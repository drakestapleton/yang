(* Wolfram Language. Run with wolframscript -file scripts/plaquette_clock.wl
   replay|campaign summary-directory raw-directory output-directory *)
ClearAll["Global`*"];
fail[msg_] := (Print["FAIL ", msg]; Exit[1]);
require[test_, msg_] := If[!TrueQ[test], fail[msg]];
args = Rest[$ScriptCommandLine];
require[Length[args] == 4, "expected replay|campaign summaries raw output"];
{mode, summaries, raw, out} = args;
require[MemberQ[{"replay", "campaign"}, mode], "unknown cohort"];
ids = If[mode == "replay", Range[40, 55], Range[100, 163]];
extent = 16; observations = 768; lags = Range[0, extent/2];
stem[i_] := "T16-chain" <> ToString[i];
file[dir_, i_, suffix_] := FileNameJoin[{dir, stem[i] <> suffix}];
require[Sort[FileNameTake /@ FileNames["*.gz", raw]] == Sort[(stem[#] <> ".tsv.gz") & /@ ids],
  "incomplete or mixed raw cohort"];
If[!DirectoryQ[out], CreateDirectory[out, CreateIntermediateDirectories -> True]];
(* Hash the decompressed bytes, as in both campaign manifests. *)
cohortDirectory = DirectoryName[ExpandFileName[raw]];
manifest = Rest[Import[FileNameJoin[{cohortDirectory,"manifest.tsv"}],"Table","FieldSeparators"->"\t"]];
require[Length[manifest] == Length[ids] && Sort[manifest[[All,1]]] == Sort[(stem[#]<>".tsv.gz") & /@ ids],
  "manifest and preregistered IDs disagree"];
digests = AssociationThread[manifest[[All,1]],manifest[[All,3]]];
(* Binary conversion preserves signed binary64 sums and the exact recorded slice bits. *)
decode[words_] := ImportByteArray[ExportByteArray[Flatten[words], "UnsignedInteger64",
  ByteOrdering -> -1], "Real64", ByteOrdering -> -1];
(* Each shifted boundary is a rotation of the same time circle. *)
selectedOrigins[d_] := Module[{ends = Mod[Range[0, extent-1]+d, extent], interiors, mixed},
  interiors = Select[Range[0,extent-1], Function[t, With[{v = ends[[t+1]]},
    Mod[t,4] != 0 && Mod[v,4] != 0 && (d == 0 || Quotient[t,4] != Quotient[v,4])]]];
  mixed = Select[Range[0,extent-1], Xor[Mod[#,4] == 0, Mod[ends[[#+1]],4] == 0] &];
  Length[If[interiors == {},mixed,interiors]]
];
expectedSelected = observations (selectedOrigins /@ lags);
readSummary[i_] := Module[{s, a, v},
  s = OpenRead[file[summaries, i, ".summary"]];
  a = ReadList[s, ConstantArray[Number, 9]]; Close[s];
  require[Dimensions[a] == {9, 9} && a[[All, 1]] == ConstantArray[i, 9] &&
    a[[All, 2]] == lags && a[[All, 3]] == ConstantArray[observations extent, 9] &&
    a[[All, 4]] == expectedSelected, {"summary", i}];
  v = Transpose[Partition[decode[a[[All, 5 ;; 9]]], 5]];
  (* Five rows of means, ordinary and selected products then the three endpoints. *)
  MapThread[Divide, {v, a[[All, #]] & /@ {3, 4, 3, 4, 4}}]
];
readSlices[i_] := Module[{s, a, moments, names, last, more},
  With[{payload = Import[file[raw, i, ".tsv.gz"], {"GZIP", "Byte"}]},
    require[Hash[ByteArray[payload],"SHA256","HexString"] == digests[stem[i]<>".tsv.gz"], {"raw SHA-256",i}];
    s = StringToStream[FromCharacterCode[payload,"ASCII"]]];
  require[Read[s, Record] == StringRiffle[{"SLAB4", "16", ToString[i], "1024", "768", "48"}, "\t"], {"header", i}];
  a = ReadList[s, ConstantArray[Number, 7], extent observations];
  last = Read[s, Record]; more = Read[s, Record]; Close[s];
  require[last == "END" && more === EndOfFile && Dimensions[a] == {extent observations, 7}, {"trailer", i}];
  names = a[[All, 1 ;; 4]];
  require[names == Flatten[Table[{extent, i, k, t}, {k, 0, observations-1}, {t, 0, extent-1}], 1], {"row order", i}];
  moments = Partition[decode[a[[All, 5 ;; 7]]], 3];
  (* A different exact offset stabilizes the independent half-difference calculation. *)
  Transpose[{moments[[All, 1]] - 0.6015625, moments[[All, 2]] - 0.6015625,
    moments[[All, 3]] - 1.203125 moments[[All, 2]] + 0.6015625^2}]
];
ordinaryEstimate[chains_] := Module[{one = chains[[All, 3, 1]], n = Length[chains]},
  Mean[chains[[All, 1 ;; 2]]] - (Total[one]^2 - one.one)/(n (n - 1))
];
jackSE[deleted_] := Sqrt[(Length[deleted]-1) Mean[(#-Mean[deleted])^2 & /@ deleted]];
jackCov[deleted_] := With[{z = (#-Mean[deleted]) & /@ deleted},
  (Length[z]-1)/Length[z] Transpose[z].z];

(* For each chain accumulate its aligned diagonal products and its contribution
   to all incident unordered replica pairs. After summing over the other chain j,
   2 sum_j halfDifference(i,j) = n xi yi + sum_j xj yj - xi sum_j yj - yi sum_j xj.
   At lag zero use the conditional second moment within each replica and omit i=j. *)
incidentTerms = Compile[{{a, _Real, 2}, {tot, _Real, 2}, {n, _Integer}, {tmax, _Integer}},
  Module[{z = Table[0., {4}, {Quotient[tmax, 2]+1}], cnt = Table[0, {Quotient[tmax, 2]+1}],
    k = 0, t = 0, d = 0, u = 0, v = 0, i = 0, j = 0, inside = False, mixed = False,
    interiorAvailable = False, p = 0., m = 0., rows = Length[a]},
    For[d = 0, d <= Quotient[tmax, 2], d++,
      interiorAvailable = False;
      For[u = 0, u < tmax, u++, v = Mod[u+d, tmax];
        If[Mod[u,4] != 0 && Mod[v,4] != 0 && (d == 0 || Quotient[u,4] != Quotient[v,4]), interiorAvailable = True]];
      For[i = 1, i <= rows, i++,
        t = Mod[i-1, tmax]; k = Quotient[i-1, tmax]; j = i-t+Mod[t+d,tmax];
        u = Mod[t-k,tmax]; v = Mod[u+d,tmax];
        p = a[[i,1]] a[[j,1]];
        z[[1,d+1]] += p;
        z[[3,d+1]] += n p - a[[i,1]] tot[[j,1]] - a[[j,1]] tot[[i,1]];
        inside = Mod[u,4] != 0 && Mod[v,4] != 0 && (d == 0 || Quotient[u,4] != Quotient[v,4]);
        mixed = Xor[Mod[u,4] == 0, Mod[v,4] == 0];
        If[If[interiorAvailable, inside, mixed],
          cnt[[d+1]]++;
          m = If[d == 0, a[[i,3]], a[[i,2]] a[[j,2]]];
          z[[2,d+1]] += m;
          z[[4,d+1]] += If[d == 0, (n-2) m - 2 a[[i,2]] (tot[[i,2]]-a[[i,2]]),
            n m - a[[i,2]] tot[[j,2]] - a[[j,2]] tot[[i,2]]]
        ]
      ];
      z[[1,d+1]] /= rows; z[[3,d+1]] /= rows;
      z[[2,d+1]] /= cnt[[d+1]]; z[[4,d+1]] /= cnt[[d+1]]
    ]; z
  ]];
replicaJack[slices_] := Module[{n = Length[slices], tot, terms, diag, incident, all},
  tot = Total[slices]; terms = incidentTerms[#, tot, n, extent] & /@ slices;
  diag = Total[terms[[All, 1 ;; 2]]];
  incident = (diag + #[[3 ;; 4]])/2 & /@ terms;
  all = Total[incident]/2;
  {all/Binomial[n, 2], ((all-#)/Binomial[n-1, 2]) & /@ incident}
];

chains = readSummary /@ ids;
fixed = ordinaryEstimate[chains];
deleted = Table[ordinaryEstimate[Delete[chains, i]], {i, Length[ids]}];
{replica, repDeleted} = replicaJack[readSlices /@ ids];
fixedSE = jackSE[deleted]; repSE = jackSE[repDeleted];
difference[m_] := m[[1]] - m[[2]];
diff = difference[fixed]; diffSE = jackSE[difference /@ deleted];
repDiff = difference[replica]; repDiffSE = jackSE[difference /@ repDeleted];
offsetDiff = fixed - replica; offsetSE = jackSE[deleted - repDeleted];

(* Compare each number with half a unit at the archived nine significant digits. *)
printedMatch[x_, ref_] := If[ref == 0, x == 0, Abs[x-ref] <= 0.5 10.^(Last[MantissaExponent[Abs[ref]]] - 9)];
asNumber[s_] := ImportString[s, "RawJSON"];
If[mode == "replay",
  fixture = DirectoryName[ExpandFileName[raw]];
  archiveRows[name_, prefix_] := StringSplit[#, "\t"] & /@ Select[
    Import[FileNameJoin[{fixture,name}], "Lines"], StringStartsQ[#, prefix] &];
  rows = Take[archiveRows["analysis.tsv", "16\t"], Length[lags]];
  reference = Map[asNumber, rows[[All,3 ;; 8]], {2}];
  check[actual_, expected_, label_] := Module[{ok},
    require[Dimensions[actual] == Dimensions[expected], {label, "dimensions"}];
    ok = MapThread[printedMatch, {actual, expected}, 2];
    require[And @@ Flatten[ok], {label, "printed precision", Position[ok, False]}]];
  check[Transpose[{fixed[[1]], fixedSE[[1]], fixed[[2]], fixedSE[[2]], diff, diffSE}],
    reference, "confirmation C(t) and paired errors"];
  rows = archiveRows["all-replica-pairs.tsv", "all_pairs\t"];
  check[Join @@ (Transpose /@ {{replica[[1]],repSE[[1]]},{replica[[2]],repSE[[2]]},{repDiff,repDiffSE}}),
    Map[asNumber, rows[[All,5 ;; 6]], {2}], "raw distinct-replica estimates and paired errors"];
  Print["PASS confirmation printed precision, 54 fixed-offset and 54 all-pairs cells"];
];

(* Profile the nonnegative amplitude at fixed q=exp(-E). On each compact fit
   window the stationary points of the rational profile are polynomial roots. *)
windowFit[start_, stop_, y_, leave_] := Module[{idx = Range[start,stop]+1, h, w, q, phi, den, fit, best, dels},
  h = jackCov[leave[[All,idx]]]; If[!PositiveDefiniteMatrixQ[h], Return[$Failed]];
  w = Rationalize[Inverse[h]/Max[Abs[Flatten[Inverse[h]]]],0];
  phi = q^(Range[start,stop]-start) + q^(extent-Range[start,stop]-start);
  den = Expand[phi.w.phi];
  fit[data_] := Module[{num, candidates, score, optimum, amp, residual},
    num = Expand[phi.w.Rationalize[data,0]];
    candidates = Join[{Exp[-12.], 1.}, Select[
      q /. NSolve[2 D[num,q] den - num D[den,q] == 0, q, Reals],
      Exp[-12.] < # < 1. &]];
    score[x_] := Max[0.,N[num /. q -> x]]^2/N[den /. q -> x];
    optimum = First[MaximalBy[candidates,score]];
    If[!TrueQ[Exp[-12.+10^-6] < optimum < Exp[-10^-6] && score[optimum]>0], Return[$Failed]];
    amp = N[(num/den) /. q -> optimum]; residual = data - amp (phi /. q -> optimum);
    {-Log[optimum], residual.LinearSolve[h,residual]}
  ];
  best = fit[y[[idx]]]; dels = fit /@ leave[[All,idx]];
  If[best === $Failed || MemberQ[dels,$Failed], Return[$Failed]];
  <|"lags"->{start,stop}, "E"->best[[1]], "SE"->jackSE[dels[[All,1]]],
    "chi2"->best[[2]], "dof"->(Length[idx]-2),
    "p"->SurvivalFunction[ChiSquareDistribution[Length[idx]-2],best[[2]]],
    "delete"->dels[[All,1]]|>
];
resolved = MapThread[Greater, {fixed,3 fixedSE}, 2];
within[values_, errors_] := MapThread[LessEqual, {Abs[values],3 errors}];
estimatorOK = And @@ Flatten[(Take[#,7] &) /@ {
  within[diff,diffSE], within[offsetDiff[[1]],offsetSE[[1]]], within[offsetDiff[[2]],offsetSE[[2]]]}];
fitOK = False; fits = {}; fitText = "";
fitEligible[signals_, agreement_] := TrueQ[signals[[7]] && agreement];
If[fitEligible[resolved[[2]],estimatorOK],
  fits = windowFit[#,6,fixed[[2]],deleted[[All,2]]] & /@ {3,4};
  If[FreeQ[fits,$Failed],
    delta = fits[[2]]["E"]-fits[[1]]["E"]; deltaSE = jackSE[fits[[2]]["delete"]-fits[[1]]["delete"]];
    fitOK = Min[(#["p"] &) /@ fits] >= 0.05 && Abs[delta]+2 deltaSE <= 0.20;
    fitText = ToString[KeyDrop[#,"delete"] & /@ fits,InputForm] <> "\nPaired energy change " <>
      ToString[{delta,deltaSE},InputForm], fitText = "A fit or one of its chain deletions was singular or on an energy boundary."],
  fitText = "The prespecified signal and estimator checks did not jointly qualify the fit comparison."
];
If[mode == "replay",
  require[fitEligible[ReplacePart[ConstantArray[True,9],6->False],True] &&
    !fitEligible[ReplacePart[ConstantArray[True,9],7->False],True] &&
    !fitEligible[ConstantArray[True,9],False], "lag-six eligibility and estimator controls"];
  (* Exercise the fit independently on a historical supported window. *)
  fit = windowFit[3,5,fixed[[2]],deleted[[All,2]]];
  require[AssociationQ[fit] && Abs[fit["E"]-1.0895441]<10^-6 && Abs[fit["chi2"]-3.7979352]<10^-6,
    {"archived fit",fit}];
  require[windowFit[3,5,fixed[[2]],ConstantArray[fixed[[2]],Length[ids]]] === $Failed,
    "singular covariance negative control"];
  model = N[10^-5 ((3/5)^lags+(3/5)^(extent-lags))];
  variations = 10^-10 Join[IdentityMatrix[Length[lags]],-IdentityMatrix[Length[lags]]];
  controls = windowFit[#,6,model,(model+# & /@ variations)] & /@ {3,4};
  require[AllTrue[controls,AssociationQ] &&
    Max[Abs[(#["E"] & /@ controls)+Log[0.6]]] < 10^-6 &&
    Min[#["p"] & /@ controls] > 0.99, "two supported fit windows"];
  controlSE = jackSE[controls[[2]]["delete"]-controls[[1]]["delete"]];
  require[0 < 2 controlSE < 0.20, "paired fit-energy stability positive control"];
  Print["PASS archived fit, both periodic fit windows, paired energy stability and singular-covariance control"]
];
rows = Transpose[Join[{lags}, Riffle[fixed,fixedSE], {diff,diffSE}, Riffle[replica,repSE],
  {repDiff,repDiffSE}, Riffle[offsetDiff,offsetSE]]];
header = {"lag","ordinary","ordinary_SE","two_level","two_level_SE","ordinary_minus_two","paired_SE",
  "replica_ordinary","replica_ordinary_SE","replica_two","replica_two_SE","replica_difference","replica_paired_SE",
  "ordinary_minus_replica","ordinary_minus_replica_SE","two_minus_replica","two_minus_replica_SE"};
require[Dimensions[rows] == {Length[lags],Length[header]} && MatrixQ[rows,NumericQ], "invalid correlation table"];
save[name_,data_,format_,opts___] := require[StringQ[Export[FileNameJoin[{out,name}],data,format,opts]],{"export",name}];
save["correlations.tsv",Prepend[rows,header],"TSV"];
series[x_,y_,se_,shift_] := MapThread[{#1+shift,Around[#2,#3]} &, {x,y,se}];
panel[x_,ys_,errors_,names_,title_,scale_] := ListPlot[
  MapThread[series[x,scale #1,scale #2,#3]&,{ys,errors,If[Length[ys]==1,{0.},{-0.09,0.09}]}],
  Frame->True, FrameTicks->{{Automatic,None},{x,None}}, PlotRange->All,
  FrameLabel->{"Time separation (lattice steps)",Row[{"Estimate \[Times] ",Superscript[10,IntegerExponent[scale,10]]}]},
  PlotLabel->title, PlotLegends->Placed[names,Below], PlotMarkers->Automatic,
  IntervalMarkers->"Fences", Axes->False, GridLines->{None,{0}}, ImagePadding->{{70,20},{45,35}},
  Background->White, FrameStyle->GrayLevel[0.3], GridLinesStyle->GrayLevel[0.8],
  LabelStyle->Directive[Black,12], ImageSize->{560,280}];
stack[panels_] := Framed[Column[panels,Alignment->Center,Spacings->1],Background->White,FrameStyle->None,FrameMargins->10];
save["correlator.png",stack[{
  panel[lags,fixed,fixedSE,{"Ordinary","Two-level"},"Wilson plaquette on "<>ToString[Length[ids]]<>" independent chains",10^6],
  panel[Drop[lags,3],Drop[#,3]& /@ {fixed[[2]],replica[[2]]},Drop[#,3]& /@ {fixedSE[[2]],repSE[[2]]},
    {"Two-level","Independent replicas"},"Long-lag estimates with one chain standard error",10^8]}],"PNG",ImageResolution->160,Background->White];
save["paired-difference.png",stack[{
  panel[lags,{diff,repDiff},{diffSE,repDiffSE},{"Fixed offset 0.6022","Independent replicas"},
    "Ordinary minus two-level",10^6],
  panel[lags,offsetDiff,offsetSE,{"Ordinary","Two-level"},"Fixed offset minus independent replicas",10^6]}],"PNG",ImageResolution->160,Background->White];
If[mode == "replay", Print["PASS correlation table and both figures exported"]; Exit[0]];
decision = If[fitOK,"Proceed to the T=24 repeat.","Close the T=16 campaign."];
leaseRows = Rest[Import[FileNameJoin[{cohortDirectory,"leases.tsv"}],"Table","FieldSeparators"->"\t"]];
require[Length[Union[leaseRows[[All,1]]]] == Length[leaseRows] &&
  SubsetQ[leaseRows[[All,1]],Union[manifest[[All,2]]]] &&
  And @@ (Last[#] == Count[manifest[[All,2]],First[#]] & /@ leaseRows) &&
  And @@ (# > 0 & /@ leaseRows[[All,5]]), "invalid FIFO lease receipts"];
held = AbsoluteTime /@ leaseRows[[All,3]]; closed = AbsoluteTime /@ leaseRows[[All,4]];
queued = AbsoluteTime["1970-01-01T00:00:00Z"] + leaseRows[[All,2]];
occupied = Total[leaseRows[[All,5]]]; elapsed = Max[closed]-Min[held];
ordered = SortBy[Transpose[{held,closed}],First];
require[And @@ Thread[held >= queued] && And @@ Thread[closed >= held] &&
  And @@ Thread[Rest[ordered[[All,1]]] >= Most[ordered[[All,2]]]] &&
  Max[Abs[closed-held-leaseRows[[All,5]]]] <= 2, "overlapping or inconsistent lease times"];
lastContiguous[row_] := Length[TakeWhile[Rest[row],TrueQ]];
fmt[x_] := StringTrim[ToString[NumberForm[N[x],{8,2}],OutputForm]];
timing = "Across "<>ToString[Length[leaseRows]]<>" leases, " <> ToString[occupied]<>
  " occupied GPU seconds and "<>ToString[Round[elapsed]]<>" elapsed seconds from first hold to final close. " <>
  fmt[3600 Length[ids]/occupied]<>" chains per occupied GPU hour. "<>
  ToString[Round[Max[closed]-Min[queued]]]<>" elapsed seconds including the first queue.";
seriesNames = {"ordinary minus two-level","ordinary minus independent replicas","two-level minus independent replicas"};
agreementFlags = {within[diff,diffSE], within[offsetDiff[[1]],offsetSE[[1]]], within[offsetDiff[[2]],offsetSE[[2]]]};
exceptions = Flatten[MapThread[Function[{name,flags},
  (name <> " at lag " <> ToString[#] & /@ Pick[lags,flags,False])],{seriesNames,agreementFlags}]];
exceptionText = If[exceptions == {}, "All paired estimator differences were within three paired standard errors on lags 0 through 8.",
  "Paired differences beyond three standard errors on lags 0 through 8 were " <> StringRiffle[exceptions,", "] <> "."];
lagText[row_] := Replace[Pick[lags,row,True], {{} -> "none", found_List :> StringRiffle[ToString /@ found,", "]}];
signalText = "Two-level C(6) was (" <> fmt[10^8 fixed[[2,7]]] <> " \:00b1 " <> fmt[10^8 fixedSE[[2,7]]] <>
  ") \:00d7 10\:207b\:2078. The estimate divided by its chain standard error was " <> fmt[fixed[[2,7]]/fixedSE[[2,7]]] <> ". " <>
  "The planning standard error was 2.07 \:00d7 10\:207b\:2078.";
ranges = "The ordinary estimator resolved lags " <> lagText[resolved[[1]]] <>
  ". The two-level estimator resolved lags " <> lagText[resolved[[2]]] <>
  ". Resolution requires a positive estimate greater than three whole-chain standard errors.";
publicFit = Which[
  fits === {}, "The signal and estimator checks did not jointly qualify the two periodic fit windows.",
  MemberQ[fits,$Failed], "A covariance or fitted energy failed the preregistered fit checks in the full sample or a chain deletion.",
  True, StringRiffle[MapThread[Function[{f,window}, "The "<>window<>" fit gave E = "<>fmt[f["E"]]<>
    " \:00b1 "<>fmt[f["SE"]]<>" in lattice units (\:03c7\:00b2 = "<>fmt[f["chi2"]]<>", "<>ToString[f["dof"]]<>
    " degrees of freedom, p = "<>fmt[f["p"]]<>")."],{fits,{"3\:20136","4\:20136"}}]," "] <>
    " The paired energy shift was "<>fmt[delta]<>" \:00b1 "<>fmt[deltaSE]<>". The allowed two-standard-error interval was \:00b10.20."
];
report = StringRiffle[{decision, timing, "Two-level C(6) and chain standard error " <>
  ToString[{fixed[[2,7]],fixedSE[[2,7]]},InputForm],
  "Last contiguous positive lag (ordinary, two-level) " <> ToString[lastContiguous /@ resolved,InputForm],
  "Resolved lags (ordinary, two-level) " <> ToString[Pick[lags,#,True]& /@ resolved,InputForm],
  "Estimator agreement through lag six " <> ToString[estimatorOK],exceptionText,fitText}, "\n"];
save["decision.txt",report<>"\n","Text"]; Print[report];
resultMarkdown = StringRiffle[{
  "# Wilson plaquette on "<>ToString[Length[ids]]<>" independent chains",
  "**"<>decision<>"** "<>signalText<>" "<>ranges,
  publicFit<>" "<>exceptionText,
  "The periodic SU(2) lattice had 8\:00b3 spatial sites, T = 16 and \:03b2 = 2.30. Each of the "<>ToString[Count[ids,_?EvenQ]]<>" cold and "<>ToString[Count[ids,_?OddQ]]<>" hot chains supplied 768 observations after 1,024 warmup sweeps. Consecutive observations were two outer sweeps apart, with 48 inner sweeps per observation. The cohort uses a fixed offset of 0.6022. The independent-replica subtraction uses all distinct replica pairs and deletes the same whole chain in both estimates. [Preregistration](design.md) \:00b7 [Correlation estimates and paired uncertainties](correlations.tsv)",
  timing<>" [Lease timings](leases.tsv) \:00b7 [Raw slices and SHA-256 manifest](manifest.tsv) \:00b7 [Per-chain summaries](summaries/)",
  "![Connected plaquette estimates and independent-replica check at long lags](correlator.png)",
  "![Paired differences between the methods, with one whole-chain standard error](paired-difference.png)",
  "## Reproduction",
  "From the repository root, use the committed summaries and raw files to reproduce the table, figures and decision in an output directory.",
  "```sh\nd=evidence/plaquette_spectrum/clock64\nwolframscript -file scripts/plaquette_clock.wl campaign \"$d/summaries\" \"$d/raw\" /tmp/yang-clock64-result\n```",
  "The Omega reducer reads one decompressed chain on standard input. On the pinned Spark host, rebuild it and replay a chain with the commands below.",
  "```sh\nscripts/run_plaquette_spectrum.sh build-reducer\ngzip -dc \"$d/raw/T16-chain100.tsv.gz\" | build/spectrum/reduce 100 | cmp - \"$d/summaries/T16-chain100.summary\"\n```",
  "The measurement answers a finite-volume question. The general transfer theorem, located-loop density result and range of the proved physical decay bound are documented separately. [Transfer and decay proofs](transfer.md)"
}, "\n\n"];
save["README.md",resultMarkdown<>"\n","Text",CharacterEncoding->"UTF8"];
