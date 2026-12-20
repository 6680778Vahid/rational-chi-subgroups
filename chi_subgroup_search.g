## Exhaustive search for rational chi-subgroups via tables of marks (GAP 4, CTblLib, TomLib).
## Usage: Read("chi_subgroup_search.g"); SearchGroup("M11", "out.txt");
LoadPackage("ctbllib");; LoadPackage("tomlib");;
SizeScreen([4000,24]);;
# For each group: exhaustive search over all conjugacy classes of subgroups
# for H and rational linear theta (trivial or sign with kernel K, |H:K|=2)
# with <chi_H, theta> = 1.
SearchGroup := function(n, out)
  local t, tom, fus, perms, ord, targets, M, subs, i, j, chi, best, cand,
        primes, p, syl, nsyl, res, str, G, rep, sd, info, H, K, pp, sylok, nok, k, idx, ptype;
  t := CharacterTable(n); tom := TableOfMarks(n);
  fus := FusionCharTableTom(t, tom);
  if fus = fail then AppendTo(out, n, " FUSIONFAIL\n"); return; fi;
  perms := PermCharsTom(fus, tom);
  ord := OrdersTom(tom);
  subs := SubsTom(tom);
  idx := Filtered([1..Length(Irr(t))], i -> Irr(t)[i][1] > 1 and Irr(t)[i][1] <= 100 and ForAll(Irr(t)[i], IsRat));
  targets := Irr(t){idx};
  M := List(targets, chi -> List(perms, pi -> ScalarProduct(t, chi, pi)));
  G := fail;
  if HasUnderlyingGroup(tom) or IsTableOfMarksWithGens(tom) then G := UnderlyingGroup(tom); fi;
  primes := Set(Factors(Size(t)));
  syl := List(primes, p -> First([1..Length(ord)], i -> ord[i] = p^Number(Factors(Size(t)), q -> q = p)));
  nsyl := List(syl, s -> NormalizerTom(tom, s));
  for k in [1..Length(targets)] do
    chi := targets[k];
    # candidate list: [order, H, K or 0]
    cand := [];
    for j in [1..Length(ord)] do
      if M[k][j] = 1 then Add(cand, [ord[j], 0, j, 0]); fi;
      for i in subs[j] do
        if ord[i]*2 = ord[j] and M[k][i] - M[k][j] = 1 then Add(cand, [ord[j], 1, j, i]); fi;
      od;
    od;
    Sort(cand);
    str := Concatenation(n, " chi_", String(idx[k]), " deg=", String(chi[1]),
            " ind=", String(Indicator(t,2)[idx[k]]));
    if cand = [] then
      Append(str, " NONE\n");
    else
      best := cand[1];
      sd := "?";
      if G <> fail and best[1] <= 5000 then
        sd := StructureDescription(RepresentativeTom(tom, best[3]));
      fi;
      Append(str, Concatenation(" minH=", String(best[1]), " [", sd, "] theta=",
            String(best[2]), " #cands=", String(Length(cand))));
      # Sylow and Sylow normalizers
      sylok := []; nok := [];
      for pp in [1..Length(primes)] do
        for ptype in [syl[pp]] do
          if M[k][ptype] = 1 then Add(sylok, [primes[pp],0]);
          elif ForAny(subs[ptype], i -> ord[i]*2 = ord[ptype] and M[k][i]-M[k][ptype]=1) then Add(sylok,[primes[pp],1]); fi;
        od;
        ptype := nsyl[pp];
        if M[k][ptype] = 1 then Add(nok, [primes[pp],0,ord[ptype]]);
        elif ForAny(subs[ptype], i -> ord[i]*2 = ord[ptype] and M[k][i]-M[k][ptype]=1) then Add(nok,[primes[pp],1,ord[ptype]]); fi;
      od;
      Append(str, Concatenation(" Syl=", String(sylok), " NSyl=", String(nok),
         " orders=", String(Set(List(cand, c -> c[1]))), "\n"));
    fi;
    AppendTo(out, str);
  od;
end;
