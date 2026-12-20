#############################################################################
##
##  dixon_rational.g
##
##  Construction of rational matrix representations of a finite group by
##  Dixon's method (J.D. Dixon, DIMACS Ser. 11 (1993), 105-112), using a
##  rational chi-subgroup: a subgroup H with a linear character theta of H
##  taking values in {1,-1} such that <chi_H, theta> = 1.
##
##  Usage (GAP 4):
##    Read("dixon_rational.g");
##    G   := PSL(3,3);;
##    tbl := CharacterTable(G);;
##    chi := First(Irr(tbl), x -> x[1] = 12 and ForAll(x, IsRat));;
##    pair := FindRationalChiSubgroup(G, tbl, chi);;   # [H, theta]
##    rep  := DixonRepresentation(G, tbl, chi, pair[1], pair[2]);;
##    VerifyRepresentation(G, tbl, chi, rep);
##
##  The element-to-class lookup is stored explicitly, so this code is meant
##  for groups of moderate order (up to a few hundred thousand elements).
##
#############################################################################

# A lookup table: element of G -> position of its class in tbl.
ClassLookup := function(G, tbl)
  local dict, ccl, i, g;
  dict := NewDictionary(One(G), true, G);
  ccl := ConjugacyClasses(tbl);
  for i in [1..Length(ccl)] do
    for g in AsList(ccl[i]) do AddDictionary(dict, g, i); od;
  od;
  return dict;
end;

# Rational linear characters of H (values in {1,-1}), as class functions.
RationalLinearCharacters := H ->
  Filtered(LinearCharacters(H), th -> ForAll(ValuesOfClassFunction(th), IsRat));

# Search the conjugacy classes of subgroups of G, by increasing order,
# for H and theta with <chi_H, theta> = 1.  Returns [H, theta] or fail.
FindRationalChiSubgroup := function(G, tbl, chi)
  local ccs, c, H, th;
  ccs := ShallowCopy(ConjugacyClassesSubgroups(G));
  SortBy(ccs, c -> Size(Representative(c)));
  for c in ccs do
    H := Representative(c);
    for th in RationalLinearCharacters(H) do
      if ScalarProduct(RestrictedClassFunction(ClassFunction(tbl, chi), H), th) = 1 then
        return [H, th];
      fi;
    od;
  od;
  return fail;
end;

# Dixon's construction.  Returns a record with the generators of G, their
# images (rational d x d matrices) and the chosen elements x_1, ..., x_d.
DixonRepresentation := function(G, tbl, chi, H, theta)
  local lookup, chiE, Hel, thetaH, alpha, alphaCache, d, xs, B, el, cand,
        rows, Ainv, A, rho, gens, x, i, j, newB;
  lookup := ClassLookup(G, tbl);
  chiE := g -> chi[LookupDictionary(lookup, g)];
  Hel := AsList(H);
  thetaH := List(Hel, h -> h^theta);
  alphaCache := NewDictionary(One(G), true, G);
  # alpha(t) = sum_{h in H} theta(h^-1) chi(h t^-1); theta(h^-1) = theta(h)
  # because theta is real.
  alpha := function(t)
    local v, k, ti;
    v := LookupDictionary(alphaCache, t);
    if v <> fail then return v; fi;
    ti := t^-1; v := 0;
    for k in [1..Length(Hel)] do v := v + thetaH[k] * chiE(Hel[k] * ti); od;
    AddDictionary(alphaCache, t, v);
    return v;
  end;
  d := chi[1];
  # Choose x_1, ..., x_d greedily so that [alpha(x_j x_i^-1)] is invertible.
  xs := [One(G)]; B := [[alpha(One(G))]];
  if B[1][1] = 0 then Error("alpha(1) = 0: H is not a chi-subgroup"); fi;
  for el in Enumerator(G) do
    if Length(xs) = d then break; fi;
    cand := Concatenation(xs, [el]);
    newB := List(cand, a -> List(cand, b -> alpha(b * a^-1)));
    if RankMat(newB) = Length(cand) then xs := cand; B := newB; fi;
  od;
  if Length(xs) < d then Error("could not find d independent rows"); fi;
  Ainv := B^-1;
  # A(x) = [alpha(x_j x^-1 x_i^-1)]_{i,j};  rho(x) = A(x) A(1)^-1.
  rho := function(x)
    local xi;
    xi := x^-1;
    return List(xs, a -> List(xs, b -> alpha(b * xi * a^-1))) * Ainv;
  end;
  gens := GeneratorsOfGroup(G);
  return rec(gens := gens, images := List(gens, rho), xs := xs, rho := rho);
end;

# Checks: the matrices are rational, the map is a homomorphism of G
# (GroupHomomorphismByImages checks that the defining relations hold),
# and its character is chi.
VerifyRepresentation := function(G, tbl, chi, rep)
  local hom, ok, i, g;
  ok := ForAll(rep.images, m -> ForAll(m, r -> ForAll(r, IsRat)));
  Print("rational entries: ", ok, "\n");
  hom := GroupHomomorphismByImages(G, Group(rep.images), rep.gens, rep.images);
  Print("homomorphism: ", hom <> fail, "\n");
  if hom = fail then return false; fi;
  for i in [1..NrConjugacyClasses(tbl)] do
    g := Representative(ConjugacyClasses(tbl)[i]);
    if TraceMat(ImagesRepresentative(hom, g)) <> chi[i] then
      Print("character mismatch on class ", i, "\n"); return false;
    fi;
  od;
  Print("character equals chi: true\n");
  return ok;
end;
