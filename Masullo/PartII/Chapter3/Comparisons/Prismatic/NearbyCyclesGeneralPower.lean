module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineAssembly
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RowResult

/-!
# The perfection map on finite fibres of arbitrary coefficient diagrams

The cone calculation here uses the conventions of NearbyCyclesAffineAssembly
for an arbitrary equivariant arrow of cosimplicial rings.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits Opposite TauCeti
open NearbyLaurent NearbyCoverage NearbyRoof NearbyIntegral
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints
open Masullo.ADIV.Interpolation Masullo.ADIV.Interpolation.NearbyCycles
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open FiniteFixed CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard

universe u

namespace PerfectChart

section Cone

variable {K L : CochainComplex AddCommGrpCat.{u} ℤ} (φ : K ⟶ K) (ψ : L ⟶ L)

private def changeCone {A : CochainComplex AddCommGrpCat.{u} ℤ} {x y : A ⟶ A}
    (hx : x = y) : (mappingCone x)⟦(-1 : ℤ)⟧ ≅ (mappingCone y)⟦(-1 : ℤ)⟧ :=
  eqToIso (congrArg (fun f => (mappingCone f)⟦(-1 : ℤ)⟧) hx)

private theorem coneSquare {A B : CochainComplex AddCommGrpCat.{u} ℤ}
    {x y : A ⟶ A} {z w : B ⟶ B} (hx : x = y) (hz : z = w)
    {a b : A ⟶ B} (ha : x ≫ a = a ≫ z) (hb : y ≫ b = b ≫ w) (h : a = b) :
    (mappingCone.map x z a a ha)⟦(-1 : ℤ)⟧' ≫
      (changeCone hz).hom =
    (changeCone hx).hom ≫
      (mappingCone.map y w b b hb)⟦(-1 : ℤ)⟧' := by
  subst y w b
  exact (comp_id _).trans (id_comp _).symm

private theorem reduce_sub (m : ℕ) :
    reduceMap m (𝟙 _ - φ) = 𝟙 _ - (FiniteFixed.reduction m).map φ := by
  change (FiniteFixed.reduction m).map (𝟙 K - φ) = _
  rw [Functor.map_sub, CategoryTheory.Functor.map_id]

private def coneIso (m : ℕ) : finiteFibre m (𝟙 _ - φ) ≅ finiteFixedPoints K φ m :=
  changeCone (reduce_sub φ m)

private theorem cone_natural (m : ℕ) (f : K ⟶ L) (hf : φ ≫ f = f ≫ ψ) :
    fibreSquare m f f (one_sub_square _ hf) ≫ (coneIso ψ m).hom =
      (coneIso φ m).hom ≫ fixedMap φ ψ m f hf := by
  unfold fibreSquare fixedMap fibreMap coneIso
  have h := (reduceMap_comp m _ _).symm.trans ((congrArg (reduceMap m)
    (one_sub_square _ hf)).trans (reduceMap_comp m _ _))
  have k : (FiniteFixed.reduction m).map φ ≫ (FiniteFixed.reduction m).map f =
      (FiniteFixed.reduction m).map f ≫ (FiniteFixed.reduction m).map ψ := by
    rw [← Functor.map_comp, hf, Functor.map_comp]
  exact coneSquare (reduce_sub φ m) (reduce_sub ψ m) h (one_sub_square _ k)
    (rfl : reduceMap m f = (FiniteFixed.reduction m).map f)


end Cone

section Values

open ArtinSchreier

private theorem valueMap_eq {A B : CosimplicialObject CommRingCat.{u}} (a : A ⟶ A) (b : B ⟶ B)
    (t : A ⟶ B) (h : a ≫ t = t ≫ b) (m : ℕ)
    (k : cochains.map a ≫ cochains.map t = cochains.map t ≫ cochains.map b) :
    FixedNatural.valueMap a b t h m =
      FiniteFixed.lift.map (fixedMap _ _ m _ k) := by
  apply (cancel_epi (FixedNatural.finiteIso (cochains.map a) m).hom).mp
  rw [← FixedNatural.value_natural, Choices.induced_eq a b t h k]
  exact FixedNatural.finite_natural _ _ _ k m

private theorem mapSquare {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D)
    {A B X Y : C} {a : A ⟶ B} {b : X ⟶ Y} {f : A ⟶ X} {g : B ⟶ Y} (h : a ≫ g = f ≫ b) :
    G.map a ≫ G.map g = G.map f ≫ G.map b :=
  (G.map_comp a g).symm.trans ((congrArg G.map h).trans (G.map_comp f b))



/-- Passing an equivariant comparison to the actual reduced fibre
in the universe of Laurent sections. -/
theorem quasi_fixed {A B : CosimplicialObject CommRingCat.{u}} (a : A ⟶ A) (b : B ⟶ B)
    (t : A ⟶ B) (h : a ≫ t = t ≫ b) (m : ℕ)
    (hi : IsIso ((FiniteFixed.derivedReduction m).map (Choices.induced a b t h)))
    (k : cochains.map a ≫ cochains.map t = cochains.map t ≫ cochains.map b) :
    QuasiIso ((AddCommGrpCat.uliftFunctor.{u+1,u}.mapHomologicalComplex (.up ℤ)).map (fibreSquare m (cochains.map t) (cochains.map t) (one_sub_square _ k))) := by
  have hn := FixedNatural.value_natural a b t h m
  have hv : IsIso (FixedNatural.valueMap a b t h m) := by
    have : IsIso ((FixedNatural.finiteIso (cochains.map a) m).hom ≫
        FixedNatural.valueMap a b t h m) := by
      rw [← hn]
      exact IsIso.comp_isIso' hi (FixedNatural.finiteIso (cochains.map b) m).isIso_hom
    exact IsIso.of_isIso_comp_left (FixedNatural.finiteIso (cochains.map a) m).hom _
  have q := mapSquare FiniteFixed.lift.{u}
    (cone_natural (cochains.map a) (cochains.map b) m (cochains.map t) k)
  erw [← valueMap_eq a b t h m k] at q
  rw [← isIso_Q_map_iff_quasiIso]
  have : IsIso (FiniteFixed.lift.map
      (fibreSquare m (cochains.map t) (cochains.map t) (one_sub_square _ k)) ≫
        FiniteFixed.lift.map (coneIso (cochains.map b) m).hom) := by
    rw [q]
    exact IsIso.comp_isIso' (FiniteFixed.lift.mapIso (coneIso _ m)).isIso_hom hv
  exact IsIso.of_isIso_comp_right (FiniteFixed.lift.map
    (fibreSquare m (cochains.map t) (cochains.map t) (one_sub_square _ k)))
    (FiniteFixed.lift.map (coneIso (cochains.map b) m).hom)

end Values

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}
    {R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
    (o : P.obj.prism.Orientation) (D : RelativeCech p R)

local notation "𝒰" => Reflection.unit o.ideal_eq D
local notation "𝒢" => Coherent.coefficients p R o.gen
local notation "φ" => Coherent.operation p R o.gen
local notation "α" => Functor.whiskerLeft (Coherent.chart D) (φ)
local notation "β" => Reflection.action o.ideal_eq D

theorem unit_comm :
    (α) ≫ Functor.whiskerRight (𝒰) (𝒢) = Functor.whiskerRight (𝒰) (𝒢) ≫ (β) :=
  NatTrans.ext (funext fun a => ((φ).naturality ((𝒰).app a)).symm)

theorem invert_unit [Algebra.Smooth (P.obj.carrier ⧸ P.obj.prism.ideal) R]
    (hp : DeltaRing.IsPerfect p.val P.obj.carrier) (r : ℕ) :
    IsIso ((FiniteFixed.derivedReduction (p.val ^ r)).map
      (Choices.induced (α) (β) (Functor.whiskerRight (𝒰) (𝒢)) (unit_comm o D))) := by
  let K := RelativeLaurent.ofCech D o.gen
  let F := FiniteFixed.derivedReduction (C := AddCommGrpCat.{u+1}) (p.val ^ r)
  have h := Reflection.invert_toPerfect_pow P.obj.prism o.ideal_eq P.property hp.bijective K r
  have i := Choices.induced_iso K.frob (α) (Global.orbitIso K).hom
    (Global.orbitIso_comm K) inferInstance
  have hc := congrArg F.map (Choices.induced_comp K.frob (α) (β)
    (Global.orbitIso K).hom (Functor.whiskerRight (𝒰) (𝒢)) (Global.orbitIso_comm K)
    (unit_comm o D))
  rw [CategoryTheory.Functor.map_comp] at hc
  have j := (congrArg IsIso hc).mpr h
  exact IsIso.of_isIso_comp_left
    (F.map (Choices.induced K.frob (α) (Global.orbitIso K).hom (Global.orbitIso_comm K))) _

end PerfectChart


end Masullo.Foundations.PrismaticSite.NearbyAssembly
