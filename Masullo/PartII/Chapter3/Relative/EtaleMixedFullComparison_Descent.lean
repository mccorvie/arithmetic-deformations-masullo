module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Affine
public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison_Reduction
public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_Comparison

/-!
# Descent of the crystalline nerve sections to intersections
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FullComparison

open CategoryTheory Limits DerivedCategory AlgebraicGeometry
open Masullo.PartII.Chapter2 (Chart)
open PerfectTower SpecialDiagonal SmoothLift
open StacksDraft.Perfect (IsPerfect isPerfect_of_iso)
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

universe u

attribute [local instance 2000] HasDerivedCategory.standard

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y) [Smooth g] [Smooth f] [IsProper f]
  {C D : Chart g} {a b : SimplexCategory} {n r : ℕ+}

open DiagramRoof
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite
attribute [local instance 2000] instHasLimitsModule

section

variable {R : Type u} [CommRing R] {K : Type (u+1)} [Category.{u} K] [EssentiallySmall.{u} K]
  {J : Type u} [Category.{u} J] (w : J ⥤ K)

private theorem pull_iff {L M : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)}
    (p : L ⟶ M) (hp : QuasiIso p.hom) : IsIso (pull w L) ↔ IsIso (pull w M) := by
  have h : IsIso (induced p) := (compare p hp).isIso_hom
  have h₀ : QuasiIso ((pre w R).mapCochainComplexPlus.map p).hom :=
    HomologicalComplex.quasiIso_map_of_preservesHomology p.hom (pre w R)
  have h₁ : IsIso (induced ((pre w R).mapCochainComplexPlus.map p)) :=
    (compare _ h₀).isIso_hom
  rw [← isIso_comp_left_iff (induced p) (pull w M), pull_natural, isIso_comp_right_iff]

end

variable {ι : Type u} [Finite ι]
  (Z : {I : Finset ι // I.Nonempty} ⥤ Chart (fibreStructure f C))

/-- Paper: Complete (II.3.5.2.7), pp. 189–190. The canonical restriction
to any labelled intersections of a finite affine open cover computes
the same derived sections. No choice of a lift occurs in the map. -/
theorem nerve_descent (a : SimplexCategory) (n : ℕ+)
    (U : ι → (pullback f C.U.hom).Opens) (hc : (⨆ i, U i) = ⊤)
    (h : ∀ j, IsOpenImmersion (Z.obj j).U.hom)
    (hr : ∀ j, Set.range (Z.obj j).U.hom = (⋂ i ∈ j.val, SetLike.coe (U i))) :
    IsIso (pull Z (plus (AlternatingRoof.diagram f C a n))) := by
  obtain ⟨s⟩ := nonempty_chartSection C a.len n
  exact (pull_iff Z _ (plusMap_quasiIso _ (rings_quasiIso f C a n))).mp
    ((pull_iff Z _ (plusMap_quasiIso _ (deRham_quasiIso f C a n s))).mpr
      (ChartCech.forms_restriction Z a s U hc h hr))

/-- A single affine open cover with its intersection labels works at
every coefficient order, for the very tower in `uncompleted_milnor`. -/
theorem nerve_cover (C : Chart g) :
    ∃ (ι : Type u) (_ : Finite ι) (U : ι → (pullback f C.U.hom).Opens)
      (Z : {I : Finset ι // I.Nonempty} ⥤ Chart (fibreStructure f C)),
      (∀ i, IsAffineOpen (U i)) ∧ (⨆ i, U i) = ⊤ ∧
      (∀ j, IsOpenImmersion (Z.obj j).U.hom ∧
        Set.range (Z.obj j).U.hom = (⋂ i ∈ j.val, SetLike.coe (U i))) ∧
      ∀ (a : SimplexCategory) (n : ℕ+),
        IsIso (pull Z (plus (AlternatingRoof.diagram f C a n))) := by
  obtain ⟨I, hI, V, T, ho, hc, ht, _⟩ := ChartCech.exists_presentation f C
  exact ⟨I, hI, V, T, ho, hc, ht, fun a n ↦
    nerve_descent f T a n V hc (fun j ↦ (ht j).1) (fun j ↦ (ht j).2)⟩

end Masullo.PartII.Chapter3.EtaleMixed.FullComparison
