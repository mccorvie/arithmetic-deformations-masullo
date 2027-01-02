module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedSections_Limit
public import Masullo.PartII.Chapter3.Relative.EtaleMixedPerfectTower_Tower
public import Masullo.PartII.Chapter3.Relative.EtaleMixedReduction_Charts

/-!
# Quasi-isomorphisms through a tower of changes of coefficients
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.Sections

open CategoryTheory Limits Opposite
universe u
local notation "upZ" => ComplexShape.up ℤ
local notation "CAb" => CochainComplex Ab ℤ

open PerfectTower
universe v
variable {K : Type v} [Category.{u} K]
    {R B : Type u} [CommRing R] [CommRing B] {ρ : R →+* B}
    {L : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)}
    {H : CochainComplex.Plus (K ⥤ ModuleCat.{u} B)}

local notation "F(" r ")" => forget₂ (ModuleCat r) Ab
local notation "U(" r ")" => CategoryTheory.Functor.mapHomologicalComplex F(r) upZ

/-- An order change on the additive groups of an individual chart. -/
@[expose] def sequenceMap (s : (pullDiagram (𝟭 K) R).mapCochainComplexPlus.obj L ⟶
    (restrictDiagram ρ K).mapCochainComplexPlus.obj H) (W : K) :
    U(R).obj (L.obj.asFunctor.obj W) ⟶ U(B).obj (H.obj.asFunctor.obj W) :=
  U(R).map (evaluateChange s W)

theorem sequenceMap_natural (s : (pullDiagram (𝟭 K) R).mapCochainComplexPlus.obj L ⟶
    (restrictDiagram ρ K).mapCochainComplexPlus.obj H) {W V : K} (w : W ⟶ V) :
    U(R).map (L.obj.asFunctor.map w) ≫ sequenceMap s V =
      sequenceMap s W ≫ U(B).map (H.obj.asFunctor.map w) := by
  have h := congrArg U(R).map (evaluateChange_naturality s w)
  rw [Functor.map_comp, Functor.map_comp] at h
  exact h

private theorem sequenceBound (h : L.obj.IsStrictlyGE 0) (W : K) :
    CochainComplex.IsStrictlyGE (U(R).obj (L.obj.asFunctor.obj W)) 0 :=
  (CochainComplex.isStrictlyGE_iff _ _).mpr fun i hi ↦
    F(R).map_isZero (((evaluation K _).obj W).map_isZero
      (L.obj.isZero_of_isStrictlyGE 0 i hi))

variable {S : ℕ → Type u} [∀ n, CommRing (S n)]
    {σ : ∀ n, R →+* S n} {τ : ∀ n, S (n + 1) →+* S n}
    {M : ∀ n, CochainComplex.Plus (K ⥤ ModuleCat.{u} (S n))}
    {s : ∀ n, (pullDiagram (𝟭 K) R).mapCochainComplexPlus.obj L ⟶
      (restrictDiagram (σ n) K).mapCochainComplexPlus.obj (M n)}
    {t : ∀ n, (pullDiagram (𝟭 K) (S (n + 1))).mapCochainComplexPlus.obj (M (n + 1)) ⟶
      (restrictDiagram (τ n) K).mapCochainComplexPlus.obj (M n)}

/-- Quasi-isomorphisms on every order induce a quasi-isomorphism of the completed rows. -/
theorem tower_quasi (h : IsTowerLimit s t) {W V : K} (w : W ⟶ V)
    (hw : ∀ n, QuasiIso ((M n).obj.asFunctor.map w)) :
    QuasiIso (L.obj.asFunctor.map w) := by
  have e (Z : K) (n : ℕ) : sequenceMap (s (n + 1)) Z ≫ sequenceMap (t n) Z =
      sequenceMap (s n) Z := by
    apply HomologicalComplex.hom_ext
    intro i
    exact ConcreteCategory.hom_ext _ _ (h.compat n i Z)
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ F(R)).mp
  exact limits_quasi (K := fun n ↦ U(S n).obj ((M n).obj.asFunctor.obj W))
    (L := fun n ↦ U(S n).obj ((M n).obj.asFunctor.obj V))
    (fun n ↦ sequenceMap (t n) W) (fun n ↦ sequenceMap (t n) V)
    (fun n ↦ sequenceMap (s n) W) (fun n ↦ sequenceMap (s n) V)
    (e W) (e V) (fun i ↦ h.lift i W) (fun i ↦ h.lift i V)
    (fun n ↦ U(S n).map ((M n).obj.asFunctor.map w))
    (fun n ↦ (sequenceMap_natural (t n) w).symm) _
    (fun n ↦ sequenceMap_natural (s n) w)
    (fun n i ↦ h.surjective n i W) (fun n i ↦ h.surjective n i V)
    (fun n ↦ sequenceBound (h.bound n) W) (fun n ↦ sequenceBound (h.bound n) V)
    (fun n ↦ HomologicalComplex.quasiIso_map_of_preservesHomology _ F(S n))

end Masullo.PartII.Chapter3.EtaleMixed.Sections
