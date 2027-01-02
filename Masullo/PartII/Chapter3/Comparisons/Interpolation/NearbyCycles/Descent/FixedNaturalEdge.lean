module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedRecoveryResult
import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic

/-! Complete II.3.8.4.1, p. 211. The coefficient edge with its degreewise formula. -/

public section
noncomputable section

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural

open CategoryTheory Category Limits Opposite TauCeti PrimeComparison FiniteFixed
open HomologicalComplex CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard
universe u


open AlgebraicTopology Generic FixedRecovery HomologicalComplex₂ Preadditive
open scoped Simplicial
attribute [local instance] AffineCris.cochainSigns

section
local notation "upN" => ComplexShape.up ℕ
variable {V : Type*} [Category* V] [Abelian V] [HasCountableCoproducts V]
local notation "bottomRow" => Functor.mapHomologicalComplex (single₀ V) upN

private def includeRow (G : CochainComplex V ℕ) : G ⟶ total ((bottomRow).obj G) upN := by
  let B : HomologicalComplex₂ V upN upN := (bottomRow).obj G
  refine CochainComplex.ofHom (fun n ↦ B.ιTotal upN n 0 n rfl) (fun n ↦ ?_)
  symm
  have hd : (B.X n).d 0 1 = 0 := HomologicalComplex.single_obj_d upN 0 (G.X n) 0 1
  rw [total_d, comp_add, B.ι_D₁, B.ι_D₂,
    B.d₁_eq upN (show (upN).Rel n (n+1) from rfl) 0 (n+1) rfl,
    B.d₂_eq upN n (show (upN).Rel 0 1 from rfl) (n+1) rfl, hd,
    zero_comp, smul_zero, add_zero, show ComplexShape.ε₁ upN upN upN (n,0) = 1 from rfl,
    one_smul]
  exact congrArg (· ≫ _) (single₀_map_f_zero (G.d n (n+1)))

private theorem includeRow_quasiIso (G : CochainComplex V ℕ) : QuasiIso (includeRow G) := by
  apply AffineCris.quasiIso_of_rowEdge G (𝟙 ((bottomRow).obj G)) (fun _ ↦ by
    rw [HomologicalComplex.id_f]
    infer_instance)
  intro n
  rw [HomologicalComplex.id_f, HomologicalComplex.id_f, Category.id_comp]
  rfl


end

variable {C : Type (u+1)} [Category.{u} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{u+1}]
    (M : Cᵒᵖ ⥤ AddCommGrpCat.{u+1})
    (I : InjectiveResolution ((presheafToSheaf J _).obj M))
    (S : SimplexCategory ⥤ Cᵒᵖ)
local notation "N" => ComplexShape.up ℕ
private def place : (S ⋙ M) ⋙ single₀ _ ≅ S ⋙ ((single₀ _).obj M).asFunctor :=
  NatIso.ofComponents (fun a ↦
    ((singleMapHomologicalComplex ((evaluation _ _).obj (S.obj a)) N 0).app M).symm) (by
    intro a b θ
    apply from_single_hom_ext
    rfl)

private def cells :
    ((single₀ _).mapHomologicalComplex N).obj ((alternatingCofaceMapComplex _).obj (S ⋙ M)) ≅
      doubleComplex (S ⋙ ((single₀ _).obj M).asFunctor) :=
  (Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso
    (single₀ _)).app (S ⋙ M) ≪≫ (alternatingCofaceMapComplex _).mapIso (place M S)

/-- Alternating cochains enter along the bottom row of the resolution. -/
def edge : ((alternatingCofaceMapComplex _).obj (S ⋙ M)) ⟶ (doubleComplex (S ⋙ (underlying J M I).asFunctor)).total N :=
  includeRow ((alternatingCofaceMapComplex _).obj (S ⋙ M)) ≫ total.map (cells M S).hom N ≫ (totalCochains _).map (recover J M I S)

theorem edge_f (n : ℕ) :
    (edge J M I S).f n = ((FixedRecovery.unit J M I).f 0).app (S.obj ⦋n⦌) ≫
      (doubleComplex (S ⋙ (underlying J M I).asFunctor)).ιTotal N n 0 n rfl := by
  let k := (alternatingCofaceMapComplex _).map (recover J M I S)
  have h : ((cells M S).hom.f n).f 0 = 𝟙 _ := by
    erw [cells, Iso.trans_hom, comp_f]
    exact id_comp _
  unfold edge
  simp only [comp_f]
  erw [← assoc, ιTotal_map _ _ (cells M S).hom N n 0 n rfl, h, id_comp]
  exact ιTotal_map _ _ k N n 0 n rfl

theorem edge_mod (m : ℕ) (hm : m ≠ 0)
    (h : ∀ a, QuasiIso ((ArcResolution.modCoefficients m).map ((recover J M I S).app a))) :
    QuasiIso ((ArcResolution.modCoefficients m).map (edge J M I S)) := by
  have h₁ := mod_quasi m _ (includeRow_quasiIso ((alternatingCofaceMapComplex _).obj (S ⋙ M)))
  have h₃ := recover_total J M I S m hm h
  have hcell : IsIso (total.map (cells M S).hom N) :=
    inferInstanceAs (IsIso ((totalFunctor _ N N N).map (cells M S).hom))
  unfold edge
  erw [Functor.map_comp, Functor.map_comp]
  have h₂ := mod_quasi m (total.map (cells M S).hom N) (by infer_instance)
  exact quasiIso_comp _ _ (hφ := h₁) (hφ' := quasiIso_comp _ _ (hφ := h₂) (hφ' := h₃))

variable {S} {T : SimplexCategory ⥤ Cᵒᵖ}
    (P : InjectiveResolution ((presheafToSheaf J _).obj M))

/-- Checking the map on the initial cocycles suffices for a square of total cochains. -/
theorem edge_square (f : S ⋙ M ⟶ T ⋙ M)
    (b : S ⋙ (underlying J M I).asFunctor ⟶ T ⋙ (underlying J M P).asFunctor)
    (h : ∀ a, f.app a ≫ ((FixedRecovery.unit J M P).f 0).app (T.obj a) =
      ((FixedRecovery.unit J M I).f 0).app (S.obj a) ≫ (b.app a).f 0) :
    (alternatingCofaceMapComplex _).map f ≫ edge J M P T =
      edge J M I S ≫ (totalCochains _).map b := by
  apply HomologicalComplex.hom_ext
  intro n
  erw [comp_f _ (edge J M P T), comp_f (edge J M I S) _, edge_f J M P T,
    edge_f J M I S, assoc (((FixedRecovery.unit J M I).f 0).app _),
    ιTotal_map _ _ ((alternatingCofaceMapComplex _).map b) N n 0 n rfl, ← assoc, ← assoc]
  exact congrArg (· ≫ _) (h ⦋n⦌)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural
