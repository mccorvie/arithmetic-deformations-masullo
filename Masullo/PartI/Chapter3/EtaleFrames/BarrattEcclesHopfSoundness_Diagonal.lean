module

public import Masullo.PartI.Chapter3.EtaleFrames.ShuffleOperadAdapter
public import Mathlib.CategoryTheory.Monoidal.Comon_
public import TauCeti.AlgebraicTopology.SimplicialObject.AlexanderWhitney
import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesHopfSoundness_Diagonal_Imports

/-!
# The normalized Alexander–Whitney diagonal

The diagonal on free simplicial modules takes a basis simplex to its tensor
square. The Alexander–Whitney map takes this to the sum over cuts. The
Dold–Kan projector ensures that this formula descends to the normalized
quotient, and the quotient is epic, so the coalgebra laws descend as well.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity

open CategoryTheory MonoidalCategory Limits HomologicalComplex AlgebraicTopology
  AlgebraicTopology.DoldKan BarrattEccles
open scoped Simplicial TensorProduct

namespace AlexanderWhitney
open scoped ComonObj

section
variable {C : Type*} [Category* C] [MonoidalCategory C]
  {X Y : C} [ComonObj X] (p : X ⟶ Y) [Epi p]
  (e : Y ⟶ 𝟙_ C) (d : Y ⟶ Y ⊗ Y)

@[instance_reducible] private def ofEpi (he : p ≫ e = ε[X]) (hd : p ≫ d = Δ[X] ≫ (p ⊗ₘ p)) :
    ComonObj Y where
  counit := e
  comul := d
  counit_comul := by
    apply (cancel_epi p).mp
    rw [← Category.assoc, hd, Category.assoc, tensorHom_comp_whiskerRight, he,
      ComonObj.counit_comul_hom]
  comul_counit := by
    apply (cancel_epi p).mp
    rw [← Category.assoc, hd, Category.assoc, tensorHom_comp_whiskerLeft, he,
      ComonObj.comul_counit_hom]
  comul_assoc := by
    apply (cancel_epi p).mp
    rw [← Category.assoc, ← Category.assoc p d, hd, Category.assoc, Category.assoc,
      tensorHom_comp_whiskerLeft, tensorHom_comp_whiskerRight_assoc, hd,
      ← whiskerLeft_comp_tensorHom, ← whiskerRight_comp_tensorHom_assoc,
      associator_naturality, ← Category.assoc, ComonObj.comul_assoc, Category.assoc, Category.assoc]

end

section
variable {C : Type*} [Category* C] [MonoidalCategory C]
  {X : C} (i : 𝟙_ C ⟶ X) (e : X ⟶ 𝟙_ C) (d : X ⟶ X ⊗ X)

private theorem laws_at (he : i ≫ e = 𝟙 _) (hd : i ≫ d = (λ_ (𝟙_ C)).inv ≫ (i ⊗ₘ i)) :
    (i ≫ d ≫ e ▷ X = i ≫ (λ_ X).inv) ∧
    (i ≫ d ≫ X ◁ e = i ≫ (ρ_ X).inv) ∧
    (i ≫ d ≫ X ◁ d = i ≫ d ≫ d ▷ X ≫ (α_ X X X).hom) := by
  let := ComonObj.instTensorUnit C
  have hu : i ≫ d = Δ[𝟙_ C] ≫ (i ⊗ₘ i) := hd
  have ht : i ≫ e = ε[𝟙_ C] := he
  refine ⟨?_,?_,?_⟩
  · rw [← Category.assoc, hu, Category.assoc, tensorHom_comp_whiskerRight, ht,
      ComonObj.counit_comul_hom]
  · rw [← Category.assoc, hu, Category.assoc, tensorHom_comp_whiskerLeft, ht,
      ComonObj.comul_counit_hom]
  · rw [← Category.assoc, ← Category.assoc i d, hu, Category.assoc, Category.assoc,
      tensorHom_comp_whiskerLeft, tensorHom_comp_whiskerRight_assoc, hu,
      ← whiskerLeft_comp_tensorHom, ← whiskerRight_comp_tensorHom_assoc,
      associator_naturality, ← Category.assoc, ComonObj.comul_assoc, Category.assoc, Category.assoc]

end

variable (R : CommRingCat.{0}) (X : SSet.{0})
local notation "C" => (ModuleCat R : Type 1)
local notation "M" => ModuleCat.of R R
local notation "F" => alternatingFaceMapComplex C
local notation "V" => FreeModule R X

/-- The diagonal on the simplicial free module. -/
def diagonal : V ⟶ V ⊗ V where
  app t := Sigma.desc fun x : X.obj t ↦ (λ_ M).inv ≫
    (Sigma.ι (fun _ : X.obj t ↦ M) x ⊗ₘ Sigma.ι (fun _ : X.obj t ↦ M) x)
  naturality s t f := by
    apply Sigma.hom_ext
    intro x
    dsimp only [FreeModule, Functor.comp_map, Monoidal.tensorHom_app, sigmaConst_obj_map,
      Monoidal.tensorObj_map]
    erw [Sigma.ι_comp_map'_assoc, Category.id_comp, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc,
      Category.assoc, tensorHom_comp_tensorHom, Sigma.ι_comp_map', Category.id_comp]

/-- Send every basis simplex to one. -/
def erase : V ⟶ 𝟙_ (SimplicialObject C) where
  app t := Sigma.desc fun _ : X.obj t ↦ 𝟙 M
  naturality s t f := by
    apply Sigma.hom_ext
    intro x
    dsimp only [FreeModule, Functor.comp_map, sigmaConst_obj_map]
    erw [Sigma.ι_comp_map'_assoc, Category.id_comp, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc,
      Category.id_comp]
    rfl

local notation "ι" t:max x:max => Sigma.ι (fun _ : Functor.obj X t ↦ M) x

theorem ι_diagonal (t : SimplexCategoryᵒᵖ) (x : X.obj t) :
    ι t x ≫ (diagonal R X).app t = (λ_ M).inv ≫ (ι t x ⊗ₘ ι t x) :=
  Sigma.ι_comp_desc _ _

theorem ι_erase (t : SimplexCategoryᵒᵖ) (x : X.obj t) :
    ι t x ≫ (erase R X).app t = 𝟙 M := Sigma.ι_comp_desc _ _

@[instance_reducible] private def simplicial : ComonObj V where
  counit := erase R X
  comul := diagonal R X
  counit_comul := by
    ext t : 1
    apply Sigma.hom_ext
    intro x
    exact (laws_at (ι t x) _ _ (ι_erase R X t x) (ι_diagonal R X t x)).1
  comul_counit := by
    ext t : 1
    apply Sigma.hom_ext
    intro x
    exact (laws_at (ι t x) _ _ (ι_erase R X t x) (ι_diagonal R X t x)).2.1
  comul_assoc := by
    ext t : 1
    apply Sigma.hom_ext
    intro x
    exact (laws_at (ι t x) _ _ (ι_erase R X t x) (ι_diagonal R X t x)).2.2

local notation "π₀" => SSet.toNormalizedChainComplex X M
local notation "s₀" => SSet.fromNormalizedChainComplex X M

/-- The Alexander–Whitney diagonal on the alternating face complex. -/
@[expose] def raw : X.chainComplex M ⟶ X.chainComplex M ⊗ X.chainComplex M :=
  (F).map (diagonal R X) ≫ SimplicialObject.alexanderWhitney V V

/-- The alternating complex counit. -/
@[expose] def rawCounit : X.chainComplex M ⟶ 𝟙_ _ :=
  (F).map (erase R X) ≫ Functor.OplaxMonoidal.η (F)

/-- The normalized diagonal, by inclusion, diagonal, Alexander–Whitney and projection. -/
@[expose] def normalized : X.normalizedChainComplex M ⟶
    X.normalizedChainComplex M ⊗ X.normalizedChainComplex M :=
  s₀ ≫ raw R X ≫ (π₀ ⊗ₘ π₀)

@[expose] def counit : X.normalizedChainComplex M ⟶ 𝟙_ _ := s₀ ≫ rawCounit R X

section
private theorem projector {A B : SimplicialObject C} (f : A ⟶ B) :
    PInfty ≫ (F).map f = (F).map f ≫ PInfty :=
  ((natTransPInfty C).naturality f).symm

private theorem quotient_aw {Y : SimplicialObject C} {Z : ChainComplex C ℕ}
    (p : (F).obj Y ⟶ Z) (hp : PInfty ≫ p = p) :
    PInfty ≫ SimplicialObject.alexanderWhitney Y Y ≫ (p ⊗ₘ p) =
      SimplicialObject.alexanderWhitney Y Y ≫ (p ⊗ₘ p) := by
  have h := SimplicialObject.PInfty_comp_alexanderWhitney_comp_tensorHom_PInfty_assoc Y Y (p ⊗ₘ p)
  rwa [tensorHom_comp_tensorHom, hp] at h

end

theorem project_normalized :
    π₀ ≫ normalized R X = raw R X ≫ (π₀ ⊗ₘ π₀) := by
  erw [normalized, ← Category.assoc, SSet.toNormalizedChainComplex_fromNormalizedChainComplex,
    raw, Category.assoc, ← Category.assoc PInfty, projector R, Category.assoc,
    quotient_aw R (Y := V) (π₀) (X.PInfty_toNormalizedChainComplex M)]
  rfl

theorem project_counit : π₀ ≫ counit R X = rawCounit R X := by
  erw [counit, ← Category.assoc, SSet.toNormalizedChainComplex_fromNormalizedChainComplex,
    rawCounit, ← Category.assoc, projector R, Category.assoc,
    SimplicialObject.PInfty_comp_η_alternatingFaceMapComplex]

/-- The counital, coassociative normalized chain coalgebra. -/
@[instance_reducible] private def auxiliary : ComonObj (X.normalizedChainComplex M) := by
  letI := simplicial R X
  letI := Functor.obj.instComonObj V (F)
  have hd : Δ[(F).obj V] = raw R X := by
    rw [Functor.obj.Δ_def, SimplicialObject.alternatingFaceMapComplex_δ]
    rfl
  letI : ComonObj (X.chainComplex M) := Functor.obj.instComonObj V (F)
  apply ofEpi (π₀) (counit R X) (normalized R X)
  · exact project_counit R X
  · erw [hd]
    exact project_normalized R X

/-- Normalized chains of an arbitrary simplicial set, with the strict
Alexander–Whitney comultiplication and its counit. -/
@[instance_reducible] def coalgebra : ComonObj (X.normalizedChainComplex M) where
  counit := counit R X
  comul := normalized R X
  counit_comul := (auxiliary R X).counit_comul
  comul_counit := (auxiliary R X).comul_counit
  comul_assoc := (auxiliary R X).comul_assoc

theorem counit_vertex (x : X _⦋0⦌) :
    X.ιNormalizedChainComplex x ≫ (counit R X).f 0 = 𝟙 M := by
  rw [← SSet.ιChainComplex_toNormalizedChainComplex_f, Category.assoc,
    ← comp_f, project_counit, rawCounit, comp_f, SimplicialObject.alternatingFaceMapComplex_η_f_zero]
  change ι (Opposite.op ⦋0⦌) x ≫ (erase R X).app _ ≫ 𝟙 M = _
  erw [Category.comp_id, ι_erase]

section
variable {X} {Y : SSet.{0}} (f : X ⟶ Y)

private theorem diagonal_nat :
    Functor.whiskerRight f (sigmaConst.obj M) ≫ diagonal R Y =
      diagonal R X ≫ (Functor.whiskerRight f (sigmaConst.obj M) ⊗ₘ
        Functor.whiskerRight f (sigmaConst.obj M)) := by
  ext t : 1
  apply Sigma.hom_ext
  intro x
  dsimp only [NatTrans.comp_app, Functor.whiskerRight_app,
    Monoidal.tensorHom_app, sigmaConst_obj_map]
  erw [Sigma.ι_comp_map'_assoc, Category.id_comp, ι_diagonal, ← Category.assoc,
    ι_diagonal, Category.assoc, tensorHom_comp_tensorHom, Sigma.ι_comp_map', Category.id_comp]
  rfl

private theorem raw_nat :
    SSet.chainComplexMap f M ≫ raw R Y =
      raw R X ≫ (SSet.chainComplexMap f M ⊗ₘ SSet.chainComplexMap f M) := by
  let g := Functor.whiskerRight f (sigmaConst.obj M)
  change (F).map g ≫ raw R Y = raw R X ≫ ((F).map g ⊗ₘ (F).map g)
  erw [raw, raw, ← Functor.map_comp_assoc, diagonal_nat, Functor.map_comp,
    Category.assoc, SimplicialObject.alexanderWhitney_naturality, Category.assoc]
  rfl

/-- Naturality holds for all simplicial maps, including those creating degeneracies. -/
theorem natural :
    SSet.normalizedChainComplexMap f M ≫ normalized R Y =
      normalized R X ≫ (SSet.normalizedChainComplexMap f M ⊗ₘ SSet.normalizedChainComplexMap f M) := by
  apply (cancel_epi (X.toNormalizedChainComplex M)).mp
  rw [SSet.toNormalizedChainComplex_normalizedChainComplexMap_assoc, project_normalized,
    ← Category.assoc (π₀), project_normalized, Category.assoc, tensorHom_comp_tensorHom,
    SSet.toNormalizedChainComplex_normalizedChainComplexMap, ← tensorHom_comp_tensorHom,
    ← Category.assoc, raw_nat, Category.assoc]

end

end AlexanderWhitney

variable (R : CommRingCat.{0}) (r : ℕ)
local notation "K" => DGOperad.obj (BE R) r
local notation "M" => ModuleCat.of R R

/-- The Alexander–Whitney diagonal on the normalized permutation chains. -/
@[expose] def BE_diagonal : K ⟶ K ⊗ K :=
  AlexanderWhitney.normalized R (E (Equiv.Perm (Fin r)))

theorem BE_diagonal_coassoc :
    BE_diagonal R r ≫ K ◁ BE_diagonal R r =
      BE_diagonal R r ≫ BE_diagonal R r ▷ K ≫ (α_ K K K).hom :=
  (AlexanderWhitney.coalgebra R (E (Equiv.Perm (Fin r)))).comul_assoc

theorem BE_diagonal_action {r : ℕ} (g : Equiv.Perm (Fin r)) :
    (BE R).action g ≫ BE_diagonal R r =
      BE_diagonal R r ≫ ((BE R).action g ⊗ₘ (BE R).action g) :=
  AlexanderWhitney.natural R (EMap (fun h ↦ h * g))

/-- The coalgebra counit is the operadic augmentation in the coordinates of the point. -/
theorem BE_diagonal_counit_eq :
    AlexanderWhitney.counit R (E (Equiv.Perm (Fin r))) =
      (BE_augmentation R).app r ≫ (comIso R).inv := by
  ext n : 1
  cases n with
  | succ n => exact (isZero_single_obj_X (ComplexShape.down ℕ) 0 M _ (Nat.succ_ne_zero n)).eq_of_tgt _ _
  | zero =>
    apply SSet.normalizedChainComplex_hom_ext (X := E (Equiv.Perm (Fin r))) (R := M)
    intro x _
    rw [AlexanderWhitney.counit_vertex]
    change 𝟙 M = _ ≫ (push R (fun _ : Equiv.Perm (Fin r) ↦ ()) ≫ (comIso R).inv).f 0
    erw [comp_f, ← Category.assoc, push, SSet.ι_normalizedChainComplexMap_f]
    have hu : (E Unit).ιNormalizedChainComplex (R := M)
        ((EMap (fun _ : Equiv.Perm (Fin r) ↦ ())).app _ x) = (comIso R).hom.f 0 := by
      rw [comIso_hom, includeVertex, ChainComplex.fromSingle₀Equiv_symm_apply_f_zero]
      rfl
    erw [hu, ← comp_f, Iso.hom_inv_id]
    rfl

theorem BE_diagonal_left :
    BE_diagonal R r ≫ ((BE_augmentation R).app r ≫ (comIso R).inv) ▷ K = (λ_ K).inv := by
  rw [← BE_diagonal_counit_eq]
  exact (AlexanderWhitney.coalgebra R (E (Equiv.Perm (Fin r)))).counit_comul

theorem BE_diagonal_right :
    BE_diagonal R r ≫ K ◁ ((BE_augmentation R).app r ≫ (comIso R).inv) = (ρ_ K).inv := by
  rw [← BE_diagonal_counit_eq]
  exact (AlexanderWhitney.coalgebra R (E (Equiv.Perm (Fin r)))).comul_counit

end Masullo.Complete.EInfinity
