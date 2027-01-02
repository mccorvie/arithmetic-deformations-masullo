module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_RowsQuasiIso
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_SystemMaps

/-!
# Replacement of a strict cone

Paper: Complete I.2.1.2.1, pp. 55–56. The comparison on injective replacements
agrees with the vertex-supported cochain map under the replacement unit.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.Holim.RowLimit

open CategoryTheory Finset HomologicalComplex AlgebraicTopology
open Masullo.Foundations.ChartSite Masullo.Roos
open scoped Simplicial

variable {R : Type} [CommRing R] {J : Type} [Category.{0} J]


variable (F : J ⥤ CochainComplex (ModuleCat.{0} R) ℤ)
local notation "P" => System.ofFunctor F
local notation "G" q:max => F ⋙ HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) q
local notation "P₀" q:max => zeroSystem (G q)

open Limits
variable (C : Cone F)
local notation "E" m:max => HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) m

open TauCeti

local notation "Rpl" => injectiveReplacement (ModuleCat R : Type 1)
local notation "η" => ιInjectiveReplacement (ModuleCat R : Type 1)
local notation "D" => Diagram.ofFunctor F
local notation "P'" => System.ofFunctor (F ⋙ Rpl)

theorem value_vertex (L : System R J) {m : ℤ} (x : L.total m) {k : ℕ}
    (κ : ComposableArrows J k) (j : Fin (k+1)) :
    x.val k κ j ∅ m = L.evalHom (κ.obj j) m x := by
  let α : Fin (0+1) →o Fin (k+1) := ⟨fun _ => j, fun _ _ _ => le_rfl⟩
  have e : pull κ α = ComposableArrows.mk₀ (κ.obj j) := ComposableArrows.ext₀ rfl
  have hx := (L.mem_total.mp x.property).natural κ α 0 ∅ m (empty_subset _)
  rw [ite_eq_left (show KeepsTo α 0 ∅ by simp [KeepsTo]), image_empty] at hx
  exact hx.symm.trans (eq_of_heq (L.heq_str x.val e 0 ∅ m))

theorem coneLinear_empty (m : ℤ) (x : C.pt.X m) {k : ℕ}
    (κ : ComposableArrows J k) (j : Fin (k+1)) :
    (coneLinear F C m x).val k κ j ∅ m = ((C.π.app (κ.obj j)).f m).hom x :=
  (value_vertex P _ κ j).trans (coneLinear_eval F C m x _)

theorem coneLinear_pos (m : ℤ) (x : C.pt.X m) {k : ℕ}
    (κ : ComposableArrows J k) (j : Fin (k+1)) (S : Finset (Fin (k+1)))
    (d : ℤ) (hd : d < m) : (coneLinear F C m x).val k κ j S d = 0 := by
  rw [coneLinear_apply]
  exact vertices_above F _ d hd k κ j S

/-- The strict system of the replacement has the same action as its differential graded nerve. -/
@[expose] def replacementSystem : System.Hom (P') (D).system where
  app i := 𝟙 _
  act κ i j S hij hS p q h x := by
    rw [System.ofFunctor_act]
    exact (Diagram.replaced_act F κ i j S hij hS p q h x).symm

/-- The map from the replacement of the cone point to the homotopy limit. -/
def comparison : (replacement C.pt).obj ⟶ (D).system.lim :=
  coneMap (F ⋙ Rpl) ((Rpl).mapCone C) ≫ System.limMap (replacementSystem F)

theorem comparison_f (m : ℤ) (x : (replacement C.pt).obj.X m) {k : ℕ}
    (κ : ComposableArrows J k) (j : Fin (k+1)) (S : Finset (Fin (k+1))) (d : ℤ) :
    (show (D).system.total m from ((comparison F C).f m).hom x).val k κ j S d =
      (coneLinear (F ⋙ Rpl) ((Rpl).mapCone C) m x).val k κ j S d := by
  change (System.mapHom (replacementSystem F) m
    (((coneMap (F ⋙ Rpl) ((Rpl).mapCone C)).f m).hom x)).val k κ j S d = _
  erw [coneMap_f]
  rfl

theorem comparison_natural :
    (η).app C.pt ≫ comparison F C = coneMap F C ≫ System.limMap (System.toReplacement F) := by
  ext m : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun x => (D).system.total_ext ?_)
  intro k κ j S d _ hd
  change (show (D).system.total m from ((comparison F C).f m).hom (((η).app C.pt).f m x)).val
      k κ j S d = (System.mapHom (System.toReplacement F) m (((coneMap F C).f m).hom x)).val k κ j S d
  erw [coneMap_f, comparison_f, System.mapHom_val, System.toReplacement_app]
  rcases S.eq_empty_or_nonempty with rfl | hs
  · obtain rfl : d = m := by simpa using hd
    rw [coneLinear_empty, coneLinear_empty]
    exact ConcreteCategory.congr_hom (congr_hom ((η).naturality (C.π.app (κ.obj j))) d).symm x
  · have l : d < m := by have := card_pos.mpr hs; omega
    erw [coneLinear_pos _ _ _ _ _ _ _ _ l, coneLinear_pos _ _ _ _ _ _ _ _ l, map_zero]
    rfl

theorem comparison_quasiIso (h : IsLimit C) (ha : ∀ d, RoAcyclic (G d)) (b : ℤ)
    (hb : ∀ d < b, ∀ i, IsZero ((F.obj i).X d)) : QuasiIso (comparison F C) := by
  rw [← quasiIso_iff_comp_left ((η).app C.pt), comparison_natural]
  exact quasiIso_comp _ _ (hφ := coneMap_quasiIso F C h ha b hb)
    (hφ' := System.quasiIso_limMap_toReplacement F)

end Masullo.Complete.EInfinity.Holim.RowLimit
