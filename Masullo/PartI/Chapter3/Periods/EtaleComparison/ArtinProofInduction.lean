module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofStep

/-!
# Induction on the length of elementary towers

The relative calculation only uses vanishing on a smooth base of
smaller dimension. That base need not itself be an elementary tower.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits Abelian Opposite AlgebraicGeometry TopologicalSpace
open Masullo.ADI.Scholze EtaleToClassicalSite Stacks.EtaleCohomology

local notation "pt" => Spec (CommRingCat.of ℂ)
local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "C(" s ")" => complexPointSpace s
attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance high] GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

open Stacks.Cohomology.FreeYonedaUnivLE
local notation "Loc(" T ")" => localHomeo.Over ⊤ T

variable (A : Ab₁) (n : ℕ) {X : Scheme.{0}} (s : X ⟶ pt) [Smooth s]

/-- The relative cohomological dimension bound is vacuous in degrees
zero and one. -/
theorem CurveBound.low (h : n ≤ 1) : CurveBound A n := by
  intro X s _ U S f t _ hf e q hq
  omega

theorem CurveBound.mono (d : CurveBound A n) {m : ℕ} (h : m ≤ n) : CurveBound A m := by
  intro X s _ U S f t _ hf e q hq
  exact d s U f t hf e q (hq.trans h)

/-- The bound and the first-degree refinement can both be checked
on the same selected families. -/
@[expose] def SelectedCurves (A : Ab₁) (n : ℕ) : Prop :=
  ∀ {X : Scheme.{0}} (s : X ⟶ pt) [Smooth s] (d : ℕ) (V : X.Etale),
    Tower (d+1) (V.hom ≫ s) → ∀ x : V.left, IsClosed ({x} : Set V.left) →
      ∃ (U : X.Etale) (j : U ⟶ V) (S : Scheme.{0}) (f : U.left ⟶ S) (t : S ⟶ pt)
        (e : f ≫ t = U.hom ≫ s) (W : X.Etale) (i : W ⟶ U),
        x ∈ Set.range (i ≫ j).left ∧ IsElementaryFibration f ∧ SmoothOfRelativeDimension d t ∧
          (∀ y : C(t), IsIntegral (pullback (i.left ≫ f) y.val)) ∧ FirstOnCurves s i f t A e ∧
          AboveOne (localTopology C(t)) (family ((realize s).obj U) (pointMap f e))
            ((constantSheaf (localTopology C(s)) Ab₁).obj A) n

/-- Vanishing at closed points for towers of a given length. -/
theorem kills_selected (r : SelectedCurves A n) (d : ℕ) :
    KillsOn s (fun V => Tower d (V.hom ≫ s)) A n := by
  induction d generalizing X with
  | zero =>
    intro q hq V hv a x hx
    exact kill_on_point s A q V hv a x
  | succ d ih =>
    intro q hq V hv a x hx
    obtain ⟨U, j, S, f, t, e, W, i, ⟨w, hw⟩, hf, ht, hi, first, b⟩ := r s d V hv x hx
    have := SmoothOfRelativeDimension.smooth d t
    have base : LocalVanishing t A n :=
      vanishing_of_basis t _ A n (fixed_cover t d) (ih t)
    let y := (Ext.mk₀ ((freeYoneda.{1} (localTopology C(s))).map
      ((realize s).map j))).comp a (zero_add (q+1))
    obtain ⟨Y, k, hk, z, hz⟩ := kill_in_family_of_bound s i f t A q e hf hi
      (fun k hk => b k (hk.trans hq)) first (fun m hm => base m (hm.trans_le hq)) y w
    refine ⟨Y, k ≫ j, ?_, z, (congrArg j.left hz).trans hw⟩
    change (Ext.mk₀ ((freeYoneda.{1} (localTopology C(s))).map
      ((realize s).map (k ≫ j)))).comp a _ = 0
    rw [Functor.map_comp, Functor.map_comp, ← Ext.mk₀_comp_mk₀_assoc]
    exact hk

/-- The uniform curve test implies the selected one. -/
theorem selected_of_curves (b : CurveBound A n) (r : CurveRefinements A) : SelectedCurves A n := by
  intro X s _ d V hv x hx
  obtain ⟨U, j, S, f, t, e, W, i, hw, hf, ht, hi, first⟩ := r s d V hv x hx
  have := SmoothOfRelativeDimension.smooth d t
  exact ⟨U, j, S, f, t, e, W, i, hw, hf, ht, hi, first, b s U f t hf e⟩

theorem kills_towers (b : CurveBound A n) (r : CurveRefinements A) (d : ℕ) :
    KillsOn s (fun V => Tower d (V.hom ≫ s)) A n :=
  kills_selected A n s (selected_of_curves A n b r) d

/-- A simultaneous test on chosen families suffices for comparison. -/
theorem imageClass_of_selected (r : SelectedCurves A n) :
    Function.Bijective (imageClass s ((constantSheaf X.smallEtaleTopology Ab₁).obj A) n) := by
  apply imageClass_of_basis s _ A n (tower_cover s) (fun _ hv => hv.choose_spec.preconnected)
  rintro q hq V ⟨d, hd⟩
  exact kills_selected A n s r d q hq V hd

/-- Étale local effacement of positive-degree classes on arbitrary
smooth complex schemes, assuming the two relative curve statements. -/
theorem vanishing_of_curves (b : CurveBound A n) (r : CurveRefinements A) :
    LocalVanishing s A n := by
  apply vanishing_of_basis s _ A n (tower_cover s)
  rintro q hq V ⟨d, hd⟩
  exact kills_towers A n s b r d q hq V hd

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. A criterion for the
actual comparison using relative curve families. -/
theorem imageClass_of_curves (b : CurveBound A n) (r : CurveRefinements A) :
    Function.Bijective (imageClass s ((constantSheaf X.smallEtaleTopology Ab₁).obj A) n) :=
  imageClass_of_local s A n (constants_local s A (connected_charts s))
    (vanishing_of_curves A n s b r)

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
