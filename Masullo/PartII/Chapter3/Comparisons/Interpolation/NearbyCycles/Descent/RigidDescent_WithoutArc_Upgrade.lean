module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcComparisonGlobal
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ValuativeUnder
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RigidDescent_WithoutArc_Isogeny
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RigidDescent_WithoutArc_Cover
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ValuativeTarget
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcOrdinaryTransport
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TorsionColumns

/-!
# From valuation covers to covers at `p`

Paper: Complete Theorem II.3.8.4.1, p. 211. A functor on rings with descent for all valuation
covers which inverts `p`-isogenies satisfies descent for all covers at `p`. The comparison with
the Čech complex of a given cover is a map of functors with descent for valuation covers, so it
may be tested on a product of valuation rings. There it is unchanged by a `p`-isogeny, and the
given cover becomes a valuation cover.
-/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.WithoutArc
universe u

open CategoryTheory Limits Generic ArcHigher ValuativeUnder ValuativeDiagram ValuativeArrow
attribute [local instance] AffineCris.cochainSigns

variable (p : ℕ) (F : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ)

/-- Isogenies are preserved by pushouts of commutative rings. -/
private theorem isogeny_pushout {R S T U : CommRingCat.{u}} {f : R ⟶ S} {g : R ⟶ T}
    {i : S ⟶ U} {j : T ⟶ U} (h : IsPushout f g i j) (hg : Isogeny p g.hom) : Isogeny p i.hom :=
  (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
    (isogeny_baseChange p)).of_isPushout h hg

/-- The Čech comparison is insensitive to isogenies of the base. -/
private theorem compare_isogeny (hi : ∀ {S T : CommRingCat.{u}} (b : S ⟶ T),
      Isogeny p b.hom → QuasiIso (F.map b)) {B C : CommRingCat.{u}} (f : B ⟶ C)
    {S T : Under B} (b : S ⟶ T) (hb : Isogeny p b.right.hom)
    (h : QuasiIso ((compare f F).app T)) : QuasiIso ((compare f F).app S) := by
  have h1 : QuasiIso ((Under.forget B ⋙ F).map b) := hi b.right hb
  have h2 : QuasiIso ((target f F).map b) := by
    refine TorsionTotal.total_map ((diagram f F).map b) fun n ↦ ?_
    exact hi ((term f n).map b).right (isogeny_pushout p (term_pushout f n b) hb)
  refine (quasiIso_iff_comp_right ((compare f F).app S) ((target f F).map b)).mp ?_
  rw [← (compare f F).naturality b]
  infer_instance

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. Descent for valuation covers and invariance under
`p`-isogenies imply descent for every cover at `p`. -/
public theorem descentAt_of_descentAll (h : DescentAll F)
    (hi : ∀ {S T : CommRingCat.{u}} (b : S ⟶ T), Isogeny p b.hom → QuasiIso (F.map b)) :
    ArcComparison.DescentAt p F := by
  intro a ha
  let f := a.hom
  have key (R : Under a.left) : QuasiIso ((compare f F).app R) := by
    refine ValuativeDetection.of_covers (compare f F) (fun R ↦ ?_) R
    obtain ⟨S, T, W, _, _, _, c, b, w, ψ, hc, hb, hw, e⟩ :=
      exists_refinement p f.hom ha R.hom.hom
    let S' : Under a.left := Under.mk (R.hom ≫ CommRingCat.ofHom c)
    let T' : Under a.left := Under.mk (S'.hom ≫ CommRingCat.ofHom b)
    let c' : R ⟶ S' := Under.homMk (CommRingCat.ofHom c) rfl
    let b' : S' ⟶ T' := Under.homMk (CommRingCat.ofHom b) rfl
    refine ⟨S', c', ValuativeUnder.forget a.left h R S' c' hc,
      target_descent f F h R S' c' hc, compare_isogeny p F hi f b' hb ?_⟩
    have hv : ((change f).obj T').hom.hom.IsVCover := by
      let r : pushout T'.hom f ⟶ CommRingCat.of W :=
        pushout.desc (CommRingCat.ofHom w) (CommRingCat.ofHom ψ)
          (CommRingCat.hom_ext e.symm)
      have hr : pushout.inl T'.hom f ≫ r = CommRingCat.ofHom w := pushout.inl_desc _ _ _
      refine RingHom.IsVCover.of_comp (g := r.hom) ?_
      exact (congrArg (fun q ↦ q.hom.IsVCover) hr).mpr hw
    exact h _ hv
  have hd : Descends F (Arrow.mk (pushout.inl (𝟙 a.left) f)) := key (Under.mk (𝟙 a.left))
  let r : pushout (𝟙 a.left) f ⟶ a.right := pushout.desc f (𝟙 _) (by simp)
  have hr : IsIso r := by
    have : IsIso (pushout.inr (𝟙 a.left) f) := inferInstance
    have e : pushout.inr (𝟙 a.left) f ≫ r = 𝟙 _ := pushout.inr_desc _ _ _
    exact IsIso.of_isIso_fac_left e
  let q : Arrow.mk (pushout.inl (𝟙 a.left) f) ⟶ Arrow.mk f :=
    Arrow.homMk (𝟙 _) r (by
      refine (Category.id_comp _).trans ?_
      exact (pushout.inl_desc _ _ _).symm)
  have : IsIso q := by
    have : IsIso q.left := inferInstanceAs (IsIso (𝟙 a.left))
    have : IsIso q.right := hr
    exact Arrow.isIso_of_isIso_left_of_isIso_right q
  refine (ArcOrdinary.transport _ _ q F rfl fun i ↦ ?_).mp hd
  have : IsIso (Arrow.mapCechConerve q) :=
    inferInstanceAs (IsIso (CosimplicialObject.cechConerve.map q))
  infer_instance

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.WithoutArc
