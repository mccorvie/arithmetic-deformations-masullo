module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcSupportResult
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RigidClopens
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ValuativeUnder
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RigidDescent_WithoutArc_Upgrade
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RigidValue
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RigidConerve
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RigidCover
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_SupportedDescent

/-!
# Rigidity and punctured descent without the arc descent theorem

Paper: Complete Theorem II.3.8.4.1, p. 211. The special fibre comparison, rigidity of complete
rings, and descent of the punctured étale cochains are deduced from descent for valuation covers.
Ordinary descent for arc covers is not assumed. For the last statement one tests covers at `p`
on products of valuation rings of rank one, where they are valuation covers.
-/

noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.RigidDescent
universe u

open CategoryTheory Limits HomologicalComplex ArcSupport RigidClopens ArcHigher ArcRelative
open ValuativeUnder LiftConstants Generic
open Complete.BettiLattices.FormalGluing.Support
open scoped Simplicial
attribute [local instance] AffineCris.cochainSigns

section Comparison
variable {F G : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ}

private theorem solved_cover (f : F ⟶ G) {R S : CommRingCat.{u}} (a : R ⟶ S)
    (h : QuasiIso (f.app S)) (n : ℕ) (x : (F.obj R).X (n+1)) (y : (G.obj R).X n)
    (hx : (F.obj R).d (n+1) (n+2) x = 0)
    (hy : (f.app R).f (n+1) x = (G.obj R).d n (n+1) y) : Solved f a n x y := by
  apply ((quasiIso_iff_lift _).mp h).2 n ((F.map a).f (n+1) x) ((G.map a).f n y)
  · rw [← map_d, hx, map_zero]
  · have e : (f.app S).f (n+1) ((F.map a).f (n+1) x) =
        (G.map a).f (n+1) ((f.app R).f (n+1) x) :=
      DFunLike.congr_fun (congrArg (fun k : F.obj R ⟶ G.obj S ↦ (k.f (n+1)).hom)
        (f.naturality a)) x
    rw [e, hy, map_d]

/-- Comparison on a class of rings stable under integral maps, tested on integral valuation
covers. -/
private theorem compare_integral (P : CommRingCat.{u} → Prop) (f : F ⟶ G) (hf : DescentAll F)
    (hg : DescentAll G) (hz : ∀ R, P R → ArcRelative.Zero (f.app R))
    (hc : ∀ R, P R → ∃ (S : CommRingCat.{u}) (a : R ⟶ S),
      a.hom.IsVCover ∧ a.hom.IsIntegral ∧ QuasiIso (f.app S))
    (hin : ∀ (R S : CommRingCat.{u}) (a : R ⟶ S), P R → a.hom.IsIntegral → P S)
    (R : CommRingCat.{u}) (hr : P R) : QuasiIso (f.app R) := by
  refine (quasiIso_iff_lift _).mpr ⟨hz R hr, ?_⟩
  intro n
  induction n using Nat.strong_induction_on generalizing R with
  | ind n ih =>
    obtain ⟨S, a, ha, hi, h⟩ := hc R hr
    let A := Arrow.mk a
    have hp (i : SimplexCategory) : P (A.cechConerve.obj i) :=
      hin R _ (A.augmentedCechConerve.hom.app i) hr (RigidConerve.integral_terms a hi i)
    intro x y hx hy
    apply ArcRelative.pullback (f.app R) _ _ _ (square f A) (hf A ha) (hg A ha) n x y hx hy
    exact on_total (aug F A) (aug G A) (Functor.whiskerLeft A.cechConerve f) n
      (fun i ↦ hz _ (hp ⦋i⦌)) (fun i j hj ↦ ih j hj _ (hp ⦋i⦌))
      x y (vertex f A n x y (solved_cover f a h n x y hx hy))

/-- Descent for valuation covers after a change of rings with pushout squares. -/
private theorem descentAll_base (B : CommRingCat.{u} ⥤ CommRingCat.{u}) (i : 𝟭 _ ⟶ B)
    (hi : ∀ {R S : CommRingCat.{u}} (a : R ⟶ S), IsPushout (i.app R) a (B.map a) (i.app S))
    (h : DescentAll F) : DescentAll (B ⋙ F) := by
  intro a ha
  have (n : ℕ) : PreservesColimitsOfShape (WidePushoutShape (Fin n)) B :=
    preserves_connected B i hi _
  have hb : (B.map a.hom).hom.IsVCover :=
    (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
      RingHom.IsVCover.isStableUnderBaseChange).of_isPushout (hi a.hom) ha
  exact of_preserves B a (h _ hb)

/-- Descent is invariant under quasi-isomorphisms of functors. -/
private theorem descentAll_iff (f : F ⟶ G) (h : ∀ R, QuasiIso (f.app R)) :
    DescentAll F ↔ DescentAll G := by
  have eq (a : Arrow CommRingCat.{u}) : Descends F a ↔ Descends G a := by
    have hm := TorsionTotal.total_map (Functor.whiskerLeft a.cechConerve f)
      (fun i ↦ h (a.cechConerve.obj i))
    have hl := h a.left
    unfold Descends
    refine (quasiIso_iff_comp_right (totalAugmentation (aug F a))
      ((totalCochains _).map (Functor.whiskerLeft a.cechConerve f))).symm.trans ?_
    rw [← square f a]
    exact quasiIso_iff_comp_left _ _
  exact forall_congr' fun a ↦ imp_congr_right fun _ ↦ eq a

end Comparison

section Special
variable (p m : ℕ)

private theorem descentAll_mod [NeZero m] : DescentAll (Sharp.modFunctor p ⋙ etale.{u} m) :=
  descentAll_base (Sharp.modFunctor p) (reduction p) (fun a ↦ ArcCechBase.mod_pushout p a)
    (etale_descentAll m)

private theorem integral_cover [NeZero m] (R : CommRingCat.{u}) (hR : Good p R) :
    ∃ (S : CommRingCat.{u}) (a : R ⟶ S), a.hom.IsVCover ∧ a.hom.IsIntegral ∧
      QuasiIso ((etale m).map ((reduction p).app S)) := by
  obtain ⟨S, i, a, hi, ha, hs⟩ := RigidCover.exists_cover R
  let f : R ⟶ CommRingCat.of S := CommRingCat.ofHom a
  have h := good_of_integral p f hi hR
  refine ⟨_, f, RingHom.IsVCover.of_isIntegral_of_comap_surjective hi ha.comap_surjective, hi, ?_⟩
  exact RigidValue.compare _ m hs (isAbsolutelyIntegrallyClosed_quotient S
    (Ideal.span {(p : S)}) hs) (iso_functions p _ h _)

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. Étale cochains with coefficients `ℤ/m` on a ring
satisfying the integral idempotent criterion agree with those on its reduction modulo `p`. -/
public theorem special_withoutArc [NeZero m] (R : CommRingCat.{u}) (hr : Good p R) :
    QuasiIso ((etale m).map ((reduction p).app R)) :=
  compare_integral (Good p) (Functor.whiskerRight (reduction p) (etale m)) (etale_descentAll m)
    (descentAll_mod p m) (fun T ht ↦ RigidValue.zero _ m (iso_functions p T ht _))
    (integral_cover p m) (fun _ _ a ht hi ↦ good_of_integral p a hi ht) R hr

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. Rigidity for the `p`-adic completion of every
ring, with coefficients `ℤ/m`. -/
public theorem rigidity_withoutArc [NeZero m] : Rigidity.{u} p m :=
  fun R ↦ special_withoutArc p m _ (good_completion p R)

end Special

section Punctured
variable (p m : ℕ)

private theorem descentAll_complete [NeZero m] : DescentAll (completion p ⋙ etale.{u} m) := by
  let i := Functor.whiskerRight (unit p) (Sharp.modFunctor p ⋙ etale.{u} m)
  have hi (R : CommRingCat.{u}) : QuasiIso (i.app R) := by
    have hj : IsIso ((Sharp.modFunctor p).map ((unit p).app R)) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr (bijective p R)
    change QuasiIso ((etale m).map ((Sharp.modFunctor p).map ((unit p).app R)))
    infer_instance
  let j := Functor.whiskerLeft (completion p) (Functor.whiskerRight (reduction p) (etale.{u} m))
  exact (descentAll_iff j (rigidity_withoutArc p m)).mpr
    ((descentAll_iff i hi).mp (descentAll_mod p m))

private theorem descentAll_punctured [NeZero m] :
    DescentAll (completion p ⋙ away p ⋙ etale.{u} m) := by
  have hk : DescentAll (completion p ⋙ supported p (etale.{u} m)) :=
    (descentAll_iff (Functor.whiskerRight (unit p) (supported p (etale m)))
      (support_completion p m)).mp (supported_descentAll p m (etale_descentAll m))
  intro a ha
  let w := (Functor.whiskeringLeft _ _ (CochainComplex AddCommGrpCat.{u+1} ℕ)).obj
    (completion.{u} p)
  let s := (sequence p (etale m)).map w
  exact ArcTotalExact.descends_right s.f s.g s.zero (fun R ↦
    (supported_exact p _ (etale_epi p m)).map_of_exact
      ((evaluation _ _).obj ((completion p).obj R))) a (hk a ha) (descentAll_complete p m a ha)

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. Étale cochains with coefficients `ℤ/m` on the
punctured `p`-adic completion satisfy Čech descent for every valuation cover. -/
public theorem generic_descentAll [NeZero m] :
    DescentAll (cochains.{u} p ⋙ TorsionTotal.part m _) := by
  obtain ⟨i⟩ := natural.{u} p
  refine (descentAll_iff (Functor.whiskerRight i.hom (etale m)) fun R ↦ ?_).mpr
    (descentAll_punctured p m)
  change QuasiIso ((etale m).map (i.hom.app R))
  infer_instance

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. Étale cochains with coefficients `ℤ/m` on the
punctured `p`-adic completion satisfy Čech descent for every cover at `p`. The proof uses only
descent for valuation covers. -/
public theorem generic_withoutArc [NeZero m] : ArcComparison.GenericDescent.{u} p m := by
  refine WithoutArc.descentAt_of_descentAll p _ (generic_descentAll p m) fun b hb ↦ ?_
  have := ArcOrdinary.puncture_iso p m b (WithoutArc.isogeny_puncture p b.hom hb)
  infer_instance

end Punctured

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.RigidDescent
