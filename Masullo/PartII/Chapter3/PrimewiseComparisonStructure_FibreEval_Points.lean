module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_FibreEval_Tests
public import Masullo.PartII.Chapter3.PrimewiseComparison
import StacksFrontier.RingTheory.AdicCompletion.LiftToComplete

/-!
# Residue points with affine labels

A map from the residue point of a test to an affine étale label is the same as a ring map to the
residue ring of the test, because that ring is complete for the prime. The ring map extends to
the completed Adams pullback and gives a marked prism. Conversely a marked prism over an affine
label is a test, and maps out of it are maps of marked prisms.
-/

public section
noncomputable section

namespace Masullo.ADIV.FibreEval

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti
open PrimeComparison CompletedSupplements Masullo.Foundations.PrismaticSite

universe u

section Pullback

open scoped TensorProduct

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {R : Type u} [CommRing R]
  [Algebra (A ⧸ G.I) R]

local notation "A₀" => A ⧸ G.I
local notation "B(" p ")" => CompletedBase G p
local notation "J(" p ")" => Ideal.map (algebraMap A B(p)) (G.J p)
local notation "C(" p ")" => B(p) ⧸ J(p)

variable (G R) in
private theorem adamsPullback_lift {T : Type u} [CommRing T] (p : Nat.Primes)
    (c : C(p) →+* T) (r : R →+* T)
    (hr : r.comp (algebraMap A₀ R) = c.comp (completedResidue G p))
    (hT : IsAdicComplete (Ideal.span {(p.val : T)}) T) :
    ∃! μ : adamsPullback G R p →+* T,
      (∀ x : C(p), μ (algebraMap C(p) (adamsPullback G R p) x) = c x) ∧
      ∀ x : R, μ (pullbackCoordinate G R p x) = r x := by
  let _ : Algebra A₀ C(p) := (completedResidue G p).toAlgebra
  let _ : Algebra C(p) T := c.toAlgebra
  let _ : Algebra A₀ T := (c.comp (completedResidue G p)).toAlgebra
  let _ : IsScalarTower A₀ C(p) T := IsScalarTower.of_algebraMap_eq' rfl
  let L := C(p) ⊗[A₀] R
  let I : Ideal L := Ideal.span {(p.val : L)}
  let J : Ideal T := Ideal.span {(p.val : T)}
  let _ : IsAdicComplete J T := hT
  let rA : R →ₐ[A₀] T := { r with commutes' := RingHom.congr_fun hr }
  let q : L →ₐ[C(p)] T := AlgHom.liftEquiv A₀ C(p) R T rA
  have hq : I.map q.toRingHom ≤ J := by
    simp only [I, J, Ideal.map_span, Set.image_singleton, map_natCast, le_rfl]
  obtain ⟨μ, hμ⟩ := AdicCompletion.exists_algHom_of_isAdicComplete I J q hq
  let ι := algebraMap L (AdicCompletion I L)
  have hqr (x : R) : q (Algebra.TensorProduct.includeRight x) = r x := by
    exact ((AlgHom.liftEquiv_tmul rA 1 x).trans (one_smul _ _))
  refine ⟨μ.toRingHom, ⟨μ.commutes, fun x => (hμ _).trans (hqr x)⟩, fun g hg => ?_⟩
  have hgc (x : C(p)) : (g.comp ι) (algebraMap C(p) L x) = c x :=
    (congrArg g (IsScalarTower.algebraMap_apply C(p) L (AdicCompletion I L) x).symm).trans (hg.1 x)
  let gA : L →ₐ[C(p)] T := { g.comp ι with commutes' := hgc }
  have hga : gA = q := by
    apply (AlgHom.liftEquiv A₀ C(p) R T).symm.injective
    rw [Equiv.symm_apply_apply]
    apply AlgHom.ext
    exact hg.2
  have hcomp : g.comp ι = q.toRingHom := congrArg AlgHom.toRingHom hga
  let gC : AdicCompletion I L →ₐ[C(p)] T := { g with commutes' := hg.1 }
  apply congrArg AlgHom.toRingHom (AdicCompletion.algHom_ext_of_isHausdorff I
    (Submodule.fg_span_singleton (p.val : L)) J gC μ
    (fun x => (RingHom.congr_fun hcomp x).trans (hμ x).symm) ?_)
  intro x hx
  exact (RingHom.congr_fun hcomp x).symm ▸ hq (Ideal.mem_map_of_mem _ hx)

private theorem coordinate_scalars (p : Nat.Primes) (x : A₀) :
    pullbackCoordinate G R p (algebraMap A₀ R x) =
      algebraMap C(p) (adamsPullback G R p) (completedResidue G p x) := by
  let := (completedResidue G p).toAlgebra
  let Z := C(p) ⊗[A₀] R
  let H := Ideal.span {(p.val : Z)}
  let inc := algebraMap Z (AdicCompletion H Z)
  exact (congrArg inc
    ((Algebra.TensorProduct.includeRight (A := C(p)) (B := R)).commutes x)).trans
    ((congrArg inc (IsScalarTower.algebraMap_apply A₀ C(p) Z x)).trans
      (IsScalarTower.algebraMap_apply C(p) Z (AdicCompletion H Z) _).symm)

end Pullback

section Stages

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G} {p : Nat.Primes}

/-- The prime of the points. -/
local instance instPrimeFibrePoints : Fact p.val.Prime := ⟨p.property⟩

local notation "𝐁" => CompletedBase G p

/-- The reduction of the residue ring to a finite stage. -/
@[expose] def residueStage (S : CommAlgCat.{u} 𝐁) (n : ℕ) :
    S ⧸ cartierIdeal G p S →+* S ⧸ residueIdeal p S n :=
  Ideal.Quotient.factor le_sup_left

/-- The map of residue rings induced by a map of algebras. -/
@[expose] def cartierMap {S S' : CommAlgCat.{u} 𝐁} (g : S ⟶ S') :
    S ⧸ cartierIdeal G p S →+* S' ⧸ cartierIdeal G p S' :=
  Ideal.quotientMap _ g.hom.toRingHom (by
    rw [cartierIdeal, cartierIdeal, Ideal.map_le_iff_le_comap, Ideal.comap_comap,
      show (g.hom.toRingHom).comp (algebraMap 𝐁 S) = algebraMap 𝐁 S' from g.hom.comp_algebraMap]
    exact Ideal.le_comap_map)

theorem cartierMap_mk {S S' : CommAlgCat.{u} 𝐁} (g : S ⟶ S') (x : S) :
    cartierMap g (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (g.hom x) := rfl

/-- The scalars of the residue ring over the reduction of the completed base. -/
@[expose] def cartierScalars (S : CommAlgCat.{u} 𝐁) :
    𝐁 ⧸ (G.J p).map (algebraMap A 𝐁) →+* S ⧸ cartierIdeal G p S :=
  Ideal.quotientMap _ (algebraMap 𝐁 S) Ideal.le_comap_map

private theorem stage_natural {S S' : CommAlgCat.{u} 𝐁} (g : S ⟶ S') (n : ℕ) :
    (residueStage S' n).comp (cartierMap g) =
      (Ideal.quotientMap _ g.hom.toRingHom (residueIdeal_le_comap p g n)).comp
        (residueStage S n) := Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl)

private theorem stage_succ (S : CommAlgCat.{u} 𝐁) (n : ℕ) :
    (Ideal.Quotient.factor (residueIdeal_succ_le p S n)).comp (residueStage S (n+1)) =
      residueStage S n := Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl)

theorem test_residue_complete (t : PrismTest f N p) :
    IsAdicComplete (Ideal.span {(p.val : t.ring ⧸ cartierIdeal G p t.ring)})
      (t.ring ⧸ cartierIdeal G p t.ring) := by
  let := t.delta
  have h := residue_complete t.prism t.bounded
  exact t.ideal_eq ▸ h

private theorem stage_eq_zero (S : CommAlgCat.{u} 𝐁) (n : ℕ) (x : S ⧸ cartierIdeal G p S) :
    residueStage S n x = 0 ↔ x ∈ Ideal.span {(p.val : S ⧸ cartierIdeal G p S)} ^ (n+1) := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h : (Ideal.span {(p.val : S) ^ (n+1)}).map (Ideal.Quotient.mk (cartierIdeal G p S)) =
      Ideal.span {(p.val : S ⧸ cartierIdeal G p S)} ^ (n+1) := by
    rw [Ideal.map_span, Set.image_singleton, map_pow, map_natCast, Ideal.span_singleton_pow]
  refine (Ideal.Quotient.eq_zero_iff_mem (I := residueIdeal p S n) (a := x)).trans ?_
  rw [← h, ← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_comm]
  rfl

theorem residue_separated (t : PrismTest f N p) {x y : t.ring ⧸ cartierIdeal G p t.ring}
    (h : ∀ n, residueStage t.ring n x = residueStage t.ring n y) : x = y := by
  have := test_residue_complete t
  refine sub_eq_zero.mp (IsHausdorff.haus (this.toIsHausdorff) _ fun n => ?_)
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  refine Ideal.pow_le_pow_right (Nat.le_succ n) ((stage_eq_zero t.ring n _).mp ?_)
  rw [map_sub, h, sub_self]

end Stages

section Marks

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G} {p : Nat.Primes}

local notation "𝐁" => CompletedBase G p
local notation "ℰ" => Scheme.AffineEtale.Spec X

/-- The ring map `ρ` induces the residue point of a test in an affine label. -/
@[expose] def IsMark (t : PrismTest f N p) {U : X.AffineEtale} (g : t.space ⟶ (ℰ).obj U)
    (ρ : U.left.unop →+* t.ring ⧸ cartierIdeal G p t.ring) : Prop :=
  ∀ n, t.point n ≫ g.left = Spec.map (CommRingCat.ofHom ((residueStage t.ring n).comp ρ))

theorem IsMark.unique {t : PrismTest f N p} {U : X.AffineEtale} {g : t.space ⟶ (ℰ).obj U}
    {ρ ρ' : U.left.unop →+* t.ring ⧸ cartierIdeal G p t.ring} (h : IsMark t g ρ)
    (h' : IsMark t g ρ') : ρ = ρ' := by
  refine RingHom.ext fun x => residue_separated t fun n => ?_
  have e := Spec.map_injective ((h n).symm.trans (h' n))
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom e) x

theorem exists_isMark (t : PrismTest f N p) {U : X.AffineEtale} (g : t.space ⟶ (ℰ).obj U) :
    ∃ ρ, IsMark t g ρ := by
  let Q := t.ring ⧸ cartierIdeal G p t.ring
  let K := Ideal.span {(p.val : Q)}
  have hc : IsAdicComplete K Q := test_residue_complete t
  have hp (n : ℕ) : ∃ ψ : U.left.unop →+* t.ring ⧸ residueIdeal p t.ring n,
      t.point n ≫ g.left = Spec.map (CommRingCat.ofHom ψ) :=
    ⟨(Spec.preimage (t.point n ≫ g.left)).hom, (Spec.map_preimage _).symm⟩
  choose ψ hψ using hp
  have hs (n : ℕ) : (Ideal.Quotient.factor (residueIdeal_succ_le p t.ring n)).comp (ψ (n+1)) =
      ψ n := by
    have e : Spec.map (CommRingCat.ofHom ((Ideal.Quotient.factor
        (residueIdeal_succ_le p t.ring n)).comp (ψ (n+1)))) = Spec.map (CommRingCat.ofHom (ψ n)) := by
      refine (Spec.map_comp (CommRingCat.ofHom (ψ (n+1))) (CommRingCat.ofHom
        (Ideal.Quotient.factor (residueIdeal_succ_le p t.ring n)))).trans ?_
      rw [← hψ, ← hψ]
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g.left) (t.point_compatible n))
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective e)
  let θ (n : ℕ) : t.ring ⧸ residueIdeal p t.ring n →+* Q ⧸ K ^ (n+1) :=
    Ideal.Quotient.lift _ ((Ideal.Quotient.mk (K ^ (n+1))).comp (Ideal.Quotient.mk _))
      fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr ((stage_eq_zero t.ring n _).mp
        (Ideal.Quotient.eq_zero_iff_mem.mpr hx))
  have hθ (n : ℕ) (x : Q) : θ n (residueStage t.ring n x) = Ideal.Quotient.mk _ x := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  have hθi (n : ℕ) (x : Q) (y) (h : Ideal.Quotient.mk (K ^ (n+1)) x = θ n y) :
      residueStage t.ring n x = y := by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.factor_surjective
      (le_sup_left : cartierIdeal G p t.ring ≤ residueIdeal p t.ring n) y
    have h' := Ideal.Quotient.eq.mp (h.trans (hθ n y))
    exact sub_eq_zero.mp ((map_sub (residueStage t.ring n) x y).symm.trans
      ((stage_eq_zero t.ring n _).mpr h'))
  have ha : StrictMono fun n : ℕ => n + 1 := fun _ _ h => Nat.succ_lt_succ h
  let ρ := IsAdicComplete.StrictMono.liftRingHom K ha (fun n => (θ n).comp (ψ n)) (by
    intro n
    refine RingHom.ext fun x => ?_
    refine Eq.trans ?_ (congrArg (θ n) (RingHom.congr_fun (hs n) x))
    exact RingHom.congr_fun (Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl) :
      (Ideal.Quotient.factorPow K (ha.monotone (Nat.le_succ n))).comp (θ (n+1)) =
        (θ n).comp (Ideal.Quotient.factor (residueIdeal_succ_le p t.ring n))) (ψ (n+1) x))
  refine ⟨ρ, fun n => (hψ n).trans (congrArg (fun h => Spec.map (CommRingCat.ofHom h))
    (RingHom.ext fun x => (hθi n _ _ ?_).symm))⟩
  exact IsAdicComplete.StrictMono.mk_liftRingHom K ha _ _ x

theorem IsMark.map {t t' : PrismTest f N p} (h : t ⟶ t') {U : X.AffineEtale}
    {g : t.space ⟶ (ℰ).obj U} {ρ} (hρ : IsMark t g ρ) :
    IsMark t' (PrismTest.Hom.space h ≫ g) ((cartierMap (PrismTest.Hom.ring h)).comp ρ) := by
  intro n
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g.left)
    (PrismTest.Hom.point h n)).trans ((Category.assoc _ _ _).trans ?_))
  refine (congrArg (Spec.map _ ≫ ·) (hρ n)).trans ((Spec.map_comp _ _).symm.trans ?_)
  refine congrArg (fun h => Spec.map (CommRingCat.ofHom h)) (RingHom.ext fun x => ?_)
  exact (RingHom.congr_fun (stage_natural (PrismTest.Hom.ring h) n) (ρ x)).symm

theorem IsMark.label {t : PrismTest f N p} {U V : X.AffineEtale}
    {g : t.space ⟶ (ℰ).obj U} {ρ} (hρ : IsMark t g ρ) (k : U ⟶ V) :
    IsMark t (g ≫ (ℰ).map k) (ρ.comp k.left.unop.hom) := by
  intro n
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ((ℰ).map k).left) (hρ n)).trans ?_)
  exact (Spec.map_comp _ _).symm

variable {U : X.AffineEtale} [Algebra (A ⧸ G.I) U.left.unop]

theorem IsMark.scalars (hU : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) U.left.unop)) =
      U.hom ≫ f) {t : PrismTest f N p} {g : t.space ⟶ (ℰ).obj U} {ρ} (hρ : IsMark t g ρ) :
    ρ.comp (algebraMap (A ⧸ G.I) U.left.unop) =
      (cartierScalars t.ring).comp (completedResidue G p) := by
  refine RingHom.ext fun x => residue_separated t fun n => ?_
  have h : g.left ≫ U.hom = t.space.hom := MorphismProperty.Over.w g
  have e : Spec.map (CommRingCat.ofHom (((residueStage t.ring n).comp ρ).comp
      (algebraMap (A ⧸ G.I) U.left.unop))) =
      Spec.map (CommRingCat.ofHom (residueScalars p t.ring n)) := by
    refine (Spec.map_comp (CommRingCat.ofHom (algebraMap (A ⧸ G.I) U.left.unop))
      (CommRingCat.ofHom ((residueStage t.ring n).comp ρ))).trans ?_
    refine (congrArg₂ (· ≫ ·) (hρ n).symm hU).trans ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (t.over n))
    exact congrArg (t.point n ≫ ·) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) h))
  refine (RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective e)) x).trans ?_
  exact RingHom.congr_fun (Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl) :
    Ideal.quotientMap _ (algebraMap 𝐁 t.ring) (cartierIdeal_le_comap p t.ring n) =
      (residueStage t.ring n).comp (cartierScalars t.ring)) (completedResidue G p x)

end Marks

section Marked

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {X : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {N : Normalization G} {p : Nat.Primes}
  {U : X.AffineEtale} [Algebra (A ⧸ G.I) U.left.unop]

local notation "𝐁" => CompletedBase G p
local notation "ℰ" => Scheme.AffineEtale.Spec X
local notation "r₀" => pullbackCoordinate G U.left.unop p

private theorem exists_pullbackMark (t : PrismTest f N p)
    (ρ : U.left.unop →+* t.ring ⧸ cartierIdeal G p t.ring)
    (hρ : ρ.comp (algebraMap (A ⧸ G.I) U.left.unop) =
      (cartierScalars t.ring).comp (completedResidue G p)) :
    ∃! μ : adamsPullback G U.left.unop p →+* t.ring ⧸ cartierIdeal G p t.ring,
      (∀ x, μ (algebraMap _ _ x) = cartierScalars t.ring x) ∧ ∀ x, μ (r₀ x) = ρ x :=
  adamsPullback_lift G U.left.unop p _ _ hρ (test_residue_complete t)

/-- The marked prism of a test whose residue point has the given ring map. -/
def toMarking (t : PrismTest f N p) (ρ : U.left.unop →+* t.ring ⧸ cartierIdeal G p t.ring)
    (hρ : ρ.comp (algebraMap (A ⧸ G.I) U.left.unop) =
      (cartierScalars t.ring).comp (completedResidue G p)) :
    Marking (R := U.left.unop) N p t.ring where
  delta := t.delta
  prism := t.prism
  bounded := t.bounded
  ideal_eq := t.ideal_eq
  base_delta := t.base_delta
  mark := (exists_pullbackMark t ρ hρ).choose
  over _ := (exists_pullbackMark t ρ hρ).choose_spec.1.1 _

theorem toMarking_coordinate (t : PrismTest f N p)
    (ρ : U.left.unop →+* t.ring ⧸ cartierIdeal G p t.ring)
    (hρ : ρ.comp (algebraMap (A ⧸ G.I) U.left.unop) =
      (cartierScalars t.ring).comp (completedResidue G p)) (x : U.left.unop) :
    (toMarking t ρ hρ).mark (r₀ x) = ρ x := (exists_pullbackMark t ρ hρ).choose_spec.1.2 x

theorem toMarking_preserves (t : PrismTest f N p)
    (ρ : U.left.unop →+* t.ring ⧸ cartierIdeal G p t.ring)
    (hρ : ρ.comp (algebraMap (A ⧸ G.I) U.left.unop) =
      (cartierScalars t.ring).comp (completedResidue G p))
    {S : CommAlgCat.{u} 𝐁} (Q : Marking (R := U.left.unop) N p S) (h : S ⟶ t.ring) :
    Q.Preserves N p (toMarking t ρ hρ) h ↔
      (∀ s : S, h.hom (Q.delta.delta s) = t.delta.delta (h.hom s)) ∧
        ∀ x : U.left.unop, cartierMap h (Q.mark (r₀ x)) = ρ x := by
  refine and_congr_right fun _ => ⟨fun H x => ?_, fun H y s hs => ?_⟩
  · obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (Q.mark (r₀ x))
    refine (congrArg (cartierMap h) hs.symm).trans ?_
    exact (H (r₀ x) s hs.symm).symm.trans (toMarking_coordinate t ρ hρ x)
  · have e : (cartierMap h).comp Q.mark = (toMarking t ρ hρ).mark := by
      refine (exists_pullbackMark t ρ hρ).unique ⟨fun x => ?_, H⟩
        (exists_pullbackMark t ρ hρ).choose_spec.1
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      refine (congrArg (cartierMap h) (Q.over b)).trans ?_
      exact congrArg (Ideal.Quotient.mk _) (h.hom.commutes b)
    exact (RingHom.congr_fun e y).symm.trans (congrArg (cartierMap h) hs)

/-- A marked prism over an affine étale label is a test. -/
@[expose] def ofMarking (hU : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) U.left.unop)) =
      U.hom ≫ f) {S : CommAlgCat.{u} 𝐁} (Q : Marking (R := U.left.unop) N p S) :
    PrismTest f N p where
  space := (ℰ).obj U
  ring := S
  delta := Q.delta
  prism := Q.prism
  bounded := Q.bounded
  ideal_eq := Q.ideal_eq
  base_delta := Q.base_delta
  point n := Spec.map (CommRingCat.ofHom ((residueStage S n).comp (Q.mark.comp (r₀))))
  «over» n := by
    refine (congrArg (Spec.map _ ≫ ·) hU.symm).trans ((Spec.map_comp _ _).symm.trans ?_)
    refine congrArg (fun h => Spec.map (CommRingCat.ofHom h)) (RingHom.ext fun x => ?_)
    refine (congrArg (fun y => residueStage S n (Q.mark y)) (coordinate_scalars p x)).trans ?_
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (completedResidue G p x)
    refine (congrArg (fun y => residueStage S n (Q.mark (algebraMap _ _ y))) hb.symm).trans ?_
    refine (congrArg (residueStage S n) (Q.over b)).trans ?_
    exact congrArg (Ideal.quotientMap _ (algebraMap 𝐁 S) (cartierIdeal_le_comap p S n)) hb
  point_compatible n := by
    refine (Spec.map_comp _ _).symm.trans ?_
    refine congrArg (fun h => Spec.map (CommRingCat.ofHom h)) (RingHom.ext fun x => ?_)
    exact RingHom.congr_fun (stage_succ S n) (Q.mark (r₀ x))

theorem ofMarking_isMark
    (hU : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) U.left.unop)) = U.hom ≫ f)
    {S : CommAlgCat.{u} 𝐁} (Q : Marking (R := U.left.unop) N p S) : IsMark (ofMarking hU Q) (𝟙 ((ℰ).obj U)) (Q.mark.comp (r₀)) :=
  fun _ => Category.comp_id _

/-- Maps out of the test of a marked prism. -/
@[expose] def fromMarking
    (hU : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) U.left.unop)) = U.hom ≫ f)
    {S : CommAlgCat.{u} 𝐁} (Q : Marking (R := U.left.unop) N p S)
    {t : PrismTest f N p} (g : t.space ⟶ (ℰ).obj U)
    (ρ : U.left.unop →+* t.ring ⧸ cartierIdeal G p t.ring) (hρ : IsMark t g ρ) (h : S ⟶ t.ring)
    (hδ : ∀ s : S, h.hom (Q.delta.delta s) = t.delta.delta (h.hom s))
    (hh : ∀ x : U.left.unop, cartierMap h (Q.mark (r₀ x)) = ρ x) : ofMarking hU Q ⟶ t where
  space := g
  ring := h
  delta := hδ
  point n := by
    refine (hρ n).trans (Eq.trans ?_ (Spec.map_comp _ _))
    refine congrArg (fun h => Spec.map (CommRingCat.ofHom h)) (RingHom.ext fun x => ?_)
    exact (congrArg (residueStage t.ring n) (hh x)).symm.trans
      (RingHom.congr_fun (stage_natural h n) (Q.mark (r₀ x)))

theorem mark_of_hom
    (hU : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) U.left.unop)) = U.hom ≫ f)
    {S : CommAlgCat.{u} 𝐁} (Q : Marking (R := U.left.unop) N p S)
    {t : PrismTest f N p} (h : ofMarking hU Q ⟶ t)
    (ρ : U.left.unop →+* t.ring ⧸ cartierIdeal G p t.ring)
    (hρ : IsMark t (PrismTest.Hom.space h) ρ) (x : U.left.unop) :
    cartierMap (PrismTest.Hom.ring h) (Q.mark (r₀ x)) = ρ x := by
  have e : IsMark t (PrismTest.Hom.space h) ((cartierMap (PrismTest.Hom.ring h)).comp
      (Q.mark.comp (r₀))) :=
    (congrArg (fun k => IsMark t k _) (Category.comp_id (PrismTest.Hom.space h))).mp
      ((ofMarking_isMark hU Q).map h)
  exact RingHom.congr_fun (e.unique hρ) x

end Marked

end Masullo.ADIV.FibreEval
