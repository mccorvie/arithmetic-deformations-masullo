module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_Diagrams
public import Masullo.Foundations.PrismaticSite.QCrystallineTwist
import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_Affine_Imports

/-!
# Affine schemes as targets of q-crystalline tests

The residue of a test is derived p-complete. To compare the two kinds
of points we must allow nonseparated residues. We extend maps by solving
the telescope recurrence, using p-regularity only in the source.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti
open Masullo.ADII Masullo.ADII.Hab.TaylorNatural
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard
local notation "SmoothZ" => smoothZ.FullSubcategory
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory

section Completion
variable {R S : Type} [CommRing R] [CommRing S] (r : R) (f : R →+* S)
local notation "C" => AdicCompletion (Ideal.span (Set.singleton r)) R
local notation "ι" => algebraMap R C

-- An expansion in the source and the solution of the same recurrence in
-- the target. The graph construction is related to the extension argument
-- for the primewise envelope in Part II, Chapter 1, Adams.Divisions.
private def paired (x : C) (y : S) : Prop :=
  ∃ (s : ℕ → C) (t : ℕ → S) (a : ℕ → R), s 0 = x ∧ t 0 = y ∧
    telescope C r s = ι ∘ a ∧ telescope S (f r) t = f ∘ a

private theorem paired_exists (ht : Function.Bijective (telescope S (f r))) (x : C) :
    ∃ y, paired r f x y := by
  have step (u : C) : ∃ (v : C) (a : R), u - r • v = ι a := by
    obtain ⟨a, ha⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
      (Submodule.fg_span_singleton r) 1 u
    rw [pow_one, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at ha
    obtain ⟨v, hv⟩ := ha
    exact ⟨v, a, by erw [Algebra.smul_def, ← hv, sub_sub_cancel]; rfl⟩
  choose go digit h using step
  let s (n : ℕ) := go^[n] x
  obtain ⟨t, ht'⟩ := ht.surjective (f ∘ digit ∘ s)
  refine ⟨t 0, s, t, digit ∘ s, rfl, rfl, ?_, ht'⟩
  funext n
  rw [telescope_apply, show s (n+1) = go (s n) from Function.iterate_succ_apply' go n x]
  exact h _

private theorem divide_digit (hr : IsLeftRegular r) (b : R) (v : C)
    (h : ι b = r • v) : ∃ a : R, ι a = v ∧ r * a = b := by
  have hmem : b ∈ Ideal.span {r} • (⊤ : Submodule R R) :=
    AdicCompletion.comap_of_smul_top_le (Submodule.fg_span_singleton r) R
      (show ι b ∈ Ideal.span {r} • (⊤ : Submodule R C) from
        h ▸ Submodule.smul_mem_smul (Ideal.mem_span_singleton_self r) Submodule.mem_top)
  rw [Submodule.ideal_span_singleton_smul] at hmem
  obtain ⟨a, -, ha⟩ := hmem
  change r * a = b at ha
  refine ⟨a, hr.isSMulRegular.adicCompletion ?_, ha⟩
  change r • ι a = r • v
  rw [Algebra.smul_def, ← map_mul, ha, h]

private theorem paired_zero (hr : IsLeftRegular r)
    (ht : Function.Bijective (telescope S (f r))) {y : S} (h : paired r f 0 y) : y = 0 := by
  obtain ⟨s, t, a, hs, ht₀, hs', ht'⟩ := h
  let P (n : ℕ) := {b : R // ι b = s n}
  have step (n : ℕ) (b : P n) : ∃ c : P (n+1), r * c.val = b.val - a n := by
    have he : ι (b.val - a n) = r • s (n+1) := by
      have h₁ : s n - r • s (n+1) = ι (a n) :=
        (telescope_apply _ _ _).symm.trans (congrFun hs' n)
      rw [map_sub, b.property, ← h₁, sub_sub_cancel]
    obtain ⟨c, hc, hrc⟩ := divide_digit r hr _ _ he
    exact ⟨⟨c,hc⟩, hrc⟩
  choose go hgo using step
  let b : ∀ n, P n := Nat.rec (motive := P) ⟨0, (map_zero _).trans hs.symm⟩ go
  have hb : telescope S (f r) (fun n => f (b n).val) = f ∘ a := by
    funext n
    rw [telescope_apply, smul_eq_mul, ← map_mul,
      show r * (b (n+1)).val = (b n).val - a n from hgo n (b n), map_sub, sub_sub_cancel]
    rfl
  exact ht₀.symm.trans ((congrFun (ht.injective (ht'.trans hb.symm)) 0).trans (map_zero f))

private theorem paired_unique (hr : IsLeftRegular r)
    (ht : Function.Bijective (telescope S (f r))) {x : C} {y z : S}
    (h : paired r f x y) (k : paired r f x z) : y = z := by
  obtain ⟨s,t,a,hs,ht₀,hs',ht'⟩ := h
  obtain ⟨u,v,c,hu,hv,hu',hv'⟩ := k
  apply sub_eq_zero.mp
  refine paired_zero r f hr ht ⟨s-u,t-v,a-c,?_,?_,?_,?_⟩
  · rw [Pi.sub_apply, hs, hu, sub_self]
  · rw [Pi.sub_apply, ht₀, hv]
  · rw [map_sub, hs', hu']
    exact funext fun _ => (map_sub ..).symm
  · rw [map_sub, ht', hv']
    exact funext fun _ => (map_sub ..).symm

private theorem paired_of_map (g : C →+* S) (hg : g.comp ι = f) (x : C)
    (ht : Function.Bijective (telescope S (f r))) : paired r f x (g x) := by
  obtain ⟨_, s, _, a, hs, _, hs', _⟩ := paired_exists r f ht x
  refine ⟨s, g ∘ s, a, hs, congrArg g hs, hs', ?_⟩
  funext n
  have h : s n - r • s (n+1) = ι (a n) :=
        (telescope_apply _ _ _).symm.trans (congrFun hs' n)
  rw [telescope_apply, Function.comp_apply, Function.comp_apply, smul_eq_mul, ← hg]
  change g (s n) - g (ι r) * g (s (n + 1)) = g (ι (a n))
  rw [← map_mul, ← map_sub, ← Algebra.smul_def, h]

private theorem extend_map (hr : IsLeftRegular r)
    (ht : Function.Bijective (telescope S (f r))) :
    ∃! g : C →+* S, g.comp ι = f := by
  choose g hg using paired_exists r f ht
  have fac (a : R) : g (ι a) = f a := by
    refine paired_unique r f hr ht (hg _) ⟨fun _ => ι a, fun _ => f a,
      fun _ => a - r * a, rfl, rfl, ?_, ?_⟩
    · funext n
      rw [telescope_apply, Algebra.smul_def, Function.comp_apply, map_sub, map_mul]
    · funext n
      rw [telescope_apply, smul_eq_mul, Function.comp_apply, map_sub, map_mul]
  have add (x y : C) : g (x+y) = g x + g y := by
    obtain ⟨s,t,a,hs,ht₀,hs',ht'⟩ := hg x
    obtain ⟨u,v,c,hu,hv,hu',hv'⟩ := hg y
    refine paired_unique r f hr ht (hg _) ⟨s+u,t+v,a+c,?_,?_,?_,?_⟩
    · rw [Pi.add_apply, hs, hu]
    · rw [Pi.add_apply, ht₀, hv]
    · rw [map_add, hs', hu']
      exact funext fun _ => (map_add ..).symm
    · rw [map_add, ht', hv']
      exact funext fun _ => (map_add ..).symm
  have smul (a : R) (x : C) : g (ι a * x) = f a * g x := by
    obtain ⟨s,t,c,hs,ht₀,hs',ht'⟩ := hg x
    refine paired_unique r f hr ht (hg _) ⟨a • s, f a • t, a • c,?_,?_,?_,?_⟩
    · rw [Pi.smul_apply, hs, Algebra.smul_def]
    · rw [Pi.smul_apply, ht₀, smul_eq_mul]
    · rw [map_smul, hs']
      funext n
      rw [Pi.smul_apply, Function.comp_apply, Function.comp_apply, Pi.smul_apply,
        smul_eq_mul, Algebra.smul_def, map_mul]
    · rw [map_smul, ht']
      exact funext fun _ => (map_mul f _ _).symm
  have one : g 1 = 1 := by simpa only [map_one] using fac 1
  have sub (x y : C) : g (x-y) = g x - g y :=
    eq_sub_of_add_eq ((add _ _).symm.trans (congrArg g (sub_add_cancel _ _)))
  have mul (x y : C) : g (x*y) = g x * g y := by
    obtain ⟨s,t,a,hs,ht₀,hs',ht'⟩ := hg x
    rw [← ht₀, ← hs]
    suffices he : (fun n => g (s n * y)) = (fun n => t n * g y) from congrFun he 0
    apply ht.injective
    funext n
    have h₁ : s n - ι r * s (n+1) = ι (a n) := by
      rw [← Algebra.smul_def]; exact (telescope_apply _ _ _).symm.trans (congrFun hs' n)
    have h₂ : t n - f r * t (n+1) = f (a n) := by
      simpa only [telescope_apply, smul_eq_mul, Function.comp_apply] using congrFun ht' n
    rw [telescope_apply, telescope_apply, smul_eq_mul, smul_eq_mul, ← smul, ← sub,
      ← mul_assoc, ← sub_mul, h₁, smul, ← mul_assoc, ← sub_mul, h₂]
  let G : C →+* S :=
    { toFun := g
      map_one' := one
      map_mul' := mul
      map_add' := add
      map_zero' := by simpa only [map_zero] using fac 0 }
  refine ⟨G, RingHom.ext fac, ?_⟩
  intro l hl
  exact RingHom.ext fun x => paired_unique r f hr ht (paired_of_map r f l hl x ht) (hg x)

end Completion

section Tensor

variable {V R S : Type} [CommRing V] [CommRing R] [CommRing S] [Algebra V S] (n : ℕ)
local notation "T" => (V ⊗[ℤ] R)
local notation "C" => AdicCompletion (Ideal.span (Set.singleton (n : T))) T
local notation "ι" => algebraMap T C

private theorem tensor_regular [Module.Flat ℤ R] (hp : IsLeftRegular (n : V)) :
    IsLeftRegular (n : T) := by
  have h := Module.Flat.isSMulRegular_of_isRegular (M := T) (isLeftRegular_iff_isRegular.mp hp)
  intro x y hxy
  apply h
  simpa only [Algebra.smul_def, map_natCast] using hxy

private theorem tensor_bijective (hr : IsLeftRegular (n : T))
    (ht : Function.Bijective (telescope S (n : S))) :
    Function.Bijective (fun g : C →ₐ[V] S =>
      g.toRingHom.comp ((ι).comp Algebra.TensorProduct.includeRight.toRingHom) : (C →ₐ[V] S) → (R →+* S)) := by
  have he (f : T →+* S) : ∃! g : C →+* S, g.comp ι = f :=
    extend_map _ f hr (by rw [map_natCast]; exact ht)
  have comm (g : C →ₐ[V] S) (v : V) :
      g (ι (v ⊗ₜ[ℤ] (1 : R))) = algebraMap V S v := g.commutes v
  constructor
  · intro g h eq
    change g.toRingHom.comp _ = h.toRingHom.comp _ at eq
    have e : g.toRingHom.comp ι = h.toRingHom.comp ι := by
      apply RingHom.ext
      intro x
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, map_add, hx, hy]
      | tmul v r =>
        have h₁ : g (ι ((1 : V) ⊗ₜ[ℤ] r)) = h (ι ((1 : V) ⊗ₜ[ℤ] r)) := RingHom.congr_fun eq r
        change g (ι _) = h (ι _)
        rw [show v ⊗ₜ[ℤ] r = (v ⊗ₜ[ℤ] (1 : R)) * ((1 : V) ⊗ₜ[ℤ] r) by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul],
          map_mul, map_mul, map_mul, comm, comm, h₁]
    exact AlgHom.ext (RingHom.congr_fun ((he _).unique rfl e.symm))
  · intro u
    let f := (Algebra.TensorProduct.lift (algebraMap V S).toIntAlgHom u.toIntAlgHom
      (fun _ _ => mul_comm _ _)).toRingHom
    obtain ⟨g, hg, _⟩ := he f
    have h (v : V) (x : R) : g (ι (v ⊗ₜ[ℤ] x)) = algebraMap V S v * u x :=
      (RingHom.congr_fun hg _).trans (Algebra.TensorProduct.lift_tmul _ _ _ _ _)
    let a : C →ₐ[V] S := { g with commutes' := fun v => (h v 1).trans (by rw [map_one, mul_one]) }
    exact ⟨a, RingHom.ext fun x => (h 1 x).trans (by rw [map_one, one_mul])⟩

end Tensor

section Affine
variable {p : Nat.Primes} [Fact p.val.Prime] (b : QBase p) (R : SmoothZ) (E : QTest b)

private theorem test_recurrence :
    Function.Bijective (telescope ((QTest.residues b).obj E)
      (p.val : (QTest.residues b).obj E)) := by
  have h := E.pair.idealComplete.quotient_range E.pair.ringComplete E.J.subtype
  rw [Submodule.range_subtype] at h
  have ht := h.bijective (Ideal.subset_span (Set.mem_insert (p.val : E.U.right.obj.carrier) _))
  have e : ⇑(telescope (E.U.right.obj.carrier ⧸ E.J) (p.val : E.U.right.obj.carrier ⧸ E.J)) =
      ⇑(telescope (E.U.right.obj.carrier ⧸ E.J) (p.val : E.U.right.obj.carrier)) := by
    funext s i
    rw [telescope_apply, telescope_apply, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  exact e.symm ▸ ht

/-- Underlying integral ring map of a point of a completed target. -/
@[expose] def qPointIntegral (x : ((qPoints b).obj (op R)).obj E) :
    R.obj →+* (QTest.residues b).obj E :=
  (qPointHom b (R := R) (E := E) x).toRingHom.comp (integralInput b R)

/-- The completion in the affine target changes no points on q-PD tests
for p-torsion-free residue bases, including both Taylor and period bases. -/
theorem qPointIntegral_bijective (hp : IsLeftRegular (p.val : b.V)) :
    Function.Bijective (qPointIntegral b R E) := by
  have : Algebra.Smooth ℤ R.obj := R.property
  have h := tensor_bijective p.val (tensor_regular (R := R.obj) p.val hp) (test_recurrence b E)
  refine ⟨fun x y e => CommAlgCat.hom_ext (h.injective (a₁ := qPointHom b (R := R) (E := E) x)
    (a₂ := qPointHom b (R := R) (E := E) y) e), ?_⟩
  intro u
  let := E.scalar.toAlgebra
  obtain ⟨a,ha⟩ := h.surjective u
  exact ⟨CommAlgCat.ofHom a, ha⟩

end Affine

section Scheme

variable {p : Nat.Primes} [Fact p.val.Prime] (b : QBase p)

/-- Restrict a point to integral coordinates and take its spectrum.
Both test and target naturality are strict. -/
@[expose] def qToSchemePoints : qPoints b ⟶ smoothSpec ⋙ qSchemePoints b where
  app R :=
    { app E := ↾fun x => Spec.map (CommRingCat.ofHom (qPointIntegral b R.unop E x))
      naturality E T f := by
        apply ConcreteCategory.hom_ext
        intro x
        exact Spec.map_comp (CommRingCat.ofHom (qPointIntegral b R.unop E x))
          (CommRingCat.ofHom ((QTest.residues b).map f).hom.toRingHom) }
  naturality R S f := by
    apply NatTrans.ext
    funext E
    apply ConcreteCategory.hom_ext
    intro x
    have he : qPointIntegral b S.unop E (((qPoints b).map f).app E x) =
        (qPointIntegral b R.unop E x).comp f.unop.hom.hom := by
      apply RingHom.ext
      intro r
      exact congrArg (qPointHom b (R := R.unop) (E := E) x) (integralInput_map b f.unop r)
    exact (congrArg (fun a => Spec.map (CommRingCat.ofHom a)) he).trans
      (Spec.map_comp f.unop.hom (CommRingCat.ofHom (qPointIntegral b R.unop E x)))

/-- Affine agreement on points, with no classical completeness hypothesis
on the quotient by the q-PD ideal. -/
theorem qToSchemePoints_isIso (hp : IsLeftRegular (p.val : b.V)) : IsIso (qToSchemePoints b) := by
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro R
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro E
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have h := qPointIntegral_bijective b R.unop E hp
  constructor
  · intro x y e
    apply h.injective
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective
      (a₁ := CommRingCat.ofHom (qPointIntegral b R.unop E x))
      (a₂ := CommRingCat.ofHom (qPointIntegral b R.unop E y)) e)
  · intro u
    change Spec (CommRingCat.of ((QTest.residues b).obj E)) ⟶ Spec R.unop.obj at u
    obtain ⟨x, hx⟩ := h.surjective (Spec.preimage u).hom
    exact ⟨x, (congrArg (fun a => Spec.map (CommRingCat.ofHom a)) hx).trans
      (Spec.map_preimage u)⟩

/-- Comparison of the contravariant functors of points. -/
def qAffinePoints (hp : IsLeftRegular (p.val : b.V)) :
    smoothSpec.rightOp ⋙ (qSchemePoints b).op ≅ (qPoints b).rightOp :=
  have := qToSchemePoints_isIso b hp
  NatIso.ofComponents (fun R => ((asIso (qToSchemePoints b)).app (op R)).op)
    (fun f => Quiver.Hom.unop_inj ((qToSchemePoints b).naturality f.op).symm)

/-- The scheme construction on all smooth integral affines agrees with
the original q-crystalline sections, naturally in every ring map. -/
def qGlobalAffine (hp : IsLeftRegular (p.val : b.V)) :
    smoothSpec.rightOp ⋙ qGlobalSections b ≅ qSections b :=
  Functor.isoWhiskerRight (qAffinePoints b hp)
    (pointedSections (QTest.forget b ⋙ testModules b.P) ⋙ lowerSections b.ring)

/-- The same natural comparison before passing to the derived category. -/
def qSchemeComplexAffine (hp : IsLeftRegular (p.val : b.V)) :
    smoothSpec.rightOp ⋙ qSchemeComplex b ≅ qComplex b :=
  Functor.isoWhiskerRight (qAffinePoints b hp)
    (PointResolution.sections (QTest.forget b ⋙ testModules b.P) ⋙ CochainComplex.Plus.ι _)

end Scheme
end Masullo.Foundations.PrismaticSite
