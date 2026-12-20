module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Base
public import Masullo.PartI.Chapter2.Globalisation.ThreeValues
public import Mathlib.Algebra.Category.ModuleCat.Localization
import Masullo.PartI.Chapter2.Globalisation.Topologies_Mixed_Imports

/-! # The cyclotomic fibres away from the prime-power factors

Complete I.2.3.2.1, p. 64. Clear the denominators of the primewise tensor
product using the Frobenius orbits of the prime q-integers. After ordinary
reduction of a regular completed envelope and localization, this identifies
the nerve with the polynomial Amitsur complex. Setting variables to zero
block by block contracts the latter onto its constants. Presentation
independence then compares one such calculation to the affine functor.
-/

noncomputable section
namespace Masullo.Complete.Globalisation.Mixed
open CategoryTheory Limits Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab
  AlgebraicTopology CochainComplex ToricPresentation
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
local notation "S" => Polynomial ℤ
local notation "P[" r "]" => MvPolynomial (Fin r) S
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "ModS" => (ModuleCat S : Type 1)
local notation "Cx" => CochainComplex ModH ℤ
local notation "ι" => algebraMap S Habiro
local notation "Res" => ModuleCat.restrictScalars ι
local notation "Loc[" B "]" => ModuleCat.localizedModuleFunctor B
local notation "U₀" => (forget₂ (CommAlgCat Habiro) (AlgCat Habiro) ⋙
  forget₂ (AlgCat Habiro) ModH)

section Clearing
open TauCeti

/-- Elements that become polynomials after clearing one denominator from M. -/
private def cleared {P : Type*} [CommRing P] (M : Submonoid P) (A : Type*)
    [CommRing A] [Algebra P A] : Subalgebra P A :=
  { carrier := {z | ∃ s ∈ M, ∃ y : P, s • z = algebraMap P A y}
    mul_mem' := by
      rintro z w ⟨u, hu, a, ha⟩ ⟨v, hv, b, hb'⟩
      exact ⟨u * v, mul_mem hu hv, a * b, by rw [← smul_mul_smul_comm, ha, hb', map_mul]⟩
    add_mem' := by
      rintro z w ⟨u, hu, a, ha⟩ ⟨v, hv, b, hb'⟩
      refine ⟨u * v, mul_mem hu hv, v * a + u * b, ?_⟩
      rw [smul_add, mul_comm u v, mul_smul, ha, mul_comm v u, mul_smul, hb',
        Algebra.smul_def, Algebra.smul_def, map_add, map_mul, map_mul]
    algebraMap_mem' := fun a => ⟨1, one_mem _, a, one_smul _ _⟩ }

-- As in the power-cover calculation, the quotient rule only introduces
-- denominators in the Frobenius orbit of the original q-integer.
private theorem delta_clear {P A : Type*} [CommRing P] [CommRing A]
    {p : ℕ} [Fact p.Prime] [DeltaRing p P] [DeltaRing p A] {f : P →+* A}
    (hf : DeltaRing.IsDeltaMap p f) {s a : P} {x : A} (h : f s * x = f a) :
    f (s ^ p * DeltaRing.frobenius p P s) * DeltaRing.delta p x =
      f (s ^ p * DeltaRing.delta p a - a ^ p * DeltaRing.delta p s) := by
  rw [map_mul, hf.map_frobenius, map_sub, map_mul, map_mul, hf.map_delta, hf.map_delta,
    map_pow, map_pow, ← h, DeltaRing.frobenius_apply, DeltaRing.delta_mul, mul_pow]
  ring

variable {P : Type*} [CommRing P] [Algebra S P]

/-- The denominators from the Frobenius orbit alone, before rationalization. -/
private def orbit (L : Ambient P) (p : Nat.Primes) : Submonoid P :=
  Submonoid.closure (Set.range fun j : ℕ =>
    (L.lambda.adams p.val)^[j] (algebraMap S P (qInt p.val)))

private theorem orbit_stable (L : Ambient P) (p : Nat.Primes) [Fact p.val.Prime] :
    letI := L.deltaRing p
    orbit L p ≤ (orbit L p).comap (DeltaRing.frobenius p.val P) := by
  let := L.deltaRing p
  apply Submonoid.closure_le.mpr
  rintro _ ⟨j, rfl⟩
  apply Submonoid.mem_comap.mpr
  apply Submonoid.subset_closure
  refine ⟨j + 1, ?_⟩
  have hfrob (x : P) : DeltaRing.frobenius p.val P x = L.lambda.adams p.val x :=
    (RingHom.congr_fun (DeltaRing.frobenius_ofFrobeniusLift (L.prime_regular p)
      (L.special.adamsRingHom p.property.ne_zero) _) x).trans
      (congrFun (L.special.coe_adamsRingHom p.property.ne_zero) x)
  exact (Function.iterate_succ_apply' _ _ _).trans (hfrob _).symm

private theorem clear_iterate (L : Ambient P) (p : Nat.Primes) [Fact p.val.Prime] (y : P) (j : ℕ) :
    ∃ s ∈ orbit L p, ∃ a : P, algebraMap P (Localization (L.denoms p)) s *
      L.fractionIterate p y j = algebraMap P _ a := by
  let := L.deltaRing p
  let := L.localizationDelta p
  let M := orbit L p
  let A := Localization (L.denoms p)
  induction j with
  | zero =>
    let d : L.denoms p := ⟨algebraMap S P (qInt p.val),
      (le_sup_right : Submonoid.closure _ ≤ L.denoms p)
        (Submonoid.subset_closure ⟨0, rfl⟩)⟩
    refine ⟨d.val, Submonoid.subset_closure ⟨0, rfl⟩, L.lambda.adams p.val y, ?_⟩
    exact (congrArg (algebraMap P A d.val * ·)
      (Localization.mk_eq_mk'_apply (L.lambda.adams p.val y) d)).trans (IsLocalization.mk'_spec' A _ d)
  | succ j ih =>
    obtain ⟨s, hs, a, ha⟩ := ih
    refine ⟨_, M.mul_mem (M.pow_mem hs p.val) (orbit_stable L p hs),
      s ^ p.val * DeltaRing.delta p.val a - a ^ p.val * DeltaRing.delta p.val s, ?_⟩
    rw [Ambient.fractionIterate, Function.iterate_succ_apply']
    exact delta_clear (L.localizationCoeff_isDeltaMap p) ha

variable (B : Submonoid S)

private theorem factor_clear (L : Ambient P) (J : Ideal P) (p : Nat.Primes)
    (hb : ∀ (q a : ℕ), q.Prime → 1 ≤ a → cycl (q ^ a) ∈ B) (x : L.Ef J p) :
    ∃ s : B, ∃ y : P, algebraMap S P s.val • x = algebraMap P _ y := by
  let M := B.map (algebraMap S P)
  have horb : orbit L p ≤ M := by
    apply Submonoid.closure_le.mpr
    rintro _ ⟨j, rfl⟩
    exact ⟨_, hb _ (j+1) p.property (by omega), (L.adams_iterate_qInt p j).symm⟩
  let A := Localization (L.denoms p)
  let E := cleared M A
  have : Fact p.val.Prime := ⟨p.property⟩
  have he : L.Ef J p ≤ E := by
    apply Algebra.adjoin_le
    rintro _ ⟨y, _, j, rfl⟩
    obtain ⟨s, hs, a, ha⟩ := clear_iterate L p y j
    exact ⟨s, horb hs, a, by rw [Algebra.smul_def]; exact ha⟩
  obtain ⟨_, ⟨s, hs, rfl⟩, y, hy⟩ := he x.property
  exact ⟨⟨s, hs⟩, y, Subtype.ext hy⟩

variable {r : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation r R)

private theorem from_factors (D : Subalgebra P[r] (U.toAmbient.Bf U.J))
    (hD : ∀ p (x : U.toAmbient.Ef U.J p), U.toAmbient.includeFraction U.J p x ∈ D)
    (b : U.toAmbient.Bf U.J) : b ∈ D := by
  let L := U.toAmbient
  let J := U.J
  let ψ := fun p : Nat.Primes => (L.includeFraction J p).codRestrict D (hD p)
  let Φ : L.Bf J ⟶ CommAlgCat.of P[r] D := Limits.Sigma.desc fun p => CommAlgCat.ofHom (ψ p)
  have he : ∀ p, Limits.Sigma.ι (fun l : Nat.Primes => CommAlgCat.of P[r] (L.Ef J l)) p ≫ Φ =
      CommAlgCat.ofHom (ψ p) := fun p => Limits.Sigma.ι_comp_desc _ p
  have hid : Φ ≫ CommAlgCat.ofHom D.val = 𝟙 (L.Bf J) :=
    Limits.Sigma.hom_ext _ _ fun p => CommAlgCat.hom_ext (AlgHom.ext fun x =>
      congrArg D.val (congrArg (fun f => f.hom x) (he p)))
  have hb : D.val (Φ.hom b) = b := congrArg (fun f => f.hom b) hid
  rw [← hb]
  exact (Φ.hom b).property

private theorem clear (hb : ∀ (q a : ℕ), q.Prime → 1 ≤ a → cycl (q ^ a) ∈ B)
    (x : U.toAmbient.Bf U.J) :
    ∃ s : B, ∃ y : P[r], U.scalar s.val * x = algebraMap P[r] _ y := by
  let L := U.toAmbient
  let A := L.Bf U.J
  let M := B.map (algebraMap S P[r])
  let E := cleared M A
  have hE (p) (z : L.Ef U.J p) : L.includeFraction U.J p z ∈ E := by
    obtain ⟨s, y, hy⟩ := factor_clear B L U.J p hb z
    exact ⟨_, ⟨_, s.property, rfl⟩, y, by rw [← map_smul, hy, AlgHom.commutes]⟩
  obtain ⟨_, ⟨s, hs, rfl⟩, y, hy⟩ := from_factors U E hE x
  rw [Algebra.smul_def] at hy
  exact ⟨⟨s, hs⟩, y, hy⟩

end Clearing

section Reduction
open HomologicalComplex
variable {R : Type} [CommRing R] {M N : ModuleCat.{0} R}

variable (r : R)

private def sub (M : ModuleCat.{0} R) : Submodule R M :=
  LinearMap.range (r • LinearMap.id : M →ₗ[R] M)

private def reduce : ModuleCat.{0} R ⥤ ModuleCat.{0} R where
  obj M := ModuleCat.of R (M ⧸ sub r M)
  map {A B} f := ModuleCat.ofHom ((sub r A).mapQ (sub r B) f.hom (by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, (map_smul f.hom r x).symm⟩))
  map_id M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (sub r M) x
    rfl
  map_comp {M N P} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (sub r M) x
    rfl

private instance reduceAdditive : (reduce r).Additive where
  map_add := by
    intro M N f g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (sub r M) x
    rfl

private def q : 𝟭 (ModuleCat.{0} R) ⟶ reduce r where
  app M := ModuleCat.ofHom (sub r M).mkQ
  naturality _ _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

private theorem q_zero (x : M) : (q r).app M x = 0 ↔ ∃ z : M, x = r • z :=
  (Submodule.Quotient.mk_eq_zero (sub r M)).trans (exists_congr fun _ => eq_comm)

private theorem q_surj (M : ModuleCat.{0} R) : Function.Surjective ((q r).app M) :=
  Submodule.Quotient.mk_surjective (sub r M)

variable {r}
private def modSequence (r : R) (K : CochainComplex (ModuleCat.{0} R) ℤ) :
    ShortComplex (CochainComplex (ModuleCat.{0} R) ℤ) :=
  ShortComplex.mk (r • 𝟙 K)
    (show K ⟶ ((reduce r).mapHomologicalComplex _).obj K from
      ((q r).mapHomologicalComplex _).app K) (by
      ext1 n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (q_zero r (r • x)).mpr ⟨x, rfl⟩)

private theorem mod_exact (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (hK : ∀ n, IsSMulRegular (K.X n) r) : (modSequence r K).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro n
  refine ModuleCat.shortComplex_shortExact _ ?_ (hK n) (q_surj r (K.X n))
  intro x
  exact (q_zero r (M := K.X n) x).trans (exists_congr fun _ => eq_comm)

private theorem regular_iso {M N : ModuleCat.{0} R} (e : M ≅ N)
    (hn : IsSMulRegular N r) : IsSMulRegular M r :=
  fun x y hxy => e.toLinearEquiv.injective (hn (by
    dsimp only
    rw [← map_smul, ← map_smul, show r • x = r • y from hxy]))

private theorem regular_extend (C : CochainComplex (ModuleCat.{0} R) ℕ)
    (hr : ∀ n, IsSMulRegular (C.X n) r) (i : ℤ) :
    IsSMulRegular ((C.extend ComplexShape.embeddingUpNat).X i) r := by
  by_cases hi : ∃ n, ComplexShape.embeddingUpNat.f n = i
  · obtain ⟨n, hn⟩ := hi
    exact regular_iso (C.extendXIso _ hn) (hr n)
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (C.isZero_extend_X ComplexShape.embeddingUpNat i (fun n hn => hi ⟨n, hn⟩))
    exact fun _ _ _ => Subsingleton.elim _ _

end Reduction

local notation "RH[" t "]" => (reduce (ι t) ⋙ Res)
local notation "LH[" B "," t "]" => (RH[t] ⋙ Loc[B])
local notation "LS[" B "," t "]" => (reduce t ⋙ Loc[B])

section Comparison

open IsLocalizedModule
variable (B : Submonoid S)

-- Surjectivity and vanishing of the kernel can both be tested after
-- multiplying each individual representative by one denominator.
private theorem localized_iso {X Y : ModS} (f : X ⟶ Y)
    (hk : ∀ x, f x = 0 → ∃ s : B, s.val • x = 0)
    (hs : ∀ y, ∃ s : B, ∃ x, f x = s.val • y) : IsIso ((Loc[B]).map f) := by
  let l := X.localizedModuleMkLinearMap B
  let k := Y.localizedModuleMkLinearMap B
  rw [ConcreteCategory.isIso_iff_bijective]
  change Function.Bijective (IsLocalizedModule.map B l k f.hom)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨x,s⟩,rfl⟩ := mk'_surjective B l z
    rw [Function.uncurry_apply_pair, map_mk', mk'_eq_zero'] at hz
    obtain ⟨t, ht⟩ := hz
    obtain ⟨u, hu⟩ := hk (t.val • x) ((map_smul f.hom t.val x).trans ht)
    exact (mk'_eq_zero' l s).mpr ⟨u*t, (mul_smul u.val t.val x).trans hu⟩
  · intro z
    obtain ⟨⟨y,s⟩,rfl⟩ := mk'_surjective B k z
    obtain ⟨t,x,hx⟩ := hs y
    refine ⟨mk' l x (t*s), ?_⟩
    rw [map_mk', show f.hom x = t • y from hx, mk'_cancel_left]
    rfl

variable (t : S) {X : ModS} {Y : ModH}

private def lift {Z : ModS} (f : X →ₗ[S] Z) (hf : ∀ x, f (t • x) = 0) :
    (reduce t).obj X ⟶ Z :=
  ModuleCat.ofHom ((sub t X).liftQ f (by rintro _ ⟨x, rfl⟩; exact hf x))

private def comparison (f : X →ₗ[S] (Res).obj Y) :
    (reduce t).obj X ⟶ RH[t].obj Y :=
  lift t (Z := RH[t].obj Y) ((((Res).map ((q (ι t)).app Y)).hom).comp f) (by
    intro x
    change (q (ι t)).app Y (f (t • x)) = 0
    rw [map_smul]
    exact (q_zero _ _).mpr ⟨f x, rfl⟩)

private theorem comparison_iso (f : X →ₗ[S] (Res).obj Y)
    (hk : ∀ x, (q (ι t)).app Y (f x) = 0 → ∃ s : B, ∃ z : X, s.val • x = t • z)
    (hs : ∀ y : Y, ∃ s : B, ∃ x, (q (ι t)).app Y (f x) = (q (ι t)).app Y (ι s.val • y)) :
    IsIso ((Loc[B]).map (comparison t f)) := by
  apply localized_iso
  · intro x hx
    obtain ⟨y,rfl⟩ := q_surj t X x
    obtain ⟨s,z,hz⟩ := hk y hx
    refine ⟨s, ?_⟩
    rw [← map_smul]
    exact (q_zero _ _).mpr ⟨z,hz⟩
  · intro y
    obtain ⟨z,rfl⟩ := q_surj (ι t) Y y
    obtain ⟨s,x,hx⟩ := hs z
    exact ⟨s, (q t).app X x, hx.trans (map_smul ((q (ι t)).app Y).hom _ _)⟩

private def constants : ModuleCat.of S S →ₗ[S] (Res).obj (ModuleCat.of Habiro Habiro) where
  toFun x := ι x
  map_add' := map_add ι
  map_smul' a x := map_mul ι a x

private theorem constants_iso {n : ℕ} (hn : 1 < n) :
    IsIso ((Loc[B]).map (comparison (cycl n) constants)) := by
  have h := quotient_bijective (Or.inr ⟨n, hn, rfl⟩) (s := 1) le_rfl
  apply comparison_iso
  · intro x hx
    obtain ⟨z,hz⟩ := (q_zero _ _).mp hx
    have he := h.1.eq_iff (a := Ideal.Quotient.mk _ x) (b := 0)
    rw [map_zero, Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.Quotient.eq_zero_iff_mem, pow_one, Ideal.mem_span_singleton, Ideal.mem_span_singleton] at he
    obtain ⟨w,hw⟩ := he.mp ⟨z,hz⟩
    exact ⟨1,w,(one_smul S x).trans hw⟩
  · intro y
    obtain ⟨z,hz⟩ := h.2 (Ideal.Quotient.mk _ y)
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq, pow_one, Ideal.mem_span_singleton] at hz
    refine ⟨1, x, ?_⟩
    rw [Submonoid.coe_one, map_one, one_smul]
    exact sub_eq_zero.mp ((map_sub ((q (ι (cycl n))).app (ModuleCat.of Habiro Habiro)).hom (ι x) y).symm.trans
      ((q_zero _ _).mpr hz))

end Comparison

section Terms
variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)
local notation "A" => U.toAmbient.Bf U.J
local notation "E" => ModuleCat.of Habiro U.habiroEnvelope
local notation "i" => algebraMap P[e] (A)

private def polynomial : ModuleCat.of S P[e] →ₗ[S] (Res).obj (E) where
  toFun x := U.toHabiroEnvelope (i x)
  map_add' x y := by rw [map_add, map_add]; rfl
  map_smul' a x := by
    change U.toHabiroEnvelope (i (a • (x : P[e]))) = ι a • U.toHabiroEnvelope (i x)
    rw [Algebra.smul_def, map_mul, map_mul, U.toHabiroEnvelope_algebraMap, Algebra.smul_def]

private theorem poly_inj : Function.Injective (i) := by
  intro x y h
  have he := congrArg (U.toAmbient.multiplication U.J) h
  rw [AlgHom.commutes, AlgHom.commutes] at he
  exact U.toAmbient.algebraMap_adams_injective he

private theorem mul_scalar (t : S) (w : U.habiroEnvelope) :
    U.toHabiroEnvelope (U.scalar t) * w = ι t • w := by
  rw [ToricPresentation.scalar, U.toHabiroEnvelope_algebraMap, Algebra.smul_def]

-- Reduce the completed envelope back to the fractional algebra first.
-- Clear a denominator of the preimage for surjectivity, and of the
-- witness of divisibility by Φₙ for injectivity.
private theorem poly_iso (B : Submonoid S)
    (hb : ∀ (p a : ℕ), p.Prime → 1 ≤ a → cycl (p ^ a) ∈ B)
    {n : ℕ} (hn : 1 < n) :
    IsIso ((Loc[B]).map (comparison (cycl n) (polynomial U))) := by
  have h := habiroEnvelope_quotient_bijective U hn (isCyclOrQInt_cycl n) 1
  rw [pow_one] at h
  apply comparison_iso
  · intro x hx
    obtain ⟨y, hy⟩ := (q_zero _ _).mp hx
    have he := h.1.eq_iff (a := Ideal.Quotient.mk _ (i x)) (b := 0)
    rw [map_zero, Masullo.System.reduce, Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, Ideal.mem_span_singleton] at he
    have hh : U.toHabiroEnvelope (i x) = U.toHabiroEnvelope (U.scalar (cycl n)) * y := by
      rw [ToricPresentation.scalar, U.toHabiroEnvelope_algebraMap, ← Algebra.smul_def]
      exact hy
    obtain ⟨w,hw⟩ := he.mp ⟨y, hh⟩
    obtain ⟨s, z, hz⟩ := clear B U hb w
    refine ⟨s,z,poly_inj U ?_⟩
    change i (s.val • (x : P[e])) = i (cycl n • z)
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, hw, ← hz, mul_left_comm]
    rfl
  · intro y
    obtain ⟨z, hz⟩ := h.2 (Ideal.Quotient.mk _ (show U.fractional.HSystem.limit from y))
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [Masullo.System.reduce, Ideal.quotientMap_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton] at hz
    obtain ⟨w, hw⟩ := hz
    have he : (q (ι (cycl n))).app (E) (U.toHabiroEnvelope b) =
        (q (ι (cycl n))).app (E) y := by
      rw [← sub_eq_zero, ← map_sub]
      apply (q_zero _ _).mpr
      exact ⟨w, hw.trans (mul_scalar U (cycl n) w)⟩
    obtain ⟨s,x,hx⟩ := clear B U hb b
    refine ⟨s,x, ?_⟩
    change (q _).app (E) (U.toHabiroEnvelope (i x)) = _
    rw [← hx, map_mul, ToricPresentation.scalar, U.toHabiroEnvelope_algebraMap,
      ← Algebra.smul_def, map_smul, he, map_smul]

end Terms

section Polynomials
open SSet MvPolynomial
local notation "AltS" => alternatingCofaceMapComplex ModS
local notation "baseS" => Functor.obj (Functor.const SimplexCategory) (ModuleCat.of S S)
variable (e : ℕ)

private def poly : CosimplicialObject ModS where
  obj a := ModuleCat.of S P[(a.len+1)*e]
  map f := ModuleCat.ofHom (rename (blockIndex f.toOrderHom)).toLinearMap
  map_id a := by
    have h : blockIndex (e := e) (SimplexCategory.Hom.toOrderHom (𝟙 a)) = id := by
      funext x
      exact finProdFinEquiv.apply_symm_apply x
    rw [h, rename_id]
    rfl
  map_comp {a b c} f g := by
    have h : blockIndex (e := e) (f ≫ g).toOrderHom =
        blockIndex g.toOrderHom ∘ blockIndex f.toOrderHom := by
      funext x
      simp only [Function.comp_apply, blockIndex, Equiv.symm_apply_apply]
      rfl
    rw [h, ← rename_comp_rename]
    rfl

private def includeS : (baseS) ⟶ poly e where
  app a := ModuleCat.ofHom (Algebra.linearMap S P[(a.len+1)*e])
  naturality {_ _} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ((rename (blockIndex (e := e) f.toOrderHom) (R := S)).commutes x).symm

private def evalS : poly e ⟶ (baseS) where
  app a := ModuleCat.ofHom (aeval (R := S) (fun _ : Fin ((a.len+1)*e) => (0 : S))).toLinearMap
  naturality {a b} f := by
    have h : (aeval (R := S) (fun _ => (0 : S))).comp
        (rename (blockIndex (e := e) f.toOrderHom)) = aeval (R := S) (fun _ => (0 : S)) := by
      apply MvPolynomial.algHom_ext
      intro x
      rw [AlgHom.comp_apply, rename_X, aeval_X, aeval_X]
    apply ModuleCat.hom_ext
    exact congrArg AlgHom.toLinearMap h

-- At a simplex of Δ[1], evaluate the blocks over vertex 0 at zero
-- and retain the variables in the blocks over vertex 1.
private def project {a : SimplexCategory} (u : Fin (a.len+1) → Fin 2) :
    P[(a.len+1)*e] →ₐ[S] P[(a.len+1)*e] :=
  aeval fun x => if u (finProdFinEquiv.symm x).1 = 0 then 0 else X x

private theorem project_natural {a b : SimplexCategory} (f : a ⟶ b) (u : Fin (b.len+1) → Fin 2) :
    (project e (a := b) u).comp (rename (blockIndex f.toOrderHom)) =
      (rename (blockIndex f.toOrderHom)).comp (project e (a := a) (u ∘ f.toOrderHom)) := by
  apply MvPolynomial.algHom_ext
  intro x
  simp only [project, AlgHom.comp_apply, rename_X, aeval_X, blockIndex, Equiv.symm_apply_apply,
    Function.comp_apply, apply_ite, map_zero]
  split <;> rfl

private theorem contract :
    Nonempty (Homotopy ((AltS).map (evalS e) ≫ (AltS).map (includeS e)) (𝟙 _)) := by
  rw [← Functor.map_comp, ← (AltS).map_id]
  apply homotopic_alternatingCofaceMapComplex_map
  refine Relation.EqvGen.rel _ _ ⟨fun a z => ModuleCat.ofHom
    (project e (a := a) (stdSimplex.objEquiv z).toOrderHom).toLinearMap, ?_, ?_, ?_⟩
  · intro a b f z
    exact ModuleCat.hom_ext (congrArg AlgHom.toLinearMap
      (project_natural e f (stdSimplex.objEquiv z).toOrderHom))
  · intro a
    have h : project e (a := a) (fun _ => 0) =
        (Algebra.ofId S P[(a.len+1)*e]).comp (aeval (R := S) (fun _ => (0 : S))) := by
      apply MvPolynomial.algHom_ext
      intro x
      simp only [project, aeval_X, ite_true, AlgHom.comp_apply, map_zero]
    exact ModuleCat.hom_ext (congrArg AlgHom.toLinearMap h)
  · intro a
    have h : project e (a := a) (fun _ => 1) = AlgHom.id S _ := by
      apply MvPolynomial.algHom_ext
      intro x
      rw [project, aeval_X, ite_eq_right one_ne_zero, AlgHom.id_apply]
    exact ModuleCat.hom_ext (congrArg AlgHom.toLinearMap h)

private def contraction :
    HomotopyEquiv ((AltS).obj (baseS)) ((AltS).obj (poly e)) := by
  refine ⟨(AltS).map (includeS e), (AltS).map (evalS e), Homotopy.ofEq ?_, (contract e).some⟩
  rw [← Functor.map_comp, ← (AltS).map_id]
  congr 1
  apply NatTrans.ext
  funext a
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (aeval (R := S) (fun _ : Fin ((a.len+1)*e) => (0 : S))).commutes x

end Polynomials

local notation "AlgH" => (CommAlgCat Habiro : Type 1)
local notation "baseH" => Functor.obj (Functor.const SimplexCategory) (CommAlgCat.of Habiro Habiro)
local notation "AltTot" => (Functor.obj (Functor.whiskeringRight SimplexCategory _ _) U₀ ⋙
  alternatingCofaceMapComplex ModH)

private def augment (X : SimplexCategory ⥤ AlgH) : (baseH) ⟶ X where
  app a := CommAlgCat.ofHom (Algebra.ofId Habiro (X.obj a))
  naturality {_ _} f := CommAlgCat.hom_ext (AlgHom.ext fun x => ((X.map f).hom.commutes x).symm)

private theorem augment_comp {X Y : SimplexCategory ⥤ AlgH} (f : X ⟶ Y) :
    augment X ≫ f = augment Y :=
  NatTrans.ext (funext fun a => CommAlgCat.hom_ext (AlgHom.ext fun x => (f.app a).hom.commutes x))

section Alternation

local notation "AltC[" R "]" => (alternatingCofaceMapComplex (ModuleCat R))
local notation "baseS" => Functor.obj (Functor.const SimplexCategory) (ModuleCat.of S S)
private def cochainIso {R T V : Type} [CommRing R] [CommRing T] [CommRing V]
    (F : ModuleCat.{0} R ⥤ ModuleCat.{0} V) [F.Additive]
    (G : ModuleCat.{0} T ⥤ ModuleCat.{0} V) [G.Additive]
    (X : CosimplicialObject (ModuleCat.{0} R)) (Y : CosimplicialObject (ModuleCat.{0} T))
    (i : ∀ a, F.obj (X.obj a) ≅ G.obj (Y.obj a))
    (hi : ∀ ⦃a b⦄ (f : a ⟶ b), F.map (X.map f) ≫ (i b).hom = (i a).hom ≫ G.map (Y.map f)) :
    (F.mapHomologicalComplex _).obj (AltC[R].obj X) ≅
      (G.mapHomologicalComplex _).obj (AltC[T].obj Y) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => i ⦋n⦌) (by
    intro n l hnl
    obtain rfl : n+1 = l := hnl
    change (i ⦋n⦌).hom ≫ G.map ((AltC[T].obj Y).d n (n+1)) =
      F.map ((AltC[R].obj X).d n (n+1)) ≫ (i ⦋n+1⦌).hom
    simp only [alternatingCofaceMapComplex, AlternatingCofaceMapComplex.obj,
      CochainComplex.of_d, AlternatingCofaceMapComplex.objD, Functor.map_sum, Functor.map_zsmul,
      Preadditive.comp_sum, Preadditive.sum_comp, Preadditive.comp_zsmul, Preadditive.zsmul_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (_ • ·) (hi (SimplexCategory.δ j)).symm)

variable (B : Submonoid S)
private theorem comparison_natural (t : S) {X X' : ModS} {Y Y' : ModH}
    (f : X →ₗ[S] (Res).obj Y) (g : X' →ₗ[S] (Res).obj Y') (u : X ⟶ X') (v : Y ⟶ Y')
    (hfg : ∀ x, g (u x) = v (f x)) :
    (LS[B,t]).map u ≫ (Loc[B]).map (comparison t g) =
      (Loc[B]).map (comparison t f) ≫ (LH[B,t]).map v := by
  simp only [Functor.comp_map, ← Functor.map_comp]
  congr 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := q_surj t X x
  exact congrArg ((q (ι t)).app Y') (hfg y)

variable {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R)

private theorem poly_natural {a b : SimplexCategory} (f : a ⟶ b) (x : (poly e).obj a) :
    polynomial (U.blocks b.len) ((poly e).map f x) =
      (Hab.cech habiroData U ⋙ U₀).map f (polynomial (U.blocks a.len) x) := by
  let g := blockPresentationMap U f.toOrderHom
  let A := U.blocks a.len
  let Z := U.blocks b.len
  change Z.toHabiroEnvelope (algebraMap _ _ (MvPolynomial.rename (blockIndex f.toOrderHom)
      (x : P[(a.len+1)*e]))) =
    habiroEnvelopeMap g (A.toHabiroEnvelope (algebraMap P[(a.len+1)*e] _ x))
  refine Eq.trans ?_ (habiroEnvelopeMap_apply g _).symm
  apply congrArg Z.toHabiroEnvelope
  have h : fractionalMap g = g.tensorMap :=
    g.exists_tensorMap.unique (fractionalMap_includeFraction g) g.tensorMap_includeFraction
  rw [h]
  refine Eq.trans ?_ (g.tensorMap_algebraMap _).symm
  exact congrArg (algebraMap _ _) (RingHom.congr_fun
    (blockPresentationMap_toRingHom U f.toOrderHom) x).symm

variable {n : ℕ}

private def polyIso (hb : ∀ (p a : ℕ), p.Prime → 1 ≤ a → cycl (p ^ a) ∈ B) (hn : 1 < n) :
    ((LS[B,cycl n]).mapHomologicalComplex _).obj (AltC[S].obj (poly e)) ≅
      ((LH[B,cycl n]).mapHomologicalComplex _).obj ((AltTot).obj (Hab.cech habiroData U)) := by
  have h (a : SimplexCategory) := poly_iso (U.blocks a.len) B hb hn
  exact cochainIso _ _ (poly e) (Hab.cech habiroData U ⋙ U₀)
    (fun a => @asIso _ _ _ _ _ (h a))
    (fun _ _ f => comparison_natural B _ _ _ _ _ (poly_natural U f))

private def scalarIso (hn : 1 < n) :
    ((LS[B,cycl n]).mapHomologicalComplex _).obj (AltC[S].obj (baseS)) ≅
      ((LH[B,cycl n]).mapHomologicalComplex _).obj ((AltTot).obj (baseH)) := by
  have := constants_iso B hn
  exact cochainIso _ _ (baseS) ((baseH) ⋙ U₀)
    (fun _ => asIso ((Loc[B]).map (comparison (cycl n) constants)))
    (fun _ _ _ => comparison_natural B _ _ _ _ _ (fun _ => rfl))

private theorem stage_reduced (hb : ∀ (p a : ℕ), p.Prime → 1 ≤ a → cycl (p ^ a) ∈ B)
    (hn : 1 < n) :
    QuasiIso (((LH[B,cycl n]).mapHomologicalComplex _).map
      ((AltTot).map (augment (Hab.cech habiroData U)))) := by
  let F := (LS[B,cycl n]).mapHomologicalComplex (ComplexShape.up ℕ)
  have h : F.map (AltC[S].map (includeS e)) ≫ (polyIso B U hb hn).hom =
      (scalarIso B hn).hom ≫ ((LH[B,cycl n]).mapHomologicalComplex _).map
        ((AltTot).map (augment (Hab.cech habiroData U))) := by
    ext j : 1
    exact comparison_natural B (cycl n) constants (polynomial (U.blocks j))
      ((includeS e).app ⦋j⦌) ((U₀).map ((augment (Hab.cech habiroData U)).app ⦋j⦌))
      (U.blocks j).toHabiroEnvelope_algebraMap
  have : QuasiIso (F.map (AltC[S].map (includeS e))) :=
    ((LS[B,cycl n]).mapHomotopyEquiv (contraction e)).quasiIso_hom
  rw [← quasiIso_iff_comp_left (scalarIso B hn).hom, ← h]
  infer_instance

end Alternation

local notation "emb" => ComplexShape.embeddingUpNat
local notation "extH" => ComplexShape.embeddingUpNat.extendFunctor ModH
local notation "upZ" => ComplexShape.up ℤ
local notation "Aℤ" => ((AltTot) ⋙ (extH))
local notation "Qℕ" => (extH) ⋙ DerivedCategory.Q
local notation "L[" B "]" => Functor.mapHomologicalComplex (Res ⋙ Loc[B]) upZ
local notation "T[" B "," t "]" => (scalarConeFunctor (ι t) ⋙ L[B])

section Cone
variable (r : Habiro)

private def toQuotient :
    scalarConeFunctor r ⟶ (reduce r).mapHomologicalComplex upZ where
  app K := mappingCone.descShortComplex (modSequence r K)
  naturality K M f := by
    let g : modSequence r K ⟶ modSequence r M :=
      { τ₁ := f
        τ₂ := f
        τ₃ := ((reduce r).mapHomologicalComplex upZ).map f
        comm₁₂ := by
          show f ≫ (r • 𝟙 M) = (r • 𝟙 K) ≫ f
          rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]
        comm₂₃ := by
          ext i : 1
          exact ((q r).naturality (f.f i)).symm }
    exact mappingCone.descShortComplex_naturality g

variable (B : Submonoid S)

private theorem quotient_quasiIso (P : CochainComplex ModH ℕ)
    (hp : ∀ n, IsSMulRegular (P.X n) r) :
    QuasiIso ((L[B]).map ((toQuotient r).app (P.extend emb))) := by
  have : QuasiIso ((toQuotient r).app (P.extend emb)) :=
    mappingCone.quasiIso_descShortComplex (mod_exact _ (regular_extend P hp))
  exact HomologicalComplex.quasiIso_map_of_preservesHomology _ _

private theorem of_reduced {P M : CochainComplex ModH ℕ} (f : P ⟶ M) (t : S)
    (hp : ∀ n, IsSMulRegular (P.X n) (ι t)) (hm : ∀ n, IsSMulRegular (M.X n) (ι t))
    (hf : QuasiIso (((LH[B,t]).mapHomologicalComplex _).map f)) :
    QuasiIso (T[B,t].map (HomologicalComplex.extendMap f emb)) := by
  have h₁ := quotient_quasiIso (ι t) B P hp
  have h₂ := quotient_quasiIso (ι t) B M hm
  let g := HomologicalComplex.extendMap f emb
  change QuasiIso ((L[B]).map ((scalarConeFunctor (ι t)).map g))
  rw [← quasiIso_iff_comp_right _ ((L[B]).map ((toQuotient (ι t)).app (M.extend emb))),
    ← Functor.map_comp, (toQuotient (ι t)).naturality g, Functor.map_comp, quasiIso_iff_comp_left]
  exact (HomologicalComplex.quasiIso_mapHomologicalComplex_map_extendMap_iff (LH[B,t]) emb f).mpr hf

private theorem stage (hb : ∀ (p a : ℕ), p.Prime → 1 ≤ a → cycl (p ^ a) ∈ B)
    {n : ℕ} (hn : 1 < n) {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) :
    QuasiIso (T[B,cycl n].map ((Aℤ).map (augment (Hab.cech habiroData U)))) :=
  of_reduced B _ _ (fun _ => (isRegular_of_isTaylorOrCyclotomic
    (Or.inr ⟨n,hn,rfl⟩)).left.isSMulRegular)
    (fun j => habiroEnvelope_regular (U.blocks j) hn (isCyclOrQInt_cycl n))
    (stage_reduced B U hb hn)

end Cone

section Completion
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "common" => commonFunctor habiroData
local notation "unitH" => habiroCohomologyComplexUnit
local notation "Q" => (DerivedCategory.Q (C := ModH))

-- Work with the composite from a single list, so that there is no need to
-- commute an ordinary quotient through either of the two limiting operations.
private theorem list_comparison {t : S} (ht : IsTaylorOrCyclotomic t) (A : SmoothZ) {e : ℕ} (V : Fin e → A.obj)
    (hV : Algebra.adjoin ℤ (Set.range V) = ⊤) :
    IsIso ((derivedReduction (ι t)).map ((Q).map ((Aℤ).map
      (listToValues A V hV ≫ colimit.ι (stages habiroData A) (listValues A V hV)) ≫
      (unitH).app A))) := by
  let f := listToValues A V hV ≫ colimit.ι (stages habiroData A) (listValues A V hV)
  let x := Functor.whiskerRight f U₀
  let i := Scholze.RelNormalization.inclusion (Hab.cech habiroData (listPresentation A V hV) ⋙ U₀)
  have hi : IsIso ((Qℕ).map i) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((HomologicalComplex.quasiIso_extendMap_iff _ emb).mpr
        (Scholze.RelNormalization.inclusion_quasiIso _))
  have hn := Scholze.RelNormalization.map_inclusion x
  have h : IsIso ((Qℕ).map ((AltTot).map f) ≫
      cyclotomicCompletionUnit.app ((derivedTotalFunctor habiroData).obj A)) := by
    have h := isIso_listToHabiro A V hV
    erw [listToHabiro, ← normalizedCommonInclusion_unit A] at h
    apply (isIso_comp_left_iff ((Qℕ).map i) _).mp
    erw [← Category.assoc, ← Functor.map_comp, ← hn, Functor.map_comp, Category.assoc]
    exact h
  -- Cancel the derived completion unit after reduction, then compose
  -- with the strict completion unit, which is inverted by the same test.
  let G := derivedReduction (ι t)
  let u := cyclotomicCompletionUnit.app ((derivedTotalFunctor habiroData).obj A)
  have hu : IsIso (G.map u) := by
    have := isIso_cyclotomicCompletionUnit_reduction ht (s := 1) le_rfl
    rw [pow_one] at this
    exact NatIso.isIso_app_of_isIso (Functor.whiskerRight cyclotomicCompletionUnit G) _
  have hf : IsIso (G.map ((Qℕ).map ((AltTot).map f))) := by
    let g := (Qℕ).map ((AltTot).map f)
    have hi : IsIso (g ≫ u) := h
    exact (@isIso_comp_right_iff _ _ _ _ _ (G.map g) (G.map u) hu).mp
      ((congrArg IsIso (G.map_comp g u)).mp (G.map_isIso (g ≫ u)))
  have hc := isIso_habiroCohomologyComplexUnit_reduction ht (s := 1) le_rfl
  rw [pow_one] at hc
  have hh : IsIso (G.map ((Q).map ((unitH).app A))) :=
    NatIso.isIso_app_of_isIso (Functor.whiskerRight (Functor.whiskerRight (unitH) (Q)) G) A
  erw [Functor.map_comp (Q), Functor.map_comp]
  exact IsIso.comp_isIso' hf hh

private def η (A : SmoothZ) : (Aℤ).obj (baseH) ⟶ habiroCohomologyComplex.obj A :=
  (Aℤ).map (augment ((common).obj A)) ≫ (unitH).app A

variable (B : Submonoid S)

private theorem localized_quasiIso (t : S) (ht : IsTaylorOrCyclotomic t)
    {K M : Cx} (f : K ⟶ M)
    (hf : IsIso ((derivedReduction (ι t)).map ((Q).map f))) : QuasiIso (T[B,t].map f) := by
  have : QuasiIso (scalarConeMap (ι t) f) := AffineDescent.scalarCone_of_reduction
    (isRegular_of_isTaylorOrCyclotomic ht).left.isSMulRegular f hf
  exact HomologicalComplex.quasiIso_map_of_preservesHomology (scalarConeMap (ι t) f) (Res ⋙ Loc[B])

private theorem η_quasiIso (hb : ∀ (p a : ℕ), p.Prime → 1 ≤ a → cycl (p ^ a) ∈ B)
    (A : SmoothZ) {n : ℕ} (hn : 1 < n) : QuasiIso (T[B,cycl n].map (η A)) := by
  have := generatingSets_filtered A
  let W := Classical.choice (IsFiltered.nonempty (C := generatingSets A.obj))
  let V : Fin W.val.card → A.obj := fun i => (W.val.equivFin.symm i).val
  have hr : Set.range V = (W.val : Set A.obj) := by
    ext x
    exact ⟨by rintro ⟨i, rfl⟩; exact (W.val.equivFin.symm i).property,
      fun hx => ⟨W.val.equivFin ⟨x, hx⟩, congrArg Subtype.val (W.val.equivFin.symm_apply_apply _)⟩⟩
  have hV : Algebra.adjoin ℤ (Set.range V) = ⊤ := by rw [hr]; exact W.property
  let f := listToValues A V hV ≫ colimit.ι (stages habiroData A) (listValues A V hV)
  have he : η A = (Aℤ).map (augment (Hab.cech habiroData (listPresentation A V hV))) ≫
      ((Aℤ).map f ≫ (unitH).app A) := by
    erw [← Category.assoc, ← (Aℤ).map_comp, augment_comp]
    rfl
  have hl := localized_quasiIso B (cycl n) (Or.inr ⟨n,hn,rfl⟩) _ (list_comparison (Or.inr ⟨n, hn, rfl⟩) A V hV)
  have := stage B hb hn (listPresentation A V hV)
  rw [he, Functor.map_comp, quasiIso_iff_comp_left]
  exact hl

/-- Paper: Complete Theorem I.2.3.2.1, p. 64. After inverting the prime-power
cyclotomic polynomials, the reduction modulo Φₙ for n > 1 is constant on
smooth affine rings. Using the augmentation makes the comparison natural
without choosing lifts of a given ring homomorphism. -/
public theorem restriction (hb : ∀ (p a : ℕ), p.Prime → 1 ≤ a → cycl (p ^ a) ∈ B)
    {n : ℕ} (hn : 1 < n) {A A' : SmoothZ} (f : A ⟶ A') :
    QuasiIso ((L[B]).map (scalarConeMap (ι (cycl n)) (habiroCohomologyComplex.map f))) := by
  have he : η A ≫ habiroCohomologyComplex.map f = η A' := by
    unfold η
    erw [Category.assoc, ← (unitH).naturality]
    change (Aℤ).map _ ≫ (Aℤ).map ((common).map f) ≫ _ = _
    erw [← Category.assoc, ← (Aℤ).map_comp, augment_comp]
  have := η_quasiIso B hb A hn
  change QuasiIso (T[B,cycl n].map (habiroCohomologyComplex.map f))
  rw [← quasiIso_iff_comp_left (T[B,cycl n].map (η A)), ← Functor.map_comp, he]
  exact η_quasiIso B hb A' hn

end Completion

end Masullo.Complete.Globalisation.Mixed
