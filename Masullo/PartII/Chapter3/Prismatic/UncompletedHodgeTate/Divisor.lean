module

public import Masullo.PartII.Chapter3.Prismatic.UncompletedHodgeTate.Colimit
public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.LocalCoefficients
public import Masullo.PartII.Chapter3.Comparisons.Classical
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Localization.BaseChange

/-! Complete, Part II, §II.3.1.1, p. 173 and §II.3.2.1, p. 176.

The localized divisor of order `n > 1`: the coefficient ring (`D` at a prime, `E_n` over `ℚ`),
the Adams residue map `σ`, the base change of a smooth algebra along `σ` with its differential
forms, and the conormal line with its twists. -/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate

open CategoryTheory Limits Masullo.ADIV
open scoped TensorProduct
open Masullo.ADII.Scholze (smoothAlgebras relDeRham)

/-- Paper: Complete Definition II.1.2.1.1, p. 140. The orders `n > 1` of the divisors `J_n`. -/
@[expose] def DivisorOrder : Type := {n : ℕ // 1 < n}

/-- Paper: Complete §II.3.1.1, p. 173. The order of the divisor `J_p`. -/
@[expose] def primeOrder (p : Nat.Primes) : DivisorOrder := ⟨p.val, p.property.one_lt⟩

/-- The order attached to a prime is the prime. -/
theorem primeOrder_val (p : Nat.Primes) : (primeOrder p).val = p.val := by rfl

/-- An order is nonzero. -/
theorem DivisorOrder.ne_zero (n : DivisorOrder) : n.val ≠ 0 := Nat.ne_zero_of_lt n.property

variable {A : Type} [CommRing A] {G : AllOrders.Prism A}

/-! ### The coefficient ring -/

section Coefficients
variable (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val))

/-- Paper: Complete Equation (II.3.1.1.1), p. 173 and Equation (II.3.2.1.1), p. 176. The
localization of `A/J_n` at a multiplicative set `M`. It is `D = (A/J_p) ⊗ ℤ_(p)` for
`primeDenominators p` and `E_n = (A/J_n) ⊗ ℚ` for `rationalDenominators n`; a larger `M` gives
the further localizations allowed on pp. 173 and 176. -/
@[expose] def Coeff : Type := Localization M

instance instCommRingCoeff : CommRing (Coeff n M) := inferInstanceAs (CommRing (Localization M))

instance instAlgebraCoeff : Algebra (A ⧸ G.J n.val) (Coeff n M) :=
  inferInstanceAs (Algebra (A ⧸ G.J n.val) (Localization M))

instance instIsLocalizationCoeff : IsLocalization M (Coeff n M) :=
  inferInstanceAs (IsLocalization M (Localization M))

/-- Paper: Complete Equation (II.3.1.1.2), p. 173. The map `A → A/J_n → D` along which `C_D` is
formed: the quotient map followed by localization. -/
@[expose] def toCoeff : A →+* Coeff n M :=
  (algebraMap (A ⧸ G.J n.val) (Coeff n M)).comp (Ideal.Quotient.mk (G.J n.val))

/-- Paper: Complete Equation (II.3.1.1.2), p. 173. The value of `A → D`. -/
theorem toCoeff_apply (a : A) : toCoeff n M a =
    algebraMap (A ⧸ G.J n.val) (Coeff n M) (Ideal.Quotient.mk (G.J n.val) a) := by rfl

/-- The map `A → D` kills `J_n`. -/
theorem toCoeff_eq_zero {a : A} (ha : a ∈ G.J n.val) : toCoeff n M a = 0 := by
  rw [toCoeff_apply, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]

/-- Paper: Complete Equation (II.3.1.1.1), p. 173; Equation (II.1.2.1.4) for general `n`. The
Adams residue map `σ_n : A₀ → D`, `ā ↦ ψⁿ(a) mod J_n`. It is defined since `ψⁿ(I) ⊆ J_n`. -/
@[expose] def adamsResidue : A ⧸ G.I →+* Coeff n M :=
  Ideal.Quotient.lift G.I ((toCoeff n M).comp (G.psi n.val n.ne_zero)) fun _ ha =>
    toCoeff_eq_zero n M (G.map_I_le n.val n.property (Ideal.mem_map_of_mem _ ha))

/-- Paper: Complete Equation (II.3.1.1.1), p. 173. `σ_n(ā) = ψⁿ(a) mod J_n`. -/
theorem adamsResidue_mk (a : A) : adamsResidue n M (Ideal.Quotient.mk G.I a) =
    toCoeff n M (G.psi n.val n.ne_zero a) := by rfl

/-- Paper: Complete Equation (II.3.1.1.2), p. 173. The ring `D` as an `A₀`-algebra *through the
Adams residue map `σ_n`*. This is not the structure induced from `A → D`. -/
instance instAlgebraResidueCoeff : Algebra (A ⧸ G.I) (Coeff n M) := (adamsResidue n M).toAlgebra

/-- The structure map over `A₀` is the Adams residue map. -/
theorem algebraMap_residue : algebraMap (A ⧸ G.I) (Coeff n M) = adamsResidue n M := by rfl

end Coefficients

variable (G) in
/-- Paper: Complete Equation (II.3.1.1.1), p. 173. The integers prime to `p`, in `A/J_p`. -/
@[expose] def primeDenominators (p : Nat.Primes) : Submonoid (A ⧸ G.J (primeOrder p).val) :=
  Algebra.algebraMapSubmonoid _ (ADII.Hab.PrimePower.pComplement p)

variable (G) in
/-- Paper: Complete Equation (II.3.2.1.1), p. 176. The nonzero integers, in `A/J_n`. -/
@[expose] def rationalDenominators (n : DivisorOrder) : Submonoid (A ⧸ G.J n.val) :=
  Algebra.algebraMapSubmonoid _ (nonZeroDivisors ℤ)

/-- Paper: Complete Equation (II.3.1.1.1), p. 173. `D = (A/J_p) ⊗_ℤ ℤ_(p)`, for any model `B` of
`ℤ_(p)`. -/
theorem primeCoeff_tensor (p : Nat.Primes) (B : Type) [CommRing B]
    [IsLocalization (ADII.Hab.PrimePower.pComplement p) B] :
    Nonempty (Coeff (primeOrder p) (primeDenominators G p) ≃ₐ[A ⧸ G.J (primeOrder p).val]
      (A ⧸ G.J (primeOrder p).val) ⊗[ℤ] B) := by
  have : IsLocalization (primeDenominators G p) ((A ⧸ G.J (primeOrder p).val) ⊗[ℤ] B) :=
    IsLocalization.tensor (S := A ⧸ G.J (primeOrder p).val) B (ADII.Hab.PrimePower.pComplement p)
  exact ⟨IsLocalization.algEquiv (primeDenominators G p) _ _⟩

/-- Paper: Complete Equation (II.3.2.1.1), p. 176. `E_n = (A/J_n) ⊗_ℤ ℚ`. -/
theorem rationalCoeff_tensor (n : DivisorOrder) :
    Nonempty (Coeff n (rationalDenominators G n) ≃ₐ[A ⧸ G.J n.val]
      (A ⧸ G.J n.val) ⊗[ℤ] ℚ) := by
  have : IsLocalization (nonZeroDivisors ℤ) ℚ := inferInstanceAs (IsFractionRing ℤ ℚ)
  have : IsLocalization (rationalDenominators G n) ((A ⧸ G.J n.val) ⊗[ℤ] ℚ) :=
    IsLocalization.tensor (S := A ⧸ G.J n.val) ℚ (nonZeroDivisors ℤ)
  exact ⟨IsLocalization.algEquiv (rationalDenominators G n) _ _⟩

/-! ### Base change along the Adams residue map and differential forms -/

section Forms
variable (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val))

/-- Paper: Complete Equation (II.3.1.1.2), p. 173. The base change `R_D = R ⊗_{A₀,σ} D`, written
with the factor `D` on the left, as a functor to smooth `D`-algebras. -/
@[expose] def adamsPullback :
    SmoothAlg G ⥤ (smoothAlgebras (Coeff n M)).FullSubcategory where
  obj R := ⟨CommAlgCat.of (Coeff n M) (Coeff n M ⊗[A ⧸ G.I] R.obj), by
    have : Algebra.Smooth (A ⧸ G.I) R.obj := R.property
    exact (inferInstanceAs (Algebra.Smooth (Coeff n M) (Coeff n M ⊗[A ⧸ G.I] R.obj)))⟩
  map f := ObjectProperty.homMk (CommAlgCat.ofHom
    (Algebra.TensorProduct.map (AlgHom.id (Coeff n M) (Coeff n M)) f.hom.hom))
  map_id R := by
    apply ObjectProperty.hom_ext
    apply CommAlgCat.hom_ext
    change Algebra.TensorProduct.map (AlgHom.id _ _) (AlgHom.id _ _) = AlgHom.id _ _
    exact Algebra.TensorProduct.map_id
  map_comp {R R' R''} f g := by
    apply ObjectProperty.hom_ext
    apply CommAlgCat.hom_ext
    change Algebra.TensorProduct.map (AlgHom.id _ _) (g.hom.hom.comp f.hom.hom) =
      (Algebra.TensorProduct.map (AlgHom.id _ _) g.hom.hom).comp
        (Algebra.TensorProduct.map (AlgHom.id _ _) f.hom.hom)
    ext
    rfl

/-- Paper: Complete Equation (II.3.1.1.2), p. 173. The ring underlying the base change. -/
theorem adamsPullback_obj (R : SmoothAlg G) : ((adamsPullback n M).obj R).obj =
    CommAlgCat.of (Coeff n M) (Coeff n M ⊗[A ⧸ G.I] R.obj) := by rfl

/-- Paper: Complete Equation (II.3.1.3.1), p. 175. The de Rham complex `Ω^•_{R_D/D}`, as a functor
of the smooth `A₀`-algebra `R`. -/
@[expose] def forms : SmoothAlg G ⥤ CochainComplex (ModuleCat.{0} (Coeff n M)) ℕ :=
  adamsPullback n M ⋙ relDeRham (Coeff n M)

/-- Paper: Complete Equation (II.3.1.3.1), p. 175. The value of the functor of forms is the de Rham
complex of `R_D` over `D`. -/
theorem forms_obj (R : SmoothAlg G) : (forms n M).obj R =
    KaehlerDifferential.deRhamComplex (Coeff n M) (Coeff n M ⊗[A ⧸ G.I] R.obj) := by rfl

end Forms

section uht_helpers

private theorem uht_tensor_bijective {T M E ι : Type*} [CommRing T] [AddCommGroup M] [Module T M]
    [AddCommGroup E] [Module T E] [Unique ι] (c : Module.Basis ι T E) (g : E) (hg : c default = g) :
    Function.Bijective (fun ω : M => ω ⊗ₜ[T] g) := by
  subst hg
  let e : E ≃ₗ[T] T := c.repr ≪≫ₗ Finsupp.uniqueLinearEquiv T T (default : ι)
  let f : M ⊗[T] E ≃ₗ[T] M :=
    TensorProduct.congr (LinearEquiv.refl T M) e ≪≫ₗ TensorProduct.rid T M
  have hc : e (c default) = 1 := by
    simp only [e, LinearEquiv.trans_apply, Module.Basis.repr_self, Finsupp.uniqueLinearEquiv_apply]
    simp
  have hf : ∀ ω : M, f (ω ⊗ₜ[T] c default) = ω := by
    intro ω
    simp only [f, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply, hc,
      TensorProduct.rid_tmul, one_smul]
  have h : (fun ω : M => ω ⊗ₜ[T] c default) = f.symm := by
    funext ω
    exact (f.symm_apply_eq.mpr (hf ω).symm).symm
  rw [h]
  exact f.symm.bijective

end uht_helpers

/-! ### The conormal line -/

section Conormal
variable (n : DivisorOrder) (M : Submonoid (A ⧸ G.J n.val)) (N : AllOrders.Normalized G)

/-- Paper: Complete Equation (II.3.1.1.1), p. 173 and Equation (II.3.2.1.1), p. 176. The conormal
line `L = (J_n/J_n²) ⊗_{A/J_n} D`. -/
@[expose] def conormalLine : ModuleCat.{0} (Coeff n M) :=
  ModuleCat.of (Coeff n M) (Coeff n M ⊗[A ⧸ G.J n.val] (G.J n.val).Cotangent)

/-- Paper: Complete Equation (II.3.1.1.1), p. 173. The generator `t = d_n` as an element of
`J_n`. -/
@[expose] def equation : G.J n.val :=
  ⟨N.d n.val, (N.generates n.val n.property).le (Ideal.mem_span_singleton_self _)⟩

/-- Paper: Complete §II.3.1.3, p. 175. The basis of `L` given by the class of `t = d_n`. -/
@[expose] def conormalClass : conormalLine n M :=
  (1 : Coeff n M) ⊗ₜ[A ⧸ G.J n.val] (G.J n.val).toCotangent (equation n N)

private theorem cotangent_bijective : Function.Bijective
    (LinearMap.toSpanSingleton (A ⧸ G.J n.val) (G.J n.val).Cotangent
      ((G.J n.val).toCotangent (equation n N))) := by
  have hJ := N.generates n.val n.property
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h1 : (G.J n.val).toCotangent (a • equation n N) = 0 := by
      rw [map_smul]
      exact hx
    have h2 := (Ideal.toCotangent_eq_zero _ _).mp h1
    have h3 : a * N.d n.val ∈ Ideal.span {N.d n.val ^ 2} := by
      rw [← Ideal.span_singleton_pow, hJ]
      exact h2
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h3
    refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
    rw [← hJ]
    refine Ideal.mem_span_singleton'.mpr ⟨c, N.regular n.val n.property ?_⟩
    change N.d n.val * (c * N.d n.val) = N.d n.val * a
    rw [mul_comm _ a, ← hc]
    ring
  · intro y
    obtain ⟨⟨y, hy⟩, rfl⟩ := (G.J n.val).toCotangent_surjective y
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp (hJ.ge hy)
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    exact ((G.J n.val).toCotangent.map_smul a (equation n N)).symm

/-- Paper: Complete §II.3.1.3, p. 175. The class of `t` is a basis of `L`, so `L` is a line. -/
theorem exists_conormalBasis : ∃ b : Module.Basis Unit (Coeff n M) (conormalLine n M),
    b () = conormalClass n M N := by
  let e := LinearEquiv.ofBijective _ (cotangent_bijective n N)
  let b : Module.Basis Unit (A ⧸ G.J n.val) (G.J n.val).Cotangent :=
    (Module.Basis.singleton Unit _).map e
  refine ⟨b.baseChange (Coeff n M), ?_⟩
  have h : b () = (G.J n.val).toCotangent (equation n N) := by
    simp only [b, Module.Basis.map_apply, Module.Basis.singleton_apply, e,
      LinearEquiv.ofBijective_apply, LinearMap.toSpanSingleton_apply, one_smul]
  exact (Module.Basis.baseChange_apply _ b ()).trans (congrArg _ h)

/-- Paper: Complete §II.3.1.3, p. 175. The dual `t^∨` of the basis `t` of `L`. -/
@[expose] def conormalDual : Module.Dual (Coeff n M) (conormalLine n M) :=
  (exists_conormalBasis n M N).choose.coord ()

/-- Paper: Complete §II.3.1.3, p. 175. The dual basis takes the value one on `t`. -/
theorem conormalDual_class : conormalDual n M N (conormalClass n M N) = 1 := by
  have h := (exists_conormalBasis n M N).choose_spec
  rw [← h, conormalDual, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]

/-- Paper: Complete §II.3.1.3, p. 175. A linear form on `L` is determined by its value on `t`. -/
theorem dual_ext {u v : Module.Dual (Coeff n M) (conormalLine n M)}
    (h : u (conormalClass n M N) = v (conormalClass n M N)) : u = v := by
  refine (exists_conormalBasis n M N).choose.ext fun _ => ?_
  have hb := (exists_conormalBasis n M N).choose_spec
  exact (congrArg u hb).trans (h.trans (congrArg v hb).symm)

/-- Paper: Complete Equation (II.3.1.3.1), p. 175. The twist `L^{⊗(−i)}`, the `i`th tensor power
of the dual of `L`. -/
@[expose] def twist (i : ℕ) : ModuleCat.{0} (Coeff n M) :=
  PrimeComparison.linePower (conormalLine n M) (-(i : ℤ))

/-- Paper: Complete Equation (II.3.1.3.1), p. 175. The generator `(t^∨)^{⊗i}` of `L^{⊗(−i)}`. -/
@[expose] def twistGenerator : (i : ℕ) → twist n M i
  | 0 => (1 : Coeff n M)
  | i + 1 => PiTensorProduct.tprod (Coeff n M) fun _ : Fin (i + 1) => conormalDual n M N

/-- The generator of the zeroth twist. -/
theorem twistGenerator_zero : twistGenerator n M N 0 = (1 : Coeff n M) := by rfl

/-- The generator of a nontrivial twist. -/
theorem twistGenerator_succ (i : ℕ) : twistGenerator n M N (i + 1) =
    PiTensorProduct.tprod (Coeff n M) fun _ : Fin (i + 1) => conormalDual n M N := by rfl

/-- Paper: Complete Equation (II.3.1.3.1), p. 175. The functor `R ↦ Ω^i_{R_D/D} ⊗_D L^{⊗(−i)}`. -/
@[expose] def twistedForms (i : ℕ) : SmoothAlg G ⥤ ModuleCat.{0} (Coeff n M) :=
  forms n M ⋙ HomologicalComplex.eval _ _ i ⋙ MonoidalCategory.tensorRight (twist n M i)

/-- Paper: Complete Equation (II.3.1.3.1), p. 175. The value of the functor of twisted forms. -/
theorem twistedForms_obj (i : ℕ) (R : SmoothAlg G) : (twistedForms n M i).obj R =
    ModuleCat.of (Coeff n M) (((forms n M).obj R).X i ⊗[Coeff n M] twist n M i) := by rfl

/-- Paper: Complete §II.3.1.3, p. 175. The trivialization `ω ↦ ω ⊗ (t^∨)^{⊗i}` of the twist in the
basis `t`. -/
@[expose] def orient (i : ℕ) (R : SmoothAlg G) :
    ((forms n M).obj R).X i →ₗ[Coeff n M] (twistedForms n M i).obj R :=
  (TensorProduct.mk (Coeff n M) (((forms n M).obj R).X i) (twist n M i)).flip
    (twistGenerator n M N i)

/-- Paper: Complete §II.3.1.3, p. 175. The value of the trivialization. -/
theorem orient_apply (i : ℕ) (R : SmoothAlg G) (ω : ((forms n M).obj R).X i) :
    orient n M N i R ω = ω ⊗ₜ[Coeff n M] twistGenerator n M N i := by rfl

/-- Paper: Complete §II.3.1.3, p. 175. The trivialization of the twist is an isomorphism. -/
theorem orient_bijective (i : ℕ) (R : SmoothAlg G) :
    Function.Bijective (orient n M N i R) := by
  cases i with
  | zero =>
    exact uht_tensor_bijective (M := ((forms n M).obj R).X 0) (E := twist n M 0)
      (show Module.Basis Unit (Coeff n M) (twist n M 0) from
        Module.Basis.singleton Unit (Coeff n M)) (twistGenerator n M N 0)
      (by
        have h := Module.Basis.singleton_apply Unit (Coeff n M) default
        exact h)
  | succ i =>
    let b := (exists_conormalBasis n M N).choose
    let c : Module.Basis (Fin (i + 1) → Unit) (Coeff n M) (twist n M (i + 1)) :=
      Basis.piTensorProduct (fun _ : Fin (i + 1) => b.dualBasis)
    have hc : c default = twistGenerator n M N (i + 1) := by
      have h := Basis.piTensorProduct_apply (R := Coeff n M)
        (fun _ : Fin (i + 1) => b.dualBasis) default
      refine h.trans (congrArg (PiTensorProduct.tprod (Coeff n M)) (funext fun _ => ?_))
      exact congrFun b.coe_dualBasis ()
    exact uht_tensor_bijective (M := ((forms n M).obj R).X (i + 1)) c _ hc

end Conormal

end Masullo.PartII.Chapter3.UncompletedHodgeTate
