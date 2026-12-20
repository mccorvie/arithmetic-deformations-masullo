module

public import Masullo.PartI.Chapter2.CrystallineSite.Witnesses
import Masullo.PartI.Chapter2.CrystallineSite.Example_Imports

/-!
# Two opens inducing the same open on the diagonal

Complete Example I.2.1.1.2, p. 55. At a primitive sixth root of unity all the denominators `t_{p^j}`
are units and `d_r = 0` for `r ≥ 6`, so the variables of `B^a_{U,V,r}` take arbitrary independent
values there (`Index.exists_point`). Hence `D(X_{b,v}) ≠ D(X_{b',v})` in `T_i` for `b ≠ b'`, although
both induce `D(v)` on the closed subscheme `U`.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory Limits Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Site.ChartLabels
  Masullo.ADII.Hab Masullo.ADII.ToricPresentation

local notation "S" => Polynomial ℤ

section Generic

variable {P K : Type} [CommRing P] [Algebra S P] [Field K] [CharZero K]

private theorem qsite_cyclotomic_ne_zero {ζ : K} (hζ : IsPrimitiveRoot ζ 6) (p : Nat.Primes) (j : ℕ) :
    Polynomial.aeval ζ (Polynomial.cyclotomic (p.val ^ (j + 1)) ℤ) ≠ 0 := by
  intro h0
  have hp := p.property
  have : NeZero ((p.val ^ (j + 1) : ℕ) : K) :=
    ⟨Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)⟩
  have h1 : Polynomial.IsRoot (Polynomial.cyclotomic (p.val ^ (j + 1)) K) ζ := by
    rw [Polynomial.IsRoot.def, ← Polynomial.map_cyclotomic_int, Polynomial.eval_map,
      ← algebraMap_int_eq, ← Polynomial.aeval_def, h0]
  have h2 : 6 = p.val ^ (j + 1) := hζ.unique (Polynomial.isRoot_cyclotomic_iff.mp h1)
  have h3 : 2 = p.val := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
    (Nat.prime_two.dvd_of_dvd_pow (h2 ▸ (by decide : 2 ∣ 6)))
  have h4 : 3 = p.val := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
    (Nat.prime_three.dvd_of_dvd_pow (h2 ▸ (by decide : 3 ∣ 6)))
  omega

private theorem qsite_denoms_isUnit (L : Ambient P) (p : Nat.Primes) {ζ : K}
    (hζ : IsPrimitiveRoot ζ 6) (c : P →+* K)
    (hc : ∀ s : S, c (algebraMap S P s) = Polynomial.aeval ζ s) (x : L.denoms p) :
    IsUnit (c x) := by
  have hle : L.denoms p ≤ (IsUnit.submonoid K).comap c.toMonoidHom := by
    rw [Ambient.denoms, sup_le_iff, Submonoid.closure_le]
    constructor
    · rintro _ ⟨z, hz, rfl⟩
      refine isUnit_iff_ne_zero.mpr ?_
      change c (z : P) ≠ 0
      rw [map_intCast]
      exact Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hz)
    · rintro _ ⟨j, rfl⟩
      refine isUnit_iff_ne_zero.mpr ?_
      change c ((L.lambda.adams p.val)^[j] (algebraMap S P (qInt p.val))) ≠ 0
      rw [L.adams_iterate_qInt, hc]
      exact qsite_cyclotomic_ne_zero hζ p j
  exact hle x.property

private theorem qsite_exists_lift (L : Ambient P) (J : Ideal P) {ζ : K}
    (hζ : IsPrimitiveRoot ζ 6) (c : P →+* K)
    (hc : ∀ s : S, c (algebraMap S P s) = Polynomial.aeval ζ s) :
    ∃ g : L.Bf J →+* K, ∀ x : P, g (algebraMap P (L.Bf J) x) = c x := by
  let : Algebra P K := c.toAlgebra
  let G (p : Nat.Primes) : L.Ef J p →ₐ[P] K := {
    (IsLocalization.lift (M := L.denoms p) (g := c) (qsite_denoms_isUnit L p hζ c hc)).comp
      (L.Ef J p).val.toRingHom with
    commutes' x := IsLocalization.lift_eq (M := L.denoms p) _ x }
  let k : L.Bf J ⟶ CommAlgCat.of P K :=
    Sigma.desc (f := fun p : Nat.Primes => CommAlgCat.of P (L.Ef J p)) fun p => CommAlgCat.ofHom (G p)
  exact ⟨k.hom.toRingHom, k.hom.commutes⟩

private theorem qsite_d_eq_zero {ζ : K} (hζ : IsPrimitiveRoot ζ 6) {r : ℕ} (hr : 6 ≤ r) :
    Polynomial.aeval ζ (d r) = 0 := by
  rw [d_eq_prod, map_prod]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 5 < r)) ?_
  rw [qInt_eq_sum, map_sum]
  simp only [map_pow, Polynomial.aeval_X]
  exact hζ.geom_sum_eq_zero (by norm_num)

end Generic

variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory}

/-- Paper: Complete Example I.2.1.1.2, p. 55. "Over `ℚ(ζ_6)` all the `t_{p^j}` are units […] Since `d_r`
vanishes, the two variables remain independent on the chart": for `r ≥ 6` and a primitive sixth root
of unity `ζ` in a field of characteristic zero there is a point of `B^a_{U,V,r}` with `q ↦ ζ` at
which the variables `X_{b,v}` take any prescribed values. -/
theorem Index.exists_point (X : Index R) (hr : 6 ≤ X.chart.r.val) {K : Type} [Field K] [CharZero K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ 6)
    (x : Fin ((X.a.len + 1) * X.chart.label.generators.val.card) → K) :
    ∃ g : X.ring →+* K, (∀ s : S, g (X.scalarS s) = Polynomial.aeval ζ s) ∧
      ∀ k, g (X.res (X.coeff (MvPolynomial.X k))) = x k := by
  let c : MvPolynomial (Fin ((X.a.len + 1) * X.chart.label.generators.val.card)) S →+* K :=
    MvPolynomial.eval₂Hom (Polynomial.aeval ζ).toRingHom x
  have hc (s : S) : c (algebraMap S _ s) = Polynomial.aeval ζ s := MvPolynomial.eval₂Hom_C _ _ s
  obtain ⟨g, hg⟩ := qsite_exists_lift X.presentation.toAmbient X.presentation.J hζ c hc
  have h0 : ∀ b ∈ X.presentation.fractional.G X.chart.r.val, g b = 0 := by
    obtain ⟨n, hn⟩ : ∃ n, X.chart.r.val = n + 1 := ⟨X.chart.r.val - 1, by omega⟩
    intro b hb
    rw [hn] at hb
    obtain ⟨y, -, rfl⟩ := Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.mp hb
    rw [smul_eq_mul, map_mul]
    refine mul_eq_zero_of_left ((hg _).trans ((hc _).trans ?_)) _
    exact qsite_d_eq_zero hζ (by omega)
  exact ⟨Ideal.Quotient.lift _ g h0, fun s => (hg _).trans (hc s),
    fun k => (hg _).trans (MvPolynomial.eval₂Hom_X' _ _ k)⟩

/-- Paper: Complete Example I.2.1.1.2, p. 55. The element of `B^a_{U,V,r}` given by the variable
`X_{b,v}`, for `0 ≤ b ≤ a` and `v ∈ V`. -/
@[expose] def Index.variable (X : Index R) (b : Fin (X.a.len + 1))
    (v : X.chart.label.generators.val) : X.ring :=
  X.res (X.coeff (MvPolynomial.X (finProdFinEquiv (b, X.chart.label.generators.val.equivFin v))))

/-- Characterizing lemma for `Index.variable`. -/
theorem Index.variable_def (X : Index R) (b : Fin (X.a.len + 1))
    (v : X.chart.label.generators.val) : X.variable b v = X.res (X.coeff (MvPolynomial.X
      (finProdFinEquiv (b, X.chart.label.generators.val.equivFin v)))) := by rfl

/-- Paper: Complete Example I.2.1.1.2, p. 55: "the two cofaces pull `X_0` back to `X_1` and to `X_0`
respectively. The codegeneracy sends the two variables to the same variable." For any map
`θ : [a] → [a']` in `Δ` and a fixed pair `(U, V)`, the variable `X_{b,v}` is sent to `X_{θ(b),v}`. -/
theorem Index.degMap_variable (c : Chart R) {a a' : SimplexCategory} (θ : a ⟶ a')
    (b : Fin (a.len + 1)) (v : c.label.generators.val) :
    (Index.ringMap (Index.degMap R c θ)).hom ((⟨c, a⟩ : Index R).variable b v) =
      (⟨c, a'⟩ : Index R).variable (θ.toOrderHom b) v := by
  obtain ⟨g, hg, h⟩ := Index.ringMap_spec (Index.degMap R c θ)
  refine (h _).trans (congrArg _ ((fractionalMap_coeff g _).trans (congrArg _ ?_)))
  rw [hg]
  refine (MvPolynomial.rename_X _ _).trans (congrArg MvPolynomial.X ?_)
  rw [Index.Hom.labels, Equiv.symm_apply_apply]
  refine congrArg (fun t => finProdFinEquiv (θ.toOrderHom b, t)) ?_
  refine congrArg c.label.generators.val.equivFin (Subtype.ext ?_)
  refine (congrArg (fun x : c.label.generators.val => (R.map (𝟙 c.label.chart)).hom.hom x.val)
    (c.label.generators.val.equivFin.symm_apply_apply v)).trans ?_
  rw [R.map_id]
  rfl

/-- Paper: Complete Example I.2.1.1.2, p. 55: "On the closed subscheme `U` the two principal opens […]
induce the same open `D(x)`." The open of `U` induced by `D(X_{b,v}) ⊆ T_i` is `D(v)` for every `b`. -/
theorem Index.comap_basicOpen_variable (X : Index R) (b : Fin (X.a.len + 1))
    (v : X.chart.label.generators.val) :
    PrimeSpectrum.comap X.augmentation ⁻¹' (PrimeSpectrum.basicOpen (X.variable b v)) =
      (PrimeSpectrum.basicOpen v.val : Set (PrimeSpectrum (R.obj X.chart.label.chart).obj)) := by
  ext x
  change X.augmentation (X.variable b v) ∉ x.asIdeal ↔ v.val ∉ x.asIdeal
  rw [Index.variable_def, Index.augmentation_variable]

/-- Paper: Complete Example I.2.1.1.2, p. 55: "On the chart defined modulo `G_r`, with `r ≥ 6`, they can
differ." For `b ≠ b'` the principal opens `D(X_{b,v})` and `D(X_{b',v})` of `T_i` are distinct,
for every index `i = (U, V, a, r)` with `r ≥ 6` and every `v ∈ V`. -/
theorem Index.basicOpen_variable_ne (X : Index R) (hr : 6 ≤ X.chart.r.val) {b b' : Fin (X.a.len + 1)}
    (hb : b ≠ b') (v : X.chart.label.generators.val) :
    PrimeSpectrum.basicOpen (X.variable b v) ≠ PrimeSpectrum.basicOpen (X.variable b' v) := by
  intro h
  have : NeZero ((6 : ℕ) : ℚ) := ⟨by norm_num⟩
  obtain ⟨ζ, hζ⟩ := (CyclotomicField.isCyclotomicExtension 6 ℚ).exists_isPrimitiveRoot rfl
    (by norm_num)
  obtain ⟨g, -, hg⟩ := X.exists_point hr hζ
    (fun k => if (finProdFinEquiv.symm k).1 = b then 0 else 1)
  let x : PrimeSpectrum X.ring := ⟨RingHom.ker g, RingHom.ker_isPrime g⟩
  have h1 : g (X.variable b v) = 0 := (hg _).trans (ite_eq_left (by rw [Equiv.symm_apply_apply]))
  have h2 : g (X.variable b' v) = 1 :=
    (hg _).trans (ite_eq_right (by rw [Equiv.symm_apply_apply]; exact hb.symm))
  have h3 : x ∈ PrimeSpectrum.basicOpen (X.variable b' v) := fun h' =>
    one_ne_zero (h2.symm.trans h')
  rw [← h] at h3
  exact h3 h1

end Masullo.Complete.Crystals

namespace Masullo.Complete.CrystallineSite

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Hab Masullo.Foundations Masullo.Complete.Crystals

open scoped Simplicial

/-- The scheme `Spec(ℤ[x])` is smooth over `ℤ`. -/
theorem smooth_line : Descent.smoothSchemes (Spec (CommRingCat.of (Polynomial ℤ))) := by
  show Smooth (specZIsTerminal.from _)
  rw [show specZIsTerminal.from (Spec (CommRingCat.of (Polynomial ℤ))) =
    Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ))) from specZIsTerminal.hom_ext _ _,
    HasRingHomProperty.Spec_iff (P := @Smooth)]
  have : Algebra.Smooth ℤ (Polynomial ℤ) := ⟨inferInstance, inferInstance⟩
  exact RingHom.smooth_algebraMap.mpr this

/-- Paper: Complete Example I.2.1.1.2, p. 55. The scheme `Spec(ℤ[x])`. -/
@[expose] def line : Descent.smoothSchemes.FullSubcategory :=
  ⟨Spec (CommRingCat.of (Polynomial ℤ)), smooth_line⟩

private theorem qsite_exists_label_line : ∃ (ℓ : Label (etaleRings line))
    (e : ((etaleRings line).obj ℓ.chart).obj ≃+* Polynomial ℤ) (v : ℓ.generators.val),
    ℓ.generators.val = {v.val} ∧ e v.val = Polynomial.X := by
  let E := equivSmallModel.{0} (line.obj.AffineEtaleᵒᵖ)
  let W : line.obj.AffineEtale := ChartSite.AffineEtale.whole (CommRingCat.of (Polynomial ℤ))
  let c := E.functor.obj (op W)
  let f : (Descent.chartRings line).obj (op W) ≅ (etaleRings line).obj c :=
    (Descent.chartRings line).mapIso (E.unitIso.app (op W))
  let e : Polynomial ℤ ≃+* ((etaleRings line).obj c).obj :=
    ((ObjectProperty.ι _).mapIso f).commRingCatIsoToRingEquiv
  have hV : ({e Polynomial.X} : Finset ((etaleRings line).obj c).obj) ∈
      generatingSets ((etaleRings line).obj c).obj := by
    change Algebra.adjoin ℤ (({e Polynomial.X} : Finset ((etaleRings line).obj c).obj) :
      Set ((etaleRings line).obj c).obj) = ⊤
    rw [Finset.coe_singleton, show ({e Polynomial.X} : Set ((etaleRings line).obj c).obj) =
      e.toIntAlgEquiv.toAlgHom '' {Polynomial.X} from Set.image_singleton.symm, ← AlgHom.map_adjoin,
      Polynomial.adjoin_X, Algebra.map_top, AlgHom.range_eq_top]
    exact e.surjective
  exact ⟨⟨c, ⟨_, hV⟩⟩, e.symm, ⟨_, Finset.mem_singleton_self _⟩, rfl, e.symm_apply_apply _⟩

/-- Paper: Complete Example I.2.1.1.2, p. 55 ("Two opens inducing the same open on the diagonal"). For
`U = Spec(ℤ[x])`, `V = {x}`, `a = 1` and every `r ≥ 6`, the principal opens `D(X_0)` and `D(X_1)` of
the chart `T^1_{U,V,r}` are distinct, and both induce `D(x)` on the closed subscheme `U`.

Deviation: `A_U` is the ring of a small model of the affine étale site of `X = Spec(ℤ[x])`, so the
statement carries the isomorphism `e : A_U ≅ ℤ[x]`. -/
theorem two_opens (r : ℕ+) (hr : 6 ≤ r.val) :
    ∃ (i : Index (etaleRings line)) (e : (affineChart i).left.unop ≃+* Polynomial ℤ)
      (v : i.chart.label.generators.val) (b₀ b₁ : Fin (i.a.len + 1)),
      i.chart.label.generators.val = {v.val} ∧ e v.val = Polynomial.X ∧ i.chart.r = r ∧
      i.a = ⦋1⦌ ∧ b₀.val = 0 ∧ b₁.val = 1 ∧
      PrimeSpectrum.basicOpen (i.variable b₀ v) ≠ PrimeSpectrum.basicOpen (i.variable b₁ v) ∧
      PrimeSpectrum.comap i.augmentation ⁻¹' (PrimeSpectrum.basicOpen (i.variable b₀ v)) =
        (PrimeSpectrum.basicOpen v.val : Set (PrimeSpectrum _)) ∧
      PrimeSpectrum.comap i.augmentation ⁻¹' (PrimeSpectrum.basicOpen (i.variable b₁ v)) =
        (PrimeSpectrum.basicOpen v.val : Set (PrimeSpectrum _)) := by
  obtain ⟨ℓ, e, v, hV, he⟩ := qsite_exists_label_line
  let i : Index (etaleRings line) := ⟨⟨ℓ, r⟩, ⦋1⦌⟩
  let b₀ : Fin (i.a.len + 1) := (0 : Fin 2)
  let b₁ : Fin (i.a.len + 1) := (1 : Fin 2)
  exact ⟨i, e, v, b₀, b₁, hV, he, rfl, rfl, rfl, rfl,
    i.basicOpen_variable_ne hr (show (0 : Fin 2) ≠ 1 by decide) v,
    i.comap_basicOpen_variable b₀ v, i.comap_basicOpen_variable b₁ v⟩

end Masullo.Complete.CrystallineSite
