module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineComparison
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBase
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.Envelopes
import Masullo.PartII.Chapter3.Comparisons.Interpolation.CrystallinePullback
import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineBridge
import TauCeti.RingTheory.Prismatic.Crystalline

/-! Complete II.3.8.2.1, pp. 208–210. Specializations of the affine comparison along a divided
power base: the canonical base S = B/IB, for the Čech–Alexander model and for the site-defined
Kₚ of a smooth affine, and the Frobenius of B when J = (p). -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison

open AlgebraicGeometry CategoryTheory TauCeti Interpolation
open CochainComplex.DerivedExtensionScalars
open scoped TensorProduct Simplicial
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u
variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
    {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {N : Normalization G} {V : Chart G R}

local instance fact_prime_baseChangeAffine : Fact p.val.Prime := ⟨p.property⟩

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (toCompletedBase G p) (G.J p)
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "pIdeal" T => Ideal.span {(p.val : T)}
local notation "pComp" T => completionFunctor (pIdeal T) (Submodule.fg_span_singleton _)

/-- On a p-torsion-free ring a δ-structure is determined by its Frobenius. -/
private theorem delta_ext {T : Type u} [CommRing T] (hr : IsRegular (p.val : T))
    (δ δ' : DeltaRing p.val T)
    (h : ∀ x, @DeltaRing.frobenius p.val T _ _ δ x = @DeltaRing.frobenius p.val T _ _ δ' x) :
    δ = δ' := by
  apply DeltaRing.ext
  funext x
  apply hr.left
  have hx := h x
  rw [@DeltaRing.frobenius_apply p.val T _ _ δ, @DeltaRing.frobenius_apply p.val T _ _ δ'] at hx
  exact add_left_cancel hx

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. For affine U the ordinary derived
specialization of the Čech–Alexander model of Kₚ(U) to S = B/IB, the relative
prismatic complex of U_k⁽¹⁾, the derived p-completed φ_S-extension of the
relative prismatic complex of U_k in (II.3.8.2.4), and the crystalline
sections of U_k over (S,pS) with its canonical divided powers are isomorphic. -/
theorem affine_canonical_comparison (F : MarkedDiagram N V p) (hF : F.IsCechAlexander) :
    let q := Ideal.Quotient.mk IB
    let k := S ⧸ pIdeal S
    let κ : A₀ →+* k := (Ideal.Quotient.mk (pIdeal S)).comp
      (Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map)
    let ordinary : CommAlgCat.{u} k := letI := κ.toAlgebra
      CommAlgCat.of k (k ⊗[A₀] R)
    let fibre := Limits.pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A₀ R)))
      (Spec.map (CommRingCat.ofHom κ))
    ∃ a : Algebra (DividedPowers.IntegersAtPrime p.val) S, letI := a
    ∃ γ : DividedPowers (pIdeal S),
      (∀ (n : ℕ) (x : S), (n.factorial : S) * γ.dpow n (p.val * x) = (p.val * x) ^ n) ∧
    ∃ Fk : k →+* k, (∀ x, Fk x = x ^ p.val) ∧
    let twisted : CommAlgCat.{u} k := letI := (Fk.comp κ).toAlgebra
      CommAlgCat.of k (k ⊗[A₀] R)
    ∃ δ : DeltaRing p.val S, letI := δ
    let φ := DeltaRing.frobenius p.val S
    (∀ b, φ (q b) = q (completedFrobenius p N b)) ∧
      ∃ (E : RelativeCech p ordinary) (E' : RelativeCech p twisted),
        Nonempty ((scalarExtension q).obj (affineComplex F.algebras) ≅ affineComplex E'.rings) ∧
        Nonempty ((pComp S).obj ((scalarExtension φ).obj (affineComplex E.rings)) ≅
          affineComplex E'.rings) ∧
        Nonempty ((ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory.obj
          (affineComplex E'.rings) ≅
            crystallineSections p γ fibre (Ideal.mem_span_singleton_self _)) := by
  intro q k κ ordinary fibre
  let a := crystallineBaseAlgebra p N
  let γ := crystallineBasePowers p N
  refine ⟨a, γ, crystallineBasePowers_factorial p N, ?_⟩
  obtain ⟨_, Z, _, hZ⟩ := resolutions_exist N V p
  obtain ⟨α, hα⟩ := (evaluation_existsUnique F Z hF).exists
  have h : IsIso (DerivedCategory.Q.map (HomologicalComplex.extendMap ((affineCochains B).map α)
      ComplexShape.embeddingUpNat)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (evaluation_isIso F Z hF hZ α hα)
  let e : affineComplex F.algebras ≅ affineComplex Z.algebras := @asIso _ _ _ _ _ h
  obtain ⟨Fk, hFk, δ, hδ, E, E', ⟨i⟩, ⟨j⟩⟩ := crystalline_frobenius_pullback_affine N p V Z hZ
  refine ⟨Fk, hFk, δ, hδ, E, E', ⟨(scalarExtension q).mapIso e ≪≫ j.symm⟩, ⟨i⟩, ?_⟩
  obtain ⟨δ', P, hb, hP, hJ, hq, _⟩ := crystallineBase_prism p N γ
  have hd : δ' = δ := delta_ext p
    (isLeftRegular_iff_isRegular.mp (crystallineBase_regular p N)) δ' δ fun x => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (hq b).symm.trans (hδ b).symm
  subst hd
  have hI : G.I ≤ (pIdeal S).comap (q.comp (toCompletedBase G p)) := fun x hx => by
    have hz : q (toCompletedBase G p x) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)
    exact Ideal.mem_comap.mpr ((congrArg (· ∈ pIdeal S) hz).mpr (Ideal.zero_mem _))
  let ψ := (dividedPowerResidue_existsUnique p (pIdeal S) γ
    (Ideal.mem_span_singleton_self _)).exists.choose
  have hψ : ψ = Fk := RingHom.ext fun x =>
    (crystallineBase_residue_apply p γ x).trans (hFk x).symm
  have hκ : Ideal.quotientMap (pIdeal S) (q.comp (toCompletedBase G p)) hI = κ :=
    Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl)
  obtain ⟨_, h₁⟩ := affine_prismatic_specialization (R := R) p F hF P hb hP q hJ hq
    (pIdeal S) γ (Ideal.mem_span_singleton_self _) hI
  obtain ⟨E₁, ⟨u⟩, ⟨v⟩⟩ := affine_dividedPower_specialization_outright (R := R) p F hF P hb hP q
    hJ hq (pIdeal S) γ (Ideal.mem_span_singleton_self _) hI (crystallineBasePowers_factorial p N)
  let K := (pComp S).obj ((scalarExtension q).obj (affineComplex F.algebras))
  have h₂ (g : A₀ →+* k) (hg : ψ.comp (Ideal.quotientMap (pIdeal S)
      (q.comp (toCompletedBase G p)) hI) = g) (E : RelativeCech p
        (letI := g.toAlgebra; CommAlgCat.of k (k ⊗[A₀] R))) :
      Nonempty (K ≅ affineComplex E.rings) := by
    subst hg
    exact h₁ E
  have h₃ (g : A₀ →+* k) (hg : Ideal.quotientMap (pIdeal S)
      (q.comp (toCompletedBase G p)) hI = g) :
      Nonempty ((ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory.obj K ≅
        crystallineSections p γ (Limits.pullback.snd
          (Spec.map (CommRingCat.ofHom (algebraMap A₀ R))) (Spec.map (CommRingCat.ofHom g)))
            (Ideal.mem_span_singleton_self _)) := by
    subst hg
    exact ⟨(ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory.mapIso u ≪≫ v⟩
  obtain ⟨w⟩ := h₂ (Fk.comp κ) (by rw [hψ, hκ]) E'
  obtain ⟨z⟩ := h₃ κ hκ
  exact ⟨(ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory.mapIso w.symm ≪≫ z⟩

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. For U = Spec R smooth over A₀, the
specialization to S = B/IB of the actual Kₚ(U), defined by derived sections on its site,
agrees with the relative prismatic complex E' of U_k⁽¹⁾ and with the derived p-completed
φ_S-extension (II.3.8.2.4) of the relative prismatic complex E of U_k. Through E' both
compute the crystalline sections of U_k. The relative prismatic complexes are the
Čech–Alexander models, and the isomorphisms are in the universe of the crystalline site. -/
theorem affine_site_specialization (N : Normalization G) (V : Chart G R) :
    let q := Ideal.Quotient.mk IB
    let k := S ⧸ pIdeal S
    let κ : A₀ →+* k := (Ideal.Quotient.mk (pIdeal S)).comp
      (Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map)
    let ordinary : CommAlgCat.{u} k := letI := κ.toAlgebra
      CommAlgCat.of k (k ⊗[A₀] R)
    let g := Spec.map (CommRingCat.ofHom (algebraMap A₀ R))
    letI : Smooth g := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
      (RingHom.smooth_algebraMap.mpr V.smooth)
    let fibre := Limits.pullback.snd g (Spec.map (CommRingCat.ofHom κ))
    let K := (pComp B).obj ((scalarExtension (toCompletedBase G p)).obj (PrismaticOpen.RGamma g N))
    let L := (ModuleCat.uliftFunctor.{u+1,u} S).mapDerivedCategory
    ∃ a : Algebra (DividedPowers.IntegersAtPrime p.val) S, letI := a
    ∃ γ : DividedPowers (pIdeal S),
      (∀ (n : ℕ) (x : S), (n.factorial : S) * γ.dpow n (p.val * x) = (p.val * x) ^ n) ∧
    ∃ Fk : k →+* k, (∀ x, Fk x = x ^ p.val) ∧
    let twisted : CommAlgCat.{u} k := letI := (Fk.comp κ).toAlgebra
      CommAlgCat.of k (k ⊗[A₀] R)
    ∃ δ : DeltaRing p.val S, letI := δ
    let φ := DeltaRing.frobenius p.val S
    (∀ b, φ (q b) = q (completedFrobenius p N b)) ∧
      ∃ (E : RelativeCech p ordinary) (E' : RelativeCech p twisted),
        Nonempty (L.obj ((scalarExtension q).obj K) ≅ L.obj (affineComplex E'.rings)) ∧
        Nonempty (L.obj ((scalarExtension q).obj K) ≅
          L.obj ((pComp S).obj ((scalarExtension φ).obj (affineComplex E.rings)))) ∧
        Nonempty (L.obj (affineComplex E'.rings) ≅
          crystallineSections p γ fibre (Ideal.mem_span_singleton_self _)) := by
  intro q k κ ordinary g fibre K L
  let : Smooth g := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr V.smooth)
  obtain ⟨F, _, hF, _⟩ := resolutions_exist N V p
  obtain ⟨a, γ, hγ, Fk, hFk, δ, hδ, E, E', -, ⟨i⟩, ⟨j⟩⟩ := affine_canonical_comparison p F hF
  obtain ⟨a', γ', -, ⟨e⟩⟩ := crystalline_comparison p g N
  obtain rfl : a' = a :=
    (crystallineBaseAlgebra_unique p N a').trans (crystallineBaseAlgebra_unique p N a).symm
  obtain rfl : γ' = γ :=
    (crystallineBasePowers_unique p N γ').trans (crystallineBasePowers_unique p N γ).symm
  exact ⟨a', γ', hγ, Fk, hFk, δ, hδ, E, E', ⟨e ≪≫ j.symm⟩, ⟨e ≪≫ j.symm ≪≫ L.mapIso i.symm⟩, ⟨j⟩⟩

/-- An algebra over the integers localized at p, when p is in the Jacobson radical. -/
private theorem localIntegers {T : Type u} [CommRing T] [IsAdicComplete (pIdeal T) T] :
    Nonempty (Algebra (DividedPowers.IntegersAtPrime p.val) T) := by
  have : (Ideal.span {(p.val : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (Int.ofNat_ne_zero.mpr p.property.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp p.property)
  refine ⟨(IsLocalization.lift (M := (Ideal.span {(p.val : ℤ)}).primeCompl)
    («S» := DividedPowers.IntegersAtPrime p.val) (g := Int.castRingHom T) ?_).toAlgebra⟩
  intro z
  have hz : IsUnit (z.val.natAbs : T) := TauCeti.Ring.isUnit_natCast_of_coprime_of_mem_jacobson
    (IsAdicComplete.le_jacobson (pIdeal T) (Ideal.mem_span_singleton_self _))
    (p.property.coprime_iff_not_dvd.mpr fun hd =>
      z.property (Ideal.mem_span_singleton.mpr (Int.natCast_dvd.mpr hd)))
  change IsUnit (z.val : T)
  rcases Int.natAbs_eq z.val with h | h
  · rwa [h, Int.cast_natCast]
  · rw [h, Int.cast_neg, Int.cast_natCast]
    exact hz.neg

private theorem frobenius_coefficients (N : Normalization G) (a : A) :
    completedFrobenius p N (toCompletedBase G p a) = toCompletedBase G p (G.phi p a) := by
  let e := completedBaseEquiv G p
  let := G.completedDeltaRing p (N.bounded p)
  apply e.injective
  change e (e.symm (DeltaRing.frobenius p.val _ (e (algebraMap A _ a)))) =
    e (algebraMap A _ (G.phi p a))
  rw [e.apply_symm_apply, e.commutes, e.commutes, DeltaRing.frobenius_apply,
    G.completedDeltaRing_apply p (N.bounded p) a]
  simp only [GlobalPrism.phi, G.special.coe_adamsRingHom,
    adams_eq_pow_add_delta G.lambda G.special p a, map_add, map_pow, map_mul, map_natCast]

private theorem frobenius_delta (N : Normalization G) (x : B) :
    letI := (completedBase_delta N p).choose
    completedFrobenius p N x = DeltaRing.frobenius p.val B x := by
  let := (completedBase_delta N p).choose
  let e := completedBaseEquiv G p
  let := G.completedDeltaRing p (N.bounded p)
  have hx : DeltaRing.delta p.val x = e.symm (DeltaRing.delta p.val (e x)) :=
    (completedBase_delta N p).choose_spec x
  change e.symm (DeltaRing.frobenius p.val _ (e x)) = _
  rw [DeltaRing.frobenius_apply, DeltaRing.frobenius_apply, map_add, map_pow, map_mul,
    map_natCast, e.symm_apply_apply, hx]

/-- Paper: Complete §II.3.8.2, p. 208, last display before Example II.3.8.2.2. When
J = (p), the derived p-completed φ_B-extension of the affine model of Kₚ(U) computes
the crystalline sections over (B,pB) of the Adams pullback U_p⁽¹⁾, the base change of
U along σ_p : A₀ → B/p. -/
theorem affine_frobenius_specialization (F : MarkedDiagram N V p) (hF : F.IsCechAlexander)
    (hJ : J = pIdeal B) :
    ∃ a : Algebra (DividedPowers.IntegersAtPrime p.val) B, letI := a
    ∃ γ : DividedPowers (pIdeal B),
      (∀ (n : ℕ) (x : B), (n.factorial : B) * γ.dpow n (p.val * x) = (p.val * x) ^ n) ∧
    ∃ σ : A₀ →+* B ⧸ pIdeal B,
      (∀ x : A, σ (Ideal.Quotient.mk G.I x) =
        Ideal.Quotient.mk _ (toCompletedBase G p (G.phi p x))) ∧
      Nonempty ((ModuleCat.uliftFunctor.{u+1,u} B).mapDerivedCategory.obj
          ((pComp B).obj ((scalarExtension (completedFrobenius p N)).obj
            (affineComplex F.algebras))) ≅
        crystallineSections p γ (Limits.pullback.snd
          (Spec.map (CommRingCat.ofHom (algebraMap A₀ R))) (Spec.map (CommRingCat.ofHom σ)))
            (Ideal.mem_span_singleton_self _)) := by
  let := (completedBase_delta N p).choose
  have hφ := frobenius_delta p N
  obtain ⟨P, hP, hb⟩ := Prismatic.completedPrism_exists p N
  have hc := P.isCrystalline_iff.mpr (hP.trans hJ)
  have := hc.isAdicComplete
  obtain ⟨a⟩ := localIntegers p (T := B)
  obtain ⟨c, γ, hq, -, hγ⟩ := DividedPowers.exists_dividedPowers_span_natCast (A := B) p.val
  have hf (n : ℕ) (x : B) : (n.factorial : B) * γ.dpow n (p.val * x) = (p.val * x) ^ n :=
    γ.factorial_mul_dpow_eq_pow (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
  have hI : G.I ≤ (pIdeal B).comap ((completedFrobenius p N).comp (toCompletedBase G p)) :=
    fun x hx => by
      have hz : completedResidue G p (Ideal.Quotient.mk G.I x) = 0 :=
        (congrArg _ (Ideal.Quotient.eq_zero_iff_mem.mpr hx)).trans (map_zero _)
      rw [completedResidue_mk, Ideal.Quotient.eq_zero_iff_mem] at hz
      have hx' : completedFrobenius p N (toCompletedBase G p x) ∈ J :=
        (congrArg (· ∈ J) (frobenius_coefficients p N x)).mpr hz
      rw [hJ] at hx'
      exact hx'
  have hJφ : Ideal.map (completedFrobenius p N) J = P.ideal := by
    rw [hP, hJ, Ideal.map_span, Set.image_singleton, map_natCast]
  obtain ⟨E, ⟨i⟩, ⟨j⟩⟩ := affine_dividedPower_specialization_outright (R := R) p F hF P hb
    (hP.trans hJ) (completedFrobenius p N) hJφ (fun x => hφ _) (pIdeal B) γ
    (Ideal.mem_span_singleton_self _) hI hf
  refine ⟨a, γ, hf, _, fun x => ?_,
    ⟨(ModuleCat.uliftFunctor.{u+1,u} B).mapDerivedCategory.mapIso i ≪≫ j⟩⟩
  exact congrArg (Ideal.Quotient.mk (pIdeal B)) (frobenius_coefficients p N x)

end Masullo.ADIV.PrimeComparison
