module

public import Masullo.PartIII.Chapter4.LubinTateSite
import Masullo.PartIII.Chapter4.LubinTateCrystals_Range_Imports

/-! Complete III.4.2.1.1 and III.4.2.2.1, pp. 310 and 314.
The two sets of divided generators give the same image. Test containment at
each prime of B, where the factorial and the local denominator differ by a unit. -/

public section
noncomputable section
namespace Masullo.ADIII.LTCrystals.Taylor

open NumberField IsDedekindDomain
open scoped TensorProduct

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
    {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 H)}
local notation "A" => 𝓞 F
local notation "B" => 𝓞 H
local notation "L[" v "]" => Localization.AtPrime (HeightOneSpectrum.asIdeal v)

private theorem local_scalar (hw : w.asIdeal.LiesOver v.asIdeal) (a : L[v]) :
    ∃ b : L[w], algebraMap L[w] H b = localRingToH (H := H) v a := by
  have h : v.asIdeal.primeCompl ≤ w.asIdeal.primeCompl.comap (algebraMap A B) := by
    intro s hs
    change algebraMap A B s ∉ w.asIdeal
    exact fun e ↦ hs ((Ideal.over_def w.asIdeal v.asIdeal).symm ▸
      (show s ∈ Ideal.under A w.asIdeal from e))
  let t : L[v] →+* L[w] := IsLocalization.map _ _ h
  have he : (algebraMap L[w] H).comp t = localRingToH (H := H) v := by
    apply IsLocalization.ringHom_ext v.asIdeal.primeCompl
    ext b
    simp only [RingHom.comp_apply, t, IsLocalization.map_eq, localRingToH_algebraMap,
      ← IsScalarTower.algebraMap_apply B L[w] H, ← IsScalarTower.algebraMap_apply A B H]
  exact ⟨t a, DFunLike.congr_fun he a⟩

include M in
private theorem uniformizer (hw : w.asIdeal.LiesOver v.asIdeal) (a : 𝓞 F)
    (ha : v.intValuation a = WithZero.exp (-1 : ℤ)) :
    Irreducible (algebraMap B L[w] (algebraMap A B a)) := by
  let := g.unramified w
  have hn : a ≠ 0 := by
    intro e
    rw [e, map_zero] at ha
    exact WithZero.exp_ne_zero ha.symm
  have he : (Ideal.span {a}).map (algebraMap A B) = Ideal.span {algebraMap A B a} := by
    rw [Ideal.map_span, Set.image_singleton]
  apply w.irreducible_algebraMap_localizationAtPrime
  rw [w.intValuation_eq_exp_neg_multiplicity ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective
    A B)).mpr hn), ← he, Ideal.IsDedekindDomain.multiplicity_map_eq_ramificationIdx_mul
      v.asIdeal w.asIdeal w.ne_bot, Ideal.ramificationIdx_eq_one, one_mul,
      ← v.intValuation_eq_exp_neg_multiplicity hn]
  exact ha

private theorem associates (hw : w.asIdeal.LiesOver v.asIdeal) (a : 𝓞 F)
    (ha : v.intValuation a = WithZero.exp (-1 : ℤ)) (n : ℕ) :
    ∃ u : L[w]ˣ, algebraMap L[w] H (u : L[w]) * algebraMap B H (scalarFactorial M n) =
      localRingToH (H := H) v (algebraMap A L[v] a) ^ qFactorialVal v.asIdeal.absNorm n := by
  obtain ⟨u, hu, _⟩ := exists_localFactorialUnit M hw _ (uniformizer M hw a ha) n
  have e := congrArg (algebraMap L[w] H) hu
  rw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply] at e
  exact ⟨u, by rw [localRingToH_algebraMap]; exact e⟩

variable {P : Type} [CommRing P] [Algebra (𝓞 H) P]
local notation "j[" P "]" => (Algebra.TensorProduct.includeRight : H →ₐ[B] P ⊗[B] H)

private theorem mul_unit_mem (U : Subring (P ⊗[B] H))
    (h : ∀ b : L[w], j[P] (algebraMap L[w] H b) ∈ U)
    (x : P) (a b : H) (u : L[w]ˣ) (he : algebraMap L[w] H (u : L[w]) * a = b) :
    x ⊗ₜ[B] b⁻¹ ∈ U ↔ x ⊗ₜ[B] a⁻¹ ∈ U := by
  have mul (z : L[w]) (s : H) (hs : x ⊗ₜ[B] s ∈ U) :
      x ⊗ₜ[B] (algebraMap L[w] H z * s) ∈ U := by
    simpa only [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul] using U.mul_mem (h z) hs
  subst b
  rw [mul_inv]
  constructor
  · intro hx
    have hv := mul u _ hx
    rwa [← mul_assoc, mul_inv_cancel₀ ((u.isUnit.map (algebraMap L[w] H)).ne_zero), one_mul] at hv
  · intro hx
    have hv := mul (↑u⁻¹) _ hx
    rwa [map_units_inv] at hv


variable {ι : Type} {R : Type} [CommRing R] [Algebra (𝓞 H) R] (u : ι → R)
local notation "P₀" => specialFibrePoly H ι
local notation "T" => P₀ ⊗[B] H
local notation "K" => RingHom.ker (presentationMap H u)
local notation "i₀" => (Algebra.TensorProduct.includeLeft : P₀ →ₐ[B] T)
local notation "f" => specialFibreToRat M K

private theorem local_test [Finite ι] (hR : Algebra.Smooth B R)
    (hu : Function.Surjective (presentationMap H u))
    (hw : w.asIdeal.LiesOver v.asIdeal) (U : Subring T)
    (hi : ∀ x, i₀ x ∈ U) (hj : ∀ x : L[w], j[P₀] (algebraMap L[w] H x) ∈ U) :
    Set.range (f) ⊆ (U : Set T) ↔ (ramifiedPDEnvelope M (specialFibreIdeal K) : Set T) ⊆ U := by
  let : Algebra L[v] T :=
    ((j[P₀]).toRingHom.comp (localRingToH (H := H) v)).toAlgebra
  let C : Subalgebra L[v] T :=
    { U.toSubsemiring with
      algebraMap_mem' := by
        intro x
        obtain ⟨y, hy⟩ := local_scalar (H := H) hw x
        exact (congrArg (fun z ↦ j[P₀] z ∈ U) hy).mp (hj y) }
  let D : Subalgebra P₀ T := { U.toSubsemiring with algebraMap_mem' := hi }
  obtain ⟨a, ha⟩ := v.intValuation_exists_uniformizer
  let π := algebraMap A L[v] a
  have hπ : Irreducible π := v.irreducible_algebraMap_localizationAtPrime ha
  change Set.range (f) ⊆ (C : Set T) ↔ ramifiedPDEnvelope M (specialFibreIdeal K) ≤ D
  rw [← Algebra.adjoin_le_iff, specialFibreEnvelope_local_generators M hR u hu v π hπ,
    Algebra.adjoin_le_iff, ramifiedPDEnvelope, Algebra.adjoin_le_iff, Set.union_subset_iff]
  have he (x : P₀) (n : ℕ) :
      (x ^ n) ⊗ₜ[B] (localRingToH (H := H) v π ^ qFactorialVal v.asIdeal.absNorm n)⁻¹ ∈ U ↔
      (x ^ n) ⊗ₜ[B] (algebraMap B H (scalarFactorial M n))⁻¹ ∈ U := by
    obtain ⟨z, hz⟩ := associates M hw a ha n
    exact mul_unit_mem U hj _ _ _ z hz
  constructor
  · rintro ⟨_, hl⟩ _ ⟨x, hx, n, hn, rfl⟩
    exact (he x n).mp (hl ⟨x, hx, n, hn, rfl⟩)
  · intro hl
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact hi x
    · rintro _ ⟨x, hx, n, hn, rfl⟩
      exact (he x n).mpr (hl ⟨x, hx, n, hn, rfl⟩)

-- Clear denominators at a maximal ideal containing the colon ideal.
private theorem global_test (C D : Subalgebra B T)
    (hi : ∀ x, i₀ x ∈ D)
    (h : ∀ (w : HeightOneSpectrum B) (U : Subring T),
      (∀ x, i₀ x ∈ U) → (∀ x : L[w], j[P₀] (algebraMap L[w] H x) ∈ U) →
        (D : Set T) ⊆ U → (C : Set T) ⊆ U) : C ≤ D := by
  intro x hx
  by_contra hn
  have hne : D.toSubmodule.colon {x} ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, Submodule.mem_colon_singleton, one_smul]
    exact hn
  obtain ⟨m, hm, hm'⟩ := Ideal.exists_le_maximal _ hne
  let w : HeightOneSpectrum B := ⟨m, hm.isPrime, NeZero.ne m⟩
  let : Algebra L[w] T := ((j[P₀]).toRingHom.comp (algebraMap L[w] H)).toAlgebra
  have : IsScalarTower B L[w] T := IsScalarTower.of_algebraMap_eq fun b ↦
    ((j[P₀]).commutes b).symm.trans
      (congrArg j[P₀] (IsScalarTower.algebraMap_apply B L[w] H b))
  let U := Algebra.adjoin L[w] (D : Set T)
  have hx' : x ∈ U := h w U.toSubring (fun a ↦ Algebra.subset_adjoin (hi a))
    (fun b ↦ U.algebraMap_mem b) Algebra.subset_adjoin hx
  obtain ⟨s, hs⟩ := multiple_mem_adjoin_of_mem_localization_adjoin m.primeCompl L[w]
    (D : Set T) x hx'
  have hle : Algebra.adjoin B (D : Set T) ≤ D := Algebra.adjoin_le fun _ hz ↦ hz
  exact Ideal.mem_primeCompl_iff.mp s.property (hm' (Submodule.mem_colon_singleton.mpr (hle hs)))

/-- Paper: Complete III.4.2.1.1, p. 310, and III.4.2.2.1, p. 314. On smooth
charts the rational image of the special fibre is generated by the divided powers. -/
theorem divided_range [Finite ι] (hR : Algebra.Smooth B R)
    (hu : Function.Surjective (presentationMap H u)) :
    Set.range (f) = (ramifiedPDEnvelope M (specialFibreIdeal K) : Set T) := by
  let C : Subalgebra B T :=
    { (f).range.toSubsemiring with
      algebraMap_mem' := fun b ↦ ⟨polyToSpecialFibreEnvelope M K (algebraMap B P₀ b),
        (RingHom.congr_fun (specialFibreToRat_comp M K) (algebraMap B P₀ b)).trans
          ((i₀).commutes b)⟩ }
  let D := (ramifiedPDEnvelope M (specialFibreIdeal K)).restrictScalars B
  have he (x) : i₀ x ∈ C := ⟨polyToSpecialFibreEnvelope M K x,
    RingHom.congr_fun (specialFibreToRat_comp M K) x⟩
  have hd (x) : i₀ x ∈ D := (ramifiedPDEnvelope M (specialFibreIdeal K)).algebraMap_mem x
  have ht (w : HeightOneSpectrum B) (U : Subring T) (hi : ∀ x, i₀ x ∈ U)
      (hj : ∀ x : L[w], j[P₀] (algebraMap L[w] H x) ∈ U) :
      (C : Set T) ⊆ U ↔ (D : Set T) ⊆ U :=
    local_test M u hR hu (v := w.under A) (w := w) ⟨rfl⟩ U hi hj
  exact Set.Subset.antisymm
    (global_test C D hd (fun w U hi hj ↦ (ht w U hi hj).mpr))
    (global_test D C he (fun w U hi hj ↦ (ht w U hi hj).mp))

end Masullo.ADIII.LTCrystals.Taylor
