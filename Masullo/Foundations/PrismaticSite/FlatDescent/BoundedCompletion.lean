module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Flat.Basic
public import StacksFrontier.Algebra.Homology.DerivedCategory.Products
public import StacksFrontier.Homology.DerivedComplete
public import StacksFrontier.Homology.Tor.DerivedExtensionScalars
import Masullo.Foundations.PrismaticSite.FlatDescent.BoundedCompletion_Imports

/-!
# Discreteness of derived p-complete flat complexes over rings with bounded p-power torsion

Bhatt–Scholze, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, Lemma 3.7(2), pp. 30–31
(citing Bhatt–Morrow–Scholze, *Topological Hochschild homology and integral p-adic Hodge theory*,
Lemma 4.7).

Over a ring `A` whose `p`-power torsion is bounded, any derived `p`-complete complex `M ∈ D(A)`
whose derived reduction `M ⊗ᴸ_A (A / p)` is a discrete flat `A / p`-module is itself discrete
(`M ≅ H⁰(M)[0]`), with `H⁰(M)` classically `p`-adically complete and of bounded `p`-power torsion,
and with `M ⊗ᴸ_A (A / pⁿ) ≅ (H⁰(M) ⊗_A (A / pⁿ))[0]` flat over `A / pⁿ` for all `n ≥ 1`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits
open CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard

universe u

/-!
## Proof

The reduction modulo every positive power has Tor amplitude `[0,0]`. Thus the inclusion
`(pⁿ) → A` induces a surjection on `Hⁱ(M ⊗ᴸ -)` for `i ≠ 0` and an injection for `i = 0`.
If `pᴺ` kills the power torsion of `A`, the inclusion of `(p^(N+1))` factors through
multiplication by `p`. Hence the nonzero-degree cohomology modules are `p`-divisible and
vanish by derived Nakayama. The same factorization for higher powers transfers the bound
to `H⁰(M)`, where the Milnor recurrence then gives separatedness.
-/

open CochainComplex.DerivedTensor StacksDraft.TorAmplitude

section FiniteReductions

variable {A B : Type u} [CommRing A] [CommRing B]

private theorem single_of_vanishing (M : DerivedCategory (ModuleCat.{u} A))
    (h : ∀ i : ℤ, i ≠ 0 → IsZero ((DerivedCategory.homologyFunctor _ i).obj M)) :
    Nonempty (M ≅ (DerivedCategory.singleFunctor _ 0).obj
      ((DerivedCategory.homologyFunctor _ 0).obj M)) := by
  have : M.IsGE 0 := (DerivedCategory.isGE_iff M 0).2 fun i hi => h i hi.ne
  have : M.IsLE 0 := (DerivedCategory.isLE_iff M 0).2 fun i hi => h i hi.ne'
  obtain ⟨Y, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE M 0
  let q := (DerivedCategory.homologyFunctor _ 0).mapIso e ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app Y
  exact ⟨e ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso q.symm⟩

private theorem amplitude_of_iso {M L : DerivedCategory (ModuleCat.{u} A)}
    (e : M ≅ L) (h : HasTorAmplitudeCanonical A M 0 0) :
    HasTorAmplitudeCanonical A L 0 0 :=
  (hasTorAmplitudeIn_canonical_iff A L 0 0).mp
    (hasTorAmplitudeIn_of_iso _ e ((hasTorAmplitudeIn_canonical_iff A M 0 0).mpr h))

private theorem amplitude_of_discrete_flat (M : DerivedCategory (ModuleCat.{u} A))
    (h : ∀ i : ℤ, i ≠ 0 → IsZero ((DerivedCategory.homologyFunctor _ i).obj M))
    (hf : Module.Flat A ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).obj M)) :
    HasTorAmplitudeCanonical A M 0 0 := by
  obtain ⟨e⟩ := single_of_vanishing M h
  exact amplitude_of_iso e.symm
    ((hasTorDimensionLECanonical_iff_hasFlatRepresentative A _ 0).2.mpr hf)

private theorem vanishing_of_amplitude (M : DerivedCategory (ModuleCat.{u} A))
    (h : HasTorAmplitudeCanonical A M 0 0) (i : ℤ) (hi : i ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor _ i).obj M) := by
  have hz := (hasTorAmplitudeIn_canonical_iff A M 0 0).mpr h
    (ModuleCat.of A A) i (lt_or_gt_of_ne hi)
  exact hz.of_iso ((DerivedCategory.homologyFunctor _ i).mapIso
    (derivedTensorProductRightUnitorIso M).symm)

private theorem amplitude_of_nilpotent_reduction (f : A →+* B) (hf : Function.Surjective f)
    (hnil : IsNilpotent (RingHom.ker f)) (M : DerivedCategory (ModuleCat.{u} A))
    (h : HasTorAmplitudeCanonical B ((totalDerivedExtensionScalars.{u, u, u} f).functor.obj M) 0 0) :
    HasTorAmplitudeCanonical A M 0 0 := by
  let L := totalDerivedExtensionScalars.{u, u, u} f
  have e := @hasTorAmplitudeIn_derivedExtensionScalars_iff_sameUniverse A B _ _ f hf hnil
    L.functor L.comparison L.isLeftDerived
    (canonicalDerivedTensorProduct A) (canonicalDerivedTensorProduct B) M 0 0
  exact (hasTorAmplitudeIn_canonical_iff A M 0 0).mp
    (e.mp ((hasTorAmplitudeIn_canonical_iff B _ 0 0).mpr h))

/-- The kernel of `A/Iⁿ → A/I` is nilpotent, so Stacks 0H75 detects Tor amplitude
of the reduction modulo `Iⁿ` on its further reduction modulo `I`. -/
private theorem amplitude_pow (I : Ideal A) (M : DerivedCategory (ModuleCat.{u} A))
    (h : HasTorAmplitudeCanonical (A ⧸ I)
      ((totalDerivedExtensionScalars.{u, u, u} (Ideal.Quotient.mk I)).functor.obj M) 0 0)
    (n : ℕ) (hn : 1 ≤ n) :
    HasTorAmplitudeCanonical (A ⧸ I ^ n)
      ((totalDerivedExtensionScalars.{u, u, u} (Ideal.Quotient.mk (I ^ n))).functor.obj M) 0 0 := by
  have hle : I ^ n ≤ I := Ideal.pow_le_self (by omega)
  have hnil : IsNilpotent (RingHom.ker (Ideal.Quotient.factor hle)) := by
    refine ⟨n, ?_⟩
    rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow, Ideal.map_quotient_self]
    rfl
  apply amplitude_of_nilpotent_reduction _ (Ideal.Quotient.factor_surjective hle) hnil
  let e := (totalDerivedExtensionScalarsComp.{u, u}
    (Ideal.Quotient.mk (I ^ n)) (Ideal.Quotient.factor hle)).app M
  apply amplitude_of_iso e.symm
  rw [Ideal.Quotient.factor_comp_mk]
  exact h

/-- The projection formula gives vanishing over `A` for the quotient module. -/
private theorem tensor_quotient_vanish (I : Ideal A) (M : DerivedCategory (ModuleCat.{u} A))
    (h : HasTorAmplitudeCanonical (A ⧸ I)
      ((totalDerivedExtensionScalars.{u, u, u} (Ideal.Quotient.mk I)).functor.obj M) 0 0)
    (i : ℤ) (hi : i ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor _ i).obj
      (((canonicalDerivedTensorProductFunctor A).obj M).obj
        ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of A (A ⧸ I))))) := by
  let f := Ideal.Quotient.mk I
  let L := totalDerivedExtensionScalars.{u, u, u} f
  let B := A ⧸ I
  exact @isZero_homology_derivedTensor_restrictScalars_of_derivedExtensionScalars
    A B _ _ f L.functor L.comparison L.isLeftDerived
    (canonicalDerivedTensorProduct A) (canonicalDerivedTensorProduct B) M (ModuleCat.of B B) i
    ((hasTorAmplitudeIn_canonical_iff B (L.functor.obj M) 0 0).mpr h
      (ModuleCat.of B B) i (lt_or_gt_of_ne hi))

end FiniteReductions

section Adjunction

/-- A left adjoint on the larger categories agrees with the original one wherever its
value belongs to the fully faithful subcategory and the right adjoints agree there. -/
private theorem leftAdjoint_on_subcategory
    {C D E H : Type*} [Category* C] [Category* D] [Category* E] [Category* H]
    (i : C ⥤ E) (j : D ⥤ H) [i.Full] [i.Faithful] [j.Full] [j.Faithful]
    {F : C ⥤ D} {G : D ⥤ C} {L : E ⥤ H} {R : H ⥤ E}
    (a : F ⊣ G) (b : L ⊣ R) (q : j ⋙ R ≅ G ⋙ i)
    {X : C} {Y : D} (e : L.obj (i.obj X) ≅ j.obj Y) :
    Nonempty (Y ≅ F.obj X) := by
  let t (Z : D) : (F.obj X ⟶ Z) ≃ (j.obj Y ⟶ j.obj Z) :=
    (a.homEquiv X Z).trans <|
      (Functor.FullyFaithful.ofFullyFaithful i).homEquiv.trans <|
      ((Iso.refl _).homCongr (q.symm.app Z)).trans <|
      (b.homEquiv _ _).symm.trans (e.homCongr (Iso.refl _))
  let f := j.preimage (t (F.obj X) (𝟙 _))
  have hf : IsIso f := by
    apply isIso_of_coyoneda_map_bijective
    intro Z
    apply (Function.Bijective.of_comp_iff'
      (Functor.FullyFaithful.ofFullyFaithful j).homEquiv.bijective _).mp
    change Function.Bijective (fun g : F.obj X ⟶ Z => j.map (f ≫ g))
    convert (t Z).bijective using 1
    funext g
    rw [j.map_comp, show j.map f = t _ (𝟙 _) from j.map_preimage _]
    simp only [t, Equiv.trans_apply, Functor.FullyFaithful.homEquiv_apply,
      Iso.homCongr_apply, Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id,
      Category.assoc, ← b.homEquiv_naturality_right_symm, R.map_id]
    rw [← show i.map (G.map g) ≫ (q.symm.app Z).hom =
        (q.symm.app _).hom ≫ R.map (j.map g) from q.inv.naturality g,
      ← Category.assoc, ← i.map_comp, ← a.homEquiv_naturality_right, Category.id_comp]
  exact ⟨asIso f⟩

end Adjunction

section ReductionFormula

/-- When both complexes are discrete, the extension–restriction adjunction identifies
the module representing derived extension with ordinary extension of scalars. -/
private theorem discrete_extension {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (M : DerivedCategory (ModuleCat.{u} A)) (X : ModuleCat.{u} A)
    (e : M ≅ (DerivedCategory.singleFunctor _ 0).obj X)
    (h : HasTorAmplitudeCanonical B
      ((totalDerivedExtensionScalars.{u, u, u} f).functor.obj M) 0 0) :
    Nonempty (((totalDerivedExtensionScalars.{u, u, u} f).functor.obj M) ≅
      (DerivedCategory.singleFunctor _ 0).obj ((ModuleCat.extendScalars f).obj X)) ∧
    Module.Flat B ((ModuleCat.extendScalars f).obj X) := by
  let D := totalDerivedExtensionScalars.{u, u, u} f
  obtain ⟨s⟩ := single_of_vanishing (D.functor.obj M) (vanishing_of_amplitude _ h)
  obtain ⟨q⟩ := leftAdjoint_on_subcategory (DerivedCategory.singleFunctor _ 0)
    (DerivedCategory.singleFunctor _ 0) (ModuleCat.extendRestrictScalarsAdj f)
    D.adjunction ((ModuleCat.restrictScalars f).mapDerivedCategorySingleFunctor 0)
    (D.functor.mapIso e.symm ≪≫ s)
  let t := s ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso q
  exact ⟨⟨t⟩, (hasTorDimensionLECanonical_iff_hasFlatRepresentative B _ 0).2.mp
    (amplitude_of_iso t h)⟩

end ReductionFormula

section BoundedTorsion

variable {A : Type u} [CommRing A]

/-- On the ideal generated by `p^(m+N)`, division by `p^m` with values in `A` is
well defined by sending `p^(m+N) x` to `p^N x`. -/
private theorem factor_power (p : A) (N : ℕ)
    (hb : ∀ x : A, (∃ k : ℕ, p ^ k * x = 0) → p ^ N * x = 0) (m : ℕ) :
    let I := Ideal.span {p ^ (m + N)}
    let R := ModuleCat.of A A
    ∃ (q : R ⟶ ModuleCat.of A I) (d : ModuleCat.of A I ⟶ R),
      q ≫ ModuleCat.ofHom I.subtype = p ^ (m + N) • 𝟙 R ∧
      q ≫ d = p ^ N • 𝟙 R ∧
      d ≫ (p ^ m • 𝟙 R) = ModuleCat.ofHom I.subtype := by
  intro I R
  let q : A →ₗ[A] I := (LinearMap.lsmul A A (p ^ (m + N))).codRestrict I
    fun x => Ideal.mem_span_singleton.mpr ⟨x, rfl⟩
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp y.property
    exact ⟨x, Subtype.ext hx.symm⟩
  have hk : q.ker ≤ (LinearMap.lsmul A A (p ^ N)).ker := by
    intro x hx
    exact hb x ⟨m + N, congrArg Subtype.val (LinearMap.mem_ker.mp hx)⟩
  let d := LinearMap.liftOfSurjective hq ⟨_, hk⟩
  have hd : ModuleCat.ofHom q ≫ ModuleCat.ofHom d = p ^ N • 𝟙 R := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun _ => LinearMap.equivOfSurjective_apply hq hk
  have he : Epi (ModuleCat.ofHom q) := (ModuleCat.epi_iff_surjective _).mpr hq
  have hi : ModuleCat.ofHom q ≫ ModuleCat.ofHom I.subtype = p ^ (m + N) • 𝟙 R := rfl
  refine ⟨ModuleCat.ofHom q, ModuleCat.ofHom d, hi, hd, ?_⟩
  rw [← cancel_epi (ModuleCat.ofHom q), ← Category.assoc, hd, hi, Linear.comp_smul,
    Category.comp_id, smul_smul, pow_add]

end BoundedTorsion

section TensorCohomology

variable {A : Type u} [CommRing A]

private def tensorCohomology (M : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) :
    ModuleCat.{u} A ⥤ ModuleCat.{u} A :=
  DerivedCategory.singleFunctor _ 0 ⋙ (canonicalDerivedTensorProductFunctor A).obj M ⋙
    DerivedCategory.homologyFunctor _ i

private theorem tensorCohomology_smul (M : DerivedCategory (ModuleCat.{u} A)) (i : ℤ)
    (a : A) :
    (tensorCohomology M i).map (a • 𝟙 (ModuleCat.of A A)) =
      a • 𝟙 ((tensorCohomology M i).obj (ModuleCat.of A A)) := by
  have := derivedHomologyFunctorLinear.{u, u} (R := A) i
  simp only [tensorCohomology, Functor.comp_map, Functor.comp_obj, Functor.map_smul,
    CategoryTheory.Functor.map_id, Stacks.DerivedTensor.map_smul_id_right]
  rfl

private def tensorCohomologyUnit (M : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) :
    (tensorCohomology M i).obj (ModuleCat.of A A) ≅
      (DerivedCategory.homologyFunctor _ i).obj M :=
  (DerivedCategory.homologyFunctor _ i).mapIso (derivedTensorProductRightUnitorIso M)

/-- Apply `M ⊗ᴸ -` to `0 → I → A → A/I → 0`. Discreteness of the last term gives
surjectivity on cohomology away from zero and injectivity in degree zero. -/
private theorem tensor_inclusion (I : Ideal A) (M : DerivedCategory (ModuleCat.{u} A))
    (h : ∀ i : ℤ, i ≠ 0 → IsZero ((tensorCohomology M i).obj (ModuleCat.of A (A ⧸ I)))) :
    (∀ i : ℤ, i ≠ 0 → Epi ((tensorCohomology M i).map (ModuleCat.ofHom I.subtype))) ∧
    Mono ((tensorCohomology M 0).map (ModuleCat.ofHom I.subtype)) := by
  let S := ModuleCat.shortComplexOfCompEqZero I.subtype I.mkQ
    (LinearMap.exact_subtype_mkQ I).linearMap_comp_eq_zero
  have hs : S.ShortExact :=
    ModuleCat.shortComplex_shortExact S (LinearMap.exact_subtype_mkQ I)
      I.injective_subtype (Submodule.mkQ_surjective I)
  let F := (canonicalDerivedTensorProductFunctor A).obj M
  let T := F.mapTriangle.obj hs.singleTriangle
  have hT := F.map_distinguished _ hs.singleTriangle_distinguished
  constructor
  · intro i hi
    exact (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T hT i).mpr
      ((h i hi).eq_of_tgt _ _)
  · exact (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T hT (-1) 0).mpr
      ((h (-1) (by decide)).eq_of_src _ _)

end TensorCohomology

section Divisibility

variable {A : Type u} [CommRing A]

private theorem divisible_of_epi_inclusion (p : A) (N : ℕ)
    (hb : ∀ x : A, (∃ k : ℕ, p ^ k * x = 0) → p ^ N * x = 0)
    (M : DerivedCategory (ModuleCat.{u} A)) (i : ℤ)
    (h : Epi ((tensorCohomology M i).map
      (ModuleCat.ofHom (Ideal.span {p ^ (1 + N)}).subtype))) :
    ∀ x : (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj M,
      ∃ y : (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj M, p • y = x := by
  obtain ⟨-, d, -, -, hd⟩ := factor_power p N hb 1
  rw [pow_one] at hd
  rw [← hd, CategoryTheory.Functor.map_comp, tensorCohomology_smul] at h
  let e := tensorCohomologyUnit M i
  intro x
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective _).mp h (e.inv x)
  refine ⟨e.hom (((tensorCohomology M i).map d) y), ?_⟩
  rw [← map_smul]
  have he : p • ((tensorCohomology M i).map d) y = e.inv x := hy
  rw [he, ← ModuleCat.comp_apply, e.inv_hom_id, ModuleCat.id_apply]

private theorem torsion_of_mono_inclusion (p : A) (N : ℕ)
    (hb : ∀ x : A, (∃ k : ℕ, p ^ k * x = 0) → p ^ N * x = 0)
    (M : DerivedCategory (ModuleCat.{u} A))
    (h : ∀ m : ℕ, 1 ≤ m → Mono ((tensorCohomology M 0).map
      (ModuleCat.ofHom (Ideal.span {p ^ m}).subtype))) :
    ∀ x : (DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).obj M,
      (∃ m : ℕ, p ^ m • x = 0) → p ^ N • x = 0 := by
  rintro x ⟨m, hx⟩
  -- Use a positive exponent even if the witness m is zero.
  obtain ⟨q, d, hq, hd, -⟩ := factor_power p N hb (m + 1)
  let e := tensorCohomologyUnit M 0
  let F := tensorCohomology M 0
  have hzero : p ^ (m + 1 + N) • e.inv x = 0 := by
    rw [← map_smul, add_assoc, add_comm m, pow_add, mul_smul, hx, smul_zero, map_zero]
  have hqx : (F.map q) (e.inv x) = 0 := by
    apply (ModuleCat.mono_iff_injective _).mp (h (m + 1 + N) (by omega))
    rw [map_zero, ← ModuleCat.comp_apply, ← CategoryTheory.Functor.map_comp, hq,
      tensorCohomology_smul]
    exact hzero
  have hdx : (F.map (q ≫ d)) (e.inv x) = 0 := by
    rw [CategoryTheory.Functor.map_comp, ModuleCat.comp_apply, hqx, map_zero]
  rw [hd, tensorCohomology_smul] at hdx
  apply (ModuleCat.mono_iff_injective e.inv).mp inferInstance
  rw [map_smul, map_zero]
  exact hdx

end Divisibility

section Completeness

variable {A : Type u} [CommRing A] [HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{u} A))]

private theorem zero_of_divisible (p : A) (X : ModuleCat.{u} A)
    (hc : IsDerivedCompleteModule (Ideal.span {p}) X)
    (hd : ∀ x : X, ∃ y : X, p • y = x) : IsZero X := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply subsingleton_of_isDerivedCompleteModule_of_quotient_smul A (Ideal.span {p}) X
    (Submodule.fg_span_singleton p) hc
  apply Submodule.Quotient.subsingleton_iff.mpr
  apply Submodule.eq_top_iff'.mpr
  intro x
  obtain ⟨y, rfl⟩ := hd x
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self p) Submodule.mem_top

/-- Bounded torsion makes a derived complete module separated. Given arbitrarily deep
divisions of an element, multiplying the chosen quotients by `p^N`
makes them compatible, so they vanish by uniqueness in the Milnor recurrence. -/
private theorem complete_of_bounded (p : A) (X : ModuleCat.{u} A)
    (hc : IsDerivedCompleteModule (Ideal.span {p}) X) (N : ℕ)
    (hb : ∀ x : X, (∃ m : ℕ, p ^ m • x = 0) → p ^ N • x = 0) :
    IsAdicComplete (Ideal.span {p}) X := by
  refine (isAdicComplete_iff_isDerivedCompleteModule_and_iInf_pow_smul_top_eq_bot
    A _ (Submodule.fg_span_singleton p) X).mpr ⟨hc, ?_⟩
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  have hx' : ∀ n : ℕ, ∃ y : X, p ^ (N + n) • y = x := by
    intro n
    have h := (Submodule.mem_iInf _).mp hx (N + n)
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists] at h
    obtain ⟨y, -, hy⟩ := h
    exact ⟨y, hy⟩
  choose y hy using hx'
  have hinj := ((bijective_recurrence_iff_isDerivedCompleteModule _ X).mp hc
    p (Ideal.mem_span_singleton_self p)).injective
  have hz : (fun n => p ^ N • y n) = (fun _ : ℕ => (0 : X)) := by
    apply hinj
    funext n
    have ht := hb (y n - p • y (n + 1)) ⟨N + n, by
      rw [smul_sub, hy n, ← mul_smul, ← pow_succ, add_assoc, hy (n + 1), sub_self]⟩
    rw [smul_sub, smul_comm (p ^ N) p] at ht
    simpa only [smul_zero, sub_zero] using ht
  rw [← hy 0, Nat.add_zero]
  exact congrFun hz 0

end Completeness

/-- Paper: BS Lemma 3.7(2), pp. 30–31 (one-parameter input, BMS2 Lemma 4.7).
If `A` has bounded `p`-power torsion and `M ∈ D(A)` is derived `p`-complete with `M ⊗ᴸ_A (A / p)`
a flat `A / p`-module concentrated in degree `0`, then `M ≅ H⁰(M)[0]`, `H⁰(M)` is classically
`p`-adically complete with bounded `p`-power torsion, and for every `n ≥ 1`, `M ⊗ᴸ_A (A / pⁿ)` is
isomorphic to `((A / pⁿ) ⊗_A H⁰(M))[0]` and `(A / pⁿ) ⊗_A H⁰(M)` is flat over `A / pⁿ`. -/
theorem discrete_of_pComplete_flat_bounded
    {A : Type u} [CommRing A] (p : A)
    (hbound : ∃ N : ℕ, ∀ x : A, (∃ m : ℕ, p ^ m * x = 0) → p ^ N * x = 0)
    (M : DerivedCategory (ModuleCat.{u} A))
    (hcomp :
      letI : HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{u} A)) :=
        Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
      IsDerivedComplete (Ideal.span {p}) M)
    (hdeg : ∀ i : ℤ, i ≠ 0 →
      IsZero ((DerivedCategory.homologyFunctor
        (ModuleCat.{u} (A ⧸ Ideal.span {p})) i).obj
          ((totalDerivedExtensionScalars (Ideal.Quotient.mk (Ideal.span {p}))).functor.obj M)))
    (hflat : Module.Flat (A ⧸ Ideal.span {p})
      ((DerivedCategory.homologyFunctor
        (ModuleCat.{u} (A ⧸ Ideal.span {p})) 0).obj
          ((totalDerivedExtensionScalars (Ideal.Quotient.mk (Ideal.span {p}))).functor.obj M))) :
    let H0 := (DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).obj M
    Nonempty (M ≅ (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj H0) ∧
    IsAdicComplete (Ideal.span {p}) H0 ∧
    (∃ N : ℕ, ∀ x : H0, (∃ m : ℕ, p ^ m • x = 0) → p ^ N • x = 0) ∧
    (∀ n : ℕ, 1 ≤ n →
      Nonempty
        (((totalDerivedExtensionScalars (Ideal.Quotient.mk (Ideal.span {p ^ n}))).functor.obj M) ≅
          (DerivedCategory.singleFunctor
            (ModuleCat.{u} (A ⧸ Ideal.span {p ^ n})) 0).obj
            ((ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {p ^ n}))).obj H0)) ∧
      Module.Flat (A ⧸ Ideal.span {p ^ n})
        ((ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {p ^ n}))).obj H0)) := by
  let : HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{u} A)) :=
    Stacks.DerivedProducts.hasProductsOfShape_derivedCategory
  have hc := (isDerivedComplete_iff_forall_isDerivedCompleteModule_homology _ M).mp hcomp
  have ha := amplitude_of_discrete_flat _ hdeg hflat
  have hpow (n : ℕ) (hn : 1 ≤ n) : HasTorAmplitudeCanonical (A ⧸ Ideal.span {p ^ n})
      ((totalDerivedExtensionScalars
        (Ideal.Quotient.mk (Ideal.span {p ^ n}))).functor.obj M) 0 0 := by
    rw [← Ideal.span_singleton_pow]
    exact amplitude_pow _ M ha n hn
  have hi (n : ℕ) (hn : 1 ≤ n) := tensor_inclusion (Ideal.span {p ^ n}) M
    (tensor_quotient_vanish _ M (hpow n hn))
  obtain ⟨N, hb⟩ := hbound
  have hz := torsion_of_mono_inclusion p N hb M (fun m hm => (hi m hm).2)
  obtain ⟨e⟩ := single_of_vanishing M fun i hne =>
    zero_of_divisible p _ (hc i)
      (divisible_of_epi_inclusion p N hb M i ((hi (1 + N) (by omega)).1 i hne))
  exact ⟨⟨e⟩, complete_of_bounded p _ (hc 0) N hz, ⟨N, hz⟩,
    fun n hn => discrete_extension _ M _ e (hpow n hn)⟩

end Masullo.Foundations.PrismaticSite

end
end
