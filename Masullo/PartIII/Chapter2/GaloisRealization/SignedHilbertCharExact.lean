module

public import Masullo.PartIII.Chapter2.GaloisRealization.GlobalCharacter
import Masullo.PartIII.Chapter1.Principalizers.FramedComplex.HilbertLayer
import Mathlib.Algebra.QuadraticAlgebra.Int
import TauCeti.Algebra.Squarefree

public section

namespace Masullo.ADIII

open NumberField IsDedekindDomain
open scoped nonZeroDivisors

section SignedHilbertHelpers

variable {F Ω : Type*} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]

private theorem sw339_26_closure_over (K : IntermediateField F Ω) : IsAlgClosure K Ω :=
  ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) K⟩

private theorem sw339_26_restrict_bot (K : IntermediateField F Ω) :
    (⊥ : IntermediateField K Ω).restrictScalars F = K := by
  ext x
  exact (IntermediateField.mem_bot).trans
    ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

private theorem sw339_26_ordinary_ground :
    ∃ (K : IntermediateField F Ω) (_ : NumberField K) (_ : Ground F K),
      IsSignedRayField (unitLevel F) ∅ K := by
  let : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  obtain ⟨K, hK, ⟨g⟩⟩ := exists_hilbertLayer F Ω
  let := sw339_26_closure_over K
  have hρ := isSignedRealization_unitLevel_empty (Ω := Ω) g
  refine ⟨K, hK, g, ?_⟩
  have hr := hρ.isSignedRayField
  rw [hρ.realizationField_eq_bot_of_empty, sw339_26_restrict_bot K] at hr
  exact hr

end SignedHilbertHelpers

section RelativeArtinHelpers

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
variable {G G' : Type*} [Group G] [Group G']

private theorem sw339_26_fixing_ker {ρ : Gal(Ω/K) →* G}
    (e : G ≃* Gal(realizationField ρ/K))
    (he : ∀ (σ : Gal(Ω/K)) (x : realizationField ρ), (e (ρ σ) x : Ω) = σ x) :
    (realizationField ρ).fixingSubgroup = ρ.ker := by
  ext σ
  rw [IntermediateField.mem_fixingSubgroup_iff, MonoidHom.mem_ker,
    ← map_eq_one_iff e e.injective]
  constructor
  · intro h
    exact AlgEquiv.ext fun x ↦ Subtype.ext ((he σ x).trans (h x x.property))
  · intro h x hx
    exact (he σ ⟨x, hx⟩).symm.trans
      (congrArg (fun f : Gal(realizationField ρ/K) ↦ (f ⟨x, hx⟩ : Ω)) h)

/-- Restrict the Artin identification to the kernel of reduction. -/
private theorem sw339_26_relative_equiv (ρ : Gal(Ω/K) →* G) (r : G →* G')
    (hs : Function.Surjective ρ)
    {M L : IntermediateField K Ω} (h : M ≤ L)
    [IsGalois M (IntermediateField.extendScalars h)]
    (hM : M.fixingSubgroup = (r.comp ρ).ker) (hL : L.fixingSubgroup = ρ.ker) :
    ∃ e : r.ker ≃* Gal(IntermediateField.extendScalars h/M),
      ∀ (σ : M.fixingSubgroup) (y : r.ker), ρ σ.val = y.val →
        ∀ (x : IntermediateField.extendScalars h), (e y x : Ω) = σ.val x := by
  let N := IntermediateField.extendScalars h
  have : IsGalois M Ω := IsGalois.tower_top_of_isGalois K M Ω
  let f : M.fixingSubgroup →* Gal(N/M) :=
    (AlgEquiv.restrictNormalHom N).comp M.fixingSubgroupEquiv.toMonoidHom
  have hf : Function.Surjective f :=
    (AlgEquiv.restrictNormalHom_surjective Ω).comp M.fixingSubgroupEquiv.surjective
  let p : M.fixingSubgroup →* r.ker :=
    (ρ.comp M.fixingSubgroup.subtype).codRestrict r.ker fun σ ↦
      (hM ▸ σ.property : σ.val ∈ (r.comp ρ).ker)
  have hp : Function.Surjective p := by
    rintro ⟨y, hy⟩
    obtain ⟨σ, rfl⟩ := hs y
    exact ⟨⟨σ, hM.symm ▸ hy⟩, rfl⟩
  have hact (σ : M.fixingSubgroup) (x : N) : (f σ x : Ω) = σ.val x :=
    (M.fixingSubgroupEquiv σ).restrictNormal_commutes N x
  have hk : p.ker = f.ker := by
    ext σ
    have hσ : σ ∈ p.ker ↔ σ.val ∈ L.fixingSubgroup := by
      rw [hL, MonoidHom.mem_ker, MonoidHom.mem_ker, Subtype.ext_iff]
      rfl
    rw [hσ, IntermediateField.mem_fixingSubgroup_iff, MonoidHom.mem_ker]
    refine ⟨fun u ↦ AlgEquiv.ext fun x ↦ Subtype.ext ((hact σ x).trans (u x x.property)), ?_⟩
    intro u x hx
    exact (hact σ ⟨x, hx⟩).symm.trans (congrArg (fun a : Gal(N/M) ↦ (a ⟨x, hx⟩ : Ω)) u)
  let A := QuotientGroup.quotientKerEquivOfSurjective p hp
  let B := QuotientGroup.quotientKerEquivOfSurjective f hf
  refine ⟨A.symm.trans ((QuotientGroup.quotientMulEquivOfEq hk).trans B), ?_⟩
  intro σ y hy x
  have hy' : A.symm y = QuotientGroup.mk σ := A.symm_apply_eq.mpr (Subtype.ext hy.symm)
  exact (congrArg (fun q ↦
    (B (QuotientGroup.quotientMulEquivOfEq hk q) x : Ω)) hy').trans (hact σ x)

end RelativeArtinHelpers

section SignedHilbert

variable {F Ω : Type*} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
variable {I : (Ideal (𝓞 F))⁰} {S : Set {τ : InfinitePlace F // τ.IsReal}}

/-- Paper: Complete Lemma III.2.5.2.3, p. 270. Clause c1, equation (III.2.5.2.4).
The arithmetic Artin map on principal ideals identifies the quotient of the sign group
by the signs of global units with Gal(H_S/H). Here H is the ray field for the trivial
modulus and H_S is the ray field for (1, S). -/
theorem signedHilbert_signArtinEquiv {H HS : IntermediateField F Ω}
    (hH : IsSignedRayField (unitLevel F) ∅ H)
    (hHS : IsSignedRayField (unitLevel F) S HS) :
    ∃ h : H ≤ HS,
      ∃! e : ((S → SignTypeˣ) ⧸ (unitSignHom S).range) ≃*
          Gal(IntermediateField.extendScalars h/H),
        ∀ (art : idealsPrimeToLevel (unitLevel F) →* Gal(HS/F)),
          IsRayArtinMap (unitLevel F) HS art →
          ∀ (a : Fˣ) (s : S → SignTypeˣ) (ha : HasSignedResidue (unitLevel F) S a 1 s)
            (x : IntermediateField.extendScalars h),
            (e (QuotientGroup.mk s) x : Ω) =
              (art ⟨toPrincipalIdeal (𝓞 F) F a, ha.mem_idealsPrimeToLevel⟩
                ⟨x.val, x.property⟩ : Ω) := by
  obtain ⟨K, hK, g, _⟩ := sw339_26_ordinary_ground (F := F) (Ω := Ω)
  let := sw339_26_closure_over K
  have hρ₀ := isSignedRealization_unitLevel_empty (Ω := Ω) g
  have hKH := hρ₀.restrictScalars_eq H hH
  rw [hρ₀.realizationField_eq_bot_of_empty, sw339_26_restrict_bot K] at hKH
  subst H
  obtain ⟨ρ, hρ⟩ := exists_isSignedRealization (Ω := Ω) (unitLevel F) S g
  have hρS := hρ.restrictScalars_eq HS hHS
  subst HS
  have h : K ≤ (realizationField ρ).restrictScalars F :=
    fun x hx ↦ (realizationField ρ).algebraMap_mem (⟨x, hx⟩ : K)
  refine ⟨h, ?_⟩
  obtain ⟨e, _, hartin⟩ := hρ.exists_artinEquiv
  obtain ⟨es, hes⟩ := signedResidueClass_unitLevel_equiv (F := F) S
  have hrep (s : S → SignTypeˣ) :
      es.symm (QuotientGroup.mk s) = QuotientGroup.mk (1, s) :=
    es.symm_apply_eq.mpr (hes 1 s).symm
  have haction (art : idealsPrimeToLevel (unitLevel F) →*
        Gal((realizationField ρ).restrictScalars F/F))
      (hart : IsRayArtinMap (unitLevel F) _ art) (a : Fˣ) (s : S → SignTypeˣ)
      (ha : HasSignedResidue (unitLevel F) S a 1 s) (x : IntermediateField.extendScalars h) :
      ((es.symm.trans e) (QuotientGroup.mk s) x : Ω) =
        (art ⟨_, ha.mem_idealsPrimeToLevel⟩ ⟨x.val, x.property⟩ : Ω) := by
    let y : realizationField ρ := ⟨x.val, x.property⟩
    exact (congrArg (fun q ↦ (e q y : Ω)) (hrep s)).trans (hartin art hart a 1 s ha y)
  refine ⟨es.symm.trans e, haction, ?_⟩
  intro e' he'
  obtain ⟨art, hart, _, _⟩ := exists_isRayArtinMap _ hHS
  apply MulEquiv.ext
  intro q
  obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨a, ha⟩ := exists_hasSignedResidue (unitLevel F) S 1 s
  apply AlgEquiv.ext
  intro x
  exact Subtype.ext ((he' art hart a s ha x).trans (haction art hart a s ha x).symm)

/-- Paper: Complete Lemma III.2.5.2.3, p. 270. Clause c2, equation (III.2.5.2.5).
The field H_S lies in F_{I,S}. Sending a residue class to the arithmetic Artin symbol
of a principal ideal with that residue and positive signs identifies the quotient by
the residues of S-positive global units with Gal(F_{I,S}/H_S). -/
theorem signedRay_positiveResidueArtinEquiv {HS L : IntermediateField F Ω}
    (hHS : IsSignedRayField (unitLevel F) S HS)
    (hL : IsSignedRayField I S L) :
    ∃ h : HS ≤ L,
      ∃! e : ((𝓞 F ⧸ I.val)ˣ ⧸ positiveUnitResidues I S) ≃*
          Gal(IntermediateField.extendScalars h/HS),
        ∀ (art : idealsPrimeToLevel I →* Gal(L/F)), IsRayArtinMap I L art →
          ∀ (a : Fˣ) (b : (𝓞 F ⧸ I.val)ˣ) (ha : HasSignedResidue I S a b 1)
            (x : IntermediateField.extendScalars h),
            (e (QuotientGroup.mk b) x : Ω) =
              (art ⟨toPrincipalIdeal (𝓞 F) F a, ha.mem_idealsPrimeToLevel⟩
                ⟨x.val, x.property⟩ : Ω) := by
  obtain ⟨K, hK, g, _⟩ := sw339_26_ordinary_ground (F := F) (Ω := Ω)
  let := sw339_26_closure_over K
  obtain ⟨ρ, hρ⟩ := exists_isSignedRealization (Ω := Ω) I S g
  let r := signedResidueReduction S I (unitLevel F) (le_unitLevel I)
  have hred : IsSignedRealization (unitLevel F) S g (r.comp ρ) :=
    hρ.reduction (le_unitLevel I)
  have hsmall := hred.restrictScalars_eq HS hHS
  have hlarge := hρ.restrictScalars_eq L hL
  subst HS L
  let M := realizationField (r.comp ρ)
  let N := realizationField ρ
  have hMN : M ≤ N := by
    rw [show M = realizationField (r.comp ρ) from rfl, show N = realizationField ρ from rfl,
      realizationField_def, realizationField_def]
    exact IntermediateField.fixedField_le fun σ hσ ↦
      (congrArg r (MonoidHom.mem_ker.mp hσ)).trans (map_one r)
  have h : M.restrictScalars F ≤ N.restrictScalars F := hMN
  have : IsGalois F (IntermediateField.extendScalars h) := hρ.isGalois
  have : IsGalois (M.restrictScalars F) (IntermediateField.extendScalars h) :=
    IsGalois.tower_top_of_isGalois F (M.restrictScalars F) _
  have : IsGalois M (IntermediateField.extendScalars hMN) := ‹_›
  obtain ⟨eN, heN, hartin⟩ := hρ.exists_artinEquiv
  obtain ⟨eM, heM, _⟩ := hred.exists_artinEquiv
  have hfM := sw339_26_fixing_ker eM heM
  have hfN := sw339_26_fixing_ker eN heN
  obtain ⟨e, he⟩ := sw339_26_relative_equiv ρ r hρ.surjective hMN hfM hfN
  obtain ⟨er, her⟩ := signedResidueReduction_unitLevel_ker_equiv I S
  have hval (b : (𝓞 F ⧸ I.val)ˣ) :
      (QuotientGroup.mk (b, 1) : SignedResidueClass I S) ∈ r.ker := by
    have : Subsingleton (𝓞 F ⧸ (unitLevel F).val) :=
      Ideal.Quotient.subsingleton_iff.mpr (unitLevel_val (F := F))
    apply (MonoidHom.mem_ker (f := r)).mpr
    have hred_mk := signedResidueReduction_mk S I (unitLevel F) (le_unitLevel I) (b, 1)
    rw [Subsingleton.elim (Units.map (Ideal.Quotient.factor (le_unitLevel I)).toMonoidHom b) 1]
      at hred_mk
    exact hred_mk.trans (map_one (QuotientGroup.mk' (signedUnitHom (unitLevel F) S).range))
  have haction (art : idealsPrimeToLevel I →* Gal(N.restrictScalars F/F))
      (hart : IsRayArtinMap I _ art) (a : Fˣ) (b : (𝓞 F ⧸ I.val)ˣ)
      (ha : HasSignedResidue I S a b 1) (x : IntermediateField.extendScalars h) :
      ((er.symm.trans e) (QuotientGroup.mk b) x : Ω) =
        (art ⟨_, ha.mem_idealsPrimeToLevel⟩ ⟨x.val, x.property⟩ : Ω) := by
    let y : r.ker := ⟨_, hval b⟩
    have hb : er.symm (QuotientGroup.mk b) = y :=
      er.symm_apply_eq.mpr (her b (hval b)).symm
    obtain ⟨σ, hσ⟩ := hρ.surjective y.val
    have hσred : σ ∈ (r.comp ρ).ker :=
      MonoidHom.mem_ker.mpr ((congrArg r hσ).trans (MonoidHom.mem_ker.mp y.property))
    have hσM : σ ∈ M.fixingSubgroup := hfM.symm ▸ hσred
    let z : N := ⟨x.val, x.property⟩
    calc
      _ = (e y x : Ω) := congrArg (fun q ↦ (e q x : Ω)) hb
      _ = σ x := he ⟨σ, hσM⟩ y hσ x
      _ = (eN (ρ σ) z : Ω) := (heN σ z).symm
      _ = _ := (congrArg (fun q ↦ (eN q z : Ω)) hσ).trans (hartin art hart a b 1 ha z)
  refine ⟨h, er.symm.trans e, haction, ?_⟩
  intro e' he'
  obtain ⟨art, hart, _, _⟩ := exists_isRayArtinMap _ hL
  apply MulEquiv.ext
  intro q
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨a, ha⟩ := exists_hasSignedResidue I S b 1
  apply AlgEquiv.ext
  intro x
  exact Subtype.ext ((he' art hart a b ha x).trans (haction art hart a b ha x).symm)

end SignedHilbert

section SqrtThreeHelpers

open QuadraticAlgebra SignType

local notation "F₃" => QuadraticAlgebra ℚ ((3 : ℤ) : ℚ) 0
local notation "A₃" => QuadraticAlgebra ℤ 3 0

private theorem sw339_26_three_squarefree : Squarefree (3 : ℤ) :=
  (show Prime (3 : ℤ) from by norm_num; exact Nat.prime_three).squarefree

private local instance sw339_26_three_nonsquare : Fact (¬ IsSquare ((3 : ℤ) : ℚ)) :=
  ⟨not_isSquare_intCast_of_squarefree_of_ne_one sw339_26_three_squarefree (by decide)⟩

private local instance sw339_26_three_numberField : NumberField F₃ where

private noncomputable def sw339_26_order : A₃ ≃ₐ[ℤ] 𝓞 F₃ :=
  QuadraticAlgebra.Int.algEquivIntegralClosure (a := 3) (b := 0) (by
    rw [QuadraticAlgebra.discr_def]
    norm_num only [zero_pow, zero_add]
    exact (Int.isFundamentalDiscr_four_mul (m := 3)).mpr
      ⟨sw339_26_three_squarefree, Or.inr rfl⟩)

private theorem sw339_26_norm_one (u : A₃ˣ) : QuadraticAlgebra.norm (u : A₃) = 1 := by
  rcases Int.isUnit_iff.mp (u.isUnit.map QuadraticAlgebra.norm) with he | he
  · exact he
  · have hz := congrArg (Int.cast : ℤ → ZMod 3) he
    simp only [QuadraticAlgebra.norm_def, zero_mul, add_zero, Int.cast_sub, Int.cast_mul,
      Int.cast_ofNat, Int.cast_neg, Int.cast_one, show (3 : ZMod 3) = 0 from rfl, zero_mul,
      sub_zero] at hz
    exact False.elim ((show ∀ x : ZMod 3, x * x ≠ -1 from by decide) _ hz)

private theorem sw339_26_real_place (f : F₃ →ₐ[ℚ] ℝ) :
    ∃ τ : ({τ : InfinitePlace F₃ // τ.IsReal}),
      ∀ z : F₃, InfinitePlace.embedding_of_isReal τ.property z = f z := by
  let φ := Complex.ofRealHom.comp f.toRingHom
  have hreal : ComplexEmbedding.IsReal φ := by
    rw [ComplexEmbedding.isReal_iff]
    exact RingHom.ext fun z ↦ Complex.conj_ofReal (f z)
  have hτ := InfinitePlace.isReal_mk_iff.mpr hreal
  refine ⟨⟨InfinitePlace.mk φ, hτ⟩, fun z ↦ Complex.ofReal_injective ?_⟩
  rw [InfinitePlace.embedding_of_isReal_apply, InfinitePlace.embedding_mk_eq_of_isReal hreal]
  rfl

private theorem sw339_26_sign_quotient :
    let S : Set {τ : InfinitePlace F₃ // τ.IsReal} := Set.univ
    Nontrivial ((S → SignTypeˣ) ⧸ (unitSignHom S).range) := by
  let S : Set {τ : InfinitePlace F₃ // τ.IsReal} := Set.univ
  let t := Real.sqrt 3
  have ht : t ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have htpos : 0 < t := Real.sqrt_pos.2 (by norm_num)
  let fp : F₃ →ₐ[ℚ] ℝ := QuadraticAlgebra.lift ⟨t, by
    rw [← sq, ht]
    norm_num [Algebra.smul_def]⟩
  let fm : F₃ →ₐ[ℚ] ℝ := QuadraticAlgebra.lift ⟨-t, by
    rw [neg_mul_neg, ← sq, ht]
    norm_num [Algebra.smul_def]⟩
  obtain ⟨τp, hp⟩ := sw339_26_real_place fp
  obtain ⟨τm, hm⟩ := sw339_26_real_place fm
  have hpω : fp (ω : F₃) = t := by simp [fp]
  have hmω : fm (ω : F₃) = -t := by simp [fm]
  have hω : (ω : F₃) ≠ 0 := fun he ↦ one_ne_zero (congrArg QuadraticAlgebra.im he)
  let s := modulusSigns S (Units.mk0 (ω : F₃) hω)
  refine ⟨⟨QuotientGroup.mk s, 1, fun he ↦ ?_⟩⟩
  obtain ⟨u, hu⟩ := (QuotientGroup.eq_one_iff (N := (unitSignHom S).range) s).mp he
  let ep : S := ⟨τp, Set.mem_univ τp⟩
  let em : S := ⟨τm, Set.mem_univ τm⟩
  let z : F₃ := (u : 𝓞 F₃)
  have hsignp : sign (fp z) = sign t := by
    have hsign := congrArg (fun v : S → SignTypeˣ ↦ (v ep : SignType)) hu
    change sign (InfinitePlace.embedding_of_isReal τp.property z) =
      sign (InfinitePlace.embedding_of_isReal τp.property (ω : F₃)) at hsign
    rw [hp, hp, hpω] at hsign
    exact hsign
  have hsignm : sign (fm z) = sign (-t) := by
    have hsign := congrArg (fun v : S → SignTypeˣ ↦ (v em : SignType)) hu
    change sign (InfinitePlace.embedding_of_isReal τm.property z) =
      sign (InfinitePlace.embedding_of_isReal τm.property (ω : F₃)) at hsign
    rw [hm, hm, hmω] at hsign
    exact hsign
  have hnorm : QuadraticAlgebra.norm z = 1 := by
    let v := Units.map sw339_26_order.symm.toMonoidHom u
    have hz : QuadraticAlgebra.mapRingHom (algebraMap ℤ ℚ) 3 0 (v : A₃) = z :=
      QuadraticAlgebra.Int.algebraMap_algEquivIntegralClosure_symm_apply _ (u : 𝓞 F₃)
    have hv := QuadraticAlgebra.norm_mapRingHom (algebraMap ℤ ℚ) 3 0 (v : A₃)
    rw [sw339_26_norm_one v, map_one] at hv
    exact (congrArg QuadraticAlgebra.norm hz).symm.trans hv
  have hprod : fp z * fm z = 1 := by
    have hr := congrArg (Rat.cast : ℚ → ℝ) hnorm
    simp only [QuadraticAlgebra.norm_def, zero_mul, add_zero, Rat.cast_sub, Rat.cast_mul,
      Int.cast_ofNat, Rat.cast_one] at hr
    have hcast : algebraMap ℚ ℝ = Rat.castHom ℝ := rfl
    simp only [fp, fm, QuadraticAlgebra.lift_apply_apply, Algebra.smul_def, hcast,
      Rat.coe_castHom, mul_one]
    linear_combination hr - (z.im : ℝ) ^ 2 * ht
  have hpz := sign_eq_one_iff.mp (hsignp.trans (sign_eq_one_iff.mpr htpos))
  have hmz := sign_eq_neg_one_iff.mp (hsignm.trans (sign_eq_neg_one_iff.mpr (neg_neg_of_pos htpos)))
  linarith [mul_neg_of_pos_of_neg hpz hmz]

private theorem sw339_26_residue_quotient (I : (Ideal (𝓞 F₃))⁰)
    (hI : I.val = Ideal.span {(5 : 𝓞 F₃)}) :
    Nontrivial ((𝓞 F₃ ⧸ I.val)ˣ ⧸ positiveUnitResidues I Set.univ) := by
  let q := Ideal.Quotient.mk I.val
  have hfive : q 5 = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hI.symm ▸ Ideal.subset_span (Set.mem_singleton 5))
  let b : (𝓞 F₃ ⧸ I.val)ˣ :=
    ⟨q 2, q 3, by rw [← map_mul, show (2 : 𝓞 F₃) * 3 = 5 + 1 by norm_num,
      map_add, hfive, map_one, zero_add],
      by rw [mul_comm, ← map_mul, show (2 : 𝓞 F₃) * 3 = 5 + 1 by norm_num,
        map_add, hfive, map_one, zero_add]⟩
  refine ⟨⟨QuotientGroup.mk b, 1, fun hb ↦ ?_⟩⟩
  obtain ⟨u, _, hu⟩ := (mem_positiveUnitResidues_iff I Set.univ b).mp
    ((QuotientGroup.eq_one_iff (N := positiveUnitResidues I Set.univ) b).mp hb)
  let v := Units.map sw339_26_order.symm.toMonoidHom u
  let m := QuadraticAlgebra.mapRingHom (Int.castRingHom (ZMod 5)) 3 0
  let φ := m.comp sw339_26_order.symm.toRingHom
  have hφ : ∀ a ∈ I.val, φ a = 0 := by
    have hk : I.val ≤ RingHom.ker φ := by
      rw [hI, Ideal.span_le, Set.singleton_subset_iff]
      exact (RingHom.mem_ker (f := φ)).mpr
        ((map_ofNat φ 5).trans (QuadraticAlgebra.ext rfl rfl))
    exact fun a ha ↦ hk ha
  let φq := Ideal.Quotient.lift I.val φ hφ
  have hu' : q (u : 𝓞 F₃) = q 2 := congrArg Units.val hu
  have hmod : m (v : A₃) = 2 :=
    (congrArg φq hu').trans (map_ofNat φ 2)
  have hnorm := QuadraticAlgebra.norm_mapRingHom (Int.castRingHom (ZMod 5)) 3 0 (v : A₃)
  rw [sw339_26_norm_one v, map_one] at hnorm
  have hn : QuadraticAlgebra.norm (2 : QuadraticAlgebra (ZMod 5) _ _) = 1 :=
    (congrArg QuadraticAlgebra.norm hmod).symm.trans hnorm
  exact (by decide : (2 : ZMod 5) ^ 2 ≠ 1)
    ((QuadraticAlgebra.norm_natCast (R := ZMod 5) 2).symm.trans hn)

private theorem sw339_26_strict_of_relative {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    {K L : IntermediateField F Ω} (h : K ≤ L)
    (hn : Nontrivial Gal(IntermediateField.extendScalars h/K)) : K < L := by
  refine lt_of_le_not_ge h fun he ↦ ?_
  obtain ⟨σ, τ, hne⟩ := hn
  apply hne
  apply AlgEquiv.ext
  intro x
  let y : K := ⟨x.val, he x.property⟩
  exact (σ.commutes y).trans (τ.commutes y).symm

/-- Paper: Complete Lemma III.2.5.2.3, p. 270. Joint non-vacuity of clauses c1 and c2
over ℚ(√3), with all real places and finite modulus (5). The two relative extensions
are strict, both quotients are nontrivial, and the arithmetic Artin maps exist. Units
have norm +1 in this field. Their sign vectors therefore have equal coordinates, and
their residues modulo 5 lie in the kernel of the residue-field norm. -/
theorem signedHilbert_sqrtThreeWitness :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (r : F),
      let S : Set {τ : InfinitePlace F // τ.IsReal} := Set.univ
      ∃ (I : (Ideal (𝓞 F))⁰) (H HS L : IntermediateField F (AlgebraicClosure F))
        (artS : idealsPrimeToLevel (unitLevel F) →* Gal(HS/F))
        (artI : idealsPrimeToLevel I →* Gal(L/F)),
        r ^ 2 = 3 ∧ Module.finrank ℚ F = 2 ∧ I.val = Ideal.span {(5 : 𝓞 F)} ∧
        IsSignedRayField (unitLevel F) ∅ H ∧
        IsSignedRayField (unitLevel F) S HS ∧ IsSignedRayField I S L ∧
        IsRayArtinMap (unitLevel F) HS artS ∧ IsRayArtinMap I L artI ∧
        H < HS ∧ HS < L ∧
        Nontrivial ((S → SignTypeˣ) ⧸ (unitSignHom S).range) ∧
        Nontrivial ((𝓞 F ⧸ I.val)ˣ ⧸ positiveUnitResidues I S) := by
  let S : Set {τ : InfinitePlace F₃ // τ.IsReal} := Set.univ
  let I : (Ideal (𝓞 F₃))⁰ :=
    ⟨Ideal.span {5}, mem_nonZeroDivisors_iff_ne_zero.mpr
      (fun h ↦ (by norm_num : (5 : 𝓞 F₃) ≠ 0) (Ideal.span_singleton_eq_bot.mp h))⟩
  obtain ⟨H, hHn, g, hH⟩ := sw339_26_ordinary_ground (F := F₃) (Ω := AlgebraicClosure F₃)
  let := sw339_26_closure_over H
  obtain ⟨ρ, hρ⟩ := exists_isSignedRealization (Ω := AlgebraicClosure F₃) I S g
  let L := (realizationField ρ).restrictScalars F₃
  let r := signedResidueReduction S I (unitLevel F₃) (le_unitLevel I)
  let HS := (realizationField (r.comp ρ)).restrictScalars F₃
  have hred : IsSignedRealization (unitLevel F₃) S g (r.comp ρ) := hρ.reduction (le_unitLevel I)
  have hHS : IsSignedRayField (unitLevel F₃) S HS := hred.isSignedRayField
  have hL : IsSignedRayField I S L := hρ.isSignedRayField
  obtain ⟨artS, hartS, _, _⟩ := exists_isRayArtinMap HS hHS
  obtain ⟨artI, hartI, _, _⟩ := exists_isRayArtinMap L hL
  have hs := sw339_26_sign_quotient
  have hb := sw339_26_residue_quotient I rfl
  obtain ⟨hleS, eS, _, _⟩ := signedHilbert_signArtinEquiv hH hHS
  obtain ⟨hleI, eI, _, _⟩ := signedRay_positiveResidueArtinEquiv hHS hL
  have hω : (ω : F₃) ^ 2 = 3 := by
    rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]
    exact map_intCast (algebraMap ℚ F₃) (3 : ℤ)
  exact ⟨F₃, inferInstance, inferInstance, ω, I, H, HS, L, artS, artI, hω,
    QuadraticAlgebra.finrank_eq_two _ _, rfl, hH, hHS, hL, hartS, hartI,
    sw339_26_strict_of_relative hleS (eS.toEquiv.nontrivial_congr.mp hs),
    sw339_26_strict_of_relative hleI (eI.toEquiv.nontrivial_congr.mp hb), hs, hb⟩

end SqrtThreeHelpers

end Masullo.ADIII
