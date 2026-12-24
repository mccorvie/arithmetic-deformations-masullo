module

public import Masullo.PartIII.Chapter4.EtaleComparison.HodgeTateFibre_Reduction
import Masullo.PartIII.Chapter4.EtaleComparison.HodgeTateFibre_Regularity_Imports

/-! # Regularity after reduction on the first division divisor

For Complete III.4.4.1.1, pp. 336–337. On a finite polynomial presentation,
flatness of the special fibre gives cancellation of the division factor
modulo the disc variable. Interchanging the two elements and passing to
the completion and filtered colimit gives cancellation on the reduced
intrinsic Adams algebra.
-/

public section
noncomputable section
namespace Masullo.ADIII.HTPresentation

open NumberField IsDedekindDomain CategoryTheory Limits SimplexCategory
open scoped Classical TensorProduct Simplicial nonZeroDivisors
open CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard

local notation "single₀[" A "]" => DerivedCategory.singleFunctor (ModuleCat A) 0

section Quotients
variable {A B O : Type} [CommRing A] [CommRing B] [CommRing O] [Algebra A B]

private def Saturated (B : Type) [CommRing B] [Algebra A B] (t h : A) : Prop :=
  ∀ x : B, algebraMap A B t ∣ h • x → algebraMap A B t ∣ x

private theorem regular_iff_saturated (t h : A) :
    IsSMulRegular ((A ⧸ Ideal.span {t}) ⊗[A] B) (Ideal.Quotient.mk (Ideal.span {t}) h) ↔
      Saturated B t h := by
  let I := Ideal.span {t}
  let q := Ideal.Quotient.mk I
  let e := (Ideal.quotEquivOfEq (by rw [Ideal.map_span, Set.image_singleton] :
      Ideal.span {algebraMap A B t} = I.map (algebraMap A B))).trans
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).toRingEquiv
  let p := Ideal.Quotient.mk (Ideal.span {algebraMap A B t})
  have hx (x : B) : e (p x) = (1 : A ⧸ I) ⊗ₜ[A] x := rfl
  have he (x : B) : e (p (h • x)) = q h • e (p x) := by
    rw [hx, hx, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rfl
  have hz (x : B) : e (p x) = 0 ↔ algebraMap A B t ∣ x := by
    rw [map_eq_zero_iff _ e.injective, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  constructor
  · intro hr x hx
    exact (hz x).mp (hr.right_eq_zero_of_smul ((he x).symm.trans ((hz _).mpr hx)))
  · intro hs
    apply IsSMulRegular.of_right_eq_zero_of_smul
    intro y hy
    obtain ⟨x, rfl⟩ := e.surjective y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (hz b).mpr (hs b ((hz _).mp ((he b).trans hy)))

private theorem regular_of_derived (t h : A) (ht : IsRegular t)
    (hB : IsSMulRegular B t) (Y : ModuleCat.{0} (A ⧸ Ideal.span {t}))
    (e : (derivedBaseChangeFunctor (Ideal.Quotient.mk (Ideal.span {t}))).obj
          (single₀[A].obj (ModuleCat.of A B)) ≅ single₀[A ⧸ Ideal.span {t}].obj Y)
    (hr : IsSMulRegular Y (Ideal.Quotient.mk (Ideal.span {t}) h)) :
    Saturated B t h := by
  let I := Ideal.span {t}
  let q := Ideal.Quotient.mk I
  let D := derivedExtensionScalarsGeneral.{0,0,0} q
  let X := ModuleCat.of A B
  let U := ModuleCat.extendScalars q
  let K := (CochainComplex.singleFunctor (ModuleCat A) 0).obj X
  have hi : IsIso (D.comparison.app K) := by
    apply Masullo.ADIV.PrimeComparison.isIso_quotientComparison_of_regular _ _ rfl ht
    intro i
    by_cases hj : i = 0
    · subst i
      let l := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).toLinearEquiv
      exact IsSMulRegular.of_injective l l.injective hB
    · have := ModuleCat.subsingleton_of_isZero
        (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 X i hj)
      exact fun _ _ _ ↦ Subsingleton.elim _ _
  let j := @asIso _ _ _ _ (D.comparison.app K) hi
  let i := (HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0).app X
  let k : single₀[A ⧸ I].obj (U.obj X) ≅ single₀[A ⧸ I].obj Y :=
    (j ≪≫ DerivedCategory.Q.mapIso i).symm ≪≫ e
  let u := (single₀[A ⧸ I]).preimageIso k
  exact (regular_iff_saturated t h).mp (IsSMulRegular.of_injective u.hom.hom
    (ConcreteCategory.bijective_of_isIso u.hom).1 hr)

private theorem regular_flat (t h : A) (hs : Saturated B t h)
    (f : A →+* O) (g : (A ⧸ Ideal.span {t}) →+* O) (hg : g.Flat)
    (he : g.comp (Ideal.Quotient.mk _) = f) :
    let : Algebra A O := f.toAlgebra
    IsSMulRegular (O ⊗[A] B) (f h) := by
  subst f
  let I := Ideal.span {t}
  let Q := A ⧸ I
  let : Algebra Q O := g.toAlgebra
  let : Algebra A O := (g.comp (Ideal.Quotient.mk I)).toAlgebra
  let : IsScalarTower A Q O := IsScalarTower.of_algebraMap_eq' rfl
  let : Module.Flat Q O := hg
  let e := TensorProduct.AlgebraTensorModule.cancelBaseChange A Q Q O B
  have hr := ((regular_iff_saturated t h).mpr hs).lTensor O
  have hq : IsSMulRegular (O ⊗[A] B) (Ideal.Quotient.mk I h) :=
    IsSMulRegular.of_injective e.symm e.symm.injective hr
  dsimp only
  intro x y hxy
  exact hq ((IsScalarTower.algebraMap_smul O (Ideal.Quotient.mk I h) x).symm.trans
    (hxy.trans (IsScalarTower.algebraMap_smul O (Ideal.Quotient.mk I h) y)))

end Quotients

section Finite

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable (v : HeightOneSpectrum (𝓞 F))
local notation "S" => PowerSeries (𝓞 H)
local notation "P[" ι "]" => MvPolynomial ι (PowerSeries (𝓞 H))

private theorem coeff_ne : (M.divisionFactor v 1).constantCoeff ≠ 0 := by
  rw [M.divisionFactor_constantCoeff]
  apply (map_ne_zero_iff _ (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v) ^ 0)).injective).mpr
  intro h
  have hspan := c.generates v
  rw [h, Ideal.span_singleton_zero] at hspan
  exact Ideal.map_ne_bot_of_ne_bot v.ne_bot hspan.symm

private theorem disc_regular {ι : Type} (K : Ideal P[ι]) :
    IsLeftRegular (algebraMap S (adamsEnvelope M K) PowerSeries.X) := by
  have h : IsRegular (algebraMap P[ι] (Localization (allDenoms M ι))
      (MvPolynomial.C PowerSeries.X)) := by
    rw [isRegular_iff_mem_nonZeroDivisors]
    exact IsLocalization.map_nonZeroDivisors_le (allDenoms M ι) _
      ⟨_, mem_nonZeroDivisors_iff_ne_zero.mpr (MvPolynomial.C_ne_zero.mpr
        PowerSeries.X_ne_zero), rfl⟩
  intro x y hxy
  exact Subtype.ext (h.left (congrArg Subtype.val hxy))

private theorem envelope_saturated {ι : Type} (K : Ideal P[ι])
    [Module.Flat (𝓞 H) (specialFibreEnvelope M K)] :
    Saturated (adamsEnvelope M K) (M.divisionFactor v 1) PowerSeries.X := by
  let q := toSpecialFibreEnvelope M K
  let a := algebraMap S (adamsEnvelope M K)
  let t := M.divisionFactor v 1
  have he : q (a t) = algebraMap (𝓞 H) (specialFibreEnvelope M K) t.constantCoeff := by
    have hd : PowerSeries.X ∣ t - PowerSeries.C t.constantCoeff := by
      rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]
    suffices q (a t) = q (a (PowerSeries.C t.constantCoeff)) from this
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub, Ideal.mem_span_singleton]
    exact map_dvd a hd
  rintro x ⟨y, hy⟩
  rw [Algebra.smul_def] at hy
  have hz : q (a t * y) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨x, hy.symm⟩)
  rw [map_mul, he, ← Algebra.smul_def] at hz
  have hy' : q y = 0 := (smul_eq_zero.mp hz).resolve_left (coeff_ne M v)
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hy')
  exact ⟨z, disc_regular M K (hy.trans (mul_left_comm _ _ _))⟩

private theorem modPow_regular {ι : Type} (K : Ideal P[ι])
    [Module.Flat (𝓞 H) (specialFibreEnvelope M K)] :
    IsSMulRegular (adamsEnvelopeModPow M K v 1 1)
      (Ideal.Quotient.mk (Ideal.span {M.divisionFactor v (1 : ℕ+).val ^ 1}) PowerSeries.X) := by
  let t := M.divisionFactor v (1 : ℕ+).val ^ 1
  have hs : Saturated (adamsEnvelope M K) t PowerSeries.X := by
    simp only [t, pow_one]
    exact envelope_saturated M v K
  let p := Ideal.Quotient.mk (Ideal.span {algebraMap S (adamsEnvelope M K) t})
  let q := Ideal.Quotient.mk (Ideal.span {M.divisionFactor v (1 : ℕ+).val ^ 1})
  have hm : algebraMap (S ⧸ Ideal.span {M.divisionFactor v (1 : ℕ+).val ^ 1})
      (adamsEnvelopeModPow M K v 1 1) (q PowerSeries.X) =
      p (algebraMap S (adamsEnvelope M K) PowerSeries.X) := by rfl
  apply IsSMulRegular.of_right_eq_zero_of_smul
  intro x hx
  rw [Algebra.smul_def, hm] at hx
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span
    {algebraMap S (adamsEnvelope M K) t}) x
  have h : p ((PowerSeries.X : S) • b) = 0 := by
    rw [Algebra.smul_def]
    exact hx
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
    (hs b (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h))))

private theorem completion_saturated {R ι : Type} [CommRing R] [Algebra (𝓞 H) R] [Finite ι]
    (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R) (hu : Function.Surjective (presentationMap H u)) :
    Saturated (factorialCompletion M (RingHom.ker (presentationMap H u))
      (presentationMap_ker_mem_h (H := H) u)) (M.divisionFactor v 1) PowerSeries.X := by
  let K := RingHom.ker (presentationMap H u)
  let hh := presentationMap_ker_mem_h (H := H) u
  let t := M.divisionFactor v (1 : ℕ+).val
  have ht : IsRegular (t ^ 1) :=
    IsRegular.of_ne_zero (pow_ne_zero _ (fun h => coeff_ne M v
      ((congrArg PowerSeries.constantCoeff h).trans (map_zero _))))
  have hr : IsSMulRegular (factorialCompletion M K hh) (t ^ 1) := by
    rw [pow_one]
    exact LubinTateRegularity.factorialCompletion_divisionFactor_regular M K hh v 1
  let : Module.Flat (𝓞 H) (specialFibreEnvelope M K) := specialFibreEnvelope_flat M hR u hu
  obtain ⟨e⟩ := (factorialCompletion_derivedMod_divisionFactor_pow M hR u hu v 1 1 le_rfl).2
  have h := regular_of_derived (t ^ 1) PowerSeries.X ht hr
    (ModuleCat.of (S ⧸ Ideal.span {M.divisionFactor v (1 : ℕ+).val ^ 1}) (adamsEnvelopeModPow M K v 1 1)) e
    (modPow_regular M v K)
  rw [pow_one] at h
  exact h

end Finite

section Filtered

variable {A R : Type} [CommRing A]

private theorem saturated_colimit (D : Finset R ⥤ CommAlgCat.{0} A)
    (t h : A) (U : Finset R) (hs : ∀ j, U ⊆ j → Saturated (D.obj j) t h) :
    Saturated (↑(colimit D : CommAlgCat.{0} A)) t h := by
  let G := (commAlgCatEquivUnder (CommRingCat.of A)).functor ⋙ Under.forget _ ⋙ forget CommRingCat
  let C := G.mapCocone (colimit.cocone D)
  have hC : IsColimit C := isColimitOfPreserves G (colimit.isColimit D)
  rintro x ⟨y, he⟩
  rw [← Algebra.smul_def] at he
  obtain ⟨i, x', rfl⟩ := Types.jointly_surjective_of_isColimit hC x
  obtain ⟨j, y', rfl⟩ := Types.jointly_surjective_of_isColimit hC y
  let xᵢ : D.obj i := x'
  let yⱼ : D.obj j := y'
  have hxy : C.ι.app i (h • xᵢ) = C.ι.app j (t • yⱼ) :=
    ((colimit.ι D i).hom.toLinearMap.map_smul h x').trans
      (he.trans ((colimit.ι D j).hom.toLinearMap.map_smul t y').symm)
  obtain ⟨k, f, g, hk⟩ := (Types.FilteredColimit.isColimit_eq_iff _ hC).mp hxy
  let L := k ∪ U
  let u : k ⟶ L := homOfLE Finset.subset_union_left
  have hL : (D.map (f ≫ u)).hom (h • xᵢ) = (D.map (g ≫ u)).hom (t • yⱼ) := by
    rw [D.map_comp, D.map_comp]
    exact congrArg (D.map u).hom hk
  rw [map_smul, map_smul, Algebra.smul_def t] at hL
  obtain ⟨z, hz⟩ := hs L Finset.subset_union_right _ ⟨_, hL⟩
  refine ⟨(colimit.ι D L).hom z, ?_⟩
  have hz' := congrArg (colimit.ι D L).hom hz
  rw [map_mul, AlgHom.commutes] at hz'
  exact (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (colimit.w D (f ≫ u))) xᵢ).symm.trans hz'

private theorem saturated_iso {B C : CommAlgCat.{0} A} (e : B ≅ C) (t h : A)
    (hs : Saturated C t h) : Saturated B t h := by
  rintro x ⟨y, hy⟩
  have hxy := congrArg e.hom.hom hy
  rw [map_smul, map_mul, AlgHom.commutes] at hxy
  obtain ⟨z, hz⟩ := hs _ ⟨_, hxy⟩
  obtain ⟨b, rfl⟩ := (ConcreteCategory.bijective_of_isIso e.hom).2 z
  refine ⟨b, (ConcreteCategory.bijective_of_isIso e.hom).1 ?_⟩
  change e.hom.hom x = e.hom.hom _
  rw [map_mul, AlgHom.commutes]
  exact hz

end Filtered

section Intrinsic

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable (v : HeightOneSpectrum (𝓞 F))
local notation "S" => PowerSeries (𝓞 H)

private theorem generating {R : Type} [CommRing R] [Algebra (𝓞 H) R] (U V : Finset R)
    (hu : Algebra.adjoin (𝓞 H) (U : Set R) = ⊤) (h : U ⊆ V) (n : ℕ) :
    Function.Surjective (presentationMap H fun p : Fin (n + 1) × V ↦ p.2.val) := by
  let u := fun p : Fin (n + 1) × V ↦ p.2.val
  have hgen : Algebra.adjoin (𝓞 H) (Set.range u) = ⊤ :=
    top_unique (hu ▸ Algebra.adjoin_mono (fun x hx => ⟨(0, ⟨x, h hx⟩), rfl⟩ :
      (U : Set R) ⊆ Set.range u))
  intro y
  have hy : y ∈ (⊤ : Subalgebra (𝓞 H) R) := trivial
  rw [← hgen, Algebra.adjoin_range_eq_range_aeval] at hy
  obtain ⟨p, hp⟩ := hy
  refine ⟨MvPolynomial.map PowerSeries.C p, ?_⟩
  rw [← hp, presentationMap, MvPolynomial.eval₂Hom_map_hom]
  simp only [MvPolynomial.coe_eval₂Hom]
  have hc : ((algebraMap (𝓞 H) R).comp PowerSeries.constantCoeff).comp
      (PowerSeries.C (R := 𝓞 H)) = algebraMap (𝓞 H) R := by
    ext b
    simp only [RingHom.comp_apply, PowerSeries.constantCoeff_C]
  rw [hc]
  rfl

/-- A finite set of algebra generators gives a surjective disc presentation. -/
theorem stageSurjective {R : Type} [CommRing R] [Algebra (𝓞 H) R] (U : Finset R)
    (hU : Algebra.adjoin (𝓞 H) (U : Set R) = ⊤) :
    Function.Surjective (presentationMap H (fun p : Fin 1 × U => p.2.val)) :=
  generating U U hU (Finset.Subset.refl _) 0

/-- The division factor is regular on the space of edges at each finite stage. -/
theorem stageRegular (R : CommAlgCat.{0} (𝓞 H)) (U : Finset R) :
    IsSMulRegular (((adamsCosimplicialDiagram M R).obj U).obj ⦋1⦌) (M.divisionFactor v 1) := by
  have hU := congrArg (fun X ↦ X.obj ⦋1⦌) (adamsCosimplicialDiagram_obj M R U)
  exact (congrArg (fun X : CommAlgCat S ↦ IsSMulRegular X (M.divisionFactor v 1))
    (hU.trans (adamsCosimplicial_obj M R U ⦋1⦌))).mpr
      (LubinTateRegularity.factorialCompletion_divisionFactor_regular M _ _ v 1)

private theorem intrinsic_saturated (R : CommAlgCat.{0} (𝓞 H))
    (hR : Algebra.Smooth (𝓞 H) R) (n : ℕ) :
    Saturated (((adamsCosimplicialFunctor M).obj R).obj ⦋n⦌) (M.divisionFactor v 1)
      PowerSeries.X := by
  obtain ⟨U, hU⟩ := Algebra.FiniteType.out (R := 𝓞 H) (A := R)
  let ev := (evaluation SimplexCategory (CommAlgCat.{0} S)).obj ⦋n⦌
  rw [adamsCosimplicialFunctor_obj]
  apply saturated_iso (preservesColimitIso ev (adamsCosimplicialDiagram M R))
  apply saturated_colimit _ _ _ U
  intro V h
  have hV := congrArg (fun X ↦ X.obj ⦋n⦌) (adamsCosimplicialDiagram_obj M R V)
  exact (congrArg (fun X : CommAlgCat S ↦ Saturated X (M.divisionFactor v 1) PowerSeries.X)
    (hV.trans (adamsCosimplicial_obj M R V ⦋n⦌))).mpr
      (completion_saturated M v hR _ (generating U V hU h n))

variable {O T : Type} [CommRing O] [CommRing T] [Algebra O T]

private theorem uniformizer_dvd (f : S →+* O) (hf : f (M.divisionFactor v 1) = 0) :
    f (PowerSeries.C (c.pi v)) ∣ f PowerSeries.X ^ v.asIdeal.absNorm := by
  have hd : PowerSeries.C (c.pi v) ∣
      M.globalFrobenius v PowerSeries.X - PowerSeries.X ^ v.asIdeal.absNorm := by
    have h := formalAdams_frobenius M v PowerSeries.X
    rwa [IsScalarTower.algebraMap_eq (𝓞 F) (𝓞 H), ← Ideal.map_map, ← c.generates,
      Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at h
  have ht : f (M.firstDivisionFactor v) = 0 := by
    rw [IntegralModel.divisionFactor, pow_zero] at hf
    exact hf
  have h := map_dvd f hd
  rwa [M.globalFrobenius_X, ← M.X_mul_firstDivisionFactor, map_sub, map_mul,
    ht, mul_zero, zero_sub, map_pow, dvd_neg] at h

private theorem chart_regular {A : SimplexCategory ⥤ CommAlgCat.{0} O}
    (c₀ : Chart A T) (π : O) (n : SimplexCategory) (hr : IsSMulRegular (A.obj n) π) :
    IsSMulRegular (c₀.diagram.obj n) (algebraMap O T π) := by
  intro x y he
  dsimp only at he
  rw [Algebra.smul_def, Algebra.smul_def] at he
  let x₀ : A.obj n := x
  let y₀ : A.obj n := y
  change c₀.action n (algebraMap O T π) * x₀ =
    c₀.action n (algebraMap O T π) * y₀ at he
  rw [AlgHom.commutes, ← Algebra.smul_def, ← Algebra.smul_def] at he
  exact hr he

/-- Paper: Complete III.4.4.1.1, pp. 336–337. The scale acts injectively on
every reduced simplex, for any compatible chart action. -/
theorem reducedRegular (R : CommAlgCat.{0} (𝓞 H)) (hR : Algebra.Smooth (𝓞 H) R)
    (f : S →+* O) (hf : f (M.divisionFactor v 1) = 0)
    (hflat : ∃ g : (S ⧸ Ideal.span {M.divisionFactor v 1}) →+* O,
      g.Flat ∧ g.comp (Ideal.Quotient.mk _) = f)
    (c₀ : Chart (reduce f ((adamsCosimplicialFunctor M).obj R)) T) (n : ℕ) :
    IsSMulRegular (c₀.diagram.obj ⦋n⦌) (algebraMap O T (f (PowerSeries.C (c.pi v)))) := by
  obtain ⟨g, hg, e⟩ := hflat
  apply chart_regular
  have hr : IsSMulRegular ((reduce f ((adamsCosimplicialFunctor M).obj R)).obj ⦋n⦌)
      (f PowerSeries.X) :=
    regular_flat _ _ (intrinsic_saturated M v R hR n) f g hg e
  have h := hr.pow v.asIdeal.absNorm
  obtain ⟨k, hk⟩ := uniformizer_dvd M v f hf
  rw [hk] at h
  exact (IsSMulRegular.mul_iff.mp h).1

end Intrinsic

end Masullo.ADIII.HTPresentation
