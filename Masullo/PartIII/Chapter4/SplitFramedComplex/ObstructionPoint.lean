module

public import Masullo.PartIII.Chapter4.DecalageComparison
import Masullo.PartIII.Chapter4.SplitFramedComplex.ObstructionPoint_Imports

/-! The point case of Complete Proposition III.4.6.2.1, p. 360. -/

public section
noncomputable section

namespace Masullo.ADIII.ObstructionTransport

open NumberField IsDedekindDomain CategoryTheory Limits Pretriangulated
open Masullo.ADII.Higher Masullo.ADII.Scholze
open CochainComplex.DerivedExtensionScalars FormalGroupDerivativeAux

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

section Point

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

private theorem linearPart_zero_bijective (ch : FramedChart H) :
    Function.Bijective (linearPart M ch.pres 0) := by
  let R := ch.ring.obj
  let e := exteriorPower.zeroEquiv R (KaehlerDifferential (𝓞 H) R)
  have read (u : dividedDiffCochains M R ch.dim 0) :
      e (linearPart M ch.pres 0 u) = dividedDiffCochainsCoeff M u Fin.elim0 := by
    rw [linearPart_def, Fintype.sum_unique]
    change e (_ • exteriorPower.ιMulti R 0 _) = _
    rw [map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]
    exact congrArg (dividedDiffCochainsCoeff M u) (Subsingleton.elim _ _)
  constructor
  · intro x y h
    apply dividedDiffCochains_ext
    intro I
    rw [Subsingleton.elim I Fin.elim0, ← read, ← read, h]
  · intro y
    obtain ⟨u, hu⟩ := dividedDiffCochainsCoeff_deg0_surjective M (l := ch.dim) (e y)
    exact ⟨u, e.injective ((read u).trans hu)⟩

private theorem linearPart_point_bijective (n : ℕ) :
    Function.Bijective (linearPart M (polynomialChart H 0).pres n) := by
  cases n with
  | zero => exact linearPart_zero_bijective M _
  | succ n =>
    have h : Subsingleton (dividedDiffCochains M (polynomialChart H 0).ring.obj 0 (n+1)) := by
      constructor
      intro x y
      apply dividedDiffCochains_ext
      intro I
      exact ((I 0).2 (Subsingleton.elim _ _)).elim
    let R := MvPolynomial (Fin 0) (𝓞 H)
    let b := (KaehlerDifferential.mvPolynomialBasis (𝓞 H) (Fin 0)).exteriorPower (n+1)
    let e := (b.reindex Set.powersetCard.ofFinEmbEquiv.symm).equivFun
    have : IsEmpty (Fin (n+1) ↪o Fin 0) := ⟨fun i ↦ Fin.elim0 (i 0)⟩
    exact ⟨fun _ _ _ ↦ h.elim _ _, fun y ↦ ⟨0, e.injective (Subsingleton.elim _ _)⟩⟩

private theorem linearPart_point_iso (ψ : frameDividedComplex M (polynomialChart H 0) ⟶
    KaehlerDifferential.deRhamComplex (𝓞 H) (polynomialChart H 0).ring.obj)
    (hψ : IsLinearPartMap M (polynomialChart H 0) ψ) : IsIso ψ := by
  let ch := polynomialChart H 0
  have hn (n : ℕ) : IsIso (ψ.f n) := by
    let i := eqToIso (frameDividedComplex_X M ch n).symm
    rw [← isIso_comp_left_iff i.hom, ConcreteCategory.isIso_iff_bijective]
    exact (congrArg Function.Bijective (show (fun x ↦ (i.hom ≫ ψ.f n) x) = linearPart M ch.pres n from
      funext (((isLinearPartMap_def M _ _).mp hψ) n))).mpr (linearPart_point_bijective M n)
  exact HomologicalComplex.Hom.isIso_of_components _

private theorem epsilon_point_iso (G : DeformedDeRhamAlgebraModel M) :
    IsIso ((exists_specialFibre_deRham_comparison M G).choose.app (polynomialChart H 0).ring) := by
  obtain ⟨ψ, hψ, e⟩ :=
    (exists_specialFibre_deRham_comparison M G).choose_spec (polynomialChart H 0)
  have := linearPart_point_iso M ψ hψ
  have h : IsIso (HomologicalComplex.extendMap ψ ComplexShape.embeddingUpNat) :=
    (ComplexShape.embeddingUpNat.extendFunctor _).map_isIso ψ
  have hr := (moduleCatLift (𝓞 H)).mapDerivedCategory.map_isIso
    (DerivedCategory.Q.map (HomologicalComplex.extendMap ψ ComplexShape.embeddingUpNat))
  have hi := @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ (canonicalDiagonal M G (polynomialChart H 0)).isIso_hom hr e
  exact @IsIso.of_isIso_comp_left _ _ _ _ _
    ((derivedModHLift (𝓞 H)).map (siteOnAffinesIso M G (polynomialChart H 0).ring).inv)
    _ ((derivedModHLift (𝓞 H)).map_isIso (siteOnAffinesIso M G (polynomialChart H 0).ring).inv) hi

end Point

section Completion

-- Use the outer Koszul cone in the pair tower. As in DeformedDeRham,
-- its defining scalar kills both outside arrows, so its square kills the cone.
open CochainComplex in
private theorem scalar_cone_smul_zero {A : Type 1} [CommRing A] (a : A) (K : CochainComplex (ModuleCat.{1} A) ℤ) (n : ℕ) :
    (a ^ ((n + 1) + (n + 1))) • 𝟙 (DerivedCategory.Q.obj (derivedElemStage a K n)) = 0 := by
  let b := a ^ (n + 1)
  let T := (DerivedCategory.Q (C := ModuleCat.{1} A)).mapTriangle.obj (mappingCone.triangle (b • 𝟙 K))
  have hT := DerivedCategory.mappingCone_triangle_distinguished (b • 𝟙 K)
  have h₁ : T.mor₁ = b • 𝟙 T.obj₁ := by
    change (DerivedCategory.Q (C := ModuleCat.{1} A)).map (b • 𝟙 K) = b • 𝟙 _
    rw [Functor.Linear.map_smul, CategoryTheory.Functor.map_id]
    rfl
  have h₂ : b • T.mor₂ = 0 := by
    have h₀ := comp_distTriang_mor_zero₁₂ T hT
    rw [h₁, Linear.smul_comp, Category.id_comp] at h₀
    exact h₀
  have h₃ : b • T.mor₃ = 0 := by
    have h₀ := comp_distTriang_mor_zero₃₁ T hT
    rw [h₁, Functor.Linear.map_smul, CategoryTheory.Functor.map_id, Linear.comp_smul, Category.comp_id] at h₀
    exact h₀
  obtain ⟨s, hs⟩ := T.coyoneda_exact₃ hT (b • 𝟙 T.obj₃)
    (by rw [Linear.smul_comp, Category.id_comp, h₃])
  rw [pow_add]
  change (b * b) • 𝟙 T.obj₃ = 0
  rw [mul_smul, hs, ← Linear.comp_smul, h₂, comp_zero]

private theorem scalar_cone_complete {A : Type 1} [CommRing A] (a : A) (K : CochainComplex (ModuleCat.{1} A) ℤ) (n : ℕ) :
    IsDerivedCompleteAt (DerivedCategory.Q.obj (derivedElemStage a K n)) a := by
  apply isDerivedCompleteAt_of_isNilpotent
  refine ⟨(n + 1) + (n + 1), End.ext ?_⟩
  rw [smul_id_pow, End.zero_asHom]
  exact scalar_cone_smul_zero a K n

private theorem pair_complete {A : Type 1} [CommRing A]
    (a b : A) (K : CochainComplex (ModuleCat.{1} A) ℤ) :
    IsDerivedCompleteAt (DerivedCategory.Q.obj (derivedPairCompletion a b K)) b := by
  have : PreservesLimitsOfShape (Discrete ℕ) (DerivedCategory.Q (C := ModuleCat.{1} A)) :=
    Stacks.DerivedProducts.preservesLimitsOfShape_Q
  have hp : IsDerivedCompleteAt (DerivedCategory.Q.obj (∏ᶜ derivedPairStage a b K)) b :=
    (DerivedCompleteRecurrence.isDerivedCompleteAt_iff_of_iso
      (PreservesProduct.iso DerivedCategory.Q (derivedPairStage a b K)) b).mpr
        (isDerivedCompleteAt_pi (D := fun n ↦ DerivedCategory.Q.obj (derivedPairStage a b K n))
          fun n ↦ scalar_cone_complete b (derivedElemStage a K n) n)
  exact isDerivedCompleteAt_of_distTriang
    (DerivedCategory.mappingCocone_triangle_distinguished (derivedPairOneMinusShift a b K)) hp hp

private theorem completed_isComplete {H : Type} [Field H] [NumberField H]
    {w : HeightOneSpectrum (𝓞 H)} {π : w.adicCompletionIntegers H} (cc : CompletionCalculus w π)
    (K : DerivedCategory (ModuleCat.{1} (ULift.{1} (PowerSeries (𝓞 H))))) :
    IsDerivedCompleteAt (cc.Λ.obj K) (ULift.up.{1} (PowerSeries.X (R := w.adicCompletionIntegers H))) := by
  let e := cc.Λ.mapIso (DerivedCategory.Q.objObjPreimageIso K).symm ≪≫
    cc.Λ_obj (DerivedCategory.Q.objPreimage K)
  apply (DerivedCompleteRecurrence.isDerivedCompleteAt_iff_of_iso e _).mpr
  rw [completedAtPlace_def]
  exact pair_complete _ _ _

-- Principal reduction on the lifted coefficient ring. This is the
-- multiplication triangle argument of FormalGroupDerivative at ULift S.
variable {A B : Type 1} [CommRing A] [CommRing B] (q : A →+* B)

private theorem scalar_iso (h : A) (hsur : Function.Surjective q) (hker : RingHom.ker q = Ideal.span {h})
    (hr : IsRegular h) (Z : DerivedCategory (ModuleCat.{1} A))
    (hz : IsZero ((totalDerivedExtensionScalars.{1,1,0} q).functor.obj Z)) :
    IsIso (h • 𝟙 Z) := by
  let D := totalDerivedExtensionScalars.{1,1,0} q
  obtain ⟨P, p, hP, hf, hqp, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{1,1}
    (DerivedCategory.Q.objPreimage Z)
  let e : DerivedCategory.Q.obj P ≅ Z :=
    asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso Z
  let E := (ModuleCat.extendScalars.{1,1,1} q).mapHomologicalComplex (ComplexShape.up ℤ)
  let U := ModuleCat.restrictScalars.{1} q
  let u : P ⟶ (U.mapHomologicalComplex _).obj (E.obj P) :=
    { f := fun i ↦ (fibreAdjUnit q).app (P.X i)
      comm' := fun i j _ ↦ ((fibreAdjUnit q).naturality (P.d i j)).symm }
  have w : (h • 𝟙 P) ≫ u = 0 := by
    ext i : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun x ↦
      ((fibre_unit_exact q h hsur hker (P.X i)).1 _).mpr ⟨x, rfl⟩)
  have hs : (ShortComplex.mk _ _ w).ShortExact := by
    refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i ↦ ?_
    obtain ⟨hex, he⟩ := fibre_unit_exact q h hsur hker (P.X i)
    have := hf i
    have hi : IsSMulRegular (P.X i) h := Module.Flat.isSMulRegular_of_isRegular hr
    exact ModuleCat.shortComplex_shortExact _ hex hi he
  have hi := D.comparison_isIso_of_kFlat P hP
  have hEP : IsZero (DerivedCategory.Q.obj (E.obj P)) :=
    hz.of_iso (D.functor.mapIso e.symm ≪≫ asIso (D.comparison.app P)).symm
  have hC : IsZero (DerivedCategory.Q.obj ((U.mapHomologicalComplex _).obj (E.obj P))) :=
    (U.mapDerivedCategory.map_isZero hEP).of_iso (U.mapDerivedCategoryFactors.app _).symm
  have hmul : IsIso (DerivedCategory.Q.map (h • 𝟙 P)) :=
    ((DerivedCategory.triangleOfSES hs).isZero₃_iff_isIso₁
      (DerivedCategory.triangleOfSES_distinguished hs)).mp hC
  rw [Functor.map_smul, DerivedCategory.Q.map_id] at hmul
  rw [← isIso_comp_left_iff e.hom, Linear.comp_smul, Category.comp_id,
    ← Category.id_comp e.hom, ← Linear.smul_comp]
  exact IsIso.comp_isIso' hmul e.isIso_hom

private theorem complete_iso (h : A) (hsur : Function.Surjective q) (hker : RingHom.ker q = Ideal.span {h})
    (hr : IsRegular h) {K L : DerivedCategory (ModuleCat.{1} A)} (φ : K ⟶ L)
    (hk : IsDerivedCompleteAt K h) (hl : IsDerivedCompleteAt L h)
    (hφ : IsIso ((totalDerivedExtensionScalars.{1,1,0} q).functor.map φ)) : IsIso φ := by
  let D := totalDerivedExtensionScalars.{1,1,0} q
  obtain ⟨Z, a, b, ht⟩ := distinguished_cocone_triangle φ
  let T := Triangle.mk φ a b
  have hz : IsZero (D.functor.obj Z) :=
    (D.functor.mapTriangle.obj T).isZero₃_of_isIso₁ (D.functor.map_distinguished T ht) hφ
  have hc : IsDerivedCompleteAt Z h :=
    isDerivedCompleteAt_of_distTriang (rot_of_distTriang _ (rot_of_distTriang T ht))
      (isDerivedCompleteAt_map (CategoryTheory.shiftFunctor _ (1 : ℤ)) _ _ hk)
      (isDerivedCompleteAt_map (CategoryTheory.shiftFunctor _ (1 : ℤ)) _ _ hl)
  have : IsIso (h • 𝟙 Z) := scalar_iso q h hsur hker hr Z hz
  have hbij : Function.Bijective (fun g : Z ⟶ Z ↦ (h • 𝟙 Z) ≫ g) :=
    ⟨fun _ _ e ↦ (cancel_epi _).mp e,
      fun g ↦ ⟨inv (h • 𝟙 Z) ≫ g, IsIso.hom_inv_id_assoc _ _⟩⟩
  apply (T.isZero₃_iff_isIso₁ ht).mp
  exact (IsZero.iff_id_eq_zero Z).mpr
    (DerivedComplete.eq_zero_of_isDerivedCompleteAt_of_bijective hc hbij (𝟙 _))

end Completion

section CompletedPoint

variable (B : Type) [CommRing B]

private theorem point_lift_q_surjective :
    Function.Surjective (uliftRingHom (PowerSeries.constantCoeff (R := B))) :=
  fun x => ⟨ULift.up (PowerSeries.C x.down), ULift.ext (PowerSeries.constantCoeff_C _)⟩

private theorem point_lift_q_kernel :
    RingHom.ker (uliftRingHom (PowerSeries.constantCoeff (R := B))) =
      Ideal.span {ULift.up (PowerSeries.X (R := B))} := by
  ext x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := PowerSeries.X_dvd_iff.mpr (congrArg ULift.down hx)
    exact ⟨ULift.up y, ULift.ext hy⟩
  · rintro ⟨y, rfl⟩
    apply ULift.ext
    change PowerSeries.constantCoeff (PowerSeries.X * y.down) = 0
    rw [map_mul, PowerSeries.constantCoeff_X, zero_mul]

private theorem point_lift_h_regular :
    IsRegular (ULift.up (PowerSeries.X (R := B)) : ULift.{1} (PowerSeries B)) := by
  apply isLeftRegular_iff_isRegular.mp
  intro x y h
  exact ULift.ext (PowerSeries.X_mul_cancel (congrArg ULift.down h))

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {w : HeightOneSpectrum (𝓞 H)} {π : w.adicCompletionIntegers H}

/-- Paper: Complete Proposition III.4.6.2.1, p. 360. The prescribed comparison on
the point is invertible modulo h by the empty coefficient computation. On the
completed objects this already implies invertibility by derived Nakayama. -/
theorem point_iso (cc : CompletionCalculus w π) :
    let X : PolynomialAlg (𝓞 H) := ⟨0⟩
    let chart := fun P : PolynomialAlg (𝓞 H) ↦ polynomialChart H P.dim
    ∀ f : (completedSiteFunctor M cc polynomialAlgebraFunctor).obj X ⟶
      completedFramedObj M cc chart X,
      (derivedModHLift (w.adicCompletionIntegers H)).map f ≫
        (completedReduction M cc polynomialAlgebraFunctor chart (fun _ ↦ rfl) X).hom =
        (completedEpsilon M cc polynomialAlgebraFunctor).app X → IsIso f := by
  intro X chart f hf
  let V := w.adicCompletionIntegers H
  have he : IsIso ((completedEpsilon M cc polynomialAlgebraFunctor).app X) := by
    let R := (polynomialChart H 0).ring
    have hi := epsilon_point_iso M (chosenSiteModel M)
    exact IsIso.comp_isIso' (cc.reduce.app ((siteOnAffines M (chosenSiteModel M)).obj R)).isIso_hom
      (cc.ΛB.map_isIso ((exists_specialFibre_deRham_comparison M (chosenSiteModel M)).choose.app R))
  have hr : IsIso ((derivedModHLift V).map f) := IsIso.of_isIso_fac_right hf
  exact complete_iso _ _ (point_lift_q_surjective V) (point_lift_q_kernel V)
    (point_lift_h_regular V) f
    (completed_isComplete cc ((siteOnAffines M (chosenSiteModel M)).obj (polynomialChart H 0).ring))
    (completed_isComplete cc (chartFramedComplex M (polynomialChart H 0))) hr

end CompletedPoint

section Specialization

variable {V O : Type} [CommRing V] [CommRing O] (f : PowerSeries V →+* O) (J : Ideal O)

private theorem residue_comp (h : f PowerSeries.X ∈ J) :
    (uliftRingHom (Ideal.Quotient.mk J)).comp (uliftRingHom f) =
      (uliftRingHom (((Ideal.Quotient.mk J).comp f).comp PowerSeries.C)).comp
        (uliftRingHom (PowerSeries.constantCoeff (R := V))) := by
  ext x
  change Ideal.Quotient.mk J (f x.down) =
    Ideal.Quotient.mk J (f (PowerSeries.C (PowerSeries.constantCoeff x.down)))
  apply sub_eq_zero.mp
  rw [← map_sub, ← map_sub]
  obtain ⟨y, hy⟩ := PowerSeries.X_dvd_iff.mpr
    (show PowerSeries.constantCoeff (x.down - PowerSeries.C (PowerSeries.constantCoeff x.down)) = 0
      by rw [map_sub, PowerSeries.constantCoeff_C, sub_self])
  rw [hy, map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr h, zero_mul]

/-- Degree zero after passing from the coefficient ring to the residue ring,
viewed over the intermediate fibre ring. -/
@[expose] def residueFunctor :
    DerivedCategory (ModuleCat.{1} (ULift.{1} V)) ⥤ ModuleCat.{1} (ULift.{1} O) :=
  (totalDerivedExtensionScalars.{1,1,0}
    (uliftRingHom (((Ideal.Quotient.mk J).comp f).comp PowerSeries.C))).functor ⋙
    (ModuleCat.restrictScalars.{1} (uliftRingHom (Ideal.Quotient.mk J))).mapDerivedCategory ⋙
      DerivedCategory.homologyFunctor (ModuleCat.{1} (ULift.{1} O)) 0

/-- The quotient unit followed by composition of derived base changes. Thus
specialization of fibre cohomology is natural even for maps defined only in
the derived category, and factors through the reduction modulo the parameter. -/
def specialize (h : f PowerSeries.X ∈ J) :
    (totalDerivedExtensionScalars.{1,1,0} (uliftRingHom f)).functor ⋙
      DerivedCategory.homologyFunctor (ModuleCat.{1} (ULift.{1} O)) 0 ⟶
    derivedModHLift V ⋙ residueFunctor f J := by
  let q := uliftRingHom (Ideal.Quotient.mk J)
  let b := uliftRingHom (((Ideal.Quotient.mk J).comp f).comp PowerSeries.C)
  let c := uliftRingHom (PowerSeries.constantCoeff (R := V))
  let L := (totalDerivedExtensionScalars.{1,1,0} (uliftRingHom f)).functor
  let H := DerivedCategory.homologyFunctor (ModuleCat.{1} (ULift.{1} O)) 0
  let U := (ModuleCat.restrictScalars.{1} q).mapDerivedCategory ⋙ H
  let i : L ⋙ (totalDerivedExtensionScalars.{1,1,0} q).functor ≅
      derivedModHLift V ⋙ (totalDerivedExtensionScalars.{1,1,0} b).functor :=
    totalDerivedExtensionScalarsComp (uliftRingHom f) q ≪≫
      eqToIso (congrArg (fun g ↦ (totalDerivedExtensionScalars.{1,1,0} g).functor)
        (residue_comp f J h)) ≪≫ (totalDerivedExtensionScalarsComp c b).symm
  exact Functor.whiskerLeft L (Functor.whiskerRight (fibreDerivedUnit q) H) ≫
    Functor.whiskerRight i.hom U

end Specialization

section Detection

open CochainComplex HomologicalComplex

variable {A B : Type 1} [CommRing A] [CommRing B]

private theorem cone_lift (a : A) {K L : CochainComplex (ModuleCat.{1} A) ℤ}
    (u : K ⟶ L) (ha : a • 𝟙 L = 0) :
    ∃ v : derivedElemStage a K 0 ⟶ L,
      mappingCone.inr (a ^ (0 + 1) • 𝟙 K) ≫ v = u := by
  have h : (a ^ (0 + 1) • 𝟙 K) ≫ u = 0 := by
    rw [pow_one, Linear.smul_comp, Category.id_comp, ← Category.comp_id u,
      ← Linear.comp_smul, ha, comp_zero]
  refine ⟨mappingCone.desc _ 0 u ?_, mappingCone.inr_desc ..⟩
  rw [h, HomComplex.δ_zero, HomComplex.Cochain.ofHom_zero]

private theorem pair_lift (a b : A) {K L : CochainComplex (ModuleCat.{1} A) ℤ}
    (u : K ⟶ L) (ha : a • 𝟙 L = 0) (hb : b • 𝟙 L = 0) :
    ∃ v : derivedPairCompletion a b K ⟶ L, derivedPairCompletionMap a b K ≫ v = u := by
  obtain ⟨v, hv⟩ := cone_lift a u ha
  obtain ⟨w, hw⟩ := cone_lift b v hb
  obtain ⟨h, he⟩ := derivedPairCompletionMap_lift a b K
  refine ⟨mappingCocone.fst (derivedPairOneMinusShift a b K) ≫
    Pi.π (derivedPairStage a b K) 0 ≫ w, ?_⟩
  erw [he, ← Category.assoc, mappingCocone.lift_fst, ← Category.assoc, Pi.lift_comp_π,
    Category.assoc, hw, hv]

private theorem detect (q : A →+* B) {K : DerivedCategory (ModuleCat.{1} A)}
    {Z : DerivedCategory (ModuleCat.{1} B)}
    (u : K ⟶ (ModuleCat.restrictScalars.{1} q).mapDerivedCategory.obj Z)
    (hu : (DerivedCategory.homologyFunctor (ModuleCat.{1} A) 0).map u ≠ 0) :
    ¬ IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{1} B) 0).obj
      ((totalDerivedExtensionScalars.{1,1,0} q).functor.obj K)) := by
  intro hz
  let L := totalDerivedExtensionScalars.{1,1,0} q
  let R := ModuleCat.restrictScalars.{1} q
  let H := DerivedCategory.homologyFunctor (ModuleCat.{1} A) 0
  let adj := @derivedExtensionScalarsAdjunction.{1,1,0} A B _ _ q _ _ L.functor L.comparison L.isLeftDerived
  have h : IsZero (H.obj (R.mapDerivedCategory.obj (L.functor.obj K))) :=
    (R.map_isZero hz).of_iso ((R.mapDerivedCategoryHomologyIso 0).app _)
  obtain ⟨f, hf⟩ := (adj.homEquiv K Z).surjective u
  apply hu
  rw [← hf, adj.homEquiv_unit, Functor.map_comp]
  rw [h.eq_of_tgt (H.map (adj.unit.app K)) 0, zero_comp]

private theorem detect_pair (q : A →+* B) (a b : A)
    (K : CochainComplex (ModuleCat.{1} A) ℤ)
    (h₀ : K.d (-1) 0 = 0) (h₁ : K.d 0 1 = 0)
    (Y : ModuleCat.{1} B) (u : K.X 0 ⟶ (ModuleCat.restrictScalars q).obj Y)
    (hu : u ≠ 0) (ha : q a • 𝟙 Y = 0) (hb : q b • 𝟙 Y = 0) :
    ¬ IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{1} B) 0).obj
      ((totalDerivedExtensionScalars.{1,1,0} q).functor.obj
        (DerivedCategory.Q.obj (derivedPairCompletion a b K)))) := by
  let R := ModuleCat.restrictScalars.{1} q
  let X := R.obj Y
  let S := HomologicalComplex.single (ModuleCat.{1} A) (ComplexShape.up ℤ) 0
  let L := S.obj X
  have hann (s : A) (hs : q s • 𝟙 Y = 0) : s • 𝟙 L = 0 := by
    have hs' : s • 𝟙 X = 0 := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact ConcreteCategory.congr_hom hs x
    change s • 𝟙 (S.obj X) = 0
    rw [← S.map_id, ← Functor.Linear.map_smul, hs', S.map_zero]
  have h : ∀ i, (ComplexShape.up ℤ).Rel i 0 → K.d i 0 ≫ u = 0 := by
    intro i hi
    change i + 1 = 0 at hi
    rw [show i = -1 by omega, h₀, zero_comp]
  let f : K ⟶ L := mkHomToSingle u h
  obtain ⟨v, hv⟩ := pair_lift a b f (hann a ha) (hann b hb)
  let e := (R.mapDerivedCategorySingleFunctor 0).app Y ≪≫
    (DerivedCategory.singleFunctorIsoCompQ _ 0).app X
  refine detect q (DerivedCategory.Q.map v ≫ e.inv) ?_
  let H := DerivedCategory.homologyFunctor (ModuleCat.{1} A) 0
  intro hz
  have hv' : H.map (DerivedCategory.Q.map v) = 0 := by
    apply (cancel_mono (H.map e.inv)).mp
    rw [zero_comp, ← H.map_comp]
    exact hz
  have hf : H.map (DerivedCategory.Q.map f) = 0 := by
    rw [← hv, Functor.map_comp, H.map_comp, hv', comp_zero]
  have hf' : homologyMap f 0 = 0 := by
    let j := DerivedCategory.homologyFunctorFactors (ModuleCat.{1} A) 0
    apply (cancel_epi (j.hom.app K)).mp
    exact (j.hom.naturality f).symm.trans (by
      change H.map (DerivedCategory.Q.map f) ≫ _ = _ ≫ 0
      rw [hf, zero_comp, comp_zero])
  have hπ : IsIso (L.homologyπ 0) :=
    L.isIso_homologyπ (-1) 0 (ComplexShape.prev_eq' _ (by show (-1 : ℤ) + 1 = 0; decide)) (single_obj_d ..)
  have hi := K.isIso_iCycles 0 1 (ComplexShape.next_eq' _ rfl) h₁
  have hc : cyclesMap f 0 = 0 := by
    apply (cancel_mono (L.homologyπ 0)).mp
    rw [← homologyπ_naturality, hf', zero_comp, comp_zero]
  have hf₀ : f.f 0 = 0 := by
    apply (cancel_epi (K.iCycles 0)).mp
    rw [← cyclesMap_i, hc, zero_comp, comp_zero]
  apply hu
  apply (cancel_mono (singleObjXSelf (ComplexShape.up ℤ) 0 X).inv).mp
  rw [zero_comp, ← mkHomToSingle_f u h]
  exact hf₀

end Detection

section PointProjection

variable {B : Type} [CommRing B]
local notation "S" => PowerSeries B
local notation "P" => MvPolynomial (Fin 0) B
local notation "E" => (Fin 0 ↪o Fin 0) → PowerSeries P

private def pointProjection :
    ((Fin 0 ↪o Fin 0) → PowerSeries (MvPolynomial (Fin 0) B)) →ₗ[PowerSeries B] PowerSeries B where
  toFun z := PowerSeries.map MvPolynomial.constantCoeff (z ((OrderIso.refl _).toOrderEmbedding))
  map_add' x y := map_add _ _ _
  map_smul' c x := by
    change PowerSeries.map MvPolynomial.constantCoeff (c • x ((OrderIso.refl _).toOrderEmbedding)) = c * _
    rw [Algebra.smul_def, PowerSeries.algebraMap_apply'', map_mul, ← RingHom.comp_apply, ← PowerSeries.map_comp]
    have h : (MvPolynomial.constantCoeff (σ := Fin 0)).comp (algebraMap B P) = RingHom.id B := by
      ext b
      exact MvPolynomial.constantCoeff_C (Fin 0) b
    rw [h, PowerSeries.map_id, id_eq]

private theorem point_test (X : ModuleCat.{1} (ULift.{1} S)) [Nontrivial X] :
    ∃ u : (moduleCatLift S).obj (ModuleCat.of S E) ⟶ X, u ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  let i : (moduleCatLift S).obj (ModuleCat.of S S) ⟶ X :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton (ULift.{1} S) X x)
  refine ⟨(moduleCatLift S).map (ModuleCat.ofHom (pointProjection (B := B))) ≫ i, fun hu ↦ hx ?_⟩
  have h := ConcreteCategory.congr_hom hu (ULift.up (fun _ : Fin 0 ↪o Fin 0 ↦ (1 : PowerSeries P)))
  change (ULift.up (PowerSeries.map MvPolynomial.constantCoeff (1 : PowerSeries P)) :
    ULift.{1} S) • x = 0 at h
  rw [map_one] at h
  exact (one_smul (ULift.{1} S) x).symm.trans h

end PointProjection

section PointFibre

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable {w : HeightOneSpectrum (𝓞 H)} {π : w.adicCompletionIntegers H}
variable {O : Type} [CommRing O] [IsLocalRing O]
local notation "S" => PowerSeries (𝓞 H)
local notation "D" => PowerSeries (w.adicCompletionIntegers H)

private theorem point_disc_test (X : ModuleCat.{1} (ULift.{1} D)) [Nontrivial X] :
    let C := M.framedComplex (polyFrameTaylor H 0)
    let U := moduleCatLift S ⋙ scalarChangeToDisc w
    ∃ u : U.obj ((C.extend ComplexShape.embeddingUpNat).X 0) ⟶ X, u ≠ 0 := by
  intro C U
  let e := C.extendXIso ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f 0)
  let j := U.mapIso e
  let f := uliftRingHom (localDiscMap w)
  let Y := (ModuleCat.restrictScalars f).obj X
  have : Nontrivial Y := inferInstanceAs (Nontrivial X)
  obtain ⟨t, ht⟩ := point_test (B := 𝓞 H) Y
  let adj := ModuleCat.extendRestrictScalarsAdj.{1,1,1} f
  obtain ⟨v, hv⟩ := (adj.homEquiv ((moduleCatLift S).obj (C.X 0)) X).surjective t
  refine ⟨j.hom ≫ v, fun h ↦ ht ?_⟩
  have hz : v = 0 := (cancel_epi j.hom).mp (h.trans (comp_zero.symm))
  rw [← hv, hz, adj.homEquiv_unit, Functor.map_zero, comp_zero]
  rfl

private theorem point_fibre_test (q : D →+* O) (hsur : Function.Surjective q) (hπ : Irreducible π) :
    let C := M.framedComplex (polyFrameTaylor H 0)
    let U := moduleCatLift S ⋙ scalarChangeToDisc w
    let K := (U.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (C.extend ComplexShape.embeddingUpNat)
    let L := derivedPairCompletion (ULift.up (PowerSeries.C π)) (ULift.up PowerSeries.X) K
    ¬ IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{1} (ULift.{1} O)) 0).obj
      ((totalDerivedExtensionScalars.{1,1,0} (uliftRingHom q)).functor.obj
        (DerivedCategory.Q.obj L))) := by
  intro C U K L
  let m := IsLocalRing.maximalIdeal O
  let Y := (moduleCatLift O).obj (ModuleCat.of O (O ⧸ m))
  let X := (ModuleCat.restrictScalars (uliftRingHom q)).obj Y
  have : Nontrivial X := inferInstanceAs (Nontrivial (ULift.{1} (O ⧸ m)))
  obtain ⟨u, hu⟩ := point_disc_test M (w := w) X
  have : IsLocalHom q := IsLocalHom.of_surjective q hsur
  have hann (z : D) (hz : ¬ IsUnit z) :
      uliftRingHom q (ULift.up z) • 𝟙 Y = 0 := by
    have h : q z ∈ m := fun h ↦ hz (isUnit_of_map_unit q z h)
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply ULift.ext
    change (Ideal.Quotient.mk m (q z)) * x.down = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr h, zero_mul]
  refine detect_pair (uliftRingHom q) _ _ K ?_ ?_ Y u hu (hann _ ?_) (hann _ ?_)
  · exact (U.map_isZero (C.isZero_extend_X ComplexShape.embeddingUpNat (-1)
      (fun n ↦ by change (n : ℤ) ≠ -1; omega))).eq_of_src _ _
  · have : IsEmpty (Fin 1 ↪o Fin 0) := ⟨fun i ↦ Fin.elim0 (i 0)⟩
    have h : IsZero (C.X 1) := ModuleCat.isZero_iff_subsingleton.mpr
      (inferInstanceAs (Subsingleton ((Fin 1 ↪o Fin 0) → PowerSeries (MvPolynomial (Fin 0) (𝓞 H)))))
    exact (U.map_isZero (h.of_iso (C.extendXIso ComplexShape.embeddingUpNat
      (ComplexShape.embeddingUpNat_f 1)))).eq_of_tgt _ _
  · intro h
    exact hπ.not_isUnit (by simpa only [PowerSeries.constantCoeff_C] using PowerSeries.isUnit_constantCoeff _ h)
  · intro h
    exact not_isUnit_zero (by simpa only [PowerSeries.constantCoeff_X] using PowerSeries.isUnit_constantCoeff _ h)

/-- Paper: Complete Proposition III.4.6.2.1, p. 360. Evaluation at the point
survives completion and passage to any nontrivial local quotient of the disc.
The residue map already factors through stage zero of the pair tower. -/
theorem point_fibre_nonzero (q : D →+* O) (hsur : Function.Surjective q) (hπ : Irreducible π)
    (cc : CompletionCalculus w π) :
    let E := (totalDerivedExtensionScalars.{1,1,0} (uliftRingHom q)).functor ⋙
      DerivedCategory.homologyFunctor (ModuleCat.{1} (ULift.{1} O)) 0
    ¬ IsZero (E.obj (cc.Λ.obj (chartFramedComplex M (polynomialChart H 0)))) := by
  intro E hz
  let C := (M.framedComplex (polyFrameTaylor H 0)).extend ComplexShape.embeddingUpNat
  let j := (moduleCatLift S).mapDerivedCategoryFactors.app C
  let K := ((moduleCatLift S).mapHomologicalComplex (ComplexShape.up ℤ)).obj C
  let e := cc.Λ.mapIso j ≪≫ cc.Λ_obj K
  exact point_fibre_test M q hsur hπ (hz.of_iso (E.mapIso e.symm))

end PointFibre
end Masullo.ADIII.ObstructionTransport
