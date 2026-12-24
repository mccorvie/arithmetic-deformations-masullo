module

public import Masullo.PartIII.Chapter4.EtaleComparison.HodgeTateFibre_Stages
import Masullo.PartIII.Chapter4.EtaleComparison.HodgeTateFibre_Vertex_Imports

/-! # Reduction of the finite vertex cover to the two fibres

Complete III.4.4.1.1, pp. 336–337. The comparison with the uncompleted
fractions must preserve the actual images of the variables. Read the
comparison on the map to the factorial completion in degree zero.
-/

public section
noncomputable section
namespace Masullo.ADIII.HTPresentation

open CategoryTheory Limits SimplexCategory NumberField IsDedekindDomain
open scoped TensorProduct Simplicial nonZeroDivisors
open CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard

section Comparison

variable {A O B D : Type} [CommRing A] [CommRing O] [CommRing B] [CommRing D]
    [Algebra A B] [Algebra A D]
local notation "single₀[" A "]" => DerivedCategory.singleFunctor (ModuleCat A) 0

private theorem regular_single_comparison (t : A) (ht : IsRegular t) (X : ModuleCat.{0} A)
    (hX : IsSMulRegular X t) :
    IsIso ((derivedExtensionScalarsGeneral.{0,0,0} (Ideal.Quotient.mk (Ideal.span {t}))).comparison.app
      ((CochainComplex.singleFunctor (ModuleCat A) 0).obj X)) := by
  apply Masullo.ADIV.PrimeComparison.isIso_quotientComparison_of_regular _ _ rfl ht
  intro i
  by_cases hi : i = 0
  · subst i
    let e := (HomologicalComplex.singleObjXSelf (.up ℤ) 0 X).toLinearEquiv
    exact IsSMulRegular.of_injective e e.injective hX
  · have := ModuleCat.subsingleton_of_isZero
      (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 X i hi)
    exact fun _ _ _ ↦ Subsingleton.elim _ _

private theorem ordinary_map (t : A) (ht : IsRegular t) {X Y : ModuleCat.{0} A}
    (u : X ⟶ Y) (hX : IsSMulRegular X t) (hY : IsSMulRegular Y t)
    (hu : IsIso ((derivedBaseChangeFunctor (Ideal.Quotient.mk (Ideal.span {t}))).map
      (single₀[A].map u))) :
    IsIso ((ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {t}))).map u) := by
  let q := Ideal.Quotient.mk (Ideal.span {t})
  let U := ModuleCat.extendScalars q
  let J := CochainComplex.singleFunctor (ModuleCat.{0} A) 0
  let D := derivedExtensionScalarsGeneral.{0,0,0} q
  have hx : IsIso (D.comparison.app (J.obj X)) := regular_single_comparison t ht X hX
  have hy : IsIso (D.comparison.app (J.obj Y)) := regular_single_comparison t ht Y hY
  rw [← DerivedCategory.Q_map_single_map] at hu
  change IsIso ((DerivedCategory.Q ⋙ D.functor).map (J.map u)) at hu
  rw [← isIso_comp_right_iff _ (D.comparison.app (J.obj Y)), D.comparison.naturality,
    isIso_comp_left_iff] at hu
  refine @isIso_of_reflects_iso _ _ _ _ _ _ (U.map u) (single₀[A ⧸ Ideal.span {t}]) ?_ _
  rw [← DerivedCategory.Q_map_single_map]
  exact (NatIso.isIso_map_iff
    (Functor.isoWhiskerRight (HomologicalComplex.singleMapHomologicalComplex U (.up ℤ) 0)
      DerivedCategory.Q) u).mp hu

private theorem tensor_map (f : A →+* O) (t : A) (ht : IsRegular t)
    (hf : f t = 0) (u : B →ₐ[A] D) (hB : IsSMulRegular B t) (hD : IsSMulRegular D t)
    (hu : IsIso ((derivedBaseChangeFunctor (Ideal.Quotient.mk (Ideal.span {t}))).map
      (single₀[A].map (ModuleCat.ofHom u.toLinearMap)))) :
    let : Algebra A O := f.toAlgebra
    Function.Bijective (Algebra.TensorProduct.map (AlgHom.id O O) u) := by
  let q := Ideal.Quotient.mk (Ideal.span {t})
  let g := Ideal.Quotient.lift (Ideal.span {t}) f (Ideal.span_le.mpr
    (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr hf)))
  let v := ModuleCat.ofHom u.toLinearMap
  have hv : IsIso ((ModuleCat.extendScalars q).map v) := ordinary_map t ht v hB hD hu
  have hi : IsIso ((ModuleCat.extendScalars f).map v) :=
    (NatIso.isIso_map_iff (ModuleCat.extendScalarsComp q g) v).mpr
      ((ModuleCat.extendScalars g).map_isIso _)
  intro inst
  let m := (ModuleCat.extendScalars f).map v
  have eq : ⇑(Algebra.TensorProduct.map (AlgHom.id O O) u) = ⇑m := by
    funext x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans
        (map_add m.hom x y).symm)
    | tmul x y => exact (ModuleCat.ExtendScalars.map_tmul f v x y).symm
  exact eq.symm ▸ (show Function.Bijective ⇑m from ConcreteCategory.bijective_of_isIso m)

end Comparison

section Vertex

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
    (v : HeightOneSpectrum (𝓞 F))
local notation "S" => PowerSeries (𝓞 H)
local notation "P[" ι "]" => MvPolynomial ι (PowerSeries (𝓞 H))

private theorem scalar_regular {ι : Type} (K : Ideal P[ι]) (s : S) (hs : s ≠ 0) :
    IsSMulRegular (adamsEnvelope M K) s := by
  have h : IsRegular (algebraMap P[ι] (Localization (allDenoms M ι)) (MvPolynomial.C s)) := by
    rw [isRegular_iff_mem_nonZeroDivisors]
    exact IsLocalization.map_nonZeroDivisors_le (allDenoms M ι) _
      ⟨_, mem_nonZeroDivisors_iff_ne_zero.mpr (MvPolynomial.C_ne_zero.mpr hs), rfl⟩
  intro x y hxy
  dsimp only at hxy
  rw [Algebra.smul_def, Algebra.smul_def] at hxy
  exact Subtype.ext (h.left (congrArg Subtype.val hxy))

variable {O : Type} [CommRing O]

/-- Paper: Complete III.4.2.1.2, p. 311. On any algebra killing the first
division factor the map from the fractions to the completion is bijective
after tensoring. -/
theorem tensorCompletion (f : S →+* O) (ht : M.divisionFactor v 1 ≠ 0) (hf : f (M.divisionFactor v 1) = 0)
    {R ι : Type} [CommRing R] [Algebra (𝓞 H) R] [Finite ι]
    (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R) (hu : Function.Surjective (presentationMap H u)) :
    let : Algebra S O := f.toAlgebra
    Function.Bijective (Algebra.TensorProduct.map (AlgHom.id O O)
      (toFactorialCompletion M (RingHom.ker (presentationMap H u))
        (presentationMap_ker_mem_h (H := H) u))) := by
  let K := RingHom.ker (presentationMap H u)
  let hh := presentationMap_ker_mem_h (H := H) u
  refine tensor_map (A := S) (B := adamsEnvelope M K) (D := factorialCompletion M K hh)
    (O := O) f (M.divisionFactor v 1) (IsRegular.of_ne_zero ht) hf (toFactorialCompletion M K hh)
    (scalar_regular M K _ ht)
    (LubinTateRegularity.factorialCompletion_divisionFactor_regular M K hh v 1) ?_
  have h := (factorialCompletion_derivedMod_divisionFactor_pow M hR u hu v 1 1 le_rfl).1
  rw [pow_one] at h
  exact h

end Vertex

section TwoFibres

variable {A B O T : Type} [CommRing A] [CommRing B] [Algebra A B] [CommRing O]
  [CommRing T] [Algebra O T]

private theorem tensor_regular (t h : A) (hs : ∀ x : B,
    algebraMap A B t ∣ h • x → algebraMap A B t ∣ x) :
    IsSMulRegular ((A ⧸ Ideal.span {t}) ⊗[A] B) (Ideal.Quotient.mk (Ideal.span {t}) h) := by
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
  apply IsSMulRegular.of_right_eq_zero_of_smul
  intro y hy
  obtain ⟨x, rfl⟩ := e.surjective y
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (hz b).mpr (hs b ((hz _).mp ((he b).trans hy)))

private theorem regular_flat (t h : A) (hs : ∀ x : B,
    algebraMap A B t ∣ h • x → algebraMap A B t ∣ x)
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
  have hr := (tensor_regular t h hs).lTensor O
  have hq : IsSMulRegular (O ⊗[A] B) (Ideal.Quotient.mk I h) :=
    IsSMulRegular.of_injective e.symm e.symm.injective hr
  dsimp only
  intro x y hxy
  exact hq ((IsScalarTower.algebraMap_smul O (Ideal.Quotient.mk I h) x).symm.trans
    (hxy.trans (IsScalarTower.algebraMap_smul O (Ideal.Quotient.mk I h) y)))

/-- The generic fibre of the cover, with the indicated chart action. -/
@[expose] def GenericCover (r : T) {E : Type} [CommRing E] [Algebra O E] (b : T →ₐ[O] E) : Prop :=
  let : Algebra T E := b.toRingHom.toAlgebra
  Module.FaithfullyFlat (Localization.Away r) (LocalizedModule.Away r E)

/-- The special fibre of the cover, with the indicated chart action. -/
@[expose] def ResidueCover (r : T) {E : Type} [CommRing E] [Algebra O E] (b : T →ₐ[O] E) : Prop :=
  let : Algebra T E := b.toRingHom.toAlgebra
  Module.FaithfullyFlat (T ⧸ Ideal.span {r}) (QuotSMulTop r E)

private theorem cover {E : Type} [CommRing E] [Algebra O E] (b : T →ₐ[O] E)
    (x : O) (ht : IsSMulRegular T (algebraMap O T x)) (he : IsSMulRegular E x)
    (hg : GenericCover (algebraMap O T x) b) (hs : ResidueCover (algebraMap O T x) b) :
    let : Algebra T E := b.toRingHom.toAlgebra
    Module.FaithfullyFlat T E := by
  intro inst
  let r := algebraMap O T x
  have : IsScalarTower O T E := IsScalarTower.of_algebraMap_eq fun y ↦ (b.commutes y).symm
  have hr : IsSMulRegular E r := (isSMulRegular_algebraMap_iff T).mpr he
  exact (Module.flat_and_faithfullyFlat_of_flat_away_of_flat_quotSMulTop r
    (Localization.Away r) (LocalizedModule.Away r E)
    (LocalizedModule.mkLinearMap (Submonoid.powers r) E) ht hr).2 hg hs

private theorem cover_transport {E : Type} [CommRing E] [Algebra O E]
    {Y : SimplexCategory ⥤ CommAlgCat.{0} O} (a : Chart Y T)
    (e : E ≃ₐ[O] Y.obj ⦋0⦌)
    (h : let : Algebra T E := (e.symm.toAlgHom.comp a.base).toRingHom.toAlgebra
         Module.FaithfullyFlat T E) :
    Module.FaithfullyFlat T (a.diagram.obj ⦋0⦌) := by
  let b := e.symm.toAlgHom.comp a.base
  let : Algebra T E := b.toRingHom.toAlgebra
  have : Module.FaithfullyFlat T E := h
  let j : a.diagram.obj ⦋0⦌ ≃ₗ[T] E :=
    { e.symm.toRingEquiv.toAddEquiv with
      map_smul' := fun x y => by
        rw [Algebra.smul_def, Algebra.smul_def]
        exact (map_mul e.symm _ _).trans (congrArg (· * e.symm y)
          (congrArg e.symm (a.action_zero x))) }
  exact Module.FaithfullyFlat.of_linearEquiv T E j

end TwoFibres

section FiniteVertex

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
    (v : HeightOneSpectrum (𝓞 F))
local notation "S" => PowerSeries (𝓞 H)
local notation "P[" ι "]" => MvPolynomial ι (PowerSeries (𝓞 H))

private theorem coeff_ne : (M.divisionFactor v 1).constantCoeff ≠ 0 := by
  rw [M.divisionFactor_constantCoeff]
  apply (map_ne_zero_iff _ (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v) ^ 0)).injective).mpr
  intro h
  have hspan := c.generates v
  rw [h, Ideal.span_singleton_zero] at hspan
  exact Ideal.map_ne_bot_of_ne_bot v.ne_bot hspan.symm

private theorem envelope_saturated {ι : Type} (K : Ideal P[ι])
    [Module.Flat (𝓞 H) (specialFibreEnvelope M K)] :
    ∀ x : adamsEnvelope M K, algebraMap S _ (M.divisionFactor v 1) ∣ (PowerSeries.X : S) • x →
      algebraMap S _ (M.divisionFactor v 1) ∣ x := by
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
  have hr := scalar_regular M K PowerSeries.X PowerSeries.X_ne_zero
  refine ⟨z, hr ?_⟩
  simp only [Algebra.smul_def]
  exact hy.trans (mul_left_comm _ _ _)

variable {O T : Type} [CommRing O] [CommRing T] [Algebra O T]

private theorem chart_parameter (f : S →+* O)
    (hflat : ∃ g : (S ⧸ Ideal.span {M.divisionFactor v 1}) →+* O,
      g.Flat ∧ g.comp (Ideal.Quotient.mk _) = f) [Module.Flat O T] :
    IsSMulRegular T (algebraMap O T (f PowerSeries.X)) := by
  obtain ⟨g, hg, rfl⟩ := hflat
  let t := M.divisionFactor v 1
  let Q := S ⧸ Ideal.span {t}
  let q := Ideal.Quotient.mk (Ideal.span {t})
  let : Algebra Q O := g.toAlgebra
  have : Module.Flat Q O := hg
  suffices IsSMulRegular Q (q PowerSeries.X) from this.of_flat.of_flat
  apply IsSMulRegular.of_right_eq_zero_of_smul
  intro y hy
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  change q PowerSeries.X * q x = 0 at hy
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hy
  obtain ⟨b, hb⟩ := hy
  have hd : PowerSeries.X ∣ b := by
    have he := congrArg PowerSeries.constantCoeff hb
    rw [map_mul, map_mul, PowerSeries.constantCoeff_X, zero_mul] at he
    exact PowerSeries.X_dvd_iff.mpr ((mul_eq_zero.mp he.symm).resolve_left (coeff_ne M v))
  obtain ⟨c, rfl⟩ := hd
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
    ⟨c, mul_left_cancel₀ PowerSeries.X_ne_zero (hb.trans (mul_left_comm _ _ _))⟩)

variable (R : CommAlgCat.{0} (𝓞 H)) (U : Finset R)
local notation "coord" => (fun p : Fin 1 × ↥U => Subtype.val (Prod.snd p))
local notation "K₀" => RingHom.ker (presentationMap H coord)
local notation "E₀" => adamsEnvelope M K₀
local notation "X₀" => Functor.obj (adamsCosimplicialDiagram M R) U

private theorem vertexEquiv (f : S →+* O) (hf : f (M.divisionFactor v 1) = 0)
    (hR : Algebra.Smooth (𝓞 H) R) (hU : Algebra.adjoin (𝓞 H) (U : Set R) = ⊤) :
    let : Algebra S O := f.toAlgebra
    ∃ e : (O ⊗[S] E₀) ≃ₐ[O] (reduce f X₀).obj ⦋0⦌, ∀ i : U,
      e ((1 : O) ⊗ₜ[S] algebraMap P[Fin 1 × U] E₀ (MvPolynomial.X (0,i) ^ v.asIdeal.absNorm)) =
        red f X₀ ⦋0⦌ (stagePower M R v U i) := by
  intro inst
  have ht : M.divisionFactor v 1 ≠ 0 := fun h =>
    coeff_ne M v ((congrArg PowerSeries.constantCoeff h).trans (map_zero _))
  let e := AlgEquiv.ofBijective _ (tensorCompletion M v f ht hf hR coord (stageSurjective U hU))
  let i := eqToHom (diagramObj M R U).symm
  let j := AlgEquiv.ofBijective i.hom (ConcreteCategory.bijective_of_isIso i)
  let k := Algebra.TensorProduct.congr (AlgEquiv.refl : O ≃ₐ[O] O) j
  refine ⟨e.trans k, fun x => ?_⟩
  let p := algebraMap P[Fin 1 × U] E₀ (MvPolynomial.X (0,x) ^ v.asIdeal.absNorm)
  have he : e ((1 : O) ⊗ₜ[S] p) =
      (1 : O) ⊗ₜ[S] toFactorialCompletion M K₀ (presentationMap_ker_mem_h coord) p :=
    Algebra.TensorProduct.map_tmul _ _ _ _
  exact (congrArg k he).trans (Algebra.TensorProduct.map_tmul (AlgHom.id O O) i.hom 1 _)

/-- Paper: Complete III.4.4.1.1, pp. 336–337. Test the two fibres on the
uncompleted fraction algebra. Cancellation of the disc parameter on this
algebra follows from flatness of the special fibre before reduction by t. -/
theorem vertexOfFibres (f : S →+* O) (hf : f (M.divisionFactor v 1) = 0)
    (hflat : ∃ g : (S ⧸ Ideal.span {M.divisionFactor v 1}) →+* O,
      g.Flat ∧ g.comp (Ideal.Quotient.mk _) = f)
    (hR : Algebra.Smooth (𝓞 H) R) (hU : Algebra.adjoin (𝓞 H) (U : Set R) = ⊤)
    [Module.Flat O T] (a : Chart (reduce f X₀) T) (x : U → T)
    (ha : ∀ i, a.base (x i) = red f X₀ ⦋0⦌ (stagePower M R v U i))
    (h : let : Algebra S O := f.toAlgebra
         ∀ b : T →ₐ[O] O ⊗[S] E₀, (∀ i, b (x i) =
           (1 : O) ⊗ₜ[S] algebraMap P[Fin 1 × U] E₀ (MvPolynomial.X (0,i) ^ v.asIdeal.absNorm)) →
           GenericCover (algebraMap O T (f PowerSeries.X)) b ∧
           ResidueCover (algebraMap O T (f PowerSeries.X)) b) :
    Module.FaithfullyFlat T (a.diagram.obj ⦋0⦌) := by
  let : Algebra S O := f.toAlgebra
  obtain ⟨e, he⟩ := vertexEquiv M v R U f hf hR hU
  let b := e.symm.toAlgHom.comp a.base
  have hb (i : U) : b (x i) =
      (1 : O) ⊗ₜ[S] algebraMap P[Fin 1 × U] E₀ (MvPolynomial.X (0,i) ^ v.asIdeal.absNorm) :=
    e.symm_apply_eq.mpr ((ha i).trans (he i).symm)
  obtain ⟨hg, hs⟩ := h b hb
  apply cover_transport a e
  refine cover b _ (chart_parameter M v f hflat) ?_ hg hs
  obtain ⟨g, hg', he'⟩ := hflat
  have : Module.Flat (𝓞 H) (specialFibreEnvelope M K₀) :=
    specialFibreEnvelope_flat M hR coord (stageSurjective U hU)
  exact regular_flat _ _ (envelope_saturated M v K₀) f g hg' he'

end FiniteVertex
end Masullo.ADIII.HTPresentation
