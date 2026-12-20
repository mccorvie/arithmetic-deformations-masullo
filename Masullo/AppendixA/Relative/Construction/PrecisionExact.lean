module

public import Masullo.AppendixA.Relative.Construction.Precision
public import Masullo.PartI.Chapter3.Relative.ProperCohomology.ChainModel
import Masullo.AppendixA.Relative.Construction.PrecisionExact_Imports

/-! Complete Lemma A.7.3.7, p. 579, display (A.7.3.4). -/

public section
noncomputable section

namespace Masullo.ADI.Scholze.Construction

open CategoryTheory AlgebraicGeometry HomologicalComplex
open Masullo.ADII (h)
open Masullo.ADII.Scholze RelativeTotal GlobalFibre SpecialComparison.GaussManin
open Masullo.ADII.Higher (ChainAlgebra)
open CochainComplex.DerivedExtensionScalars
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)

local notation "S" => Polynomial ℤ
local notation "Ah(" R ")" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "A" => Ah(R)
local notation "t" => algebraMap S A h
local notation "A[" m "]" => A ⧸ (Ideal.span {t}) ^ m
local notation "π[" m "]" => Ideal.Quotient.mk ((Ideal.span {t}) ^ m)
local notation "K" => relativeComplex F
local notation "ι" => RingHom.comp (constIncl R) (algebraMap ℤ R)

/-- Paper: Complete Lemma A.7.3.7, p. 579. The termwise precision diagram used to form
`C_m` computes the derived reduction of the chain algebra from Theorem A.7.3.6. -/
theorem precisionDerivedComparison (m : ℕ) :
    Nonempty ((chainModel F ⋙ ChainAlgebra.evaluation _ ⋙ DerivedCategory.Q) ⋙
        (totalDerivedExtensionScalars.{0,0,0} (π[m])).functor ≅
      precModel K m ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} A[m]) ⋙
        DerivedCategory.Q) := by
  let emb := ComplexShape.embeddingUpNat
  let e := (ModuleCat.extendScalars (π[m]))
  obtain ⟨κ, hκ⟩ := chainModel_comparison F
  let q := Functor.whiskerRight κ DerivedCategory.Q
  have hq (E) : IsIso (q.app E) := by
    change IsIso (DerivedCategory.Q.map (κ.app E))
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso (ModuleCat.{0} A) (κ.app E)).mpr (hκ E)
  have : IsIso q := NatIso.isIso_of_isIso_app q
  let c := Functor.whiskerLeft (K ⋙ emb.extendFunctor _)
    (totalDerivedExtensionScalars.{0,0,0} (π[m])).comparison
  have hc : ∀ E, IsIso (c.app E) := computesPrec F m
  have : IsIso c := NatIso.isIso_of_isIso_app c
  let u : emb.extendFunctor _ ⋙ e.mapHomologicalComplex (.up ℤ) ≅
      e.mapHomologicalComplex (.up ℕ) ⋙ emb.extendFunctor _ :=
    NatIso.ofComponents (fun L => (mapHomologicalComplexExtendIso e L emb).symm)
      (fun g => mapHomologicalComplexExtendIso_inv_naturality e _ g emb)
  exact ⟨Functor.isoWhiskerRight (asIso q) _ ≪≫ asIso c ≪≫
    Functor.isoWhiskerLeft K (Functor.isoWhiskerRight u DerivedCategory.Q)⟩

section ChartReduction

open RelativeNerve

variable {R' B C : Type} [CommRing R'] [CommRing B] [CommRing C]
  {Y : Scheme.{0}} (f : Y ⟶ Spec (CommRingCat.of R')) [Smooth f]
  (G : (smoothAlgebras R').FullSubcategory ⥤ CochainComplex (ModuleCat.{0} B) ℕ)
  (σ : ℤ →+* B) (π : B →+* C) (s : B)

local notation "upN" => ComplexShape.up ℕ
local notation "W" => CategoryTheory.Functor.mapHomologicalComplex (forgetChartScalars Y σ) upN
local notation "P" => relChartComplex f G
local notation "Gπ" => G ⋙ CategoryTheory.Functor.mapHomologicalComplex (ModuleCat.extendScalars π) upN
local notation "θ" => (CategoryTheory.Functor.map W (chartScalar Y P s))

variable (j : ℤ)
local notation "V" => relCoh f G j
local notation "Vπ" => relCoh f Gπ j
local notation "H" => chartH Y j
local notation "B₁" => ModuleCat.restrictScalars σ
local notation "C₁" => ModuleCat.restrictScalars (algebraMap ℤ C)

private theorem pe348_mono_chart (hf : σ.Flat) (hr : IsSMulRegular V s) : Mono ((H).map θ) := by
  let a := (chartH_comparison σ f G hf j).val
  let g := (B₁).map (s • 𝟙 V)
  have hg : Mono g := (ModuleCat.mono_iff_injective _).mpr hr
  have ha : a.hom ≫ (H).map θ = g ≫ a.hom := ((chartH_comparison σ f G hf j).property s).symm
  have : (H).map θ = a.inv ≫ g ≫ a.hom := by rw [← ha, a.inv_hom_id_assoc]
  rw [this]
  infer_instance

-- Keep the pointwise identification with the chart map when lifting linearity.
private theorem pe348_quotientH (hf : σ.Flat) (hb : (algebraMap ℤ C).Flat)
    (hs : Function.Surjective π) (hk : RingHom.ker π = Ideal.span {s})
    (hr : ∀ E n, IsSMulRegular ((G.obj E).X n) s)
    (hj : IsSMulRegular (relCoh f G (j+1)) s) :
    let u := (chartH_comparison σ f G hf j).val.hom ≫
      (H).map (quotientChart f G σ π) ≫ (chartH_comparison (algebraMap ℤ C) f Gπ hb j).val.inv
    ∃ q : V ⟶ (ModuleCat.restrictScalars π).obj Vπ,
      (∀ x : V, q x = u x) ∧ Function.Surjective q ∧
      ∀ x : V, q x = 0 ↔ ∃ y : V, s • y = x := by
  intro u
  let a := (chartH_comparison σ f G hf j).val
  let b := (chartH_comparison (algebraMap ℤ C) f Gπ hb j).val
  let p := (H).map (quotientChart f G σ π)
  have hu (r : B) : (B₁).map (r • 𝟙 V) ≫ u = u ≫ (C₁).map (π r • 𝟙 Vπ) := by
    have h := congrArg (H).map (quotientChart_scalar f G σ π r)
    rw [Functor.map_comp, Functor.map_comp] at h
    apply (cancel_mono b.hom).mp
    unfold u
    rw [Category.assoc, Category.assoc, Category.assoc, b.inv_hom_id, Category.comp_id,
      ← Category.assoc, (chartH_comparison σ f G hf j).property r, Category.assoc, h]
    rw [Category.assoc, (chartH_comparison (algebraMap ℤ C) f Gπ hb j).property,
      Category.assoc, Category.assoc, b.inv_hom_id_assoc]
  let q : V ⟶ (ModuleCat.restrictScalars π).obj Vπ := ModuleCat.ofHom
    (X := V) (Y := (ModuleCat.restrictScalars π).obj Vπ)
    { toFun := fun x => u x
      map_add' := map_add u.hom
      map_smul' := fun r x => ConcreteCategory.congr_hom (hu r) x }
  have he := quotientChart_exact f G σ π s hs hk hr j
  have : Epi p := he.2 (pe348_mono_chart f G σ s (j+1) hf hj)
  refine ⟨q, fun _ => rfl, (ModuleCat.epi_iff_surjective u).mp (by unfold u; infer_instance),
    fun x => ⟨?_, ?_⟩⟩
  · intro hx
    have hp : p (a.hom x) = 0 := b.symm.toLinearEquiv.injective
      ((show u x = 0 from hx).trans (map_zero b.inv.hom).symm)
    obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).mp he.1 _ hp
    obtain ⟨y, hy⟩ := a.toLinearEquiv.surjective z
    exact ⟨y, a.toLinearEquiv.injective
      ((ConcreteCategory.congr_hom ((chartH_comparison σ f G hf j).property s) y).trans
        ((congrArg ((H).map θ) hy).trans hz))⟩
  · rintro ⟨y, rfl⟩
    have ht : π s = 0 := by
      apply RingHom.mem_ker.mp
      rw [hk]
      exact Ideal.subset_span rfl
    exact (q.hom.map_smul s y).trans
      ((ModuleCat.restrictScalars.smul_def π s (q y)).trans (by rw [ht, zero_smul]; rfl))

end ChartReduction

section Reduction

private theorem sw331_96_intFlat (frame : ZFrame d R) : (ι).Flat := by
  have : Algebra.Smooth ℤ R := zframe_smooth frame
  exact RingHom.Flat.comp (RingHom.flat_algebraMap_iff.mpr inferInstance) (flat_constIncl R)

private theorem sw331_96_precFlat (frame : ZFrame d R) (m : ℕ) : (algebraMap ℤ A[m]).Flat := by
  have : Algebra.Smooth ℤ R := zframe_smooth frame
  exact RingHom.flat_algebraMap_iff.mpr
    (quotient_flat t (constAug R) (Projectivity.ker_constAug R)
      (Projectivity.regular_parameter R) m)

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] (i : ℤ)

local notation "M" => relCoh f K i
local notation "N[" m "]" => relCoh f (precModel K m) i

/-- Paper: Complete Lemma A.7.3.7, p. 579. Reduction from unreduced cohomology to
precision `m`, given by the extension-of-scalars unit on the affine étale charts. -/
def precisionReduction (m : ℕ) :
    (ModuleCat.restrictScalars ι).obj M ⟶
      (ModuleCat.restrictScalars (algebraMap ℤ A[m])).obj N[m] :=
  (chartH_comparison ι f K (sw331_96_intFlat F) i).val.hom ≫
    (chartH X i).map (quotientChart f K ι (π[m])) ≫
    (chartH_comparison (algebraMap ℤ A[m]) f (precModel K m) (sw331_96_precFlat F m) i).val.inv

/-- The chart hypercohomology expression for reduction to precision `m`. -/
theorem precisionReduction_def (m : ℕ) (ha : (ι).Flat) (hb : (algebraMap ℤ A[m]).Flat) :
    precisionReduction F f i m =
      (chartH_comparison ι f K ha i).val.hom ≫
        (chartH X i).map (quotientChart f K ι (π[m])) ≫
        (chartH_comparison (algebraMap ℤ A[m]) f (precModel K m) hb i).val.inv := by rfl

private theorem pe348_reduction (m : ℕ)
    (hr : IsSMulRegular (relCoh f K (i+1)) (t ^ m)) :
    ∃ q : M ⟶ (ModuleCat.restrictScalars (π[m])).obj N[m],
      (∀ x : M, q x = precisionReduction F f i m x) ∧ Function.Surjective q ∧
      ∀ x : M, q x = 0 ↔ ∃ y : M, t ^ m • y = x := by
  exact pe348_quotientH f K ι (π[m]) (t ^ m) i (sw331_96_intFlat F) (sw331_96_precFlat F m)
    Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker, Ideal.span_singleton_pow])
    (fun E n => (relativeComplex_regular F E n).pow m) hr

private theorem pe348_globalReduction_kernel (x : M) :
    globalReduction F f i x = 0 ↔ ∃ y : M, t • y = x := by
  refine ⟨globalReduction_kernel F f i x, ?_⟩
  rintro ⟨y, rfl⟩
  let p := globalReduction F f i
  have ht : constAug R t = 0 := RingHom.mem_ker.mp
    ((Projectivity.ker_constAug R).symm ▸ Ideal.subset_span rfl)
  exact (p.hom.map_smul t y).trans
    ((ModuleCat.restrictScalars.smul_def (constAug R) t (p y)).trans (by rw [ht, zero_smul]; rfl))

end Reduction

section LayerMaps

variable {B : Type} [CommRing B] {V P Q T : ModuleCat.{0} B}

private theorem pe348_descend (q : V ⟶ P) (v : V ⟶ Q) (hs : Function.Surjective q)
    (hk : ∀ x, q x = 0 → v x = 0) :
    ∃ g : P ⟶ Q, ∀ x, g (q x) = v x := by
  have h : LinearMap.ker q.hom ≤ LinearMap.ker v.hom := fun x hx => hk x hx
  exact ⟨ModuleCat.ofHom (q.hom.liftOfSurjective hs ⟨v.hom, h⟩),
    fun _ => LinearMap.equivOfSurjective_apply hs h⟩

private theorem pe348_layers (s : B) (hs : IsSMulRegular V s) (n : ℕ)
    (p : V ⟶ P) (q : V ⟶ Q) (r : V ⟶ T)
    (sp : Function.Surjective p) (sq : Function.Surjective q) (sr : Function.Surjective r)
    (kp : ∀ x, p x = 0 ↔ ∃ y : V, s • y = x)
    (kq : ∀ x, q x = 0 ↔ ∃ y : V, s ^ (n+1) • y = x)
    (kr : ∀ x, r x = 0 ↔ ∃ y : V, s ^ n • y = x) :
    ∃ (a : P ⟶ Q) (b : Q ⟶ T), (∀ x : V, a (p x) = q (s ^ n • x)) ∧
      (∀ x : V, b (q x) = r x) ∧ Function.Injective a ∧
      LinearMap.range a.hom = LinearMap.ker b.hom ∧ Function.Surjective b := by
  let v := (s ^ n • 𝟙 V) ≫ q
  obtain ⟨a, ha⟩ := pe348_descend p v sp (by
    intro x hx
    obtain ⟨y, rfl⟩ := (kp x).mp hx
    change q (s ^ n • s • y) = 0
    rw [← mul_smul, ← pow_succ]
    exact (kq _).mpr ⟨y, rfl⟩)
  obtain ⟨b, hb⟩ := pe348_descend q r sq (by
    intro x hx
    obtain ⟨y, rfl⟩ := (kq x).mp hx
    exact (kr _).mpr ⟨s • y, by rw [pow_succ, mul_smul]⟩)
  have ha' (x : V) : a (p x) = q (s ^ n • x) := ha x
  refine ⟨a, b, ha', hb, ?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := sp x
    rw [ha', kq] at hx
    obtain ⟨z, hz⟩ := hx
    rw [pow_succ, mul_smul] at hz
    exact (kp y).mpr ⟨z, hs.pow n hz⟩
  · ext x
    change (∃ y, a y = x) ↔ b x = 0
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := sp y
      rw [ha', hb, kr]
      exact ⟨z, rfl⟩
    · obtain ⟨y, rfl⟩ := sq x
      rw [hb, kr]
      rintro ⟨z, rfl⟩
      exact ⟨p z, ha' z⟩
  · intro x
    obtain ⟨y, rfl⟩ := sr x
    exact ⟨q y, hb y⟩

end LayerMaps

section ShortExact

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) [Smooth f] (i : ℤ)
variable [IsProper f]

local notation "M" => relCoh f K i
local notation "N[" m "]" => relCoh f (precModel K m) i

/-- Paper: Complete Lemma A.7.3.7, p. 579. The first map in (A.7.3.4) sends
the reduction of a class to its multiple by `h^(m+1)` at precision `m+2`.
The second sends a class reduced to precision `m+2` to its reduction at
precision `m+1`. These maps give a short exact sequence. -/
theorem precisionLayerShortExact
    (hp : ∀ j : ℤ, Module.Finite R (relDeRhamCoh f j) ∧ Module.Projective R (relDeRhamCoh f j))
    (m : ℕ) :
    let P := (ModuleCat.restrictScalars (constAug R)).obj (relDeRhamCoh f i)
    let Q := (ModuleCat.restrictScalars (π[m+2])).obj N[m+2]
    let T := (ModuleCat.restrictScalars (π[m+1])).obj N[m+1]
    ∃ arrows : (P ⟶ Q) × (Q ⟶ T),
      (∀ x : M, arrows.1 (reduceH F f i x) = precisionReduction F f i (m + 2) (t ^ (m + 1) • x)) ∧
      (∀ x : M, arrows.2 (precisionReduction F f i (m + 2) x) = precisionReduction F f i (m + 1) x) ∧
      Function.Injective arrows.1 ∧ LinearMap.range arrows.1.hom = LinearMap.ker arrows.2.hom ∧
      Function.Surjective arrows.2 := by
  dsimp only
  obtain ⟨q, hq, sq, kq⟩ := pe348_reduction F f i (m+2) ((proper_regular F f (i+1) hp).pow _)
  obtain ⟨r, hr, sr, kr⟩ := pe348_reduction F f i (m+1) ((proper_regular F f (i+1) hp).pow _)
  let p := globalReduction F f i
  obtain ⟨a, b, ha, hb, hinj, hex, hsurj⟩ := pe348_layers t (proper_regular F f i hp) (m+1) p q r
    (globalReduction_surjective F f i (proper_regular F f (i+1) hp)) sq sr
    (pe348_globalReduction_kernel F f i) kq kr
  refine ⟨(a, b), fun x => ?_, fun x => ?_, hinj, hex, hsurj⟩
  · have hx : p x = reduceH F f i x :=
      (globalReduction_apply F f i x).trans (reduceH_apply F f i x).symm
    exact (congrArg a hx.symm).trans ((ha x).trans (hq _))
  · exact (congrArg b (hq x).symm).trans ((hb x).trans (hr x))

end ShortExact

section Witness

private theorem pe348_top_power_apply {B : Type} [CommRing B] {V : ModuleCat.{0} B}
    (s : B) (x : V) : s ^ (0 + 1 : ℕ) • x = (s • 𝟙 V) x :=
  congrArg (fun r : B => r • x) (pow_one s)

private theorem pe348_resolution_choice {C : Type*} [Category* C] [Abelian C]
    {L L' : CochainComplex C ℕ} (e : L = L')
    (a : ∃ (I : CochainComplex C ℕ) (g : L ⟶ I), QuasiIso g ∧ ∀ n, Injective (I.X n))
    (b : ∃ (I : CochainComplex C ℕ) (g : L' ⟶ I), QuasiIso g ∧ ∀ n, Injective (I.X n)) :
    a.choose = b.choose := by
  subst L'
  rfl

private theorem pe348_identity_deRham_nontrivial [Nontrivial R] :
    Nontrivial (relDeRhamCoh (𝟙 (Spec (CommRingCat.of R))) 0) := by
  let Y := Spec (CommRingCat.of R)
  have e : relDeRham R = specifiedRelDeRham R := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ g => ?_)
    change relDeRhamMap g = 𝟙 _ ≫ (exists_relDeRhamMap g).exists.choose ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, relDeRhamMap_choice]
  have he : relEtaleSections (𝟙 Y) (relDeRham R) = specifiedRelEtaleSections R := by
    rw [e, relEtaleSections_choice, pe348_resolution_choice
      (relEtaleComplex_choice (𝟙 Y) (specifiedRelDeRham R))
      (exists_relResolution _ _) (exists_specifiedRelResolution R)]
    rfl
  unfold relDeRhamCoh relCoh
  rw [he]
  exact (specifiedRelDeRhamCoh_zero R).toLinearEquiv.toEquiv.nontrivial

local notation "R₀" => MvPolynomial (Fin 1) ℤ
local notation "F₀" => ZFrame.polynomial 1

/-- At the identity of the polynomial base, degree zero and precision two give a
nonzero top layer and a nonzero reduction to precision one. -/
theorem precisionLayerWitness :
    let f := 𝟙 (Spec (CommRingCat.of R₀))
    let V : ModuleCat.{0} Ah(R₀) := relCoh f (relativeComplex F₀) 0
    let mulH : V ⟶ V := algebraMap S Ah(R₀) h • 𝟙 V
    IsProper f ∧ (∀ j : ℤ, Module.Finite R₀ (relDeRhamCoh f j) ∧
      Module.Projective R₀ (relDeRhamCoh f j)) ∧
    ∃ x : V, precisionReduction F₀ f 0 2 (mulH x) ≠ 0 ∧ precisionReduction F₀ f 0 1 x ≠ 0 := by
  intro f V mulH
  obtain ⟨hf, hp⟩ := relDeRhamCoh_witness R₀
  have : IsProper f := hf
  have : Nontrivial (relDeRhamCoh f 0) := pe348_identity_deRham_nontrivial (R := R₀)
  obtain ⟨y, hy⟩ := exists_ne (0 : relDeRhamCoh f 0)
  obtain ⟨x, hx⟩ := reduceH_surjective F₀ f 0 hp y
  obtain ⟨arrows, htop, _, hinj, _, _⟩ := precisionLayerShortExact F₀ f 0 hp 0
  obtain ⟨q, hq, _, kq⟩ := pe348_reduction F₀ f 0 1
    ((proper_regular F₀ f 1 hp).pow 1)
  refine ⟨hf, hp, x, ?_, ?_⟩
  · intro hz
    have hmul := pe348_top_power_apply (V := V) (algebraMap S Ah(R₀) h) x
    have ha : arrows.1 y = 0 := (congrArg arrows.1 hx.symm).trans
      ((htop x).trans ((congrArg (precisionReduction F₀ f 0 2) hmul).trans hz))
    exact hy (hinj (ha.trans (map_zero arrows.1.hom).symm))
  · intro hz
    obtain ⟨z, hz'⟩ := (kq x).mp ((hq x).trans hz)
    rw [pow_one] at hz'
    have hred := (pe348_globalReduction_kernel F₀ f 0 x).mpr ⟨z, hz'⟩
    exact hy (hx.symm.trans ((reduceH_apply F₀ f 0 x).trans
      ((globalReduction_apply F₀ f 0 x).symm.trans hred)))

end Witness

end Masullo.ADI.Scholze.Construction
