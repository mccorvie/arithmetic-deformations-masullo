module

public import Masullo.PartIV.Chapter2.PerfectRealizations
public import Masullo.PartIII.Chapter4.EtaleComparison.HodgeTateFibre
import Masullo.PartIV.Chapter2.CrystalCohomologyCriterion_HodgeTate_Imports

/-! Complete IV.2.5.2 (3), p. 424. Transfer Part III's comparison along the coefficient
equivalence. The two generators need only be associated. Normalization uses the joint
codegeneracy kernels, and completion uses the power cones and their homotopy limit. -/

noncomputable section

namespace Masullo.PartIV.Shtukas

open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII
open Limits Pretriangulated
open Masullo.ADII.Scholze CochainComplex.DerivedExtensionScalars
open scoped TensorProduct Simplicial KaehlerDifferential

attribute [local instance] HasDerivedCategory.standard

local notation "bc" => derivedBaseChangeFunctor

section ChangeBar

open MvPolynomial IsLocalization
variable {A B : Type} [CommRing A] [CommRing B] {p : A} {q : B} {Q l : ℕ}
local notation "L" x:arg => Localization.Away x

private theorem awayEquiv (e : A ≃+* B) (h : Associated (e p) q) :
    ∃ d : L p ≃+* L q, ∀ a, d (algebraMap A (L p) a) = algebraMap B (L q) (e a) := by
  let : Away (e p) (L q) := Away.of_associated h.symm
  have hm : (Submonoid.powers p).map e.toMonoidHom = Submonoid.powers (e p) :=
    Submonoid.map_powers _ _
  exact ⟨ringEquivOfRingEquiv (L p) (L q) e hm,
    ringEquivOfRingEquiv_eq hm⟩

private theorem latticeMap {ι : Type} (e : A ≃+* B) (h : Associated (e p) q)
    (d : L p ≃+* L q) (hd : ∀ a, d (algebraMap A (L p) a) = algebraMap B (L q) (e a))
    (k : ℕ) (z : MvPolynomial ι (L p))
    (hz : z ∈ Algebra.adjoin A {y | ∃ (i : ι) (n : ℕ), y =
      C (Away.invSelf p ^ qFactorialVal k n) * X i ^ n}) :
    mapEquiv ι d z ∈ Algebra.adjoin B {y | ∃ (i : ι) (n : ℕ), y =
      C (Away.invSelf q ^ qFactorialVal k n) * X i ^ n} := by
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨i, n, rfl⟩ := hz
    obtain ⟨u, hu⟩ := h
    have hi : d (Away.invSelf p) = algebraMap B (L q) (u : B) * Away.invSelf q := by
      apply (Away.algebraMap_isUnit (S := L q) q).mul_right_inj.mp
      have hu' := congrArg (algebraMap B (L q)) hu
      rw [map_mul] at hu'
      rw [← hu', mul_right_comm, ← hd, ← map_mul, Away.mul_invSelf, map_one, one_mul,
        hd, hu', mul_left_comm, Away.mul_invSelf, mul_one]
    rw [mapEquiv_apply, map_mul, map_C, map_pow (MvPolynomial.map _), map_X, map_pow, RingEquiv.coe_toRingHom,
      hi, mul_pow, ← map_pow, map_mul, mul_assoc]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ ((u : B) ^ qFactorialVal k n))
      (Algebra.subset_adjoin ⟨i, n, rfl⟩)
  | algebraMap r =>
    rw [MvPolynomial.algebraMap_apply, mapEquiv_apply, map_C, RingEquiv.coe_toRingHom, hd]
    exact Subalgebra.algebraMap_mem _ (e r)
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  | mul _ _ _ _ h₁ h₂ => rw [map_mul]; exact mul_mem h₁ h₂

private def changeCoeffs (f : B →+* A) : CommAlgCat.{0} A ⥤ CommAlgCat.{0} B where
  obj R := letI := ((algebraMap A R).comp f).toAlgebra
           CommAlgCat.of B R
  map {R S} u := by
    letI := ((algebraMap A R).comp f).toAlgebra
    letI := ((algebraMap A S).comp f).toAlgebra
    exact CommAlgCat.ofHom (AlgHom.mk' u.hom.toRingHom (by
      intro r x
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      exact congrArg (· * u.hom x) (u.hom.commutes (f r))))
  map_id _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)
  map_comp _ _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)

private def transportedEmbedding (e : A ≃+* B)
    (d : L p ≃+* L q) (hd : ∀ a, d (algebraMap A (L p) a) = algebraMap B (L q) (e a))
    (U : HodgeTateBar A p Q l) (a : SimplexCategory) :
    (changeCoeffs e.symm.toRingHom).obj (U.bar.obj a) →ₐ[B]
      MvPolynomial (Fin a.len × Fin l) (L q) where
  __ := (mapEquiv _ d).toRingHom.comp (U.embed a).toRingHom
  commutes' b := by
    show mapEquiv _ d (U.embed a (algebraMap A (U.bar.obj a) (e.symm b))) = _
    rw [AlgHom.commutes, MvPolynomial.algebraMap_apply, mapEquiv_apply, map_C,
      RingEquiv.coe_toRingHom, hd, e.apply_symm_apply, MvPolynomial.algebraMap_apply]

private theorem transportedRange (e : A ≃+* B) (h : Associated (e p) q)
    (d : L p ≃+* L q) (hd : ∀ a, d (algebraMap A (L p) a) = algebraMap B (L q) (e a))
    (U : HodgeTateBar A p Q l) (a : SimplexCategory) :
    (transportedEmbedding e d hd U a).range = Algebra.adjoin B
      {z | ∃ (i : Fin a.len × Fin l) (n : ℕ), z =
        C (Away.invSelf q ^ qFactorialVal Q n) * X i ^ n} := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    apply latticeMap e h d hd Q (U.embed a x)
    rw [← U.lattice]
    exact ⟨x, rfl⟩
  · intro hz
    have h' : Associated (e.symm q) p := by
      simpa only [e.symm_apply_apply] using h.symm.map e.symm
    have hd' (b : B) : d.symm (algebraMap B (L q) b) = algebraMap A (L p) (e.symm b) := by
      apply d.injective
      rw [d.apply_symm_apply, hd, e.apply_symm_apply]
    have hx := latticeMap e.symm h' d.symm hd' Q z hz
    rw [← U.lattice] at hx
    obtain ⟨x, hx⟩ := hx
    exact ⟨x, (congrArg (mapEquiv _ d) hx).trans ((mapEquiv _ d).apply_symm_apply z)⟩

private theorem subdivideMap {ι κ : Type} (d : A ≃+* B) (u : ι → MvPolynomial κ A)
    (v : ι → MvPolynomial κ B) (h : ∀ i, mapEquiv _ d (u i) = v i)
    (z : MvPolynomial ι A) :
    mapEquiv _ d (aeval u z) = aeval v (mapEquiv _ d z) := by
  induction z using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, algebraMap_eq, mapEquiv_apply, map_C]
  | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | mul_X _ i hx => rw [map_mul, map_mul, map_mul, map_mul, hx, aeval_X, h,
      mapEquiv_apply _ d (X i), map_X, aeval_X]

private def transportBar (e : A ≃+* B) (h : Associated (e p) q)
    (d : L p ≃+* L q) (hd : ∀ a, d (algebraMap A (L p) a) = algebraMap B (L q) (e a))
    (U : HodgeTateBar A p Q l) : HodgeTateBar B q Q l where
  bar := U.bar ⋙ changeCoeffs e.symm.toRingHom
  embed := transportedEmbedding e d hd U
  inj a := (mapEquiv _ d).injective.comp (U.inj a)
  lattice := transportedRange e h d hd U
  subdivision {a b} f z := by
    show mapEquiv _ d (U.embed b (U.bar.map f z)) = _
    refine (congrArg (mapEquiv _ d) (U.subdivision f z)).trans ?_
    refine subdivideMap d _ _ ?_ (U.embed a z)
    intro i
    simp only [map_sum, apply_ite (mapEquiv _ d), map_zero, mapEquiv_apply, map_X]

end ChangeBar

section Normalize

open RelativeTotal
variable {A B : Type} [CommRing A] [CommRing B] (f : B →+* A)
  (R : SimplexCategory ⥤ CommAlgCat.{0} A)
local notation "X₀" => Functor.obj (RelativeAlgebra.modules A) R
local notation "X₁" => Functor.obj (RelativeAlgebra.modules B) (R ⋙ changeCoeffs f)

private theorem termMem (n : ℕ) (z : (X₀).obj ⦋n⦌) :
    z ∈ term X₀ n ↔ z ∈ term X₁ n := by
  cases n with
  | zero => rw [term, term]; exact iff_of_true (by trivial) (by trivial)
  | succ n => exact (mem_term X₀ n z).trans (mem_term X₁ n z).symm

private def termIso (n : ℕ) :
    (ModuleCat.restrictScalars f).obj ((normalized X₀).X n) ≅ (normalized X₁).X n :=
  LinearEquiv.toModuleIso (show ((ModuleCat.restrictScalars f).obj ((normalized X₀).X n)) ≃ₗ[B]
      (normalized X₁).X n from
    { toFun := fun z => ⟨z.val, (termMem f R n z.val).mp z.property⟩
      invFun := fun z => ⟨z.val, (termMem f R n z.val).mpr z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun b z => by
        apply Subtype.ext
        show f b • (z.val : R.obj ⦋n⦌) = b • (show (changeCoeffs f).obj (R.obj ⦋n⦌) from z.val)
        exact (Algebra.smul_def (f b) (show R.obj ⦋n⦌ from z.val)).trans
          (Algebra.smul_def b (show (changeCoeffs f).obj (R.obj ⦋n⦌) from z.val)).symm })

private def normalizedIso :
    ((ModuleCat.restrictScalars f).mapHomologicalComplex (.up ℕ)).obj (normalized X₀) ≅
      normalized X₁ :=
  HomologicalComplex.Hom.isoOfComponents (termIso f R) (by
    intro n j h
    obtain rfl : n + 1 = j := h
    rw [Functor.mapHomologicalComplex_obj_d, normalized_d, normalized_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    exact (step_val X₁ n ((termIso f R n).hom z)).trans (step_val X₀ n z).symm)

private def barComplexIso {p : A} {q : B} {Q l : ℕ} (e : A ≃+* B)
    (h : Associated (e p) q) (d : Localization.Away p ≃+* Localization.Away q)
    (hd : ∀ a, d (algebraMap A _ a) = algebraMap B _ (e a))
    (U : HodgeTateBar A p Q l) :
    ((ModuleCat.restrictScalars e.symm.toRingHom).mapHomologicalComplex (.up ℤ)).obj
      (hodgeTateBarComplex U) ≅ hodgeTateBarComplex (transportBar e h d hd U) :=
  (HomologicalComplex.mapHomologicalComplexExtendIso _ _ _).symm ≪≫
    (ComplexShape.embeddingUpNat.extendFunctor _).mapIso (normalizedIso e.symm.toRingHom U.bar)

end Normalize

section DerivedTransport

variable {A B T W : Type} [CommRing A] [CommRing B] [CommRing T] [CommRing W]
local notation "res" f:arg => CategoryTheory.Functor.mapDerivedCategory (ModuleCat.restrictScalars f)

private def resEquiv (e : A ≃+* B) (K : DerivedCategory (ModuleCat.{0} A)) :
    (res e.symm.toRingHom).obj K ≅ (bc e.toRingHom).obj K :=
  (totalDerivedExtensionScalarsId.{0,0} _).app ((res e.symm.toRingHom).obj K) ≪≫
    (StacksDraft.DerivedRingIso.derivedExtensionScalarsRestrictIso
      e.toRingHom e.symm.toRingHom e.symm_apply_apply e.apply_symm_apply (RingHom.id B)).app K

private def resComp (f : A →+* B) (g : B →+* T) (K : DerivedCategory (ModuleCat.{0} T)) :
    (res f).obj ((res g).obj K) ≅ (res (g.comp f)).obj K :=
  (Functor.mapDerivedCategoryCompIso (ModuleCat.restrictScalars g)
    (ModuleCat.restrictScalars f)).app K ≪≫
    (Stacks.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _
      (ModuleCat.restrictScalarsComp f g).symm).app K

private def resSquare (e : A ≃+* B) (d : T ≃+* W) (j : A →+* T) (i : B →+* W)
    (h : ∀ a, d (j a) = i (e a)) (K : DerivedCategory (ModuleCat.{0} T)) :
    (res e.symm.toRingHom).obj ((res j).obj K) ≅
      (res i).obj ((res d.symm.toRingHom).obj K) := by
  have he : j.comp e.symm.toRingHom = d.symm.toRingHom.comp i := by
    ext b
    show j (e.symm b) = d.symm (i b)
    rw [← d.symm_apply_apply (j _), h, e.apply_symm_apply]
  exact resComp _ _ K ≪≫ eqToIso (congrArg (fun f => (res f).obj K) he) ≪≫
    (resComp _ _ K).symm

private def chartSquare (e : A ≃+* B) (d : T ≃+* W) (j : A →+* T) (i : B →+* W)
    (h : ∀ a, d (j a) = i (e a)) (K : DerivedCategory (ModuleCat.{0} A)) :
    (res e.symm.toRingHom).obj ((res j).obj ((bc j).obj K)) ≅
      (res i).obj ((bc i).obj ((res e.symm.toRingHom).obj K)) :=
  resSquare e d j i h _ ≪≫ (res i).mapIso
    (resEquiv d _ ≪≫ (baseChangeComp j d.toRingHom).app K ≪≫
      eqToIso (congrArg (fun f => (bc f).obj K)
        (show d.toRingHom.comp j = i.comp e.toRingHom from RingHom.ext h)) ≪≫
      ((baseChangeComp e.toRingHom i).app K).symm ≪≫ (bc i).mapIso (resEquiv e K).symm)

-- Exact extension along the flat twisted chart is computed degree by degree.
private def flatComparison (f : A →+* T) (hf : f.Flat) (K : CochainComplex (ModuleCat.{0} A) ℤ) :
    (bc f).obj (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).obj K) := by
  let D := derivedExtensionScalarsGeneral.{0,0,0} f
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  have : (ModuleCat.extendScalars.{0,0,0} f).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj f).isLeftAdjoint
  have hF : (HomologicalComplex.quasiIso (ModuleCat.{0} A) (ComplexShape.up ℤ)).IsInvertedBy
      (extensionOfScalarsComplexGeneral.{0,0,0} f) := by
    intro P L φ hφ
    have : QuasiIso φ := hφ
    change IsIso (DerivedCategory.Q.map
      (((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).map φ))
    infer_instance
  have hD : IsIso D.comparison :=
    Functor.isIso_of_isLeftDerivedFunctor_of_inverts D.functor D.comparison hF
  have h : IsIso (D.comparison.app K) := by infer_instance
  exact @asIso _ _ _ _ (D.comparison.app K) h

end DerivedTransport

section HTCompletion

open CochainComplex CochainComplex.DerivedExtensionScalars

variable {S T : Type} [CommRing S] [CommRing T]
local notation "ChMap(" G ")" => CategoryTheory.Functor.mapHomologicalComplex G (ComplexShape.up ℤ)

private theorem htConeQuasi {K L : CochainComplex (ModuleCat.{0} T) ℤ} (d : K ⟶ K) (d' : L ⟶ L)
    (u : K ⟶ L) (h : d ≫ u = u ≫ d') (hu : QuasiIso u) :
    QuasiIso (mappingCone.map d d' u u h) := by
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  let m := DerivedCategory.Q.mapTriangle.map (mappingCone.triangleMap d d' u u h)
  have e : IsIso (DerivedCategory.Q.map u) := inferInstance
  exact Pretriangulated.isIso₃_of_isIso₁₂ m
    (DerivedCategory.mappingCone_triangle_distinguished d)
    (DerivedCategory.mappingCone_triangle_distinguished d') e e

-- Naturality of the comparison between the image of a cone and the cone of the image.
private theorem htConeNaturality {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] [HasBinaryBiproducts C] [HasBinaryBiproducts D]
    (H : C ⥤ D) [H.Additive] {F₁ G₁ F₂ G₂ : CochainComplex C ℤ}
    (φ₁ : F₁ ⟶ G₁) (φ₂ : F₂ ⟶ G₂) (f : F₁ ⟶ F₂) (g : G₁ ⟶ G₂) (hf : φ₁ ≫ g = f ≫ φ₂)
    (hf' : (H.mapHomologicalComplex (.up ℤ)).map φ₁ ≫ (H.mapHomologicalComplex (.up ℤ)).map g =
      (H.mapHomologicalComplex (.up ℤ)).map f ≫ (H.mapHomologicalComplex (.up ℤ)).map φ₂) :
    mappingCone.map _ _ ((H.mapHomologicalComplex (.up ℤ)).map f)
        ((H.mapHomologicalComplex (.up ℤ)).map g) hf' ≫
        (mappingCone.mapHomologicalComplexIso φ₂ H).inv =
      (mappingCone.mapHomologicalComplexIso φ₁ H).inv ≫
        (H.mapHomologicalComplex (.up ℤ)).map (mappingCone.map φ₁ φ₂ f g hf) := by
  ext n
  dsimp [mappingCone.mapHomologicalComplexIso]
  rw [mappingCone.mapHomologicalComplexXIso_eq φ₂ H n (n + 1) rfl,
    mappingCone.mapHomologicalComplexXIso_eq φ₁ H n (n + 1) rfl]
  rw [mappingCone.ext_from_iff _ (n + 1) n rfl]
  constructor
  · simp [mappingCone.map]
    rw [← H.map_comp, ← H.map_comp]
    congr 1
    simp
  · simp [mappingCone.map]
    rw [← H.map_comp, ← H.map_comp]
    congr 1
    simp

variable (G : ModuleCat.{0} S ⥤ ModuleCat.{0} T) [G.Additive]
    (a : S) (b : T) (K : CochainComplex (ModuleCat.{0} S) ℤ) (L : CochainComplex (ModuleCat.{0} T) ℤ)

-- Compare each power cone, retaining compatibility with the transition maps.
private theorem htStageMaps (hs : ∀ n : ℕ, (ChMap(G)).map (a ^ n • 𝟙 K) =
      b ^ n • 𝟙 ((ChMap(G)).obj K))
    (u : (ChMap(G)).obj K ⟶ L) (hu : QuasiIso u) :
    ∃ p : ∀ n, (ChMap(G)).obj (derivedElemStage a K n) ⟶ derivedElemStage b L n,
      (∀ n, QuasiIso (p n)) ∧ ∀ n, (ChMap(G)).map (derivedElemStep a K n) ≫ p n =
        p (n + 1) ≫ derivedElemStep b L n := by
  let F := ChMap(G)
  let d := fun n : ℕ => a ^ (n + 1) • 𝟙 K
  let d' := fun n : ℕ => b ^ (n + 1) • 𝟙 L
  have sq (n : ℕ) : F.map (d n) ≫ u = u ≫ d' n := by
    simp only [F, d, d', hs, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id]
  let e := fun n => mappingCone.mapHomologicalComplexIso (d n) G
  let v := fun n => mappingCone.map _ _ u u (sq n)
  refine ⟨fun n => (e n).hom ≫ v n, fun n =>
    quasiIso_comp (e n).hom (v n) (hφ' := htConeQuasi _ _ u (sq n) hu), ?_⟩
  intro n
  have h : d (n + 1) ≫ 𝟙 K = (a • 𝟙 K) ≫ d n := by
    simp only [d, Category.comp_id, Linear.comp_smul, smul_smul, pow_succ a (n + 1)]
  have h' : F.map (d (n + 1)) ≫ F.map (𝟙 K) = F.map (a • 𝟙 K) ≫ F.map (d n) := by
    rw [← F.map_comp, h, F.map_comp]
  have ht : F.map (a • 𝟙 K) = b • 𝟙 (F.obj K) := by simpa only [pow_one] using hs 1
  have hb : d' (n + 1) ≫ 𝟙 L = (b • 𝟙 L) ≫ d' n := by
    simp only [d', Category.comp_id, Linear.comp_smul, smul_smul, pow_succ b (n + 1)]
  let A := mappingCone.map _ _ (a • 𝟙 K) (𝟙 K) h
  let B := mappingCone.map _ _ (F.map (a • 𝟙 K)) (F.map (𝟙 K)) h'
  let C := mappingCone.map _ _ (b • 𝟙 L) (𝟙 L) hb
  have hnat : F.map A ≫ (e n).hom = (e (n + 1)).hom ≫ B := by
    apply (e n).eq_comp_inv.mp
    rw [Category.assoc]
    exact (e (n + 1)).inv_comp_eq.mp (htConeNaturality G _ _ _ _ h h').symm
  have hsquare : B ≫ v n = v (n + 1) ≫ C := by
    dsimp only [B, v, C]
    rw [← mappingCone.map_comp, ← mappingCone.map_comp]
    congr 1 <;> simp only [ht, F.map_id, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id]
  have hstep : F.map A ≫ (e n).hom ≫ v n = ((e (n + 1)).hom ≫ v (n + 1)) ≫ C := by
    rw [← Category.assoc, hnat, Category.assoc, hsquare, Category.assoc]
  rw [derivedElemStep_def, derivedElemStep_def]
  exact hstep

-- The product comparison intertwines the two one-minus-shift operators.
private theorem htMilnorMap [PreservesLimitsOfShape (Discrete ℕ) G]
    (p : ∀ n, (ChMap(G)).obj (derivedElemStage a K n) ⟶ derivedElemStage b L n)
    (hp : ∀ n, QuasiIso (p n))
    (hs : ∀ n, (ChMap(G)).map (derivedElemStep a K n) ≫ p n = p (n + 1) ≫ derivedElemStep b L n) :
    ∃ q : (ChMap(G)).obj (∏ᶜ derivedElemStage a K) ⟶ ∏ᶜ derivedElemStage b L,
      QuasiIso q ∧ (ChMap(G)).map (derivedElemOneMinusShift a K) ≫ q =
        q ≫ derivedElemOneMinusShift b L := by
  let F := ChMap(G)
  let q := piComparison F (derivedElemStage a K) ≫ Limits.Pi.map p
  have hq (n : ℕ) : q ≫ Pi.π (derivedElemStage b L) n =
      F.map (Pi.π (derivedElemStage a K) n) ≫ p n := by
    dsimp only [q]
    rw [Category.assoc, Pi.map_π, ← Category.assoc, piComparison_comp_π]
  refine ⟨q, ?_, ?_⟩
  · have : QuasiIso (Limits.Pi.map p) := by
      have := Stacks.DerivedProducts.quasiIso_isStableUnderProductsOfShape
        (A := ModuleCat.{0} T) (I := ℕ)
      let τ : Discrete.functor (fun n => F.obj (derivedElemStage a K n)) ⟶
          Discrete.functor (derivedElemStage b L) := Discrete.natTrans fun n => p n.as
      exact MorphismProperty.limMap (W := HomologicalComplex.quasiIso _ (.up ℤ)) τ
        fun n => (HomologicalComplex.mem_quasiIso_iff _).mpr (hp n.as)
    exact quasiIso_comp (piComparison F (derivedElemStage a K)) (Limits.Pi.map p)
  · apply Pi.hom_ext
    intro n
    rw [Category.assoc, hq, ← F.map_comp_assoc, derivedElemOneMinusShift_π, F.map_sub,
      F.map_comp, Preadditive.sub_comp, Category.assoc, hs, Category.assoc q,
      derivedElemOneMinusShift_π, Preadditive.comp_sub, hq, ← Category.assoc q, hq, Category.assoc]

private theorem htMilnorQuasi [PreservesLimitsOfShape (Discrete ℕ) G]
    (hs : ∀ n : ℕ, (ChMap(G)).map (a ^ n • 𝟙 K) = b ^ n • 𝟙 ((ChMap(G)).obj K))
    (u : (ChMap(G)).obj K ⟶ L) (hu : QuasiIso u) :
    Nonempty (DerivedCategory.Q.obj ((ChMap(G)).obj (derivedElemCompletion a K)) ≅
      DerivedCategory.Q.obj (derivedElemCompletion b L)) := by
  obtain ⟨p, hp, hs'⟩ := htStageMaps G a b K L hs u hu
  obtain ⟨q, hq, he⟩ := htMilnorMap G a b K L p hp hs'
  let d := derivedElemOneMinusShift a K
  let v := mappingCone.map _ _ q q he
  have hv := (CochainComplex.quasiIso_shift_iff v (-1)).mpr (htConeQuasi _ _ q he hq)
  let e := ((ChMap(G)).commShiftIso (-1 : ℤ)).app (mappingCone d) ≪≫
    (CategoryTheory.shiftFunctor _ (-1 : ℤ)).mapIso (mappingCone.mapHomologicalComplexIso d G)
  exact ⟨DerivedCategory.Q.mapIso e ≪≫ @asIso _ _ _ _ (DerivedCategory.Q.map (v⟦(-1 : ℤ)⟧'))
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hv)⟩

-- Apply the power-cone construction on both legs of a roof.
private theorem completionTransport (e : S ≃+* T)
    (α : (ModuleCat.restrictScalars e.symm.toRingHom).mapDerivedCategory.obj
      (DerivedCategory.Q.obj K) ≅ DerivedCategory.Q.obj L) :
    Nonempty ((ModuleCat.restrictScalars e.symm.toRingHom).mapDerivedCategory.obj
      (DerivedCategory.Q.obj (derivedElemCompletion a K)) ≅
        DerivedCategory.Q.obj (derivedElemCompletion (e a) L)) := by
  let F := ModuleCat.restrictScalars.{0,0,0} e.symm.toRingHom
  let β := (F.mapDerivedCategoryFactors.app K).symm ≪≫ α
  obtain ⟨Z, u, s, hs, he⟩ := DerivedCategory.left_fac β.hom
  have hu : IsIso (DerivedCategory.Q.map u) := by
    have h : DerivedCategory.Q.map u = β.hom ≫ DerivedCategory.Q.map s := by
      rw [he, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [h]
    infer_instance
  have hm (n : ℕ) : (ChMap(F)).map (a ^ n • 𝟙 K) =
      e a ^ n • 𝟙 ((ChMap(F)).obj K) := by
    ext i x
    show a ^ n • (show K.X i from x) = e.symm (e a ^ n) • (show K.X i from x)
    rw [map_pow, e.symm_apply_apply]
  obtain ⟨u'⟩ := htMilnorQuasi F a (e a) K Z hm u
    ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp hu)
  obtain ⟨s'⟩ := htMilnorQuasi (𝟭 (ModuleCat.{0} T)) (e a) (e a) L Z
    (fun _ => rfl) s ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp hs)
  exact ⟨F.mapDerivedCategoryFactors.app _ ≪≫ u' ≪≫ s'.symm⟩

end HTCompletion

section DifferentialForms

variable {A B T W : Type} [CommRing A] [CommRing B] [CommRing T] [CommRing W]
  [Algebra A T] [Algebra B W]

private def diffBasis {l : ℕ} (fr : MvPolynomial (Fin l) A →ₐ[A] T)
    (et : fr.toRingHom.Etale) : Module.Basis (Fin l) T Ω[T⁄A] := by
  let P := MvPolynomial (Fin l) A
  let : Algebra P T := fr.toRingHom.toAlgebra
  have : IsScalarTower A P T := IsScalarTower.of_algebraMap_eq fun a => (fr.commutes a).symm
  have : Algebra.Etale P T := et.toAlgebra
  exact ((KaehlerDifferential.mvPolynomialBasis A (Fin l)).baseChange T).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A P T)

private theorem changeFrame (e : A ≃+* B) (d : T ≃+* W)
    (h : ∀ a, d (algebraMap A T a) = algebraMap B W (e a))
    {l : ℕ} (fr : MvPolynomial (Fin l) A →ₐ[A] T) (et : fr.toRingHom.Etale) :
    ∃ fr' : MvPolynomial (Fin l) B →ₐ[B] W, fr'.toRingHom.Etale := by
  let r := MvPolynomial.mapEquiv (Fin l) e.symm
  let u := d.toRingHom.comp (fr.toRingHom.comp r.toRingHom)
  have hu (b : B) : u (algebraMap B _ b) = algebraMap B W b := by
    show d (fr (r (algebraMap B _ b))) = _
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.mapEquiv_apply, MvPolynomial.map_C,
      ← MvPolynomial.algebraMap_eq, fr.commutes, h, RingEquiv.coe_toRingHom, e.apply_symm_apply]
  exact ⟨{ __ := u, commutes' := hu }, RingHom.Etale.respectsIso.1 _ d (RingHom.Etale.respectsIso.2 _ r et)⟩

private def formsCoordinates {l : ℕ} (b : Module.Basis (Fin l) T Ω[T⁄A]) (n : ℕ) :
    (KaehlerDifferential.deRhamComplex A T).X n ≅
      ModuleCat.of A (Set.powersetCard (Fin l) n → T) :=
  ((b.exteriorPower n).equivFun.restrictScalars A).toModuleIso

private def changeCoordinates (e : A ≃+* B) (d : T ≃+* W)
    (h : ∀ a, d (algebraMap A T a) = algebraMap B W (e a)) (ι : Type) :
    (ModuleCat.restrictScalars e.symm.toRingHom).obj (ModuleCat.of A (ι → T)) ≅
      ModuleCat.of B (ι → W) := by
  let N := (ModuleCat.restrictScalars e.symm.toRingHom).obj (ModuleCat.of A (ι → T))
  let f : N ≃ₗ[B] (ι → W) :=
    { toFun := fun x i => d (x i)
      invFun := fun x i => d.symm (x i)
      left_inv := fun x => funext fun i => d.symm_apply_apply (x i)
      right_inv := fun x => funext fun i => d.apply_symm_apply (x i)
      map_add' := fun x y => funext fun i => map_add d (x i) (y i)
      map_smul' := fun b x => by
        funext i
        show d (e.symm b • x i) = b • d (x i)
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, h, e.apply_symm_apply] }
  exact f.toModuleIso

private theorem changeForms (e : A ≃+* B) (d : T ≃+* W)
    (h : ∀ a, d (algebraMap A T a) = algebraMap B W (e a))
    {l : ℕ} (fr : MvPolynomial (Fin l) A →ₐ[A] T) (et : fr.toRingHom.Etale)
    (n : ℕ) :
    Nonempty ((ModuleCat.restrictScalars e.symm.toRingHom).obj
      ((KaehlerDifferential.deRhamComplex A T).X n) ≅
        (KaehlerDifferential.deRhamComplex B W).X n) := by
  obtain ⟨fr', et'⟩ := changeFrame e d h fr et
  exact ⟨(ModuleCat.restrictScalars e.symm.toRingHom).mapIso (formsCoordinates (diffBasis fr et) n)
    ≪≫ changeCoordinates e d h _ ≪≫ (formsCoordinates (diffBasis fr' et') n).symm⟩

end DifferentialForms

section BarUniqueness

variable {O : Type} [CommRing O] {π : O} {Q l : ℕ}

private def barLevelEquiv (U V : HodgeTateBar O π Q l) (a : SimplexCategory) :
    U.bar.obj a ≃ₐ[O] V.bar.obj a :=
  (AlgEquiv.ofInjective (U.embed a) (U.inj a)).trans
    (((U.embed a).range.equivOfEq (V.embed a).range ((U.lattice a).trans (V.lattice a).symm)).trans
      (AlgEquiv.ofInjective (V.embed a) (V.inj a)).symm)

private theorem barLevelEquiv_embed (U V : HodgeTateBar O π Q l) (a : SimplexCategory)
    (u : U.bar.obj a) :
    V.embed a (barLevelEquiv U V a u) = U.embed a u := by
  rw [← AlgEquiv.ofInjective_apply (V.embed a) (V.inj a)]
  simp only [barLevelEquiv, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply,
    Subalgebra.equivOfEq_apply, AlgEquiv.ofInjective_apply]

private def barIso (U V : HodgeTateBar O π Q l) : U.bar ≅ V.bar :=
  NatIso.ofComponents (fun a => CommAlgCat.isoMk (barLevelEquiv U V a)) (by
    intro a b f
    apply CommAlgCat.hom_ext
    apply AlgHom.ext
    intro z
    show barLevelEquiv U V b (U.bar.map f z) =
      V.bar.map f (barLevelEquiv U V a z)
    apply V.inj b
    rw [barLevelEquiv_embed, V.subdivision, barLevelEquiv_embed, U.subdivision])

private def barChartIso (T : Type) [CommRing T] (j : O →+* T)
    (U V : HodgeTateBar O π Q l) :
    ((ModuleCat.restrictScalars j).mapHomologicalComplex (.up ℤ)).obj
      (((ModuleCat.extendScalars j).mapHomologicalComplex (.up ℤ)).obj (hodgeTateBarComplex U)) ≅
    ((ModuleCat.restrictScalars j).mapHomologicalComplex (.up ℤ)).obj
      (((ModuleCat.extendScalars j).mapHomologicalComplex (.up ℤ)).obj (hodgeTateBarComplex V)) :=
  ((ModuleCat.restrictScalars j).mapHomologicalComplex (.up ℤ)).mapIso
    (((ModuleCat.extendScalars j).mapHomologicalComplex (.up ℤ)).mapIso
      ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso
        ((RelativeAlgebra.cochains O).mapIso (barIso U V))))

end BarUniqueness

section Chart

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
variable (x : PlaceIndex F H)
local notation "S" => PowerSeries (𝓞 H)
local notation "A" => htFibreRing G (PlaceIndex.v x) (PlaceIndex.w x)
local notation "A'" => twistedHtFibreRing G (PlaceIndex.v x) (PlaceIndex.w x)
local notation "T" R:arg => htTwistedAlgebra G (PlaceIndex.v x) (PlaceIndex.w x) R
local notation "P" => htFibreUniformizer G (PlaceIndex.v x) (PlaceIndex.w x)
local notation "Q" => Ideal.absNorm (HeightOneSpectrum.asIdeal (PlaceIndex.v x))
local notation "res" f:arg => CategoryTheory.Functor.mapDerivedCategory (ModuleCat.restrictScalars f)
variable {O : Type} [CommRing O]

private theorem twistEquiv (e : A ≃+* O) (b : 𝓞 H →+* O)
    (hb : ∀ a, e (toHtFibreRing G x.v x.w
      (PowerSeries.C (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal x.v)) a))) = b a)
    (R : CommAlgCat.{0} (𝓞 H)) :
    let W := (ScalarTarget b) ⊗[𝓞 H] (↑R)
    let i := (algebraMap (ScalarTarget b) W).comp (ScalarTarget.ringEquiv b).symm.toRingHom
    ∃ d : T R ≃+* W, ∀ a, d (algebraMap A (T R) a) = i (e a) := by
  let r := twistedHtFibreRingEquiv G x.v x.w
  let y := (ScalarTarget.ringEquiv b).symm
  let s := (r.trans e).trans y
  have hs (a : 𝓞 H) : s (algebraMap (𝓞 H) A' a) = algebraMap (𝓞 H) (ScalarTarget b) a := by
    show y (e (twistedHtFibreRingEquiv G x.v x.w _)) = _
    rw [twistedHtFibreRing_algebraMap_B, hb]
    rfl
  let u : A' ≃ₐ[𝓞 H] ScalarTarget b := AlgEquiv.ofCommutes s hs
  let D := Algebra.TensorProduct.congr u (AlgEquiv.refl : (↑R) ≃ₐ[𝓞 H] (↑R))
  refine ⟨D.toRingEquiv, fun a => ?_⟩
  show D (r.symm a ⊗ₜ[𝓞 H] (1 : R)) = y (e a) ⊗ₜ[𝓞 H] (1 : R)
  rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  show y (e (r (r.symm a))) ⊗ₜ[𝓞 H] (1 : R) = _
  rw [r.apply_symm_apply]

private theorem twistFlat (R : (smoothBAlgebras H).FullSubcategory) :
    (algebraMap A (T R.obj)).Flat := by
  have : Algebra.Smooth (𝓞 H) R.obj := R.property
  have hf := RingHom.Flat.isStableUnderBaseChange.tensorProduct A'
    (RingHom.flat_algebraMap_iff.mpr (Algebra.Smooth.flat (𝓞 H) R.obj))
  exact RingHom.Flat.comp (f := (twistedHtFibreRingEquiv G x.v x.w).symm.toRingHom)
    (RingHom.Flat.of_bijective (twistedHtFibreRingEquiv G x.v x.w).symm.bijective) hf

private theorem barForms (R : (smoothBAlgebras H).FullSubcategory) {l : ℕ}
    (frame : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R.obj) (et : frame.toRingHom.Etale)
    (U : HodgeTateBar A P Q l)
    (hr : x.v.asIdeal.ramificationIdx ℤ = 1) (hq : Q = residueChar x.v) (n : ℕ) :
    Nonempty ((DerivedCategory.homologyFunctor (ModuleCat.{0} A) (n : ℤ)).obj
      (htBarChart G x.v x.w U R.obj) ≅ (KaehlerDifferential.deRhamComplex A (T R.obj)).X n) := by
  obtain ⟨E, _, _⟩ := (htBarChart_degreeOne_exterior G x.v x.w x.liesOver hr hq R l frame et U).1
  let K := htBarChartLinearComplex G x.v x.w U R.obj
  let F₀ := ModuleCat.restrictScalars.{0,0,0} (algebraMap A (T R.obj))
  exact ⟨(DerivedCategory.homologyFunctorFactors _ (n : ℤ)).app
    (htBarChartComplex G x.v x.w U R.obj) ≪≫
      (F₀.mapHomologicalComplexHomologyIso (.up ℤ) (n : ℤ)).app K ≪≫
        F₀.mapIso (E n).symm.toModuleIso⟩

private theorem chartIso (R : (smoothBAlgebras H).FullSubcategory)
    {l : ℕ} (U : HodgeTateBar A P Q l) {p : O} (e : A ≃+* O) (hp : Associated (e P) p)
    {W : Type} [CommRing W] (i : O →+* W) (d : T R.obj ≃+* W)
    (h : ∀ a, d (algebraMap A (T R.obj) a) = i (e a)) :
    ∃ V : HodgeTateBar O p Q l,
      Nonempty ((res e.symm.toRingHom).obj (htBarChart G x.v x.w U R.obj) ≅
        (res i).obj ((bc i).obj (DerivedCategory.Q.obj (hodgeTateBarComplex V)))) := by
  obtain ⟨δ, hδ⟩ := awayEquiv e hp
  let j := algebraMap A (T R.obj)
  let K := hodgeTateBarComplex U
  let F₀ := ModuleCat.restrictScalars.{0,0,0} e.symm.toRingHom
  let F₁ := ModuleCat.restrictScalars.{0,0,0} j
  let V := transportBar e hp δ hδ U
  let α : F₀.mapDerivedCategory.obj (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj (hodgeTateBarComplex V) :=
    F₀.mapDerivedCategoryFactors.app K ≪≫ DerivedCategory.Q.mapIso (barComplexIso e hp δ hδ U)
  let β : (res j).obj ((bc j).obj (DerivedCategory.Q.obj K)) ≅ htBarChart G x.v x.w U R.obj :=
    F₁.mapDerivedCategory.mapIso (flatComparison j (twistFlat G x R) K) ≪≫
      F₁.mapDerivedCategoryFactors.app _
  exact ⟨V, ⟨F₀.mapDerivedCategory.mapIso β.symm ≪≫ chartSquare e d j i h _ ≪≫
    (res i).mapIso ((bc i).mapIso α)⟩⟩

private theorem chartForms (R : (smoothBAlgebras H).FullSubcategory) {l : ℕ}
    (frame : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R.obj) (et : frame.toRingHom.Etale)
    (U : HodgeTateBar A P Q l) (e : A ≃+* O)
    {W : Type} [CommRing W] (i : O →+* W) (d : T R.obj ≃+* W)
    (h : ∀ a, d (algebraMap A (T R.obj) a) = i (e a))
    (hr : x.v.asIdeal.ramificationIdx ℤ = 1) (hq : Q = residueChar x.v) (n : ℕ) :
    letI : Algebra O W := i.toAlgebra
    Nonempty ((DerivedCategory.homologyFunctor (ModuleCat.{0} O) (n : ℤ)).obj
      ((res e.symm.toRingHom).obj (htBarChart G x.v x.w U R.obj)) ≅
        (KaehlerDifferential.deRhamComplex O W).X n) := by
  let : Algebra O W := i.toAlgebra
  obtain ⟨fr, _, hfr⟩ := htTwistedAlgebra_frame_etale G x.v x.w x.liesOver R l frame et
  obtain ⟨u⟩ := barForms G x R frame et U hr hq n
  obtain ⟨v⟩ := changeForms (W := W) e d h fr hfr n
  let F₀ := ModuleCat.restrictScalars.{0,0,0} e.symm.toRingHom
  exact ⟨(F₀.mapDerivedCategoryHomologyIso (n : ℤ)).app _ ≪≫ F₀.mapIso u ≪≫ v⟩

private def fibreExtension (f : S →+* O) (e : A ≃+* O)
    (he : ∀ z, e (toHtFibreRing G x.v x.w z) = f z)
    (K : DerivedCategory (ModuleCat.{0} S)) :
    (bc f).obj K ≅ (res e.symm.toRingHom).obj ((bc (toHtFibreRing G x.v x.w)).obj K) :=
  eqToIso (congrArg (fun u => (bc u).obj K) (show f =
    e.toRingHom.comp (toHtFibreRing G x.v x.w) from (RingHom.ext he).symm)) ≪≫
    ((baseChangeComp _ _).app K).symm ≪≫ (resEquiv e _).symm

private theorem completedChart (R : (smoothBAlgebras H).FullSubcategory) {l : ℕ}
    (frame : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R.obj) (et : frame.toRingHom.Etale)
    (U : HodgeTateBar A P Q l) (f : S →+* O) (e : A ≃+* O)
    (he : ∀ z, e (toHtFibreRing G x.v x.w z) = f z)
    (Z : DerivedCategory (ModuleCat.{0} O))
    (α : (res e.symm.toRingHom).obj (htBarChart G x.v x.w U R.obj) ≅ Z) :
    Nonempty ((bc f).obj (DerivedCategory.Q.obj (derivedElemCompletion (PowerSeries.X : S)
        ((adamsComplexExtFunctor G).obj R.obj))) ≅
      DerivedCategory.Q.obj (derivedElemCompletion (f PowerSeries.X)
        (DerivedCategory.Q.objPreimage Z))) := by
  obtain ⟨V, ⟨β⟩⟩ := deformedDeRham_integralHodgeTate_completed G x.v x.w x.liesOver
    (canonicalLocalGround g x.liesOver) _ (canonicalLocalUniformizer_irreducible x.v)
    R l frame et
  let F₀ := res e.symm.toRingHom
  let γ : htBarChart G x.v x.w V R.obj ≅ htBarChart G x.v x.w U R.obj :=
    DerivedCategory.Q.mapIso (barChartIso (T R.obj) (algebraMap A (T R.obj)) V U)
  obtain ⟨δ⟩ := completionTransport (toHtFibreRing G x.v x.w PowerSeries.X)
    (htBarChartComplex G x.v x.w V R.obj) (DerivedCategory.Q.objPreimage Z) e
    (F₀.mapIso γ ≪≫ α ≪≫ (DerivedCategory.Q.objObjPreimageIso Z).symm)
  rw [he] at δ
  exact ⟨fibreExtension G x f e he _ ≪≫ F₀.mapIso β ≪≫ δ⟩

/-- Paper: Complete III.4.4.1.1, p. 336 and IV.2.5.2 (3), p. 424. Transport the framed
comparison to an isomorphic coefficient ring with an associated generator. The ordinary
and completed comparisons use a single bar, with derived extension to the twisted chart. -/
public theorem framedBarOverEquiv (R : (smoothBAlgebras H).FullSubcategory) {l : ℕ}
    (frame : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R.obj) (et : frame.toRingHom.Etale)
    (f : S →+* O) (e : A ≃+* O) (he : ∀ z, e (toHtFibreRing G x.v x.w z) = f z)
    (p : O) (hp : Associated (e P) p) :
    let σ := (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal x.v))).toRingHom
    let b := f.comp (PowerSeries.C.comp σ)
    let W := (ScalarTarget b) ⊗[𝓞 H] (↑R.obj)
    let i := (algebraMap (ScalarTarget b) W).comp (ScalarTarget.ringEquiv b).symm.toRingHom
    ∃ V : HodgeTateBar O p Q l,
      let Z := (res i).obj ((bc i).obj (DerivedCategory.Q.obj (hodgeTateBarComplex V)))
      (x.v.asIdeal.ramificationIdx ℤ = 1 → Q = residueChar x.v →
        letI : Algebra O W := i.toAlgebra
        ∀ n : ℕ, Nonempty ((DerivedCategory.homologyFunctor (ModuleCat.{0} O) (n : ℤ)).obj Z ≅
          (KaehlerDifferential.deRhamComplex O W).X n)) ∧
      Nonempty ((bc f).obj ((adamsDerivedFunctor G).obj R.obj) ≅ Z) ∧
      Nonempty ((bc f).obj (DerivedCategory.Q.obj (derivedElemCompletion (PowerSeries.X : S)
        ((adamsComplexExtFunctor G).obj R.obj))) ≅
        DerivedCategory.Q.obj (derivedElemCompletion (f PowerSeries.X)
          (DerivedCategory.Q.objPreimage Z))) := by
  intro σ b W i
  obtain ⟨U, ⟨u⟩⟩ := adamsComplex_integralHodgeTate G x.v x.w x.liesOver
    (canonicalLocalGround g x.liesOver) _ (canonicalLocalUniformizer_irreducible x.v)
    R l frame et
  obtain ⟨d, hd⟩ := twistEquiv G x e b (fun a => he (PowerSeries.C (σ a))) R.obj
  obtain ⟨V, ⟨α⟩⟩ := chartIso G x R U e hp i d hd
  refine ⟨V, fun hr hq n => ?_, ⟨fibreExtension G x f e he _ ≪≫
    (res e.symm.toRingHom).mapIso u ≪≫ α⟩, completedChart G x R frame et U f e he _ α⟩
  obtain ⟨v⟩ := chartForms G x R frame et U e i d hd hr hq n
  exact ⟨(DerivedCategory.homologyFunctor (ModuleCat.{0} O) (n : ℤ)).mapIso α.symm ≪≫ v⟩

end Chart

end Masullo.PartIV.Shtukas
