module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameLocalComparisonAssembly_Expansion
import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameLocalComparisonAssembly_Imports

/-!
# From completed Jackson cochains to the fixed Kummer tower

Paper: Complete §§I.3.2.3, I.3.3.2.1 and Theorem I.3.5.3.1, pp. 85, 90 and 102.
BMS §9, Theorem 9.4(iii), Lemmas 9.6 and 9.13, pp. 70–72 and 76–77.
The target here is the décalage of continuous cochains for the given frame.
The comparison with pro-étale sections is a separate step.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.FixedAssembly

open CategoryTheory CategoryTheory.Limits Masullo.ADI.Scholze
open Ideal TauCeti TauCeti.Perfectoid KummerTorus EtaleKummerTower EnlargedKummer
open PeriodChart JacksonLog FrameLift
open scoped TensorProduct NormedField Valued

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

section Zero

open Analytification
variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  (R : smoothZ.FullSubcategory) [Subsingleton ((qTarget (.period c)).obj R)]
  (D : ModelCover (frameModelMap R c))

/-- Paper: Complete I.3.5.3.1, p. 102. The empty model comparison at the
actual formal sections functor, including restriction of scalars. -/
def zeroComparison : ((qSections (.period c)).obj R) ≅ formalSections c D := by
  rw [formalSections, RΓ_def]
  exact zeroModelIso R c D

theorem zeroFormalSections : IsZero (formalSections c D) :=
  (zeroModel_qSections (.period c) R).of_iso (zeroComparison c R D).symm

theorem zeroComparison_isIso (f : ((qSections (.period c)).obj R) ⟶ formalSections c D) :
    IsIso f :=
  (zeroModel_qSections (.period c) R).isIso (zeroFormalSections c R D) f

theorem zeroReverse_isIso (f : formalSections c D ⟶ ((qSections (.period c)).obj R)) :
    IsIso f :=
  (zeroFormalSections c R D).isIso (zeroModel_qSections (.period c) R) f

end Zero

section Graph

variable {k : Type} [CommRing k] (a : k)
  (C D : CochainComplex (ModuleCat.{0} k) ℤ)
  (e : ∀ i, C.X i ≅ D.X i)

private def graph (h : ∀ i (x : C.X i), D.d i (i+1) ((e i).hom x) =
    a • (e (i+1)).hom (C.d i (i+1) x))
    (i : ℤ) : C.X i →ₗ[k] etaTerm a D i where
  toFun x := ⟨((e i).hom x,(e (i+1)).hom (C.d i (i+1) x)),h i x,by
    dsimp only
    rw [h, ← ModuleCat.comp_apply (C.d i (i+1)), C.d_comp_d]
    exact (congrArg (a • ·) (map_zero (e (i+1+1)).hom.hom)).trans (smul_zero a)⟩
  map_add' x y := Subtype.ext (Prod.ext (map_add _ _ _) (by
    change (e _).hom (C.d _ _ (x + y)) = _ + _
    rw [map_add, map_add]))
  map_smul' r x := Subtype.ext (Prod.ext (map_smul _ _ _) (by
    change (e _).hom (C.d _ _ (r • x)) = r • _
    rw [map_smul, map_smul]))

private theorem graph_bijective (h : ∀ i (x : C.X i), D.d i (i+1) ((e i).hom x) =
    a • (e (i+1)).hom (C.d i (i+1) x))
    (reg : ∀ i, IsSMulRegular (D.X i) a) (i : ℤ) :
    Function.Bijective (graph a C D e h i) := by
  have he := ConcreteCategory.bijective_of_isIso (e i).hom
  refine ⟨fun x y heq => he.1 (congrArg (fun z : etaTerm a D i => z.val.1) heq),?_⟩
  intro z
  obtain ⟨x,hx⟩ := he.2 z.val.1
  refine ⟨x,Subtype.ext (Prod.ext hx (reg (i+1) ?_))⟩
  exact (h i x).symm.trans ((congrArg (D.d i (i+1)) hx).trans z.property.1)

/-- When d on D is a times d on C, the pair description of η is the
graph of the differential on C. Regularity gives uniqueness of the second entry. -/
private def graphIso (h : ∀ i (x : C.X i), D.d i (i+1) ((e i).hom x) =
    a • (e (i+1)).hom (C.d i (i+1) x))
    (reg : ∀ i, IsSMulRegular (D.X i) a) : C ≅ etaObj a D :=
  HomologicalComplex.Hom.isoOfComponents (fun i =>
    (LinearEquiv.ofBijective _ (graph_bijective a C D e h reg i)).toModuleIso) (by
      rintro i _ rfl
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun x => ?_
      rw [etaObj_d]
      refine Subtype.ext (Prod.ext rfl ?_)
      change (0 : D.X (i+1+1)) =
        (e (i+1+1)).hom (C.d (i+1) (i+1+1) (C.d i (i+1) x))
      rw [← ModuleCat.comp_apply (C.d i (i+1)), C.d_comp_d]
      exact (map_zero (e (i+1+1)).hom.hom).symm)

end Graph

section Extend

variable {k : Type} [CommRing k] (a : k)
  (C D : CochainComplex (ModuleCat.{0} k) ℕ) (e : ∀ n, C.X n ≅ D.X n)
local notation "ι₊" => ComplexShape.embeddingUpNat
local notation "C'" => HomologicalComplex.extend C ι₊
local notation "D'" => HomologicalComplex.extend D ι₊

private theorem extendTerms (i : ℤ) :
    ∃ f : (C').X i ≅ (D').X i, ∀ n (hn : (ι₊).f n = i),
      f = C.extendXIso ι₊ hn ≪≫ e n ≪≫ (D.extendXIso ι₊ hn).symm := by
  by_cases hi : ∃ n, (ι₊).f n = i
  · obtain ⟨n,hn⟩ := hi
    refine ⟨C.extendXIso ι₊ hn ≪≫ e n ≪≫ (D.extendXIso ι₊ hn).symm, fun m hm => ?_⟩
    have he := (ι₊).injective_f (hn.trans hm.symm)
    subst m
    rfl
  · push Not at hi
    exact ⟨(C.isZero_extend_X ι₊ i hi).iso (D.isZero_extend_X ι₊ i hi),
      fun n hn => (hi n hn).elim⟩

private theorem extendReg (reg : ∀ n, IsSMulRegular (D.X n) a) (i : ℤ) :
    IsSMulRegular ((D').X i) a := by
  by_cases hi : ∃ n, (ι₊).f n = i
  · obtain ⟨n,hn⟩ := hi
    let f := (D.extendXIso ι₊ hn).hom
    intro x y hxy
    exact (ConcreteCategory.bijective_of_isIso f).1 (reg n
      ((map_smul f.hom a x).symm.trans ((congrArg f hxy).trans (map_smul f.hom a y))))
  · push Not at hi
    have := ModuleCat.isZero_iff_subsingleton.mp (D.isZero_extend_X ι₊ i hi)
    exact fun _ _ _ => Subsingleton.elim _ _

private theorem extendScaled (h : ∀ n (x : C.X n), D.d n (n+1) ((e n).hom x) =
    a • (e (n+1)).hom (C.d n (n+1) x)) (i : ℤ) (x : (C').X i) :
    (D').d i (i+1) ((extendTerms C D e i).choose.hom x) =
      a • (extendTerms C D e (i+1)).choose.hom ((C').d i (i+1) x) := by
  by_cases hi : ∃ n, (ι₊).f n = i
  · obtain ⟨n,hn⟩ := hi
    have hs : (ι₊).f (n+1) = i+1 := by rw [← hn]; rfl
    rw [(extendTerms C D e i).choose_spec n hn,
      (extendTerms C D e (i+1)).choose_spec (n+1) hs, D.extend_d_eq ι₊ hn hs,
      C.extend_d_eq ι₊ hn hs]
    simp only [Iso.trans_hom, Iso.symm_hom, ← ModuleCat.comp_apply, Category.assoc,
      Iso.inv_hom_id_assoc]
    simp only [ModuleCat.comp_apply, h, map_smul]
  · push Not at hi
    have := ModuleCat.isZero_iff_subsingleton.mp (C.isZero_extend_X ι₊ i hi)
    rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero, map_zero, smul_zero]

end Extend

section Divide

variable {k A : Type} [CommRing k] [AddCommGroup A] [Module k A]
  {d : ℕ} (a : k) {D : Fin d → Module.End k A}
local notation "ι₊" => ComplexShape.embeddingUpNat

private theorem scaled_d (hc : ∀ i j, Function.Commute (D i) (D j)) (n : ℕ)
    (x : (koszul D hc).X n) :
    (koszul _ (scaled_commute a hc)).d n (n+1) x = a • (koszul D hc).d n (n+1) x := by
  let z : (Fin n ↪o Fin d) → A := x
  simp only [koszul, CochainComplex.of_d]
  change differential (fun i => a • D i) n z = a • differential D n z
  funext K
  simp only [differential, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

private def divideIso (hc : ∀ i j, Function.Commute (D i) (D j)) (hr : IsSMulRegular A a) :
    (koszul D hc).extend ι₊ ≅ etaObj a ((koszul _ (scaled_commute a hc)).extend ι₊) :=
  let C := koszul D hc
  let N := koszul _ (scaled_commute a hc)
  let e : ∀ n, C.X n ≅ N.X n := fun _ => Iso.refl _
  graphIso a _ _ (fun i => (extendTerms C N e i).choose)
    (extendScaled a C N e (scaled_d a hc))
    (extendReg a N fun _ _ _ h => funext fun K => hr (congrFun h K))


/-- After adjoining the negative zero terms, the first projection
of the décalage graph recovers the usual Koszul comparison when
weighted by the degree. -/
private theorem divideIso_scaled (hc : ∀ i j, Function.Commute (D i) (D j)) (hr : IsSMulRegular A a)
    (i : ℤ) (x : ((koszul D hc).extend ι₊).X i) :
    a ^ i.toNat • (((divideIso a hc hr).hom.f i).hom x).val.1 =
      ((HomologicalComplex.extendMap (scaleMap a hc) ι₊).f i).hom x := by
  let C := koszul D hc
  let N := koszul _ (scaled_commute a hc)
  let e : ∀ n, C.X n ≅ N.X n := fun _ => Iso.refl _
  change a ^ i.toNat • ((extendTerms C N e i).choose.hom.hom x) = _
  by_cases hi : ∃ n, (ι₊).f n = i
  · obtain ⟨n,hn⟩ := hi
    have ht : i.toNat = n := by rw [← hn]; exact Int.toNat_natCast n
    rw [(extendTerms C N e i).choose_spec n hn, HomologicalComplex.extendMap_f _ ι₊ hn, ht]
    simp only [Iso.trans_hom, Iso.symm_hom, ModuleCat.hom_comp, LinearMap.comp_apply]
    let z := (C.extendXIso ι₊ hn).hom.hom x
    refine (map_smul (N.extendXIso ι₊ hn).inv.hom (a ^ n) ((e n).hom.hom z)).symm.trans ?_
    exact congrArg (N.extendXIso ι₊ hn).inv.hom (funext fun j => (scaleMap_apply a hc n z j).symm)
  · push Not at hi
    have := ModuleCat.isZero_iff_subsingleton.mp (C.isZero_extend_X ι₊ i hi)
    rw [Subsingleton.elim x 0, map_zero, map_zero, smul_zero]

end Divide

section Composition

private theorem precompose_quasiIso {k : Type} [CommRing k]
    (G : CochainComplex (ModuleCat.{0} k) ℕ ⥤ CochainComplex (ModuleCat.{0} k) ℤ)
    {C D E : CochainComplex (ModuleCat.{0} k) ℕ}
    (e : C ≅ D) (f : D ⟶ E) (hf : QuasiIso (G.map f)) :
    QuasiIso (G.map (e.hom ≫ f)) := by
  rw [Functor.map_comp]
  infer_instance

variable {C : Type*} [Category* C] {X Y Z T : C}

private theorem precompose_fac (e : X ≅ Y) (f : Y ⟶ Z) (g : Z ≅ T)
    {h : Y ⟶ T} (hf : f ≫ g.hom = h) :
    (e.hom ≫ f) ≫ g.hom = e.hom ≫ h := by rw [Category.assoc,hf]

private theorem precompose_iso (e : X ≅ Y) (f : Y ⟶ Z) (hf : IsIso f) :
    IsIso (e.hom ≫ f) := by infer_instance

private theorem square_iso (f : Y ⟶ Z) (g : Z ≅ T)
    {h : Y ⟶ T} (hf : f ≫ g.hom = h) (hh : IsIso h) : IsIso f := by
  rw [← hf] at hh
  exact IsIso.of_isIso_comp_right f g.hom

private theorem map_factor {A B : Type*} [Category* A] [Category* B] (G : A ⥤ B)
    {X : B} {Y Z T : A} (s : X ≅ G.obj Y) (e : Y ≅ Z) (f : Z ⟶ T) :
    s.hom ≫ G.map (e.hom ≫ f) = (s.hom ≫ G.map e.hom) ≫ G.map f := by
  rw [Functor.map_comp, Category.assoc]

end Composition

section Iterated

open Masullo.ADII Masullo.ADII.Scholze Masullo.ADI.Primewise

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S

section Unit

variable (p : Nat.Primes)
local notation "J" => phIdeal p S
local notation "Ap" => AdicCompletion J S
local notation "P" => phCompletion p ⋙ ModuleCat.restrictScalars (algebraMap S Ap)

private def forgetCompletion (X : ModuleCat.{0} S) :
    AdicCompletion J X ≃ₗ[S] (P).obj X :=
  { toAddEquiv := AddEquiv.refl _
    map_smul' := fun s x => (algebraMap_smul Ap s x).symm }

private def phUnit : 𝟭 (ModuleCat.{0} S) ⟶ P where
  app X := ConcreteCategory.ofHom (C := ModuleCat S) (X := X) (Y := (P).obj X)
    ((forgetCompletion p X).toLinearMap.comp (AdicCompletion.of J X))
  naturality X Y f := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => (AdicCompletion.map_of J f.hom x).symm

private theorem phUnit_isIso (X : ModuleCat.{0} S) :
    IsIso ((phCompletion p).map ((phUnit p).app X)) := by
  let Y := (P).obj X
  let f : X →ₗ[S] Y := ((phUnit p).app X).hom
  have fg : (J).FG := Submodule.fg_span (Set.toFinite _)
  have : IsAdicComplete J (AdicCompletion J X) := AdicCompletion.isAdicComplete fg
  have : IsAdicComplete J Y := .of_linearEquiv (forgetCompletion p X)
  have : IsAdicComplete J (AdicCompletion J Y) := AdicCompletion.isAdicComplete fg
  let e := (forgetCompletion p X).trans (AdicCompletion.ofLinearEquiv J Y)
  have he : (AdicCompletion.map J f).restrictScalars S = e.toLinearMap := by
    apply completion_ext J fg
    exact fun x => AdicCompletion.map_of J f x
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective ((AdicCompletion.map J f).restrictScalars S)
  rw [he]
  exact e.bijective

private def complexUnit {A : Type} [CommRing A]
    (G : ModuleCat.{0} S ⥤ ModuleCat.{0} A) [G.PreservesZeroMorphisms]
    (N : ModuleCat.{0} S ⥤ ModuleCat.{0} S) [N.PreservesZeroMorphisms]
    (u : 𝟭 _ ⟶ N) (hu : ∀ X, IsIso (G.map (u.app X)))
    (X : CochainComplex (ModuleCat.{0} S) ℕ) :
    (G.mapHomologicalComplex (.up ℕ)).obj X ≅
      (G.mapHomologicalComplex (.up ℕ)).obj ((N.mapHomologicalComplex (.up ℕ)).obj X) := by
  let f := (G.mapHomologicalComplex (.up ℕ)).map ((u.mapHomologicalComplex (.up ℕ)).app X)
  have h : IsIso f :=
    @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ f (fun n => hu (X.X n))
  exact @asIso _ _ _ _ f h

variable {A : Type} [CommRing A]
  (β : AdicCompletion (phIdeal p (Polynomial ℤ)) (Polynomial ℤ) →+* A) (I : Ideal A)
local notation "E" => completedExtension p β I
local notation "E₊" => Functor.mapHomologicalComplex E (ComplexShape.up ℕ)

private theorem extensionUnit_isIso (X : ModuleCat.{0} S) :
    IsIso ((E).map ((phUnit p).app X)) := by
  have := phUnit_isIso p X
  exact (ModuleCat.extendScalars β ⋙ ToricNerve.complete I).map_isIso
    ((phCompletion p).map ((phUnit p).app X))

private def extensionUnit (X : CochainComplex (ModuleCat.{0} S) ℕ) :
    (E₊).obj X ≅ (E₊).obj (((P).mapHomologicalComplex (.up ℕ)).obj X) :=
  complexUnit E P (phUnit p) (extensionUnit_isIso p β I) X

private def directIso (X : CochainComplex (ModuleCat.{0} S) ℕ) :
    ((P).mapHomologicalComplex (.up ℕ)).obj X ≅
      ((ModuleCat.restrictScalars (algebraMap S Ap)).mapHomologicalComplex (.up ℕ)).obj
        (((phCompletion p).mapHomologicalComplex (.up ℕ)).obj X) :=
  (Functor.mapHomologicalComplexCompIso (Iso.refl (P)) (.up ℕ)).symm.app X

private def extensionIso (X Y : CochainComplex (ModuleCat.{0} S) ℕ)
    (e : ((ModuleCat.restrictScalars (algebraMap S Ap)).mapHomologicalComplex (.up ℕ)).obj
        (((phCompletion p).mapHomologicalComplex (.up ℕ)).obj X) ≅ Y) :
    (E₊).obj X ≅ (E₊).obj Y :=
  extensionUnit p β I X ≪≫ (E₊).mapIso (directIso p X ≪≫ e)

end Unit

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {R : Type} [CommRing R] (F : VerySmallFrame R)

local notation "G" => completedExtension p (periodScalars c) (JacksonLog.periodIdeal c)
local notation "G₊" => Functor.mapHomologicalComplex G (ComplexShape.up ℕ)
local notation "iter" => Functor.obj
  (Functor.mapHomologicalComplex (ModuleCat.restrictScalars (algebraMap S Sh)) (ComplexShape.up ℕ))
  (primeJackson p (frame F))

/-- Paper: Complete Corollary I.3.3.2.1, p. 90 and Theorem I.3.5.3.1, p. 102.
Period extension of the iterated h- then p-completion of the framed qΩ. -/
@[expose] def completedQOmega := (G₊).obj iter

-- JacksonLog.completionIso is primeJackson_iso_phCompletion applied to frame F.
-- Choose the comparison before specializing the frame to keep kernel reduction small.
private def iteratedIso (p : Nat.Primes) {d : ℕ} {A : Type} [CommRing A] [Algebra S A]
    (X : EtaleFrame d A) :
    ((ModuleCat.restrictScalars (algebraMap S (AdicCompletion (phIdeal p S) S))).mapHomologicalComplex
      (.up ℕ)).obj (((phCompletion p).mapHomologicalComplex (.up ℕ)).obj X.L) ≅
      ((ModuleCat.restrictScalars (algebraMap S Sh)).mapHomologicalComplex (.up ℕ)).obj
        (primeJackson p X) :=
  (primeJackson_iso_phCompletion p X).choose

/-- The iterated model and the direct model agree after completed scalar extension.
The first arrow is induced by the completion unit, followed by the comparison
which sends each original element to its two successive completion images. -/
def completionComparison : periodJackson c F ≅ completedQOmega c F :=
  extensionIso p (periodScalars c) (JacksonLog.periodIdeal c) (frame F).L iter
    (iteratedIso p (frame F))

end Iterated

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {R : Type} [CommRing R] (F : VerySmallFrame R)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W₀" => WittVector q (PreTilt O q)
local notation "μ" => (WittVector.teichmuller q (Cyclo.ε c) - 1)
local notation "I" => JacksonLog.periodIdeal c
local notation "V" => JacksonLog.coefficients p (periodScalars c) I R
local notation "hδ" => divided_commute p (periodScalars c) I (frame F)
local notation "b" => EnlargedKummer.coeff c F
local notation "U" => frameUnits c F
local notation "L" => decalage (QBase.period c)

variable [Fact ¬IsUnit (p.val : Completed c (EnlargedKummer.coeff c F) (frameUnits c F))]

section Comparison

theorem rawMap_quasiIso : QuasiIso ((L).map (rawMap c F)) := by
  rw [rawMap_fac]
  exact precompose_quasiIso L (rawEquiv c F) (integralMap c F) (integralMap_quasiIso c F)

open DerivedCategory

/-- The unique arrow specified by the continuous décalage square. -/
def rawComparison : Q.obj ((L).obj (raw c F)) ⟶ Q.obj (continuousDecalage c b U) :=
  (decalage_square c F).exists.choose

theorem rawComparison_fac :
    rawComparison c F ≫ (towerDecalageIso c b U).hom = Q.map ((L).map (rawMap c F)) :=
  (decalage_square c F).exists.choose_spec

theorem rawComparison_isIso : IsIso (rawComparison c F) := by
  exact square_iso (rawComparison c F) (towerDecalageIso c b U) (rawComparison_fac c F)
    ((isIso_Q_map_iff_quasiIso _ _).mpr (rawMap_quasiIso c F))

include F in
private theorem coeffRegular : IsSMulRegular V μ := by
  intro x y h
  apply (liftEquiv c F).injective
  apply frameMu_regular c F
  exact (map_smul (liftEquiv c F) μ x).symm.trans
    ((congrArg (liftEquiv c F) h).trans (map_smul (liftEquiv c F) μ y))

local notation "ι₊" => ComplexShape.embeddingUpNat

/-- The divided Koszul complex is the graph of the logarithmic
differential in the pair model for décalage of the undivided complex. -/
def logarithmicIso :
    Q.obj ((logarithmic c F).extend ι₊) ≅ Q.obj ((L).obj (raw c F)) :=
  Q.mapIso (divideIso μ hδ (coeffRegular c F)) ≪≫
    ((moduleLEtaResolve μ ≪≫ moduleLEtaFactors μ).app ((raw c F).extend ι₊)).symm

/-- The strict period Jackson comparison followed by division of
the raw differential, in the derived category. -/
def jacksonDecalageIso :
    Q.obj ((periodJackson c F).extend ι₊) ≅ Q.obj ((L).obj (raw c F)) :=
  Q.mapIso ((ComplexShape.Embedding.extendFunctor ι₊ _).mapIso (jacksonIso c F)) ≪≫
    logarithmicIso c F

/-- Paper: Complete I.3.5.3.1, p. 102, BMS Lemma 9.6, p. 71.
The framed comparison to continuous cochains after décalage. -/
def jacksonComparison :
    Q.obj ((periodJackson c F).extend ι₊) ⟶ Q.obj (continuousDecalage c b U) :=
  (jacksonDecalageIso c F).hom ≫ rawComparison c F

theorem jacksonComparison_fac :
    jacksonComparison c F ≫ (towerDecalageIso c b U).hom =
      (jacksonDecalageIso c F).hom ≫ Q.map ((L).map (rawMap c F)) := by
  exact precompose_fac (jacksonDecalageIso c F) (rawComparison c F)
    (towerDecalageIso c b U) (rawComparison_fac c F)

theorem jacksonComparison_isIso : IsIso (jacksonComparison c F) := by
  exact precompose_iso (jacksonDecalageIso c F) (rawComparison c F) (rawComparison_isIso c F)

end Comparison

section Endpoint

open DerivedCategory
local notation "ι₊" => ComplexShape.embeddingUpNat

/-- Paper: Complete I.3.5.3.1, p. 102. Change from the iterated completed
qΩ to the direct completed Jackson model, then to the raw décalage. -/
def sourceIso :
    Q.obj ((completedQOmega c F).extend ι₊) ≅ Q.obj ((L).obj (raw c F)) :=
  Q.mapIso ((ComplexShape.Embedding.extendFunctor ι₊ _).mapIso
    (completionComparison c F).symm) ≪≫ jacksonDecalageIso c F

/-- The pair part of the integral comparison in the logarithmic basis. -/
def dividedLocal :
    (logarithmic c F).extend ι₊ ≅ etaObj μ ((raw c F).extend ι₊) :=
  divideIso μ hδ (coeffRegular c F)

theorem dividedLocal_scaled (i : ℤ) (x : ((logarithmic c F).extend ι₊).X i) :
    μ ^ i.toNat • (((dividedLocal c F).hom.f i).hom x).val.1 =
      ((HomologicalComplex.extendMap (scaleMap μ hδ) ι₊).f i).hom x :=
  divideIso_scaled μ hδ (coeffRegular c F) i x

/-- Explicit integral pair representative on the Jackson model. -/
theorem jacksonDecalageIso_hom :
    (jacksonDecalageIso c F).hom =
      Q.map ((ComplexShape.Embedding.extendFunctor ι₊ _).map (jacksonIso c F).hom) ≫
      Q.map (dividedLocal c F).hom ≫
      (moduleLEtaResolve μ ≪≫ moduleLEtaFactors μ).inv.app ((raw c F).extend ι₊) := by
  rfl

/-- The direct completed Jackson complex is the input to the divided comparison. -/
theorem sourceIso_hom :
    (sourceIso c F).hom =
      Q.map ((ComplexShape.Embedding.extendFunctor ι₊ _).map (completionComparison c F).inv) ≫
      (jacksonDecalageIso c F).hom := by
  rfl

/-- Paper: Complete I.3.5.3.1, p. 102, BMS §9, pp. 70–72.
The map from completed framed qΩ to the fixed-frame Kummer tower. -/
def qOmegaToTower :
    Q.obj ((completedQOmega c F).extend ι₊) ⟶ Q.obj (continuousDecalage c b U) :=
  (sourceIso c F).hom ≫ rawComparison c F

theorem qOmegaToTower_fac :
    qOmegaToTower c F ≫ (towerDecalageIso c b U).hom =
      (sourceIso c F).hom ≫ Q.map ((L).map (rawMap c F)) := by
  exact precompose_fac (sourceIso c F) (rawComparison c F)
    (towerDecalageIso c b U) (rawComparison_fac c F)

/-- This characterizes the map by the specified continuous comparison square. -/
theorem qOmegaToTower_unique
    (g : Q.obj ((completedQOmega c F).extend ι₊) ⟶ Q.obj (continuousDecalage c b U))
    (hg : g ≫ (towerDecalageIso c b U).hom =
      (sourceIso c F).hom ≫ Q.map ((L).map (rawMap c F))) :
    g = qOmegaToTower c F :=
  (cancel_mono (towerDecalageIso c b U).hom).mp (hg.trans (qOmegaToTower_fac c F).symm)

theorem qOmegaToTower_isIso : IsIso (qOmegaToTower c F) := by
  exact precompose_iso (sourceIso c F) (rawComparison c F) (rawComparison_isIso c F)

/-- The resulting isomorphism in D(Ainf). -/
def qOmegaTowerIso :
    Q.obj ((completedQOmega c F).extend ι₊) ≅ Q.obj (continuousDecalage c b U) :=
  have := qOmegaToTower_isIso c F
  asIso (qOmegaToTower c F)

theorem qOmegaTowerIso_hom : (qOmegaTowerIso c F).hom = qOmegaToTower c F := by rfl

/-- Identification with the décalage of the integral frame, before including
the origin in the fractional expansion. -/
def frameSourceIso :
    Q.obj ((completedQOmega c F).extend ι₊) ≅
      Q.obj ((L).obj (show CochainComplex (ModuleCat W₀) ℕ from
        koszul (frameDiff c F) (frameDiff_commute c F))) :=
  sourceIso c F ≪≫ Q.mapIso ((L).mapIso (rawEquiv c F))

/-- The object-level comparison obtained by composing with the existing
fixed-frame isomorphism of BMS Lemma 9.6. -/
def comparisonViaFrame :
    Q.obj ((completedQOmega c F).extend ι₊) ≅ Q.obj (continuousDecalage c b U) :=
  frameSourceIso c F ≪≫ frameDecalageIso c F ≪≫ (towerDecalageIso c b U).symm

/-- The actual comparison factors through the specified coefficientwise
inclusion of the integral block. This calculation uses its formula on
cochains, independently of the choice of a bundled derived isomorphism. -/
theorem qOmegaToTower_viaIntegral :
    qOmegaToTower c F ≫ (towerDecalageIso c b U).hom =
      (frameSourceIso c F).hom ≫ Q.map ((L).map (integralMap c F)) := by
  refine (qOmegaToTower_fac c F).trans ?_
  rw [rawMap_fac]
  exact map_factor (L ⋙ Q) (sourceIso c F) (rawEquiv c F) (integralMap c F)

end Endpoint

section Smooth

open Analytification

variable (A : smoothZ.FullSubcategory) (G : VerySmallFrame A.obj)
local notation "Z" => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) A)
local notation "units" => frameUnits c G
local notation "baseRing" => EnlargedKummer.coeff c G
local notation "C" => DerivedCategory.Q.obj
  (HomologicalComplex.extend (continuousCochains c baseRing units) ComplexShape.embeddingUpNat)

/-- Paper: Complete I.3.5.3.1, p. 102, BMS §9. The local conclusion for
every smooth framed algebra. The nonunit witness for the Witt tower is
constructed only on the nonzero branch. -/
theorem fixedFrameLocalComparison :
    (Subsingleton Z ∧ IsZero ((qSections (.period c)).obj A) ∧
      ∀ D : ModelCover (frameModelMap A c), IsZero (formalSections c D) ∧
        ∀ f : ((qSections (.period c)).obj A) ⟶ formalSections c D, IsIso f) ∨
    ∃ h : Fact ¬IsUnit (p.val : Completed c baseRing units),
      letI := h
      IsIso (qOmegaToTower c G) ∧ ∀ i : ℤ,
        DividedIntersection c ((DerivedCategory.homologyFunctor (ModuleCat.{0} W₀) i).obj C) ∧
        WittDividedIntersection c
          ((DerivedCategory.homologyFunctor (ModuleCat.{0} W₀) i).obj C) := by
  cases subsingleton_or_nontrivial Z with
  | inl hz =>
    exact Or.inl ⟨hz,zeroModel_qSections (.period c) A,
      fun D => ⟨zeroFormalSections c A D,zeroComparison_isIso c A D⟩⟩
  | inr hn =>
    have hf := frameModelNonunit c A G
    exact Or.inr ⟨hf,qOmegaToTower_isIso c G,fun i =>
      ⟨dividedIntersection c G i,wittDividedIntersection c G i⟩⟩

end Smooth

end Masullo.Foundations.PrismaticSite.AOmega.FixedAssembly
