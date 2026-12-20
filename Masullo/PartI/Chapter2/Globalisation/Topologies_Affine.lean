module

public import Masullo.PartI.Chapter2.Globalisation.ThreeValues
public import Masullo.Supplement.HabiroTests.ToricDiagonalFiltration
import Masullo.PartI.Chapter2.Globalisation.Topologies_Affine_Imports

/-! # Computing the affine values after reduction (Complete, I.2.3.3.1, pp. 65–66)

We first compare local and objectwise quasi-isomorphisms. At one we use the strict de Rham
comparison and acyclicity of each row of forms. At a nontrivial prime-power root we use
acyclicity of the cohomology sheaves instead. -/

noncomputable section
namespace Masullo.Complete.Globalisation.AffineDescent

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "ModZ" => (ModuleCat ℤ : Type 1)
local notation "Ab" => (AddCommGrpCat : Type 1)
local notation "upZ" => ComplexShape.up ℤ
local notation "Cx" => (CochainComplex (ModuleCat Habiro) ℤ : Type 1)
local notation "ι" => algebraMap (Polynomial ℤ) Habiro

section Resolutions

variable {C : Type*} [Category.{0} C]

/-- Read a presheaf of complexes as a complex of presheaves, degree by degree. -/
private def diagram :
    (Cᵒᵖ ⥤ Cx) ⥤ CochainComplex (Cᵒᵖ ⥤ ModH) ℤ where
  obj F := {
    X := termPresheaf F
    d := fun i j => Functor.whiskerLeft F (HomologicalComplex.dNatTrans _ _ i j)
    shape := fun i j h => NatTrans.ext (funext fun U => (F.obj U).shape i j h)
    d_comp_d' := fun i j k _ _ => NatTrans.ext (funext fun U => (F.obj U).d_comp_d i j k) }
  map f := {
    f := fun i => Functor.whiskerRight f (HomologicalComplex.eval _ _ i)
    comm' := fun i j _ => NatTrans.ext (funext fun U => (f.app U).comm i j) }
  map_id _ := by rfl
  map_comp _ _ := by rfl

end Resolutions
section Models

variable {C : Type*} [Category.{0} C]

/-- Compare the two ways of computing homology in a diagram. -/
private def diagramHomologyIso (F : Cᵒᵖ ⥤ Cx) (n : ℤ) :
    (F ⋙ HomologicalComplex.homologyFunctor ModH upZ n) ≅
      (diagram.obj F).homology n :=
  NatIso.ofComponents
    (fun U => ((diagram.obj F).sc n).mapHomologyIso ((evaluation _ ModH).obj U))
    (fun {X Y} f => by
      let short := (diagram.obj F).sc n
      let t := (evaluation _ ModH).map f
      change ShortComplex.homologyMap (short.mapNatTrans t) ≫
        (short.mapHomologyIso ((evaluation _ ModH).obj Y)).hom =
        (short.mapHomologyIso ((evaluation _ ModH).obj X)).hom ≫ t.app short.homology
      rw [ShortComplex.homologyMap_mapNatTrans, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id])

private theorem localQuasiIso_iff_sheafify (J : GrothendieckTopology C)
    [HasSheafify J ModH] {F G : Cᵒᵖ ⥤ Cx} (f : F ⟶ G) :
    IsLocalQuasiIso J f ↔ QuasiIso
      ((Functor.mapHomologicalComplex (presheafToSheaf J ModH) upZ).map
        (diagram.map f)) := by
  simp only [IsLocalQuasiIso]
  rw [quasiIso_iff]
  apply forall_congr'
  intro n
  rw [GrothendieckTopology.W_iff, quasiIsoAt_iff, ShortComplex.quasiIso_iff]
  let a := presheafToSheaf J ModH
  let H := HomologicalComplex.homologyFunctor ModH upZ n
  let sc := HomologicalComplex.shortComplexFunctor (Cᵒᵖ ⥤ ModH) upZ n
  let φ := sc.map (diagram.map f)
  have hn : (Functor.whiskerRight f H) ≫ (diagramHomologyIso G n).hom =
      (diagramHomologyIso F n).hom ≫ ShortComplex.homologyMap φ := by
    apply NatTrans.ext
    funext U
    exact ShortComplex.mapHomologyIso_hom_naturality φ ((evaluation _ ModH).obj U)
  change IsIso (a.map (Functor.whiskerRight f H)) ↔
    IsIso (ShortComplex.homologyMap (a.mapShortComplex.map φ))
  rw [← isIso_comp_right_iff _ (a.map (diagramHomologyIso G n).hom),
    ← a.map_comp, hn, a.map_comp, isIso_comp_left_iff,
    ← isIso_comp_right_iff (ShortComplex.homologyMap (a.mapShortComplex.map φ))
      (((diagram.obj G).sc n).mapHomologyIso a).hom,
    ShortComplex.mapHomologyIso_hom_naturality, isIso_comp_left_iff]

private def sheafComplex {C : Type*} [Category.{0} C] {J : GrothendieckTopology C}
    [HasSheafify J ModH] (F : Cᵒᵖ ⥤ Cx) (hF : ∀ n, Presheaf.IsSheaf J (termPresheaf F n)) :
    CochainComplex (Sheaf J ModH) ℤ where
  X n := ⟨termPresheaf F n, hF n⟩
  d i j := ⟨(diagram.obj F).d i j⟩
  shape i j hij := Sheaf.hom_ext ((diagram.obj F).shape i j hij)
  d_comp_d' i j k _ _ := Sheaf.hom_ext ((diagram.obj F).d_comp_d i j k)

private theorem injectiveComplex {A : Type*} [Category* A] [Abelian A]
    (I : CochainComplex A ℤ) (hi : ∀ n, Injective (I.X n))
    (hb : ∃ m : ℤ, ∀ n < m, IsZero (I.X n)) : I.IsKInjective := by
  obtain ⟨m, hm⟩ := hb
  have : I.IsStrictlyGE m := (CochainComplex.isStrictlyGE_iff _ _).2 hm
  exact CochainComplex.isKInjective_of_injective I m

private def modelAdjunction {C : Type*} [Category.{0} C] (J : GrothendieckTopology C)
    [HasSheafify J ModH] :=
  (sheafificationAdjunction J ModH).mapHomologicalComplexAdjunction (ComplexShape.up ℤ)

private theorem isIsoComplexCounit {C : Type*} [Category.{0} C] (J : GrothendieckTopology C)
    [HasSheafify J ModH] (K : CochainComplex (Sheaf J ModH) ℤ) :
    IsIso ((modelAdjunction J).counit.app K) := by
  refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ (fun n => ?_)
  change IsIso ((sheafificationAdjunction J ModH).counit.app (K.X n))
  infer_instance

private theorem modelBounded {C : Type*} [Category.{0} C] {J : GrothendieckTopology C}
    [HasSheafify J ModH] {F : Cᵒᵖ ⥤ Cx} (N : HyperModel J F) :
    ∃ m : ℤ, ∀ n < m, IsZero ((sheafComplex N.val N.isSheaf).X n) := by
  obtain ⟨m, hm⟩ := N.bounded
  refine ⟨m, fun n hn => ?_⟩
  rw [IsZero.iff_id_eq_zero]
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  exact (hm n hn U).eq_of_src _ _

variable {J : GrothendieckTopology C} [HasSheafify J ModH] {F G : Cᵒᵖ ⥤ Cx}
local notation "L" => Functor.mapHomologicalComplex (presheafToSheaf J ModH) upZ
local notation "adj" => modelAdjunction J

/-- Test the adjunction unit against all bounded below injective resolutions. -/
private def Computes (J : GrothendieckTopology C) [HasSheafify J ModH] (F : Cᵒᵖ ⥤ Cx) : Prop :=
  ∀ I : CochainComplex (Sheaf J ModH) ℤ, (∀ n, Injective (I.X n)) →
    (∃ b : ℤ, ∀ n < b, IsZero (I.X n)) →
    ∀ i : (Functor.mapHomologicalComplex (presheafToSheaf J ModH) upZ).obj (diagram.obj F) ⟶ I,
      QuasiIso i → QuasiIso ((modelAdjunction J).homEquiv _ _ i)

private theorem unit_of_computes (N : HyperModel J F) (h : Computes J F) (U : Cᵒᵖ) :
    QuasiIso (N.unit.app U) := by
  let I := sheafComplex N.val N.isSheaf
  let i := ((adj).homEquiv (diagram.obj F) I).symm (diagram.map N.unit)
  have hi : QuasiIso i := by
    have := isIsoComplexCounit J I
    rw [show i = _ from (adj).homEquiv_counit _ I _, quasiIso_iff_comp_right]
    exact (localQuasiIso_iff_sheafify J N.unit).mp N.isLocal
  have hq := h I N.injective (modelBounded N) i hi
  dsimp only [i] at hq
  rw [((adj).homEquiv (diagram.obj F) I).apply_symm_apply (diagram.map N.unit)] at hq
  exact (HomologicalComplex.quasiIso_iff_evaluation _).mp hq U

/-- A zigzag of strict, objectwise quasi-isomorphisms preserves the test.
For a backwards arrow, factor through it up to homotopy after sheafification. -/
private theorem computes_iff (f : F ⟶ G) (hf : ∀ U, QuasiIso (f.app U)) :
    Computes J F ↔ Computes J G := by
  have hq : QuasiIso (diagram.map f) := (HomologicalComplex.quasiIso_iff_evaluation _).mpr hf
  let a := (L).map (diagram.map f)
  have ha : QuasiIso a := HomologicalComplex.quasiIso_map_of_preservesHomology (diagram.map f) (presheafToSheaf J ModH)
  have eq (I : CochainComplex (Sheaf J ModH) ℤ) (i : (L).obj (diagram.obj G) ⟶ I) :
      (adj).homEquiv _ _ (a ≫ i) = diagram.map f ≫ (adj).homEquiv _ _ i :=
    (adj).homEquiv_naturality_left (diagram.map f) i
  constructor
  · intro h I hi hb i hqi
    have h' := h I hi hb (a ≫ i) (quasiIso_comp _ _)
    rw [eq, quasiIso_iff_comp_left] at h'
    exact h'
  · intro h I hi hb i hqi
    have := injectiveComplex I hi hb
    obtain ⟨g, ⟨hg⟩⟩ := (CochainComplex.IsKInjective.exists_factorization_of_quasiIso a i).1
    have hqg : QuasiIso (a ≫ g) := by
      rw [← DerivedCategory.isIso_Q_map_iff_quasiIso,
        DerivedCategory.Q_map_eq_of_homotopy _ hg]
      infer_instance
    have h' := h I hi hb g ((quasiIso_iff_comp_left a g).mp hqg)
    have hh : Homotopy ((adj).homEquiv _ _ (a ≫ g)) ((adj).homEquiv _ _ i) :=
      ((sheafToPresheaf J ModH).mapHomotopy hg).compLeft ((adj).unit.app _)
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso,
      ← DerivedCategory.Q_map_eq_of_homotopy _ hh, eq, DerivedCategory.Q.map_comp]
    infer_instance

variable [EnoughInjectives (Sheaf J ModH)]

/-- The degree filtration argument for the integral de Rham complex. -/
private theorem computes_of_terms (b : ℤ) (hb : ∀ n < b, IsZero (termPresheaf F n))
    (hs : ∀ n, Presheaf.IsSheaf J (termPresheaf F n))
    (ha : ∀ n, (sheafToPresheaf J ModH).rightAcyclic
      ((presheafToSheaf J ModH).obj (termPresheaf F n))) : Computes J F := by
  rintro I hi ⟨m, hm⟩ i hqi
  have hu : IsIso ((adj).unit.app (diagram.obj F)) :=
    @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ (fun n =>
      isIso_toSheafify _ (hs n))
  rw [Adjunction.homEquiv_unit, quasiIso_iff_comp_left]
  exact (sheafToPresheaf J ModH).quasiIso_mapHomologicalComplex_of_rightAcyclic i
    ⟨b, (CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn =>
      (presheafToSheaf J ModH).map_isZero (hb n hn)⟩
    ⟨m, (CochainComplex.isStrictlyGE_iff _ _).mpr hm⟩ ha
    (fun n => (sheafToPresheaf J ModH).rightAcyclic_of_injective _)

end Models

section Homology

/-- Dimension shifting over the integers, using the one-step calculation of
StacksFrontier's AcyclicPreservesHomology. Start below both the bound and the requested degree. -/
private theorem preservesHomologyAt {A B : Type*} [Category* A] [Category* B]
    [Abelian A] [Abelian B] [EnoughInjectives A] (G : A ⥤ B) [G.Additive]
    [PreservesFiniteLimits G] (K : CochainComplex A ℤ) (b : ℤ)
    (hb : ∀ n < b, IsZero (K.X n))
    (hx : ∀ n, G.rightAcyclic (K.X n)) (hh : ∀ n, G.rightAcyclic (K.homology n))
    (n : ℤ) : G.PreservesLeftHomologyOf (K.sc n) := by
  suffices ∀ m : ℤ, min b n ≤ m →
      G.rightAcyclic (K.cycles m) ∧ G.PreservesLeftHomologyOf (K.sc m) from
    (this n (min_le_right _ _)).2
  intro m hm
  induction m, hm using Int.leInduction with
  | base =>
    have hz : (K.sc (min b n)).f = 0 :=
      (hb _ (show (upZ).prev (min b n) < b by simp)).eq_of_src _ _
    have : IsIso (K.homologyπ (min b n)) := ShortComplex.isIso_homologyπ _ hz
    exact ⟨G.rightAcyclic.prop_of_iso (asIso (K.homologyπ _)).symm (hh _),
      G.preservesLeftHomology_of_zero_f _ hz⟩
  | succ m hm ih =>
    let j := (upZ).prev (m + 1)
    have hj : j = m := by simp [j]
    have hj' : (upZ).next j = m + 1 := by simp [hj]
    have w : K.iCycles j ≫ (K.sc (m + 1)).toCycles = 0 := by
      rw [← cancel_mono (K.sc (m + 1)).iCycles, Category.assoc,
        ShortComplex.toCycles_i, zero_comp]
      exact K.iCycles_d j (m + 1)
    exact G.rightAcyclic_cycles_and_preservesLeftHomologyOf (K.sc (m + 1)) _ w
      (isKernelOfComp (K.sc (m + 1)).iCycles (K.sc (m + 1)).f
        (K.cyclesIsKernel j (m + 1) hj') w (K.sc (m + 1)).toCycles_i)
      (by rw [hj]; exact ih.1) (hx j) (hh _)
variable {C : Type*} [Category.{0} C] {J : GrothendieckTopology C}
  [HasSheafify J ModH] {F : Cᵒᵖ ⥤ Cx}

/-- Compute the homology of the injective sheaf complex by sheafifying cohomology. -/
private def modelHomologyIso (N : Cᵒᵖ ⥤ Cx)
    (hN : ∀ i, Presheaf.IsSheaf J (termPresheaf N i)) (u : F ⟶ N) (hu : IsLocalQuasiIso J u) (n : ℤ) :
    (presheafToSheaf J ModH).obj (homologyPresheaf F n) ≅
      (sheafComplex N hN).homology n := by
  let A := presheafToSheaf J ModH
  let I := sheafComplex N hN
  let c := (modelAdjunction J).counit.app I
  have hc : IsIso c := isIsoComplexCounit J I
  have h := (J.W_iff (A := ModH) _).mp (hu n)
  exact @asIso _ _ _ _ _ h ≪≫ A.mapIso (diagramHomologyIso N n) ≪≫
    (((diagram.obj N).sc n).mapHomologyIso A).symm ≪≫
    (HomologicalComplex.homologyFunctor (Sheaf J ModH) upZ n).mapIso (asIso c)

variable [EnoughInjectives (Sheaf J ModH)]

/-- Acyclicity of all cohomology sheaves on the basis suffices if the presheaves
of cohomology already satisfy the sheaf condition. -/
private theorem unit_of_acyclic_cohomology (N : Cᵒᵖ ⥤ Cx)
    (hN : ∀ i, Presheaf.IsSheaf J (termPresheaf N i)) (u : F ⟶ N) (hu : IsLocalQuasiIso J u)
    (hbN : ∃ b : ℤ, ∀ n < b, ∀ U, IsZero ((N.obj U).X n))
    (hAN : ∀ n, (sheafToPresheaf J ModH).rightAcyclic (⟨termPresheaf N n, hN n⟩ : Sheaf J ModH))
    (hs : ∀ n, Presheaf.IsSheaf J (homologyPresheaf F n))
    (ha : ∀ n, (sheafToPresheaf J ModH).rightAcyclic
      ((presheafToSheaf J ModH).obj (homologyPresheaf F n))) (U : Cᵒᵖ) :
    QuasiIso (u.app U) := by
  let R := sheafToPresheaf J ModH
  let I := sheafComplex N hN
  obtain ⟨b, hb⟩ := hbN
  have hI (n : ℤ) (hn : n < b) : IsZero (I.X n) := by
    rw [IsZero.iff_id_eq_zero]
    exact Sheaf.hom_ext (NatTrans.ext (funext fun U => (hb n hn U).eq_of_src _ _))
  have hi (n : ℤ) : R.rightAcyclic (I.X n) := hAN n
  have hh (n : ℤ) : R.rightAcyclic (I.homology n) :=
    R.rightAcyclic.prop_of_iso (modelHomologyIso N hN u hu n) (ha n)
  rw [quasiIso_iff]
  intro n
  have := preservesHomologyAt R I b hI hi hh n
  let e : homologyPresheaf N n ≅ (I.homology n).obj :=
    diagramHomologyIso N n ≪≫ (I.sc n).mapHomologyIso R
  have hN := (Presheaf.isSheaf_of_iso_iff e).mpr (I.homology n).property
  let f := Functor.whiskerRight u (HomologicalComplex.homologyFunctor ModH upZ n)
  have hIso : IsIso f := (ObjectProperty.isLocal_iff_isIso _ f (hs n) hN).mp (hu n)
  exact (quasiIsoAt_iff_isIso_homologyMap _ n).mpr (NatIso.isIso_app_of_isIso f U)
end Homology

section AcyclicRows

-- Flatness permits comparison of injective resolutions over ℋ and over ℤ.
-- As in TaylorComparisonSite, use the monic polynomial quotients defining ℋ.
private theorem integer_dvd (r : ℕ) {n : ℤ} (hn : n ≠ 0)
    (w : Polynomial ℤ) (hw : a r ∣ n • w) : a r ∣ w := by
  induction r generalizing w with
  | zero => rw [a, Finset.prod_range_zero]; exact one_dvd w
  | succ r ih =>
    have ha : a r ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
      sub_ne_zero.mpr fun h0 => Nat.succ_ne_zero i
        (by simpa using (congrArg Polynomial.natDegree h0).symm)
    rw [a_succ] at hw ⊢
    obtain ⟨v, rfl⟩ := ih w ((Dvd.intro _ rfl).trans hw)
    rw [← mul_smul_comm, mul_dvd_mul_iff_left ha] at hw
    refine mul_dvd_mul_left _ ?_
    have hm := Polynomial.monic_X_pow_sub_C (1 : ℤ) (Nat.succ_ne_zero r)
    rw [← neg_sub, neg_dvd, ← map_one Polynomial.C] at hw ⊢
    rw [← Polynomial.modByMonic_eq_zero_iff_dvd hm] at hw ⊢
    rw [Polynomial.smul_modByMonic] at hw
    exact (smul_eq_zero.mp hw).resolve_left hn

/-- Habiro's ring is flat over `ℤ`: each `a_r` is a unit multiple of a monic polynomial. -/
private theorem flat_habiro : (algebraMap ℤ Habiro).Flat := by
  rw [RingHom.flat_algebraMap_iff]
  have : Module.IsTorsionFree ℤ Habiro := ⟨fun n hn => by
    refine isSMulRegular_iff_right_eq_zero_of_smul.mpr fun x hx => ?_
    apply Subtype.ext
    funext r
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (proj r x)
    have h₁ : proj r (n • x) = 0 := (congrArg (proj r) hx).trans (map_zero _)
    rw [map_zsmul, ← hw, ← map_zsmul] at h₁
    have h₂ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h₁)
    refine (proj_apply r x).symm.trans (Eq.trans ?_
      ((map_zero (proj r)).symm.trans (proj_apply r 0)))
    exact hw.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
      (integer_dvd r hn.ne_zero w h₂)))⟩
  infer_instance

variable {X : Scheme.{0}}
local notation "rZ" => (ModuleCat.restrictScalars (algebraMap ℤ Habiro) : ModH ⥤ ModZ)
local notation "abZ" => (forget₂ ModZ Ab)
local notation "forgetH" => (rZ ⋙ abZ)
local notation "J" => X.smallEtaleTopology
local notation "K" => Scheme.AffineEtale.topology X
local notation "S" => Scheme.AffineEtale.Spec X
local notation "N" => ComplexShape.up ℕ

/-- The underlying groups of the values of a Habiro module resolution compute
ordinary sheaf cohomology. Compare FunctorialDecalageEtale. -/
private theorem acyclic_sections (T : X.Etale) (F : Sheaf J ModH)
    (h : ∀ n : ℕ, 0 < n → IsZero (Sheaf.H'.{0} ((sheafCompose J forgetH).obj F) n T)) :
    (sheafToPresheaf J ModH ⋙ (evaluation _ _).obj (op T)).rightAcyclic F := by
  let U := rZ
  let R := sheafCompose J U
  have : R.Additive := ⟨by intros; rfl⟩
  have : R.IsLeftAdjoint := by
    let e := asIso (sheafificationAdjunction J ModZ).counit
    exact Functor.isLeftAdjoint_of_iso (F := Sheaf.composeAndSheafify J U)
      (Functor.isoWhiskerLeft R e ≪≫ Functor.rightUnitor _)
  have : R.PreservesInjectiveObjects := by
    have := extendScalars_preservesFiniteLimits_of_flat'.{0,0} (algebraMap ℤ Habiro)
      flat_habiro
    have : (Sheaf.composeAndSheafify J (ModuleCat.extendScalars.{0,0,0}
        (algebraMap ℤ Habiro))).PreservesMonomorphisms := by
      unfold Sheaf.composeAndSheafify
      infer_instance
    exact ⟨fun {I} hI => (Sheaf.adjunction J (ModuleCat.extendRestrictScalarsAdj
      (algebraMap ℤ Habiro))).map_injective I hI⟩
  let G := (sheafToPresheaf J ModH ⋙ (evaluation _ _).obj (op T))
  let I := injectiveResolution F
  rw [Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat]
  intro n hn
  refine IsZero.of_iso ?_ (I.isoRightDerivedObj G n)
  let L := (G.mapHomologicalComplex N).obj I.cocomplex
  have e : (U ⋙ abZ).obj (L.homology n) ≅ _ :=
    (abZ).mapIso ((U.mapHomologicalComplexHomologyIso N n).symm.app L) ≪≫
      Descent.moduleResolutionHomologyIso (R.mapInjectiveResolution I) T n
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (U ⋙ abZ).map_injective
  exact ((h n hn).of_iso e).eq_of_src _ _

/-- Check acyclicity of restriction to all charts by evaluating a single injective
resolution over the small site. -/
private theorem acyclic_restriction (F : Sheaf J ModH)
    (h : ∀ U : X.AffineEtale, ∀ n : ℕ, 0 < n →
      IsZero (Sheaf.H'.{0} ((sheafCompose J forgetH).obj F) n ((S).obj U))) :
    (sheafToPresheaf K ModH).rightAcyclic
      ((Scheme.AffineEtale.sheafEquiv X ModH).inverse.obj F) := by
  let E := (Scheme.AffineEtale.sheafEquiv X ModH).inverse
  have : E.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_full E
  have : E.Additive := by
    have := preservesBinaryBiproducts_of_preservesBinaryCoproducts E
    exact Functor.additive_of_preservesBinaryBiproducts E
  let I := injectiveResolution F
  let G := sheafToPresheaf K ModH
  let L := (G.mapHomologicalComplex N).obj (E.mapInjectiveResolution I).cocomplex
  rw [Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat]
  intro n hn
  refine IsZero.of_iso ?_ ((E.mapInjectiveResolution I).isoRightDerivedObj G n)
  rw [IsZero.iff_id_eq_zero]
  apply NatTrans.ext
  funext U
  let V := (evaluation _ ModH).obj U
  let T := (S).obj U.unop
  let Γ := sheafToPresheaf J ModH ⋙ (evaluation _ _).obj (op T)
  have hz := (Stacks.DerivedIndexing.rightAcyclic_iff_forall_nat Γ F).mp
    (acyclic_sections T F (h U.unop)) n hn
  let e : V.obj (L.homology n) ≅ _ :=
    ((L.sc n).mapHomologyIso V).symm ≪≫ (I.isoRightDerivedObj Γ n).symm
  exact (hz.of_iso e).eq_of_src _ _

private def GoodRow (P : X.AffineEtaleᵒᵖ ⥤ ModH) : Prop :=
  Presheaf.IsSheaf K P ∧ (sheafToPresheaf K ModH).rightAcyclic ((presheafToSheaf K ModH).obj P)

private theorem goodRow_of_underlying (P : X.AffineEtaleᵒᵖ ⥤ ModH) (F : Sheaf J Ab)
    (e : P ⋙ forgetH ≅ (S).op ⋙ F.obj)
    (h : ∀ U : X.AffineEtale, ∀ n : ℕ, 0 < n → IsZero (Sheaf.H'.{0} F n ((S).obj U))) :
    GoodRow P := by
  let A := Scheme.AffineEtale.sheafEquiv X Ab
  let E := Scheme.AffineEtale.sheafEquiv X ModH
  have hs : Presheaf.IsSheaf K P := by
    let g := toSheafify K P
    let f := Functor.whiskerRight g forgetH
    have hw : (K).W f := ((K).W_iff_isLocallyBijective _).mpr
      ⟨(Presheaf.isLocallyInjective_forget_iff K f).mp
        ((Presheaf.isLocallyInjective_forget_iff K g).mpr ((K).W_toSheafify P).isLocallyInjective),
       (Presheaf.isLocallySurjective_iff_whisker_forget K f).mpr
        ((Presheaf.isLocallySurjective_iff_whisker_forget K g).mp
          ((K).W_toSheafify P).isLocallySurjective)⟩
    have hf : IsIso f := (ObjectProperty.isLocal_iff_isIso _ f
      ((Presheaf.isSheaf_of_iso_iff e).mpr (A.inverse.obj F).property)
      ((sheafCompose K forgetH).obj ((presheafToSheaf K ModH).obj P)).property).mp hw
    have hg : IsIso g := (NatTrans.isIso_iff_isIso_app g).mpr fun U =>
      @isIso_of_reflects_iso _ _ _ _ _ _ (g.app U) forgetH (NatIso.isIso_app_of_isIso f U) _
    exact (Presheaf.isSheaf_of_iso_iff (asIso g)).mpr ((presheafToSheaf K ModH).obj P).property
  let Q : Sheaf K ModH := ⟨P, hs⟩
  let W := E.functor.obj Q
  let u := (sheafToPresheaf K ModH).mapIso (E.unitIso.app Q)
  let d : (sheafCompose J forgetH).obj W ≅ F :=
    (A.inverse ⋙ sheafToPresheaf K Ab).preimageIso ((Functor.isoWhiskerRight u.symm forgetH) ≪≫ e)
  refine ⟨hs, (sheafToPresheaf K ModH).rightAcyclic.prop_of_iso
    ((E.unitIso.app Q).symm ≪≫ (asIso ((sheafificationAdjunction K ModH).counit.app Q)).symm)
    (acyclic_restriction W ?_)⟩
  intro U n hn
  exact (h U n hn).of_iso (((Sheaf.cohomologyPresheafFunctor.{0} J n).mapIso d).app _)

end AcyclicRows

section Quotients

open CochainComplex
open scoped Pointwise
variable (r : Habiro) {B : Type} [CommRing B] (φ : Habiro →+* B)

local notation "Ec" => Functor.mapHomologicalComplex (ModuleCat.extendScalars φ) upZ
local notation "Rc" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars φ) upZ
local notation "η" => Adjunction.unit (ModuleCat.extendRestrictScalarsAdj φ)

-- The adjunction unit is the quotient by the regular scalar.

private theorem unitExact (hφ : Function.Surjective φ ∧ RingHom.ker φ = Ideal.span {r})
    (M : ModuleCat.{0} Habiro) :
    Function.Exact (fun x : M => r • x) ((η).app M) ∧ Function.Surjective ((η).app M) := by
  obtain ⟨e, he⟩ := Masullo.ADII.Scholze.Projectivity.scalar_quotient φ hφ.1 M
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [← e.map_eq_zero_iff, he, Submodule.Quotient.mk_eq_zero, hφ.2,
      Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
    simp only [Submodule.mem_top, true_and, Set.mem_range]
  · obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ (e y)
    exact ⟨x, e.injective ((he x).trans hx)⟩

private def quotientSequence (hφ : Function.Surjective φ ∧ RingHom.ker φ = Ideal.span {r})
    (K : Cx) : ShortComplex Cx :=
  let q : K ⟶ (Rc).obj ((Ec).obj K) :=
    { f i := (η).app (K.X i)
      comm' _ _ _ := ((η).naturality _).symm }
  ShortComplex.mk (r • 𝟙 K) q (by
    ext i : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact ((unitExact r φ hφ (K.X i)).1 _).mpr ⟨x, rfl⟩)


private def coneToQuotient (hφ : Function.Surjective φ ∧ RingHom.ker φ = Ideal.span {r}) :
    scalarConeFunctor r ⟶ Ec ⋙ Rc where
  app K := mappingCone.descShortComplex (quotientSequence r φ hφ K)
  naturality K L f := by
    let g : quotientSequence r φ hφ K ⟶ quotientSequence r φ hφ L :=
      { τ₁ := f
        τ₂ := f
        τ₃ := (Rc).map ((Ec).map f)
        comm₁₂ := by
          show f ≫ (r • 𝟙 L) = (r • 𝟙 K) ≫ f
          rw [Linear.comp_smul, Linear.smul_comp, Category.id_comp, Category.comp_id]
        comm₂₃ := by
          ext i : 1
          exact ((η).naturality (f.f i)).symm }
    exact mappingCone.descShortComplex_naturality g

private theorem coneToQuotient_quasiIso (hφ : Function.Surjective φ ∧ RingHom.ker φ = Ideal.span {r})
    (P : Cx) (hp : ∀ i, IsSMulRegular (P.X i) r) :
    QuasiIso ((coneToQuotient r φ hφ).app P) := by
  apply mappingCone.quasiIso_descShortComplex (S := quotientSequence r φ hφ P)
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  obtain ⟨he, hs⟩ := unitExact r φ hφ (P.X i)
  exact ModuleCat.shortComplex_shortExact _ he (hp i) hs

end Quotients

section AtOne

open CochainComplex Descent
open Masullo.ADII.Hab.TaylorNerve (aug aug_quotient)
open scoped Pointwise
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "CxZ" => (CochainComplex ModZ ℤ)
local notation "extZ" => ComplexShape.embeddingUpNat.extendFunctor ModZ
local notation "H" => ι h
local notation "Ec" => Functor.mapHomologicalComplex (ModuleCat.extendScalars aug) upZ
local notation "Rc" => Functor.mapHomologicalComplex (ModuleCat.restrictScalars aug) upZ
variable (Y : SmSch)
local notation "K" => Scheme.AffineEtale.topology Y.obj
local notation "DR" => (chartRings Y ⋙ deRham ⋙ extZ ⋙ Rc)

private theorem forms_negative (n : ℤ) (hn : n < 0) : IsZero (termPresheaf DR n) := by
  apply Functor.isZero
  intro U
  exact (ModuleCat.restrictScalars aug).map_isZero (CochainComplex.isZero_of_isStrictlyGE
    ((deRham.obj ((chartRings Y).obj U)).extend ComplexShape.embeddingUpNat) 0 n hn)

private theorem forms_good (q : ℕ) : GoodRow (termPresheaf DR q) := by
  let F := (sheafCompose Y.obj.smallEtaleTopology (forget₂ ModZ Ab)).obj (etaleFormsSheaf Y q)
  let e := Functor.isoWhiskerLeft (chartRings Y ⋙ deRham)
    (ComplexShape.embeddingUpNat.extendFunctorCompEvalIso ModZ (i := q) (i' := (q : ℤ)) rfl) ≪≫
      (etaleFormsSheafIso Y q).symm
  exact goodRow_of_underlying _ F (Functor.isoWhiskerRight e (forget₂ ModZ Ab))
    (fun U => FormsSlice.isZero_forms_H' Y U q)

private theorem forms_computes : Computes K DR := by
  have ht (n : ℤ) : GoodRow (termPresheaf DR n) := by
    cases n with
    | ofNat q => exact forms_good Y q
    | negSucc q =>
      have hz := forms_negative Y _ (Int.negSucc_lt_zero q)
      let A := presheafToSheaf K ModH
      let B := sheafToPresheaf K ModH
      have hi := (A.map_isZero hz).injective
      refine ⟨?_, B.rightAcyclic_of_injective _⟩
      let e := hz.iso (B.map_isZero (A.map_isZero hz))
      exact (Presheaf.isSheaf_of_iso_iff e).mpr (A.obj _).property
  exact computes_of_terms 0 (forms_negative Y) (fun n => (ht n).1) (fun n => (ht n).2)

private theorem computes_restricted_iff {F G : SmoothZ ⥤ CxZ} (f : F ⟶ G)
    (hf : ∀ A, QuasiIso (f.app A)) :
    Computes K (chartRings Y ⋙ F ⋙ Rc) ↔ Computes K (chartRings Y ⋙ G ⋙ Rc) := by
  apply computes_iff (Functor.whiskerLeft (chartRings Y) (Functor.whiskerRight f Rc))
  intro U
  have := hf ((chartRings Y).obj U)
  exact HomologicalComplex.quasiIso_map_of_preservesHomology (f.app ((chartRings Y).obj U))
    (ModuleCat.restrictScalars aug)

private theorem completed_computes :
    Computes K (chartRings Y ⋙ habiroCompletedReduced ⋙ Rc) := by
  have hq := habiroCompletedZigzag_quasiIso
  apply (computes_restricted_iff Y habiroReducedToCompleted (fun A => (hq A).1)).mp
  apply (computes_restricted_iff Y (Functor.whiskerRight habiroToRestricted extZ)
    (fun A => (hq A).2.1)).mpr
  apply (computes_restricted_iff Y (Functor.whiskerRight normalizedToRestricted extZ)
    (fun A => (hq A).2.2.1)).mp
  apply (computes_restricted_iff Y (Functor.whiskerRight normalizedToReduced extZ)
    (fun A => (hq A).2.2.2.1)).mpr
  apply (computes_restricted_iff Y (Functor.whiskerRight classicalFromCech extZ)
    (fun A => (hq A).2.2.2.2.1)).mpr
  exact (computes_restricted_iff Y (Functor.whiskerRight classicalFromForms extZ)
    (fun A => (hq A).2.2.2.2.2)).mp (forms_computes Y)

/-- Paper: Complete Theorem I.2.3.3.1, p. 65, the case of the factor h.
The cone projects onto the termwise quotient by regularity, and the strict comparison
with forms identifies the adjunction-unit test for the two diagrams. -/
public theorem atOne (M : HyperModel K (chartRule Y ⋙ scalarConeFunctor (ι h)))
    (U : Y.obj.AffineEtaleᵒᵖ) : QuasiIso (M.unit.app U) := by
  refine unit_of_computes M ?_ U
  exact (computes_iff (J := K) (Functor.whiskerLeft (chartRule Y) (coneToQuotient H aug aug_quotient))
    (fun V => coneToQuotient_quasiIso H aug aug_quotient _
      (habiroCohomologyComplex_h_regular ((chartRings Y).obj V)))).mpr (completed_computes Y)

end AtOne

section AffineRestriction

open Descent Descent.EtaleNerve Masullo.Foundations.ChartSite

local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "forgetH" => (ModuleCat.restrictScalars (algebraMap ℤ Habiro) ⋙ forget₂ ModZ Ab)

variable {X : Scheme.{0}} (U : X.AffineEtale)
local notation "A" => U.left.unop
local notation "C" => Scheme.AffineEtale (Spec A)

-- The chart structure maps of FormsAcyclic, now assembled into the functor of algebras.
private def structureMap (V : C) : A ⟶ V.left.unop :=
  (Scheme.Spec.preimage V.hom).unop

private theorem spec_structureMap (V : C) : Spec.map (structureMap U V) = V.hom :=
  Scheme.Spec.map_preimage V.hom

private theorem structureMap_etale (V : C) : (structureMap U V).hom.Etale := by
  apply (HasRingHomProperty.Spec_iff (P := @Etale)).mp
  rw [spec_structureMap]
  exact V.prop

private theorem structureMap_comp {V W : C} (g : V ⟶ W) :
    structureMap U W ≫ g.left.unop = structureMap U V := by
  apply Quiver.Hom.op_inj
  apply Scheme.Spec.map_injective
  rw [op_comp, Functor.map_comp]
  change Scheme.Spec.map g.left ≫ Spec.map (structureMap U W) = Spec.map (structureMap U V)
  rw [spec_structureMap, spec_structureMap]
  exact g.w

private def algebras : (C)ᵒᵖ ⥤ (etaleAlgebras A).FullSubcategory where
  obj V := ⟨Under.mk (structureMap U V.unop), structureMap_etale U V.unop⟩
  map g := ObjectProperty.homMk (Under.homMk g.unop.left.unop (structureMap_comp U g.unop))
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

private def chartSpecIso :
    algebras U ⋙ qcEtaleSpecFunctor A ≅ (Scheme.AffineEtale.Spec (Spec A)).op :=
  NatIso.ofComponents (fun V => Iso.op
    (MorphismProperty.Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ Spec.map (structureMap U V.unop) = V.unop.hom
      rw [Category.id_comp, spec_structureMap]))) (fun g => by
        apply Quiver.Hom.unop_inj
        apply MorphismProperty.Over.Hom.ext
        exact (Category.id_comp _).trans (Category.comp_id _).symm)

private theorem chart_cocontinuous : (chartCompose U).IsCocontinuous
    (Scheme.AffineEtale.topology (Spec A)) (Scheme.AffineEtale.topology X) where
  cover_lift {W S} hS := by
    rw [EtaleChart.mem_affineEtale_topology] at hS ⊢
    intro x
    obtain ⟨V, f, hf, hx⟩ := hS x
    have hu : Etale U.hom := U.prop
    have hw : (Spec.map f.left.unop ≫ W.hom) ≫ U.hom = V.hom :=
      (Category.assoc _ _ _).trans (EtaleChart.affineEtale_w f)
    have ht : Etale ((Spec.map f.left.unop ≫ W.hom) ≫ U.hom) := hw.symm ▸ V.prop
    have : Etale (Spec.map f.left.unop ≫ W.hom) := Etale.of_comp _ U.hom
    let V' : C := .mk (R := V.left.unop) (Spec.map f.left.unop ≫ W.hom)
    let g : V' ⟶ W := MorphismProperty.CostructuredArrow.homMk f.left trivial rfl
    let e : (chartCompose U).obj V' ⟶ V := MorphismProperty.CostructuredArrow.homMk
      (𝟙 V.left) trivial ((congrArg (· ≫ V.hom) (Scheme.Spec.map_id V.left)).trans
        ((Category.id_comp _).trans hw.symm))
    refine ⟨V', g, ?_, hx⟩
    change S ((chartCompose U).map g)
    rw [show (chartCompose U).map g = e ≫ f from
      MorphismProperty.CostructuredArrow.Hom.ext (Category.id_comp _).symm]
    exact S.downward_closed hf e

private def chartAtSelf :
    (chartCompose U).obj (Scheme.AffineEtale.mk (𝟙 (Spec A))) ≅ U :=
  MorphismProperty.CostructuredArrow.isoMk (Iso.refl _) trivial trivial
    (congrArg (· ≫ U.hom) (Scheme.Spec.map_id U.left))

end AffineRestriction

section TensorDescent

open Descent Descent.EtaleNerve

local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "forgetH" => (ModuleCat.restrictScalars (algebraMap ℤ Habiro) ⋙ forget₂ ModZ Ab)
variable {Y : SmSch}
local notation "J" => Scheme.AffineEtale.topology Y.obj
local notation "S" => Scheme.AffineEtale.Spec Y.obj

private theorem goodRow_of_tensor (P : Y.obj.AffineEtaleᵒᵖ ⥤ ModH)
    (h : ∀ U : Y.obj.AffineEtale, ∃ M : ModuleCat.{0} U.left.unop, Nonempty
      ((chartCompose U).op ⋙ P ⋙ forgetH ≅
        (Scheme.AffineEtale.Spec (Spec U.left.unop)).op ⋙ (qcEtaleSheaf M).obj)) :
    GoodRow P := by
  let G := P ⋙ forgetH
  let E := Scheme.AffineEtale.sheafEquiv Y.obj Ab
  let B := (presheafToSheaf J Ab).obj G
  let F := E.functor.obj B
  let e := (sheafToPresheaf J Ab).mapIso (E.unitIso.app B)
  let u : G ⟶ (S).op ⋙ F.obj := toSheafify J G ≫ e.hom
  have hu : (J).W u := (J).W.comp_mem _ _ ((J).W_toSheafify G) ((J).W.of_isIso e.hom)
  have hlocal (U : Y.obj.AffineEtale) : IsIso (Functor.whiskerLeft (chartCompose U).op u) := by
    let K := Scheme.AffineEtale.topology (Spec U.left.unop)
    let A := Scheme.AffineEtale.sheafEquiv (Spec U.left.unop) Ab
    let v := chartCompose U
    have : v.IsCocontinuous K J := chart_cocontinuous U
    have := hu.isLocallyInjective
    have := hu.isLocallySurjective
    obtain ⟨M, ⟨d⟩⟩ := h U
    have hs : Presheaf.IsSheaf K (v.op ⋙ G) :=
      (Presheaf.isSheaf_of_iso_iff d).mpr (A.inverse.obj (qcEtaleSheaf M)).property
    have ht : Presheaf.IsSheaf K (v.op ⋙ (S).op ⋙ F.obj) :=
      (A.inverse.obj ((EtaleSlice.restrict ((S).obj U)).obj F)).property
    exact (ObjectProperty.isLocal_iff_isIso _ _ hs ht).mp
      ((K.W_iff_isLocallyBijective _).mpr ⟨Presheaf.isLocallyInjective_whisker K J v u,
        Presheaf.isLocallySurjective_whisker K J v u⟩)
  have : IsIso u := (NatTrans.isIso_iff_isIso_app u).mpr fun U =>
    (u.isIso_app_iff_of_iso (chartAtSelf U.unop).op.symm).mp
      (NatIso.isIso_app_of_isIso (Functor.whiskerLeft (chartCompose U.unop).op u) _)
  refine goodRow_of_underlying P F (asIso u) ?_
  intro U n hn
  obtain ⟨M, ⟨d⟩⟩ := h U
  let A := Scheme.AffineEtale.sheafEquiv (Spec U.left.unop) Ab
  let r := EtaleSlice.restrict ((S).obj U)
  let i : r.obj F ≅ qcEtaleSheaf M :=
    (A.inverse ⋙ sheafToPresheaf _ Ab).preimageIso
      (Functor.isoWhiskerLeft (chartCompose U).op (asIso u).symm ≪≫ d)
  exact EtaleSlice.isZero_H'_of_restrictIso _ _ i n
    (isZero_qcEtaleSheaf_H' M (Scheme.Etale.mk (𝟙 (Spec U.left.unop)))
      (hU := inferInstanceAs (IsAffine (Spec U.left.unop))) n hn)

private theorem good_tensor (F : SmoothZ ⥤ Cx)
    (h : ∀ i : ℤ, ∀ A : SmoothZ,
      TensorValues (F ⋙ HomologicalComplex.homologyFunctor ModH upZ i ⋙ forgetH) A)
    (i : ℤ) : GoodRow (homologyPresheaf (chartRings Y ⋙ F) i) := by
  apply goodRow_of_tensor (Y := Y)
  intro V
  obtain ⟨N, ⟨e⟩⟩ := h i ((chartRings Y).obj (op V))
  exact ⟨N, ⟨Functor.isoWhiskerLeft (algebras V) (e ≪≫ (qcEtaleSectionsNatIso N).symm) ≪≫
      Functor.isoWhiskerRight (chartSpecIso V) (qcEtaleSheaf N).obj⟩⟩
end TensorDescent

section CompareModels
variable {C : Type*} [Category.{0} C]
private theorem quasiIso_transfer {P I K : Cx} {f : P ⟶ I} {g : I ⟶ K} {u : P ⟶ K}
    (h : Homotopy (f ≫ g) u) (hf : QuasiIso f) (hg : QuasiIso g) : QuasiIso u := by
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso,
    ← DerivedCategory.Q_map_eq_of_homotopy ModH h, DerivedCategory.Q.map_comp]
  infer_instance

/-- Independence of the unit test, at a specified object of a site. -/
public theorem unit_quasiIso_of_model {J : GrothendieckTopology C} [HasSheafify J ModH]
    {F : Cᵒᵖ ⥤ Cx} (M N : HyperModel J F) (U : Cᵒᵖ)
    (hu : QuasiIso (M.unit.app U)) : QuasiIso (N.unit.app U) := by
  let R := sheafToPresheaf J ModH
  let R0 := R.mapHomologicalComplex (ComplexShape.up ℤ)
  let L0 := (presheafToSheaf J ModH).mapHomologicalComplex (ComplexShape.up ℤ)
  let A : L0 ⊣ R0 := modelAdjunction J
  let P := diagram.obj F
  let I := sheafComplex M.val M.isSheaf
  let K := sheafComplex N.val N.isSheaf
  let i := (A.homEquiv P I).symm (diagram.map M.unit)
  let j := (A.homEquiv P K).symm (diagram.map N.unit)
  have := isIsoComplexCounit J I
  have := isIsoComplexCounit J K
  have hi : QuasiIso i := by
    rw [show i = _ from A.homEquiv_counit P I _, quasiIso_iff_comp_right]
    exact (localQuasiIso_iff_sheafify J M.unit).mp M.isLocal
  have hj : QuasiIso j := by
    rw [show j = _ from A.homEquiv_counit P K _, quasiIso_iff_comp_right]
    exact (localQuasiIso_iff_sheafify J N.unit).mp N.isLocal
  have := injectiveComplex I M.injective (modelBounded M)
  have := injectiveComplex K N.injective (modelBounded N)
  obtain ⟨f, ⟨h⟩⟩ := (CochainComplex.IsKInjective.exists_factorization_of_quasiIso i j).1
  have hf : QuasiIso f := by
    have hf' : QuasiIso (i ≫ f) := by
      rw [← DerivedCategory.isIso_Q_map_iff_quasiIso (Sheaf J ModH),
        DerivedCategory.Q_map_eq_of_homotopy (Sheaf J ModH) h]
      infer_instance
    exact (quasiIso_iff_comp_left i f).1 hf'
  obtain ⟨e, rfl⟩ := (CochainComplex.IsKInjective.quasiIso_iff f).mp hf
  have htrans (Q : CochainComplex (Sheaf J ModH) ℤ) (k : L0.obj P ⟶ Q) :
      A.unit.app P ≫ R0.map k = A.homEquiv P Q k := (A.homEquiv_unit P Q k).symm
  have hM : A.unit.app P ≫ R0.map i = diagram.map M.unit :=
    (htrans I i).trans ((A.homEquiv P I).apply_symm_apply _)
  have hN : A.unit.app P ≫ R0.map j = diagram.map N.unit :=
    (htrans K j).trans ((A.homEquiv P K).apply_symm_apply _)
  have h' := (R.mapHomotopy h).compLeft (A.unit.app P)
  change Homotopy (A.unit.app P ≫ R0.map (i ≫ e.hom)) (A.unit.app P ≫ R0.map j) at h'
  rw [R0.map_comp, ← Category.assoc, hM, hN] at h'
  let V := (evaluation Cᵒᵖ ModH).obj U
  let E := V.mapHomologicalComplex upZ
  have hh : Homotopy (M.unit.app U ≫ E.map (R0.map e.hom)) (N.unit.app U) :=
    V.mapHomotopy h'
  have hq : QuasiIso (E.map (R0.map e.hom)) :=
    (V.mapHomotopyEquiv (R.mapHomotopyEquiv e)).quasiIso_hom
  exact quasiIso_transfer hh hu hq

end CompareModels

section Localization

variable {X : Scheme.{0}}
local notation "K" => Scheme.AffineEtale.topology X
local notation "J" => X.smallEtaleTopology
local notation "rZ" => (ModuleCat.restrictScalars (algebraMap ℤ Habiro) : ModH ⥤ ModZ)
local notation "abZ" => (forget₂ ModZ Ab)
local notation "forgetH" => (rZ ⋙ abZ)
local notation "N" => ComplexShape.up ℕ

private theorem underlying_injective (I : Sheaf K ModH) (hI : Injective I) :
    Injective (I.obj ⋙ forgetH) := by
  have := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (sheafificationAdjunction K ModH)
  have h₀ : Injective I.obj := (sheafToPresheaf K ModH).injective_obj_of_injective hI
  have := extendScalars_preservesFiniteLimits_of_flat'.{0,0} (algebraMap ℤ Habiro) flat_habiro
  let E := ModuleCat.extendScalars.{0,0,0} (algebraMap ℤ Habiro)
  let L := (Functor.whiskeringRight X.AffineEtaleᵒᵖ _ _).obj E
  have : L.PreservesMonomorphisms := by unfold L E; infer_instance
  have h₁ : Injective (I.obj ⋙ rZ) :=
    ((ModuleCat.extendRestrictScalarsAdj (algebraMap ℤ Habiro)).whiskerRight
      X.AffineEtaleᵒᵖ).map_injective I.obj h₀
  let V := (Functor.whiskeringRight X.AffineEtaleᵒᵖ _ _).obj abZ
  exact V.injective_obj_of_injective h₁

/-- Restrict an injective resolution along the dense inclusion and evaluate. -/
private def affineH' (F : Sheaf J Ab) (U : X.AffineEtale) (n : ℕ) :
    Sheaf.H'.{0} F n ((Scheme.AffineEtale.Spec X).obj U) ≅
      Sheaf.H'.{0} ((Scheme.AffineEtale.sheafEquiv X Ab).inverse.obj F) n U := by
  let E := (Scheme.AffineEtale.sheafEquiv X Ab).inverse
  have : E.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_full E
  have : E.Additive := by
    have := preservesBinaryBiproducts_of_preservesBinaryCoproducts E
    exact Functor.additive_of_preservesBinaryBiproducts E
  let I := injectiveResolution F
  let T := (Scheme.AffineEtale.Spec X).obj U
  let G := sheafToPresheaf J Ab ⋙ (evaluation _ _).obj (op T)
  let H := sheafToPresheaf K Ab ⋙ (evaluation _ _).obj (op U)
  exact (Stacks.Cohomology.FreeYonedaUnivLE.rightDerivedSheafToPresheafEvaluationIsoSheafCohomology
    J F n T).symm ≪≫ I.isoRightDerivedObj G n ≪≫
    ((E.mapInjectiveResolution I).isoRightDerivedObj H n).symm ≪≫
    Stacks.Cohomology.FreeYonedaUnivLE.rightDerivedSheafToPresheafEvaluationIsoSheafCohomology
      K (E.obj F) n U

private theorem acyclic_after_change (I : Sheaf K ModH) (hI : Injective I)
    (G : ModH ⥤ ModH) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    (sheafToPresheaf K ModH).rightAcyclic
      (⟨I.obj ⋙ G, isSheaf_postcompose I.obj I.property G⟩ : Sheaf K ModH) := by
  let R := sheafToPresheaf K ModH
  let P : Sheaf K ModH := ⟨I.obj ⋙ G, isSheaf_postcompose I.obj I.property G⟩
  let E := Scheme.AffineEtale.sheafEquiv X ModH
  let F := E.functor.obj P
  apply R.rightAcyclic.prop_of_iso (E.unitIso.app P).symm
  apply acyclic_restriction F
  intro U n hn
  let A := Scheme.AffineEtale.sheafEquiv X Ab
  let M : Sheaf K Ab := (sheafCompose K forgetH).obj P
  let e : M ≅ A.inverse.obj ((sheafCompose J forgetH).obj F) :=
    (sheafCompose K forgetH).mapIso (E.unitIso.app P)
  have hz : IsZero (Sheaf.H'.{0} M n U) :=
    isZero_after_change I.obj I.property forgetH (underlying_injective I hI)
      (G ⋙ forgetH) U n hn
  exact hz.of_iso (affineH' _ U n ≪≫
    ((Sheaf.cohomologyPresheafFunctor.{0} K n).mapIso e.symm).app (op U))

variable (t : Habiro)
local notation "Λ" => Localization (Submonoid.powers t)
local notation "λt" => algebraMap Habiro Λ
local notation "L" => (ModuleCat.extendScalars λt ⋙ ModuleCat.restrictScalars λt : ModH ⥤ ModH)

private theorem preserves_limits : PreservesFiniteLimits (L) := by
  have := extendScalars_preservesFiniteLimits_of_flat'.{0,0} (λt)
    (RingHom.flat_algebraMap_iff.mpr inferInstance)
  infer_instance

private theorem local_after_change {P Q : X.AffineEtaleᵒᵖ ⥤ ModH}
    (f : P ⟶ Q) (hf : (K).W f) : (K).W (Functor.whiskerRight f (L)) := by
  let e := ModuleCat.extendScalars.{0,0,0} λt
  let g := Functor.whiskerRight f e
  have hg := (K).W_of_preservesSheafification e f hf
  let v := Functor.whiskerRight g (ModuleCat.restrictScalars λt)
  exact ((K).W_iff_isLocallyBijective v).mpr
    ⟨(Presheaf.isLocallyInjective_forget_iff K v).mp
        ((Presheaf.isLocallyInjective_forget_iff K g).mpr hg.isLocallyInjective),
      (Presheaf.isLocallySurjective_iff_whisker_forget K v).mpr
        ((Presheaf.isLocallySurjective_iff_whisker_forget K g).mp hg.isLocallySurjective)⟩

local notation "LG" => Functor.mapHomologicalComplex (L) upZ

private theorem localized_unit {Y : SmSch}
    (F : smoothRings.FullSubcategory ⥤ Cx)
    (h : ∀ i : ℤ, ∀ A,
      TensorValues (F ⋙ LG ⋙ HomologicalComplex.homologyFunctor ModH upZ i ⋙ forgetH) A)
    (M : HyperModel (Scheme.AffineEtale.topology Y.obj) (Descent.chartRings Y ⋙ F))
    (U : Y.obj.AffineEtaleᵒᵖ) : QuasiIso ((LG).map (M.unit.app U)) := by
  have := preserves_limits t
  let J₀ := Scheme.AffineEtale.topology Y.obj
  let u := Functor.whiskerRight M.unit (LG)
  have hN (n : ℤ) : Presheaf.IsSheaf J₀ (termPresheaf (M.val ⋙ LG) n) :=
    isSheaf_postcompose _ (M.isSheaf n) (L)
  have hh := good_tensor (Y := Y) (F ⋙ LG) h
  refine unit_of_acyclic_cohomology _ hN u ?_ ?_ ?_
    (fun i => (hh i).1) (fun i => (hh i).2) U
  · intro i
    let H := HomologicalComplex.homologyFunctor ModH upZ i
    let e := (L).mapHomologicalComplexHomologyIso upZ i
    let d := Functor.whiskerRight (Functor.whiskerRight M.unit H) (L)
    have hd : J₀.W d := local_after_change t _ (M.isLocal i)
    let v := Functor.whiskerRight u H
    have eq : v ≫ (Functor.isoWhiskerLeft M.val e).hom =
        (Functor.isoWhiskerLeft (Descent.chartRings Y ⋙ F) e).hom ≫ d :=
      NatTrans.ext (funext fun V => e.hom.naturality (M.unit.app V))
    exact (J₀.W.postcomp_iff _ _ (J₀.W.of_isIso (Functor.isoWhiskerLeft M.val e).hom)).mp
      (eq.symm ▸ J₀.W.comp_mem _ _ (J₀.W.of_isIso _) hd)
  · obtain ⟨b, hb⟩ := M.bounded
    exact ⟨b, fun n hn V => (L).map_isZero (hb n hn V)⟩
  · intro n
    exact acyclic_after_change _ (M.injective n) (L)

private theorem zero_of_localize (M : ModH) (ht : IsIso (t • 𝟙 M))
    (hz : IsZero ((L).obj M)) : IsZero M := by
  have h0 (x : M) : (TensorProduct.mk Habiro Λ M (1 : Λ)) x = 0 := by
    let Y := (ModuleCat.restrictScalars λt).obj (ModuleCat.of Λ Λ)
    have : IsScalarTower Habiro Λ Y := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
    let e : Y ≃ₗ[Λ] Λ := LinearEquiv.refl Λ Λ
    have : Subsingleton (TensorProduct Habiro Y M) := ModuleCat.subsingleton_of_isZero hz
    have := (TensorProduct.AlgebraTensorModule.congr e (LinearEquiv.refl Habiro M)).surjective.subsingleton
    exact Subsingleton.elim _ _
  rw [IsZero.iff_id_eq_zero]
  ext x
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_iff_exists (Submonoid.powers t)
    (TensorProduct.mk Habiro Λ M (1 : Λ))).mp ((h0 x).trans (map_zero _).symm)
  have hi (j : ℕ) : IsIso (t ^ j • 𝟙 M) := by
    induction j with
    | zero => rw [pow_zero, one_smul]; infer_instance
    | succ j ih =>
      rw [pow_succ', mul_smul, ← Category.id_comp (t ^ j • 𝟙 M), ← Linear.smul_comp]
      infer_instance
  exact (ModuleCat.mono_iff_injective (t ^ n • 𝟙 M)).mp (by have := hi n; infer_instance) hn

open Pretriangulated DerivedCategory.HomologySequence in
private theorem quasiIso_of_localize {P Q : Cx} (f : P ⟶ Q)
    (ht : IsSMulRegular Habiro t)
    (hr : IsIso ((derivedReduction t).map (DerivedCategory.Q.map f)))
    (hl : QuasiIso ((LG).map f)) : QuasiIso f := by
  have := preserves_limits t
  obtain ⟨W, g, w, hd⟩ := distinguished_cocone_triangle (DerivedCategory.Q.map f)
  have hw := (isIso_derivedReduction_map_iff hd ht).mp hr
  let H := DerivedCategory.homologyFunctor ModH
  have hi (i : ℤ) : IsIso ((L).map ((H i).map (DerivedCategory.Q.map f))) := by
    let e := Functor.isoWhiskerRight (DerivedCategory.homologyFunctorFactors ModH i) (L) ≪≫
      ((L).mapHomologicalComplexHomologyIso upZ i).symm
    exact (NatIso.isIso_map_iff e f).mpr ((quasiIsoAt_iff_isIso_homologyMap _ i).mp
      ((quasiIso_iff _).mp hl i))
  have hz (i : ℤ) : IsZero ((H i).obj W) := by
    have : (H i).Linear Habiro := DerivedCategory.homologyFunctor_linear Habiro i
    have hs := (H i).map_isIso (t • 𝟙 W)
    rw [Functor.map_smul, (H i).map_id] at hs
    apply zero_of_localize t _ hs
    apply ((exact₃ _ hd i (i+1) rfl).map (L)).isZero_of_both_zeros
    · apply (cancel_epi ((L).map ((H i).map (DerivedCategory.Q.map f)))).mp
      change _ ≫ (L).map ((H i).map g) = _
      have hfg : DerivedCategory.Q.map f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hd
      rw [← (L).map_comp, ← (H i).map_comp, hfg,
        Functor.map_zero, Functor.map_zero, comp_zero]
    · apply (cancel_mono ((L).map ((H (i+1)).map (DerivedCategory.Q.map f)))).mp
      exact (Functor.map_comp (L) _ _).symm.trans
        ((congrArg (L).map (δ_comp _ hd i (i+1) rfl)).trans
          (((L).map_zero _ _).trans zero_comp.symm))
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, DerivedCategory.isIso_iff]
  intro i
  have : Epi ((H i).map (DerivedCategory.Q.map f)) :=
    (epi_homologyMap_mor₁_iff _ hd i).mpr ((hz i).eq_of_tgt _ _)
  have : Mono ((H i).map (DerivedCategory.Q.map f)) :=
    (mono_homologyMap_mor₁_iff _ hd (i-1) i (by omega)).mpr ((hz (i-1)).eq_of_src _ _)
  exact isIso_of_mono_of_epi _

end Localization

local notation "D" => (DerivedCategory (ModuleCat Habiro) : Type 1)
section ScalarTests
open Pretriangulated CochainComplex

private theorem scalar_orthogonal {r : Habiro} {X Y W : D} {v : X ⟶ Y} {w : Y ⟶ X⟦(1 : ℤ)⟧}
    (hd : Triangle.mk (r • 𝟙 X) v w ∈ distTriang D)
    (hw : IsIso (r • 𝟙 W)) (g : W ⟶ Y) : g = 0 := by
  have hv : (r • 𝟙 X) ≫ v = 0 := comp_distTriang_mor_zero₁₂ _ hd
  have ht : w ≫ (r • 𝟙 X)⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hd
  rw [Linear.smul_comp, Category.id_comp] at hv
  rw [Functor.map_smul, (CategoryTheory.shiftFunctor D (1 : ℤ)).map_id,
    Linear.comp_smul, Category.comp_id] at ht
  apply (cancel_epi (r • 𝟙 W)).mp
  obtain ⟨b, hb⟩ := Triangle.coyoneda_exact₃ _ hd ((r • 𝟙 W) ≫ g) (by
    change ((r • 𝟙 W) ≫ g) ≫ w = 0
    rw [Linear.smul_comp, Category.id_comp, Linear.smul_comp, ← Linear.comp_smul, ht, comp_zero])
  change (r • 𝟙 W) ≫ g = b ≫ v at hb
  rw [hb, comp_zero]
  apply (cancel_epi (r • 𝟙 W)).mp
  rw [Linear.smul_comp, Category.id_comp, ← Linear.comp_smul, hv, comp_zero, comp_zero]

private theorem cone_orthogonal (r : Habiro) (K : Cx) {W : D} (hw : IsIso (r • 𝟙 W))
    (g : W ⟶ DerivedCategory.Q.obj (scalarCone r K)) : g = 0 := by
  let Q := DerivedCategory.Q (C := ModH)
  let T := Q.mapTriangle.obj (mappingCone.triangle (r • 𝟙 K))
  have hd : Triangle.mk (r • 𝟙 (Q.obj K)) T.mor₂ T.mor₃ ∈ distTriang D := by
    rw [show r • 𝟙 (Q.obj K) = Q.map (r • 𝟙 K) by rw [Functor.map_smul, Q.map_id]]
    exact DerivedCategory.mappingCone_triangle_distinguished _
  exact scalar_orthogonal hd hw g

private theorem scalarCone_precomp {X Y : D} {r : Habiro} (hr : IsSMulRegular Habiro r)
    (u : X ⟶ Y) (hu : IsIso ((derivedReduction r).map u)) (K : Cx) :
    Function.Bijective (fun f : Y ⟶ DerivedCategory.Q.obj (scalarCone r K) => u ≫ f) := by
  obtain ⟨W, v, w, hd⟩ := distinguished_cocone_triangle u
  have hw := (isIso_derivedReduction_map_iff hd hr).mp hu
  have hw' : IsIso (r • 𝟙 (W⟦(-1 : ℤ)⟧)) := by
    rw [← (CategoryTheory.shiftFunctor D (-1 : ℤ)).map_id, ← Functor.map_smul]
    infer_instance
  constructor
  · intro f g he
    obtain ⟨k, hk⟩ := Triangle.yoneda_exact₂ _ hd (f - g)
      (by rw [Preadditive.comp_sub, sub_eq_zero]; exact he)
    exact sub_eq_zero.mp (hk.trans (by rw [cone_orthogonal r K hw k, comp_zero]))
  · intro f
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hd) f
      (cone_orthogonal r K hw' _)
    exact ⟨g, hg.symm⟩

/-- Reduction by a regular scalar detects quasi-isomorphisms between its mapping cones. -/
public theorem scalarCone_of_reduction {r : Habiro} (hr : IsSMulRegular Habiro r)
    {K L : Cx} (f : K ⟶ L) (hf : IsIso ((derivedReduction r).map (DerivedCategory.Q.map f))) :
    QuasiIso (scalarConeMap r f) := by
  let T := CochainComplex.DerivedTensor.canonicalDerivedTensorProduct Habiro
  let M := (DerivedCategory.singleFunctor ModH 0).obj
    (ModuleCat.of Habiro (Habiro ⧸ Ideal.span {r}))
  let R := T.tensor.flip.obj M
  let := T.commShift_left M
  have := T.exact_left M
  let Q := DerivedCategory.Q (C := ModH)
  have e : (r • 𝟙 K) ≫ f = f ≫ (r • 𝟙 L) := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  let u := Q.mapTriangle.map (mappingCone.triangleMap _ _ _ _ e)
  let g := Q.map (scalarConeMap r f)
  have hi : IsIso ((derivedReduction r).map g) :=
    isIso₃_of_isIso₁₂ (R.mapTriangle.map u)
      (R.map_distinguished _ (DerivedCategory.mappingCone_triangle_distinguished _))
      (R.map_distinguished _ (DerivedCategory.mappingCone_triangle_distinguished _)) hf hf
  obtain ⟨b, hb⟩ := (scalarCone_precomp hr g hi K).surjective (𝟙 _)
  change g ≫ b = 𝟙 _ at hb
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  refine ⟨b, hb, (scalarCone_precomp hr g hi L).injective ?_⟩
  change g ≫ b ≫ g = g ≫ 𝟙 _
  rw [← Category.assoc, hb, Category.id_comp, Category.comp_id]

end ScalarTests

section Cyclotomic

local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "forgetH" => (ModuleCat.restrictScalars (algebraMap ℤ Habiro) ⋙ forget₂ ModZ Ab)

local notation "λh" => algebraMap Habiro (Localization (Submonoid.powers (ι h)))
local notation "away" => Functor.mapHomologicalComplex
  (ModuleCat.extendScalars λh ⋙ ModuleCat.restrictScalars λh : ModH ⥤ ModH) upZ

local notation "raw" => (totalComplexFunctor habiroData ⋙ ComplexShape.embeddingUpNat.extendFunctor ModH)

private theorem tensor_transfer {P Q : SmoothZ ⥤ Cx} (f : P ⟶ Q) (hf : ∀ A, QuasiIso (f.app A))
    (i : ℤ) (A : SmoothZ) :
    TensorValues (P ⋙ away ⋙ HomologicalComplex.homologyFunctor ModH upZ i ⋙ forgetH) A ↔
      TensorValues (Q ⋙ away ⋙ HomologicalComplex.homologyFunctor ModH upZ i ⋙ forgetH) A := by
  have := preserves_limits (ι h)
  let u := Functor.whiskerRight f (away ⋙ HomologicalComplex.homologyFunctor ModH upZ i)
  have : IsIso u := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro B
    have := hf B
    have hq : QuasiIso ((away).map (f.app B)) :=
      HomologicalComplex.quasiIso_map_of_preservesHomology _ _
    exact (quasiIsoAt_iff_isIso_homologyMap _ i).mp ((quasiIso_iff _).mp hq i)
  let e := Functor.isoWhiskerLeft (targets A) (Functor.isoWhiskerRight (asIso u) forgetH)
  constructor
  · rintro ⟨M, ⟨d⟩⟩
    exact ⟨M, ⟨e.symm ≪≫ d⟩⟩
  · rintro ⟨M, ⟨d⟩⟩
    exact ⟨M, ⟨e ≪≫ d⟩⟩

private theorem tensor_at_root (p n : ℕ) [Fact p.Prime] [NeZero n] (hn : 1 < n)
    (hpn : ∃ a : ℕ, p ^ a = n) (i : ℤ) (A : SmoothZ) :
    TensorValues (raw ⋙ (ModuleCat.extendScalars (zetaOHom n)).mapHomologicalComplex upZ ⋙
      (ModuleCat.restrictScalars (zetaOHom n)).mapHomologicalComplex upZ ⋙
      away ⋙ HomologicalComplex.homologyFunctor ModH upZ i ⋙ forgetH) A := by
  obtain ⟨e⟩ := normalCoefficientIso p n hn hpn
  obtain ⟨hF⟩ := Normal.normal_charts p n hn hpn
  obtain ⟨M, ⟨d⟩⟩ := primePower_tensor_away hn hpn hF i A
  let v := Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e upZ)
    (HomologicalComplex.homologyFunctor ModH upZ i ⋙ forgetH)
  let b := Functor.isoWhiskerRight
    ((ModuleCat.restrictScalars (normalPoint p n)).mapHomologicalComplexHomologyIso upZ i) forgetH
  exact ⟨M, ⟨Functor.isoWhiskerLeft (targets A ⋙ raw) v ≪≫
    Functor.isoWhiskerLeft (targets A ⋙ normalNerve p n) b ≪≫ d⟩⟩

/-- Reduction removes the outer cyclotomic completion. Termwise regularity on
the original nerve identifies the remaining cone with the ordinary quotient. -/
private theorem primePower_tensor (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a) (i : ℤ) (A : SmoothZ) :
    TensorValues (habiroCohomologyComplex ⋙ scalarConeFunctor (ι (cycl (p ^ a))) ⋙
      away ⋙ HomologicalComplex.homologyFunctor ModH upZ i ⋙ forgetH) A := by
  let n := p ^ a
  have hn : 1 < n := Nat.one_lt_pow (by omega) hp.one_lt
  have : NeZero n := ⟨by omega⟩
  let r := ι (cycl n)
  have hc : IsTaylorOrCyclotomic (cycl n) := Or.inr ⟨n, hn, rfl⟩
  have hr : IsSMulRegular Habiro r := (isRegular_of_isTaylorOrCyclotomic hc).left.isSMulRegular
  have hunit := isIso_habiroCohomologyComplexUnit_reduction hc (s := 1) le_rfl
  rw [pow_one] at hunit
  let u := Functor.whiskerRight habiroCohomologyComplexUnit (scalarConeFunctor r)
  have hu (B) : QuasiIso (u.app B) := scalarCone_of_reduction hr
    (habiroCohomologyComplexUnit.app B) ((NatTrans.isIso_iff_isIso_app _).mp hunit B)
  apply (tensor_transfer u hu i A).mp
  let v := Functor.whiskerLeft raw (coneToQuotient r (zetaOHom n) (primitive_quotient n hn))
  have hv (B) : QuasiIso (v.app B) :=
    coneToQuotient_quasiIso r (zetaOHom n) (primitive_quotient n hn) _
      (habiro_nerve_regular B hn (isCyclOrQInt_cycl n))
  have : Fact p.Prime := ⟨hp⟩
  exact (tensor_transfer v hv i A).mpr (tensor_at_root p n hn ⟨a, rfl⟩ i A)

/-- Paper: Complete Theorem I.2.3.3.1, pp. 65–66. At a single prime-power
order it suffices to compare modulo q − 1 and after inverting q − 1. Apply this
test to the cone of the comparison itself, avoiding any choice of a Frobenius
action on the special fibre of the comparison. -/
public theorem atRoot {Y : SmSch} (p a : ℕ) (hp : p.Prime) (ha : 1 ≤ a)
    (M : HyperModel (Scheme.AffineEtale.topology Y.obj)
      (chartRule Y ⋙ scalarConeFunctor (ι (cycl (p ^ a)))))
    (U : Y.obj.AffineEtaleᵒᵖ)
    (hr : IsIso ((derivedReduction (ι h)).map (DerivedCategory.Q.map (M.unit.app U)))) :
    QuasiIso (M.unit.app U) :=
  quasiIso_of_localize (ι h) _ (isRegular_of_isTaylorOrCyclotomic (Or.inl rfl)).left.isSMulRegular
    hr (localized_unit (ι h) (Y := Y)
      (habiroCohomologyComplex ⋙ scalarConeFunctor (ι (cycl (p ^ a))))
      (primePower_tensor p a hp ha) M U)

end Cyclotomic

end Masullo.Complete.Globalisation.AffineDescent
