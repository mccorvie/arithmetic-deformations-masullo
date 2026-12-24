module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalAOmegaPullbackFinal_Sections
import Masullo.PartI.Chapter3.Periods.Analytic.ProperPullbackCompatibility_LocalizedDirect_Imports

/-!
# Localized proper pullbacks on integral Witt classes

Paper: Complete, Theorem I.3.5.3.2, pp. 103–104, equation (I.3.5.3.6).
We use the direct image description of the coefficient map and work over
the lifted period ring until after taking cohomology.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ProperPullback

open CategoryTheory Limits Opposite Analytification ProEtale
open PullbackClosure PullbackFinal ConstantsAssembly ConstantsArrow InvertMu
open AlgebraicGeometry (Scheme Spec)
open Masullo.Complete.BettiLattices
open scoped NormedField Valued

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

local instance (priority := 10000) directSheafify {C : Type 1} [Category.{0} C]
    (J : GrothendieckTopology C) (A : Type 1) [CommRing A] : HasSheafify J (ModuleCat.{1} A) :=
  Stacks.ConstantSheaf.hasSheafify_moduleCat_of_univLE.{1, 0, 1, 1} J A

section Transpose

variable {C B : Type 1} [Category.{0} C] [Category.{0} B]
    (J : GrothendieckTopology C) (K : GrothendieckTopology B)
    (A : Type 1) [CommRing A] (x : A) (u : C ⥤ B)
    [u.IsContinuous J K] [RepresentablyFlat u]
    {M : DerivedCategory (Sheaf J (ModuleCat.{1} A))}
    {N : DerivedCategory (Sheaf K (ModuleCat.{1} A))}

/-- Direct image formula for the actual comparison on décalage, including
the two changes between the named and sheafified functors. -/
theorem decalage_transpose (a : (derivedPull J K A u).obj M ⟶ N) :
    (siteAdjunction J K A u).homEquiv _ _
      ((LηPull J K A x u).app M ≫ (Lη K A x).map a) =
    (LηIso A x J).hom.app M ≫
      (sheafifiedEta J A x).map ((siteAdjunction J K A u).homEquiv _ _ a) ≫
      (sheafifiedEtaPush J K A x u).app N ≫
      (derivedPush J K A u).map ((LηIso A x K).inv.app N) := by
  dsimp only [LηPull, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app]
  rw [Category.assoc, Category.assoc, ← (LηIso A x K).inv.naturality a,
    Adjunction.homEquiv_naturality_left, ← Category.assoc,
    Adjunction.homEquiv_naturality_right, sheafifiedEtaPull_transpose, Category.assoc]

/-- Transport the transposed coefficient arrow through global sections. -/
theorem decalage_sections (a : (derivedPull J K A u).obj M ⟶ N) :
    sectionsMap J K A u ((siteAdjunction J K A u).homEquiv _ _
      ((LηPull J K A x u).app M ≫ (Lη K A x).map a)) ≫
        (RΓ K A).map ((LηIso A x K).hom.app N) =
    (RΓ J A).map ((LηIso A x J).hom.app M) ≫
      sectionsMap J K A u
        ((sheafifiedEta J A x).map ((siteAdjunction J K A u).homEquiv _ _ a) ≫
          (sheafifiedEtaPush J K A x u).app N) := by
  have h := (sectionsPush J K A u).inv.naturality ((LηIso A x K).hom.app N)
  dsimp only [Functor.comp_map] at h
  erw [decalage_transpose, sectionsMap, sectionsMap, Category.assoc, ← h,
    ← Category.assoc, ← Functor.map_comp, Category.assoc, Category.assoc, Category.assoc,
    ← Functor.map_comp, Iso.inv_hom_id_app, (derivedPush J K A u).map_id, Category.comp_id,
    Functor.map_comp, Category.assoc]

end Transpose

section Models

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y Z : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p) (E : ModelCover q)
    [AlgebraicGeometry.IsSeparated p] [AlgebraicGeometry.IsSeparated q]

local notation "A" => (ULift (Ainf c) : Type 1)
local notation "ZD" => formalZariski p
local notation "ZE" => formalZariski q
local notation "P" D:max => Functor.obj (RνFormal A D) (formalPeriodComplex c D)
local notation "U" => Functor.mapDerivedCategory (ModuleCat.restrictScalars
  (RingEquiv.toRingHom (RingEquiv.symm (ULift.ringEquiv (R := Ainf c)))))

/-- Global sections of the sheafified diagram décalage over the lifted ring. -/
@[expose] def etaSections :=
  (RΓ ZD A).obj ((sheafifiedEta ZD A (periodMu c)).obj (P D))

/-- Change of presentation of the décalage on global sections. -/
@[expose] def etaPresentation :
    (RΓ ZD A).obj (AΩ_formal c D) ≅ etaSections c D :=
  (RΓ ZD A).mapIso ((LηIso A (periodMu c) ZD).app (P D))

/-- Pullback on the sections of the sheafified diagram, using only
direct images and their comparison with décalage. -/
@[expose] def etaTransfer (f : Y ⟶ Z) (hf : f ≫ q = p) : etaSections c E ⟶ etaSections c D :=
  sectionsMap ZE ZD A (formalOpenMap f hf)
    ((sheafifiedEta ZE A (periodMu c)).map (beforeEtaPush c D E f hf) ≫
      (sheafifiedEtaPush ZE ZD A (periodMu c) (formalOpenMap f hf)).app (P D))

/-- Paper: Complete I.3.5.3.2, p. 104. The geometric map is the direct
image comparison applied to the map of completed coefficients. -/
theorem formalSections_pullback_transfer (f : Y ⟶ Z) (hf : f ≫ q = p) :
    formalSections_pullback c D E f hf ≫ (U).map (etaPresentation c D).hom =
      (U).map (etaPresentation c E).hom ≫ (U).map (etaTransfer c D E f hf) := by
  have h : (formalPullSections A f hf).app (AΩ_formal c E) =
      sectionsMap ZE ZD A (formalOpenMap f hf)
        ((formalPullAdjunction A f hf).unit.app (AΩ_formal c E)) := by
    rw [formalPullSections_eq, formalPullAdjunction_eq]
    exact pullSections_eq_sectionsMap_unit _ _ _ _ (derivedPullEq_of_flat _ _ _ _)
      (siteAdjunctionUnit_of_flat _ _ _ _) (pullSectionsUnit_of_flat _ _ _ _)
      (sectionsPushUnit_of_flat _ _ _ _) _
  erw [formalSections_pullback_eq c D E f hf h, formalSectionsMap, ← (U).map_comp, ← (U).map_comp]
  apply congrArg (U).map
  have t := decalage_sections ZE ZD A (periodMu c) (formalOpenMap f hf)
    (formalBeforeEta c D E f hf)
  have k := formalBeforeEta_adj c D E f hf
  erw [formalPullAdjunction_eq] at k ⊢
  erw [k] at t
  exact t

end Models

section Tests

local notation "H" R:max i:max => DerivedCategory.homologyFunctor (ModuleCat R : Type 2) i

variable {R : Type 1} [CommRing R] (x : R)

local notation "S" => Localization.Away x
local notation "L" => localizeModules x S

/-- The class of an integral cohomology element after localization. -/
def localizedClass (i : ℤ) (M : DerivedCategory (ModuleCat.{1} R)) :
    (H R i).obj M ⟶ (ModuleCat.restrictScalars (algebraMap R S)).obj
      ((H S i).obj ((L).obj M)) := by
  have := localizationLex x S
  have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R S)).isLeftAdjoint
  have : (ModuleCat.extendScalars.{1,1,1} (algebraMap R S)).Additive :=
    (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R S)).left_adjoint_additive
  exact (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R S)).homEquiv _ _
    (((ModuleCat.extendScalars.{1,1,1} (algebraMap R S)).mapDerivedCategoryHomologyIso i).inv.app M)

/-- Integral classes commute with all maps of derived modules. -/
theorem localizedClass_natural (i : ℤ) {M N : DerivedCategory (ModuleCat.{1} R)} (f : M ⟶ N) :
    (H R i).map f ≫ localizedClass x i N =
      localizedClass x i M ≫
        (ModuleCat.restrictScalars (algebraMap R S)).map ((H S i).map ((L).map f)) := by
  have := localizationLex x S
  have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R S)).isLeftAdjoint
  have : (ModuleCat.extendScalars.{1,1,1} (algebraMap R S)).Additive :=
    (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R S)).left_adjoint_additive
  have h :=
    ((ModuleCat.extendScalars.{1,1,1} (algebraMap R S)).mapDerivedCategoryHomologyIso i).inv.naturality f
  dsimp only [Functor.comp_map] at h
  unfold localizedClass
  erw [← Adjunction.homEquiv_naturality_left, h, Adjunction.homEquiv_naturality_right]
  rfl

/-- The adjunction for extension of scalars reduces equality to the integral classes. -/
theorem localizedClass_ext (i : ℤ) (M : DerivedCategory (ModuleCat.{1} R))
    {N : ModuleCat.{1} S} {f g : (H S i).obj ((L).obj M) ⟶ N}
    (h : localizedClass x i M ≫ (ModuleCat.restrictScalars (algebraMap R S)).map f =
      localizedClass x i M ≫ (ModuleCat.restrictScalars (algebraMap R S)).map g) : f = g := by
  have := localizationLex x S
  have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R S)).isLeftAdjoint
  have : (ModuleCat.extendScalars.{1,1,1} (algebraMap R S)).Additive :=
    (ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R S)).left_adjoint_additive
  apply (cancel_epi
    (((ModuleCat.extendScalars.{1,1,1} (algebraMap R S)).mapDerivedCategoryHomologyIso i).inv.app M)).mp
  apply ((ModuleCat.extendRestrictScalarsAdj.{1,1,1} (algebraMap R S)).homEquiv _ _).injective
  erw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right]
  exact h

end Tests

section Negative

open DerivedCategory.Plus AnalyticSite.AnalyticEtale

attribute [local instance] ConstantsArrow.enoughTowers enoughModuleTowers

private theorem limit_nonnegative {C : Type 2} [Category.{1} C] [Abelian C] [EnoughInjectives C]
    {A : Type 1} [CommRing A] (F : C ⥤ ℕᵒᵖ ⥤ ModuleCat.{1} A) [F.Additive] (X : C) :
    (ι.obj ((RlimModules A).obj ((derivedSections F).obj X))).IsGE 0 := by
  let L : (ℕᵒᵖ ⥤ ModuleCat.{1} A) ⥤ _ := lim
  let : L.Additive := Functor.additive_of_preserves_binary_products _
  have : (Q.obj ((inDegreeZero C).obj X)).IsGE 0 := by
    have : ((inDegreeZero C).obj X).obj.IsStrictlyGE 0 :=
      inferInstanceAs (((CochainComplex.singleFunctor C 0).obj X).IsStrictlyGE 0)
    exact Functor.isGE_Q_obj _ _
  have : ((derivedSections F).obj X).IsGE 0 :=
    F.isGE_rightDerivedFunctorPlus_obj (Q.obj ((inDegreeZero C).obj X)) 0
  rw [isGE_ι_obj_iff]
  exact L.isGE_rightDerivedFunctorPlus_obj ((derivedSections F).obj X) 0

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p)

/-- The Witt limit is connective by right derivation twice. -/
theorem wittLimit_nonnegative : (wittLimit c D).IsGE 0 := by
  let := finiteLimits (rigid_analytic D)
  let S := ProEtale.analyticData D.rigid (rigid_analytic D)
  let A := ULift.{1} (Ainf c)
  exact limit_nonnegative (A := ULift (Ainf c))
    (levelwise (directImage S A ⋙ global S A))
    (ConstantsArrow.periodTower S l.val (analyticTilted (rigid_analytic D) l.val)
      (tiltedConstants c (Specialization.scalars D) (rigid_analytic D)) (modelWittBase c D))

end Negative

section Towers

open AnalyticSite AnalyticEtale

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y Z : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p) (E : ModelCover q)
    [AlgebraicGeometry.IsProper q]

local notation "A" => (ULift (Ainf c) : Type 1)
local notation "S" => ProEtale.analyticData E.rigid (rigid_analytic E)
local notation "T" => ProEtale.analyticData D.rigid (rigid_analytic D)
local notation "v" f:max hf:max => (proChange (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D) :
  ObjectProperty.FullSubcategory (objects S) ⥤ ObjectProperty.FullSubcategory (objects T))
local notation "B" f:max hf:max => Functor.sheafPushforwardContinuous (v f hf) (ModuleCat A : Type 2)
  (ProEtaleSite S) (ProEtaleSite T)
local notation "F" => analyticTilted (rigid_analytic E) l.val
local notation "F₂" => analyticTilted (rigid_analytic D) l.val
local notation "a" => tiltedConstants c (Specialization.scalars E) (rigid_analytic E)
local notation "b" => tiltedConstants c (Specialization.scalars D) (rigid_analytic D)
local notation "α" f:max hf:max => tiltedChange (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D) l.val

/-- Paper: Complete I.3.5.3.2, p. 104. Before passing to the derived limit,
the actual map of integral period modules induces the pullback of the
truncated Witt towers, even though the sites are different. -/
theorem truncateTower_pullback (f : Y ⟶ Z) (hf : f ≫ q = p) :
    letI := finiteLimits (rigid_analytic E)
    letI := finiteLimits (rigid_analytic D)
    letI : (v f hf).IsContinuous (ProEtaleSite S) (ProEtaleSite T) :=
      proChangeContinuous (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D)
    (Functor.const ℕᵒᵖ).map (periodModule_pullback c D E f hf) ≫
      (levelwise (B f hf)).map (truncateTower T l.val F₂ b (modelWittBase c D)) =
    truncateTower S l.val F a (modelWittBase c E) ≫
      @changeTower _ _ _ _ S T (v f hf)
        (proChangeContinuous (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D))
        l.val inferInstance A _ F F₂ a b (modelWittBase c E) (modelWittBase c D)
        (α f hf).hom (wittCompatible c D E f hf) := by
  let := finiteLimits (rigid_analytic E)
  let := finiteLimits (rigid_analytic D)
  have : (v f hf).IsContinuous (ProEtaleSite S) (ProEtaleSite T) :=
    proChangeContinuous (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D)
  apply NatTrans.ext
  funext k
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext X
  apply ConcreteCategory.hom_ext
  intro w
  have e := scalarModuleMap_apply (formalWittBase c E)
    (G := ((v f hf).sheafPushforwardContinuous CommRingCat.{1} (ProEtaleSite S) (ProEtaleSite T)).obj
      (analyticWitt (rigid_analytic D) l.val))
    (Functor.whiskerLeft (v f hf).op (formalWittBase c D)) _ (wittChange_base c D E f hf) X w
  erw [wittChange_hom] at e
  exact (congrArg (WittVector.truncate k.unop) e).trans
    (TruncatedWittVector.map_wittVector_truncate k.unop ((α f hf).hom.app X).hom w).symm

end Towers

section Completion

attribute [local instance] ConstantsArrow.enoughTowers

private theorem push_transport {C D : Type*} [Category* C] [Category* D] (F : D ⥤ C)
    {X Y Z : C} {X' Y' Z' : D} (h : X = Y) (k : X' = Y') (a : Y = Z) (b : Y' = Z')
    (f : Z ⟶ F.obj Z') :
    (by rw [h, k, a, b]; exact f : X ⟶ F.obj X') ≫ F.map (eqToHom (k.trans b)) =
      eqToHom (h.trans a) ≫ f := by
  subst h k a b
  rw [eqToHom_refl, eqToHom_refl, F.map_id, Category.comp_id, Category.id_comp]
  rfl

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y Z : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p) (E : ModelCover q)
    [AlgebraicGeometry.IsSeparated q]

local notation "A" => (ULift (Ainf c) : Type 1)
local notation "J" => ProEtale.analyticTopology E.rigid (rigid_analytic E)
local notation "T" => ProEtale.analyticTopology D.rigid (rigid_analytic D)
local notation "v" f:max hf:max => proChange (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D)

/-- Remove the transports in the chosen geometric pullback. Both ends
now use exactly the Koszul completions that occur in the Witt comparison. -/
theorem period_pullback_completion (f : Y ⟶ Z) (hf : f ≫ q = p) :
    formalPeriodComplex_pullback c D E f hf ≫ (derivedPush J T A (v f hf)).map
      (eqToHom (period_eq c D)) =
    eqToHom (period_eq c E) ≫ koszulCompletionPush J T A (v f hf) l.val
      (periodModule_pullback c D E f hf) := by
  let : (lim : (ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{1} A)) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  let : (lim : (ℕᵒᵖ ⥤ Sheaf T (ModuleCat.{1} A)) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact push_transport (derivedPush J T A (v f hf)) (formalPeriodComplex_eq c E)
    (formalPeriodComplex_eq c D) (completeDerived_eq J A l.val (formalPeriodModule c E))
    (completeDerived_eq T A l.val (formalPeriodModule c D))
    (koszulCompletionPush J T A (v f hf) l.val (periodModule_pullback c D E f hf))

end Completion

section Diagrams

variable {C D : Type*} [Category* C] [Category* D]

private theorem pasteSpecialization {X Y X' Y' X'' Y'' : C}
    (s : X' ≅ X) (t : Y' ≅ Y) (a : X ⟶ Y) (b : X' ⟶ Y') (d : X'' ⟶ Y'')
    (m : X' ⟶ X'') (n : Y' ⟶ Y'')
    (h : s.hom ≫ a ≫ t.inv = b) (k : b ≫ n = m ≫ d) :
    a ≫ (t.inv ≫ n) = (s.inv ≫ m) ≫ d := by
  rw [← cancel_epi s.hom, Category.assoc s.inv, Iso.hom_inv_id_assoc, ← k, ← h]
  simp only [Category.assoc]

private theorem factorSpecialization (L : C ⥤ D) {X Y Z W : C} {X' Y' : D}
    (u : X' ≅ Y') (g : Y' ≅ L.obj X) (s : X ≅ Y) (t : Z ≅ X) (a : X ⟶ W) (b : W ⟶ Z)
    (h : t.inv = a ≫ b) :
    (u ≪≫ g ≪≫ L.mapIso t.symm).hom =
      (u ≪≫ g ≪≫ L.mapIso s).hom ≫ L.map (s.inv ≫ a) ≫ L.map b := by
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, h, Category.assoc,
    ← Functor.map_comp, Iso.hom_inv_id_assoc]

private theorem pasteThree {X Y M N P Q Z W : C}
    (a : X ⟶ Y) (b : M ⟶ N) (c : P ⟶ Q) (d : Z ⟶ W)
    (i : X ⟶ M) (j : Y ⟶ N) (k : M ⟶ P) (l : N ⟶ Q) (m : P ⟶ Z) (n : Q ⟶ W)
    (e : a ≫ j = i ≫ b) (f : b ≫ l = k ≫ c) (g : c ≫ n = m ≫ d) :
    a ≫ j ≫ l ≫ n = i ≫ k ≫ m ≫ d := by
  rw [reassoc_of% e, reassoc_of% f, g]

end Diagrams

section Comparison

open AnalyticSite AnalyticEtale

attribute [local instance] ConstantsArrow.enoughTowers ConstantsArrow.enoughSheaves
  ConstantsArrow.enoughModuleTowers

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y Z : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p) (E : ModelCover q)
    [AlgebraicGeometry.IsSeparated p] [AlgebraicGeometry.IsSeparated q]

local notation "A" => (ULift (Ainf c) : Type 1)
local notation "JD" => ProEtale.analyticTopology D.rigid (rigid_analytic D)
local notation "JE" => ProEtale.analyticTopology E.rigid (rigid_analytic E)
local notation "ZD" => formalZariski p
local notation "ZE" => formalZariski q
local notation "v" f:max hf:max => proChange (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D)
local notation "P" D:max => Functor.obj (RνFormal A D) (formalPeriodComplex c D)
local notation "S" => ProEtale.analyticData D.rigid (rigid_analytic D)
local notation "W" => ConstantsArrow.periodTower S l.val (analyticTilted (rigid_analytic D) l.val)
  (tiltedConstants c (Specialization.scalars D) (rigid_analytic D)) (modelWittBase c D)

/-- Take global sections before décalage back to the completed
coefficient on the generic site. -/
@[expose] def specialization :
    (RΓ ZD A).obj (P D) ≅ (RΓ JD A).obj (completedPeriod c D).obj :=
  (sectionsPush ZD JD A (ν_formal D)).symm.app (formalPeriodComplex c D) ≪≫
    (RΓ JD A).mapIso (eqToIso (period_eq c D))

private theorem specialization_hom :
    (specialization c D).hom =
      (sectionsPush ZD JD A (ν_formal D)).inv.app (formalPeriodComplex c D) ≫
        (RΓ JD A).map (eqToHom (period_eq c D)) := by rfl

/-- Reduction to the Witt tower, with no transport of the period complex. -/
@[expose] def completedToWitt : (RΓ JD A).obj (completedPeriod c D).obj ≅ wittLimit c D := by
  let := finiteLimits (rigid_analytic D)
  let : (lim : (ℕᵒᵖ ⥤ Sheaf JD (ModuleCat.{1} A)) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  let H : DerivedCategory.Plus (ℕᵒᵖ ⥤ Sheaf JD (ModuleCat.{1} A)) ⥤
      DerivedCategory (ModuleCat.{1} A) :=
    lim.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ⋙ RΓ JD A
  exact H.mapIso (modelReduction c D) ≪≫ ((sectionsLimit JD A (terminal_image S)).app W).symm

/-- The original inverse comparison uses the same reduction after transport. -/
theorem targetIso_completedToWitt :
    (targetIso c D).inv = (RΓ JD A).map (eqToHom (period_eq c D)) ≫ (completedToWitt c D).hom :=
  targetIso_inv_eq c D

/-- Specialization cancels the formal Zariski site. In these coordinates
the pullback before décalage uses just the map into the derived direct
image of the Koszul completion. -/
theorem specialization_natural (f : Y ⟶ Z) (hf : f ≫ q = p) :
    sectionsMap ZE ZD A (formalOpenMap f hf) (beforeEtaPush c D E f hf) ≫
        (specialization c D).hom =
      (specialization c E).hom ≫ sectionsMap JE JD A (v f hf)
        (koszulCompletionPush JE JD A (v f hf) l.val (periodModule_pullback c D E f hf)) := by
  have n := (sectionsPush JE JD A (v f hf)).inv.naturality (eqToHom (period_eq c D))
  dsimp only [Functor.comp_map] at n
  refine pasteSpecialization
    ((sectionsPush ZE JE A (ν_formal E)).app (formalPeriodComplex c E))
    ((sectionsPush ZD JD A (ν_formal D)).app (formalPeriodComplex c D))
    _ _ _ ((RΓ JE A).map (eqToHom (period_eq c E))) ((RΓ JD A).map (eqToHom (period_eq c D)))
    (sectionsMap_beforeEtaPush c D E f hf) ?_
  unfold sectionsMap
  erw [Category.assoc, ← n, ← Category.assoc, ← (RΓ JE A).map_comp, period_pullback_completion,
    (RΓ JE A).map_comp, Category.assoc]
  rfl

end Comparison

section Classes

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y Z : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p) (E : ModelCover q)
    [AlgebraicGeometry.IsSeparated p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsProper q]

local notation "A" => (ULift (Ainf c) : Type 1)
local notation "S" => Localization.Away (periodMu c)
local notation "L" => localizeModules (periodMu c) S
local notation "U" => Functor.mapDerivedCategory (ModuleCat.restrictScalars
  (RingEquiv.toRingHom (RingEquiv.symm (ULift.ringEquiv (R := Ainf c)))))
local notation "K" => (U ⋙ invertMu (periodMu c))
local notation "H" R:max i:max => DerivedCategory.homologyFunctor (ModuleCat R : Type 2) i
local notation "res" => ModuleCat.restrictScalars (algebraMap A S)

/-- Localized period comparison using sheafified décalage on the formal side
and the derived Witt limit on the generic side, still over the lifted ring. -/
@[expose] def etaToWitt : (K).obj (etaSections c D) ≅ (L).obj (wittLimit c D) :=
  (K).mapIso (etaPresentation c D).symm ≪≫ formalGeneric c D ≪≫
    (L).mapIso (targetIso c D).symm

/-- The image of integral Witt classes under the inverse period comparison. -/
@[expose] def wittClass (i : ℤ) :
    (H A i).obj (wittLimit c D) ⟶ (res).obj ((H S i).obj ((K).obj (etaSections c D))) :=
  localizedClass (periodMu c) i (wittLimit c D) ≫ (res).map ((H S i).map (etaToWitt c D).inv)

/-- Testing the two morphisms only on integral classes suffices. The
negative degrees follow from connectivity of the derived Witt limit. -/
theorem etaToWitt_natural_of_classes (f : Y ⟶ Z) (hf : f ≫ q = p) (i : ℤ)
    (h : 0 ≤ i → wittClass c E i ≫ (res).map ((H S i).map ((K).map (etaTransfer c D E f hf))) =
      (H A i).map (wittPullback c D E f hf) ≫ wittClass c D i) :
    (H S i).map ((K).map (etaTransfer c D E f hf)) ≫ (H S i).map (etaToWitt c D).hom =
      (H S i).map (etaToWitt c E).hom ≫ (H S i).map ((L).map (wittPullback c D E f hf)) := by
  rw [← cancel_epi ((H S i).map (etaToWitt c E).inv), ← Category.assoc,
    ← Category.assoc ((H S i).map (etaToWitt c E).inv) ((H S i).map (etaToWitt c E).hom),
    ← (H S i).map_comp (etaToWitt c E).inv (etaToWitt c E).hom,
    Iso.inv_hom_id, (H S i).map_id, Category.id_comp]
  apply localizedClass_ext (periodMu c) i (wittLimit c E)
  rcases lt_or_ge i 0 with hi | hi
  · have := wittLimit_nonnegative c E
    exact (DerivedCategory.isZero_of_isGE (wittLimit c E) 0 i hi).eq_of_src _ _
  have e := h hi
  unfold wittClass at e
  rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, ← Category.assoc, e,
    Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, Iso.inv_hom_id,
    (H S i).map_id, (res).map_id, Category.comp_id, localizedClass_natural]

end Classes

section Factorization

attribute [local instance] ConstantsArrow.enoughTowers

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y Z : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p) (E : ModelCover q)
    [AlgebraicGeometry.IsSeparated p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsProper q]

local notation "A" => (ULift (Ainf c) : Type 1)
local notation "S" => Localization.Away (periodMu c)
local notation "L" => localizeModules (periodMu c) S
local notation "U" => Functor.mapDerivedCategory (ModuleCat.restrictScalars
  (RingEquiv.toRingHom (RingEquiv.symm (ULift.ringEquiv (R := Ainf c)))))
local notation "K" => (U ⋙ invertMu (periodMu c))
local notation "H" r:max i:max => DerivedCategory.homologyFunctor (ModuleCat r : Type 2) i
local notation "res" => ModuleCat.restrictScalars (algebraMap A S)
local notation "JD" => ProEtale.analyticTopology D.rigid (rigid_analytic D)
local notation "JE" => ProEtale.analyticTopology E.rigid (rigid_analytic E)
local notation "ZD" => formalZariski p
local notation "ZE" => formalZariski q
local notation "v" f:max hf:max => proChange (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D)
local notation "P" D:max => Functor.obj (RνFormal A D) (formalPeriodComplex c D)

/-- Return the comparison to the formal site with the direct image
sections isomorphism, isolating the removal of décalage. -/
@[expose] def removeFormalEta :
    (K).obj (etaSections c D) ≅ (L).obj ((RΓ ZD A).obj (P D)) :=
  (K).mapIso (etaPresentation c D).symm ≪≫ formalGeneric c D ≪≫
    (L).mapIso ((sectionsPush ZD JD A (ν_formal D)).app (formalPeriodComplex c D))

/-- The factorization uses the specified reduction isomorphism and
the direct image comparison, with their original orientations. -/
theorem etaToWitt_factor :
    (etaToWitt c D).hom =
      (removeFormalEta c D).hom ≫
      (L).map (specialization c D).hom ≫ (L).map (completedToWitt c D).hom := by
  rw [specialization_hom]
  exact factorSpecialization L ((K).mapIso (etaPresentation c D).symm) (formalGeneric c D)
    ((sectionsPush ZD JD A (ν_formal D)).app (formalPeriodComplex c D)) (targetIso c D)
    ((RΓ JD A).map (eqToHom (period_eq c D))) (completedToWitt c D).hom
    (targetIso_completedToWitt c D)

private theorem integralSquare {C : Type*} [Category* C] {X Y Z W : C}
    (s : X ≅ Z) (t : Y ≅ W) (a : X ⟶ Y) (b : Z ⟶ W)
    (h : a ≫ t.hom = s.hom ≫ b) : s.inv ≫ a = b ≫ t.inv := by
  rw [← cancel_mono t.hom, Category.assoc, h, Iso.inv_hom_id_assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- Paste the two localized comparisons through the geometric specialization
square. All three equalities in the pasting can be used on cohomology. -/
theorem wittClass_natural_of_factors (f : Y ⟶ Z) (hf : f ≫ q = p) (i : ℤ)
    (hη : (H S i).map ((K).map (etaTransfer c D E f hf)) ≫
          (H S i).map (removeFormalEta c D).hom =
        (H S i).map (removeFormalEta c E).hom ≫ (H S i).map ((L).map
          (sectionsMap ZE ZD A (formalOpenMap f hf) (beforeEtaPush c D E f hf))))
    (ht : (H S i).map ((L).map (sectionsMap JE JD A (v f hf)
            (koszulCompletionPush JE JD A (v f hf) l.val (periodModule_pullback c D E f hf)))) ≫
          (H S i).map ((L).map (completedToWitt c D).hom) =
        (H S i).map ((L).map (completedToWitt c E).hom) ≫
          (H S i).map ((L).map (wittPullback c D E f hf))) :
    wittClass c E i ≫ (res).map ((H S i).map ((K).map (etaTransfer c D E f hf))) =
      (H A i).map (wittPullback c D E f hf) ≫ wittClass c D i := by
  have hs := congrArg (fun u => (H S i).map ((L).map u)) (specialization_natural c D E f hf)
  erw [(L).map_comp _ (specialization c D).hom, (L).map_comp (specialization c E).hom,
    (H S i).map_comp _ ((L).map (specialization c D).hom),
    (H S i).map_comp ((L).map (specialization c E).hom)] at hs
  have h : (H S i).map ((K).map (etaTransfer c D E f hf)) ≫ (H S i).map (etaToWitt c D).hom =
      (H S i).map (etaToWitt c E).hom ≫ (H S i).map ((L).map (wittPullback c D E f hf)) := by
    rw [etaToWitt_factor, etaToWitt_factor]
    simp only [Functor.map_comp, Category.assoc]
    exact pasteThree _ _ _ _ _ _ _ _ _ _ hη hs ht
  have t := integralSquare ((H S i).mapIso (etaToWitt c E))
    ((H S i).mapIso (etaToWitt c D)) _ _ h
  dsimp only [Functor.mapIso_inv] at t
  rw [wittClass, wittClass, Category.assoc, ← Functor.map_comp, t, Functor.map_comp,
    ← Category.assoc, ← localizedClass_natural, Category.assoc]

end Factorization

section Pasting

variable {C D : Type*} [Category* C] [Category* D]
    {X Y X' Y' Z W Z' W' : C}

private theorem transferSquare (H : C ⥤ D)
    (a : X ⟶ Y) (b : X' ⟶ Y') (w : Z' ⟶ W')
    (s : X ≅ X') (t : Y ≅ Y') (e : X ≅ Z) (d : Y ≅ W)
    (m : Z' ≅ Z) (n : W' ≅ W)
    (h : a ≫ t.hom = s.hom ≫ b)
    (k : H.map b ≫ H.map (t.inv ≫ d.hom ≫ n.inv) =
      H.map (s.inv ≫ e.hom ≫ m.inv) ≫ H.map w) :
    H.map a ≫ H.map d.hom = H.map e.hom ≫ H.map (m.inv ≫ w ≫ n.hom) := by
  have u := congrArg (fun z => H.map s.hom ≫ z ≫ H.map n.hom) k
  simp only [← Functor.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Iso.hom_inv_id_assoc] at u ⊢
  rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id_assoc] at u
  exact u

private theorem changeSquare (H : C ⥤ D) {P : Type*} [Category* P]
    {F G : P ⥤ C} (e : F ≅ G) {M N : P}
    (a : X ⟶ Y) (b : M ⟶ N) (m : X ⟶ F.obj M) (n : Y ⟶ F.obj N)
    (h : H.map a ≫ H.map n = H.map m ≫ H.map (F.map b)) :
    H.map a ≫ H.map (n ≫ e.hom.app N) =
      H.map (m ≫ e.hom.app M) ≫ H.map (G.map b) := by
  rw [Functor.map_comp, ← Category.assoc, h, Category.assoc, ← H.map_comp (F.map b),
    e.hom.naturality, Functor.map_comp, Functor.map_comp, Category.assoc]

end Pasting

section BaseChange

private theorem homology_change {C D : Type 2} [Category.{1} C] [Category.{1} D]
    [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {X Y : DerivedCategory C} {f g : X ⟶ Y} (i : ℤ)
    (h : (DerivedCategory.homologyFunctor C i).map f =
      (DerivedCategory.homologyFunctor C i).map g) :
    (DerivedCategory.homologyFunctor D i).map (F.mapDerivedCategory.map f) =
      (DerivedCategory.homologyFunctor D i).map (F.mapDerivedCategory.map g) := by
  let e := F.mapDerivedCategoryHomologyIso i
  apply (cancel_mono (e.hom.app Y)).mp
  exact (e.hom.naturality f).trans
    ((congrArg (fun z => e.hom.app X ≫ F.map z) h).trans (e.hom.naturality g).symm)

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y Z : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p) (E : ModelCover q)
    [AlgebraicGeometry.IsSeparated p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsProper q]

local notation "A" => (ULift (Ainf c) : Type 1)
local notation "S" => Localization.Away (periodMu c)
local notation "L" => localizeModules (periodMu c) S
local notation "U" => Functor.mapDerivedCategory (ModuleCat.restrictScalars
  (RingEquiv.toRingHom (RingEquiv.symm (ULift.ringEquiv (R := Ainf c)))))
local notation "K" => (U ⋙ invertMu (periodMu c))
local notation "H" R:max i:max => DerivedCategory.homologyFunctor (ModuleCat R : Type 2) i
local notation "res" => ModuleCat.restrictScalars (algebraMap A S)

/-- The two consecutive restrictions along the lift cancel before
localization, naturally on the whole derived category. -/
private def restoreLift {B : Type} [CommRing B] (x : ULift.{1} B) :
    localizeModules x (Localization.Away x) ≅
    (ModuleCat.restrictScalars.{1} (ULift.ringEquiv (R := B)).symm.toRingHom).mapDerivedCategory ⋙
      invertMu x :=
  Functor.isoWhiskerRight
    (Functor.mapDerivedCategoryCompIso
      (ModuleCat.restrictScalars.{1} (ULift.ringEquiv (R := B)).symm.toRingHom)
      (ModuleCat.restrictScalars.{1} (ULift.ringEquiv (R := B)).toRingHom) ≪≫
      Functor.mapDerivedCategoryIdIso (ModuleCat.{1} (ULift.{1} B))).symm
    (localizeModules x (Localization.Away x))

private theorem generic_square (f : Y ⟶ Z) (hf : f ≫ q = p) (i : ℤ)
    (h : 0 ≤ i → wittClass c E i ≫ (res).map ((H S i).map ((K).map (etaTransfer c D E f hf))) =
      (H A i).map (wittPullback c D E f hf) ≫ wittClass c D i) :
    (H S i).map ((invertMu (periodMu c)).map (formalSections_pullback c D E f hf)) ≫
      (H S i).map (formalGeneric c D).hom =
    (H S i).map (formalGeneric c E).hom ≫ (H S i).map ((L).map (genericPullback c D E f hf)) := by
  let I := invertMu (periodMu c)
  have a := congrArg I.map (formalSections_pullback_transfer c D E f hf)
  erw [I.map_comp (formalSections_pullback c D E f hf),
    I.map_comp ((U).map (etaPresentation c E).hom)] at a
  have t := transferSquare (H S i) (I.map (formalSections_pullback c D E f hf))
    ((K).map (etaTransfer c D E f hf)) ((L).map (wittPullback c D E f hf))
    ((K).mapIso (etaPresentation c E)) ((K).mapIso (etaPresentation c D))
    (formalGeneric c E) (formalGeneric c D) ((L).mapIso (targetIso c E))
    ((L).mapIso (targetIso c D)) a (etaToWitt_natural_of_classes c D E f hf i h)
  rw [genericPullback, (L).map_comp, (L).map_comp (wittPullback c D E f hf)]
  exact t

end BaseChange

section Large

variable {N : ℕ+} {l : Nat.Primes} [Fact l.val.Prime] (d : PeriodData N l)
    [PeriodPair (cyclo d)] {Y Z : Scheme.{0}}
    {p : Y ⟶ Spec (CommRingCat.of 𝒪[(cyclo d).C])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[(cyclo d).C])}
    (D : ModelCover p) (E : ModelCover q)
    [AlgebraicGeometry.IsSeparated p] [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsProper q]

local notation "c" => cyclo d
local notation "A" => (ULift (Ainf c) : Type 1)
local notation "S" => Localization.Away (periodMu c)
local notation "Tₚ" => Localization.Away (PeriodData.μ d)
local notation "L" => localizeModules (periodMu c) S
local notation "U" => Functor.mapDerivedCategory (ModuleCat.restrictScalars
  (RingEquiv.toRingHom (RingEquiv.symm (ULift.ringEquiv (R := Ainf c)))))
local notation "K" => (U ⋙ invertMu (periodMu c))
local notation "H" r:max i:max => DerivedCategory.homologyFunctor (ModuleCat r : Type 2) i
local notation "res" => ModuleCat.restrictScalars (algebraMap A S)
local notation "V" => ModuleCat.restrictScalars (RingEquiv.toRingHom
  (localizationEquiv (PeriodData.μ d)))

private theorem formalGenericLarge_lift :
    (formalGenericLarge d D).hom =
      (V).mapDerivedCategory.map ((formalGeneric c D).hom ≫
        (restoreLift (periodMu c)).hom.app ((RΓ
          (ProEtale.analyticTopology D.rigid (rigid_analytic D)) A).obj (formalPeriodComplex c D))) := by
  erw [formalGenericLarge_eq, formalGeneric_eq, comparisonAtPeriodData_eq]
  rfl

/-- The original pullbacks at the arithmetic period data agree in degree
`i` if the direct image formula holds on integral Witt classes in that degree. -/
theorem localized_pullback_of_classes (f : Y ⟶ Z) (hf : f ≫ q = p) (i : ℤ)
    (h : 0 ≤ i → wittClass c E i ≫ (res).map ((H S i).map ((K).map (etaTransfer c D E f hf))) =
      (H A i).map (wittPullback c D E f hf) ≫ wittClass c D i) :
    (ProperBetaMaster.localized d i).map (formalSections_pullback c D E f hf) =
      (H Tₚ i).map (formalPullback d D E f hf) := by
  have t := changeSquare (H S i) (restoreLift (periodMu c))
    ((invertMu (periodMu c)).map (formalSections_pullback c D E f hf))
    (genericPullback c D E f hf) (formalGeneric c E).hom (formalGeneric c D).hom
    (generic_square c D E f hf i h)
  rw [← Functor.map_comp, ← Functor.map_comp] at t
  have s := homology_change (V) i t
  apply (cancel_mono ((H Tₚ i).map (formalGenericLarge d D).hom)).mp
  erw [← (H Tₚ i).map_comp (formalPullback d D E f hf), formalGenericLarge_naturality,
    formalGenericLarge_lift, formalGenericLarge_lift]
  erw [(V).mapDerivedCategory.map_comp, (V).mapDerivedCategory.map_comp
      ((formalGeneric c E).hom ≫ _), (H Tₚ i).map_comp] at s
  exact s

/-- Paper: Complete I.3.5.3.2, pp. 103–104. The pullbacks agree in every
negative degree by connectivity of the Witt limit alone. -/
theorem localized_pullback_negative (f : Y ⟶ Z) (hf : f ≫ q = p) (i : ℤ) (hi : i < 0) :
    (ProperBetaMaster.localized d i).map (formalSections_pullback c D E f hf) =
      (H Tₚ i).map (formalPullback d D E f hf) :=
  localized_pullback_of_classes d D E f hf i (fun h => (not_le.mpr hi h).elim)

end Large

end Masullo.Foundations.PrismaticSite.AOmega.ProperPullback

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57

open CategoryTheory Masullo.Foundations.PrismaticSite AOmega AOmega.InvertMu
open AOmega.ProperPullback AOmega.ConstantsAssembly
open AlgebraicGeometry (Scheme Spec Smooth IsProper)
open scoped NormedField Valued

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {N : ℕ+} {p : Nat.Primes} [Fact p.val.Prime] (d : PeriodData N p)

local notation "c" => cyclo d
local notation "A" => (ULift (Ainf c) : Type 1)
local notation "S" => Localization.Away (periodMu c)
local notation "U" => Functor.mapDerivedCategory (ModuleCat.restrictScalars
  (RingEquiv.toRingHom (RingEquiv.symm (ULift.ringEquiv (R := Ainf c)))))
local notation "K" => (U ⋙ invertMu (periodMu c))
local notation "H" R:max i:max => DerivedCategory.homologyFunctor (ModuleCat R : Type 2) i
local notation "res" => ModuleCat.restrictScalars (algebraMap A S)
local notation "Base" => Spec (CommRingCat.of (Localization.Away ((N : ℕ+) : ℤ)))

/-- Paper: Complete I.3.5.3.2, pp. 103–104. For the specified period data,
it suffices to check the direct image calculation on classes in the integral
Witt limit, in nonnegative degrees and on the chosen models only. -/
theorem properPullbackCompatibility_of_witt_classes
    (h : ∀ {X Y : Over Base} (u : Smooth X.hom) (v : Smooth Y.hom)
      (hX : IsProper X.hom) (hY : IsProper Y.hom) (f : X ⟶ Y) (i : ℤ), 0 ≤ i →
      have : IsProper (integralModel d X.hom u hX).a := properStructure d X.hom hX
      have : IsProper (integralModel d Y.hom v hY).a := properStructure d Y.hom hY
      let D := (integralModel d X.hom u hX).atlas
      let E := (integralModel d Y.hom v hY).atlas
      wittClass c E i ≫ (res).map ((H S i).map ((K).map
        (etaTransfer c D E (modelMap d f) (modelMap_over d f)))) =
        (H A i).map (wittPullback c D E (modelMap d f) (modelMap_over d f)) ≫ wittClass c D i) :
    ProperPullbackCompatibility d := by
  intro X Y u v hX hY f i
  have : IsProper (integralModel d X.hom u hX).a := properStructure d X.hom hX
  have : IsProper (integralModel d Y.hom v hY).a := properStructure d Y.hom hY
  exact localized_pullback_of_classes d (integralModel d X.hom u hX).atlas
    (integralModel d Y.hom v hY).atlas
    (modelMap d f) (modelMap_over d f) i (h u v hX hY f i)

end Masullo.Complete.BettiLattices.ProperBetaBMS57
