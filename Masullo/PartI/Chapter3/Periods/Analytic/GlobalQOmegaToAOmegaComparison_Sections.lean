module

public import Masullo.PartI.Chapter3.Periods.Analytic.DecalageAinfComparison_Derived
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalAOmegaPullbackClosure
public import Masullo.PartI.Chapter3.Periods.Analytic.AOmegaInvertMuComparison_Sections
public import StacksFrontier.CategoryTheory.Sites.Cohomology.UnboundedDerivedFunctor.BoundedBelowRestriction
import Masullo.PartI.Chapter3.Periods.Analytic.GlobalQOmegaToAOmegaComparison_Sections_Imports

/-!
# From pro-étale sections to formal sections and Zariski descent

Paper: BMS Theorem 9.4(iii) and Proposition 9.14, pp. 70, 77–78.
The comparison evaluates the sheafification unit at the terminal open. Descent takes the derived limit
over the covering sieve of the given model charts.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.GlobalComparison

open CategoryTheory CategoryTheory.Limits Opposite Analytification ProEtale AnalyticSite
open Stacks.DerivedFunctor Masullo.ADI.Scholze
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

section Evaluation

open DerivedCategory

variable {S : Type 1} [SmallCategory S] {A : Type 1} [CommRing A] (x : A)

/-- Evaluation of the diagram décalage uses the same resolution as
`moduleLEtaResolve` on the individual complex of sections. -/
private def etaEvaluation (s : S) :
    derivedEtaDiagram S x ⋙ ((evaluation S (ModuleCat.{1} A)).obj s).mapDerivedCategory ≅
      ((evaluation S (ModuleCat.{1} A)).obj s).mapDerivedCategory ⋙ moduleLEta x := by
  let i := Localization.fac _ (etaDiagram_inverts S x) Q
  let V := (evaluation S (ModuleCat.{1} A)).obj s
  let F := derivedEtaDiagram S x ⋙ V.mapDerivedCategory
  let G := V.mapDerivedCategory ⋙ moduleLEta x
  let j : etaDiagram S x ⋙ V.mapHomologicalComplex (.up ℤ) ≅
      V.mapHomologicalComplex (.up ℤ) ⋙ leta x := Iso.refl _
  refine Localization.liftNatIso Q
    (HomologicalComplex.quasiIso (S ⥤ ModuleCat.{1} A) (.up ℤ)) (Q ⋙ F) (Q ⋙ G) F G ?_
  exact (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight i V.mapDerivedCategory ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ V.mapDerivedCategoryFactors ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight j Q ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (moduleLEtaResolve x) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight V.mapDerivedCategoryFactors.symm _ ≪≫
    Functor.associator _ _ _

variable {C : Type 1} [Category.{0} C]

/-- Paper: BMS Proposition 9.14, pp. 77–78. The value of the presheaf
décalage on an open is décalage of the value on that open. -/
def presheafEtaEvaluation (t : Cᵒᵖ) :
    presheafEta C A x ⋙ ((evaluation Cᵒᵖ (ModuleCat.{1} A)).obj t).mapDerivedCategory ≅
      ((evaluation Cᵒᵖ (ModuleCat.{1} A)).obj t).mapDerivedCategory ⋙ moduleLEta x := by
  let D := AsSmall.{1} Cᵒᵖ
  let i := (Functor.whiskeringLeft D Cᵒᵖ (ModuleCat.{1} A)).obj AsSmall.down
  let r := (Functor.whiskeringLeft Cᵒᵖ D (ModuleCat.{1} A)).obj AsSmall.up
  let V := (evaluation Cᵒᵖ (ModuleCat.{1} A)).obj t
  let W := (evaluation D (ModuleCat.{1} A)).obj (AsSmall.up.obj t)
  let a : r.mapDerivedCategory ⋙ V.mapDerivedCategory ≅ W.mapDerivedCategory :=
    Functor.mapDerivedCategoryCompIso r V
  let b : i.mapDerivedCategory ⋙ W.mapDerivedCategory ≅ V.mapDerivedCategory :=
    Functor.mapDerivedCategoryCompIso i W
  exact Functor.isoWhiskerLeft (i.mapDerivedCategory ⋙ derivedEtaDiagram D x) a ≪≫
    Functor.isoWhiskerLeft i.mapDerivedCategory (etaEvaluation x (AsSmall.up.obj t)) ≪≫
    Functor.isoWhiskerRight b (moduleLEta x)

end Evaluation

section

open Stacks.Cohomology.SiteCohomologyPresheaf

variable {M N P : Type 2} [Category.{1} M] [Category.{1} N] [Category.{1} P]
    [Abelian M] [Abelian N] [Abelian P] [IsGrothendieckAbelian.{1} M]

private def derivedPostExact (F : M ⥤ N) (V : N ⥤ P)
    [F.Additive] [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V] :
    totalRightDerived (F ⋙ V) ≅ totalRightDerived F ⋙ V.mapDerivedCategory := by
  have := isRightDerivedFunctor_totalRightDerived_comp (homotopyMap F) V.mapDerivedCategory
  refine Functor.rightDerivedNatIso _ _
    ((homotopyMap (F ⋙ V)).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso M (.up ℤ)))
    (totalRightDerivedCompUnit (homotopyMap F) V.mapDerivedCategory)
    (HomotopyCategory.quasiIso M (.up ℤ)) ?_
  exact Functor.isoWhiskerRight (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ V))
    (.up ℤ)).symm DerivedCategory.Qh ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ V.mapDerivedCategoryFactorsh.symm ≪≫
    (Functor.associator _ _ _).symm

end

section Sheafification

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) (A : Type 1) [CommRing A]
    (x : A) {t : C}

local instance comparisonGrothendieck :
    IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} A)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J _

private def topSections (ht : IsTerminal t) :
    RΓ J A ≅ totalRightDerived (sheafToPresheaf J (ModuleCat.{1} A)) ⋙
      ((evaluation Cᵒᵖ (ModuleCat.{1} A)).obj (op t)).mapDerivedCategory := by
  letI : HasLimitsOfShape Cᵒᵖ (ModuleCat.{1} A) :=
    hasLimitsOfShape_of_essentiallySmall.{1} _ _
  let : (lim : (Cᵒᵖ ⥤ ModuleCat.{1} A) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  rw [RΓ_def]
  let F := sheafToPresheaf J (ModuleCat.{1} A)
  let V := (evaluation Cᵒᵖ (ModuleCat.{1} A)).obj (op t)
  refine totalRightDerivedIsoOfIso (F ⋙ lim) (G := F ⋙ V) ?_ ≪≫ derivedPostExact F V
  refine NatIso.ofComponents (fun M => ?_) ?_
  · have : IsIso (limit.π M.obj (op t)) :=
      (limit.isLimit M.obj).isIso_π_app_of_isInitial _ (IsTerminal.op C ht)
    exact asIso (limit.π M.obj (op t))
  · intro M N f
    exact limMap_π f.hom _

/-- Paper: BMS Proposition 9.14, pp. 77–78. Apply evaluation at the
terminal open to the unit of derived sheafification, after presheaf décalage. -/
def etaSections (ht : IsTerminal t) :
    RΓ J A ⋙ moduleLEta x ⟶ Lη J A x ⋙ RΓ J A := by
  let R := totalRightDerived (sheafToPresheaf J (ModuleCat.{1} A))
  let V := ((evaluation Cᵒᵖ (ModuleCat.{1} A)).obj (op t)).mapDerivedCategory
  let P := presheafEta C A x
  let a := topSections J A ht
  let u := (derivedSheafificationAdj J A).unit
  let e := PullbackClosure.LηIso A x J
  exact (Functor.isoWhiskerRight a (moduleLEta x)).hom ≫
    (Functor.isoWhiskerLeft R (presheafEtaEvaluation x (op t))).inv ≫
    Functor.whiskerLeft (R ⋙ P) (Functor.whiskerRight u V) ≫
    (Functor.isoWhiskerLeft (sheafifiedEta J A x) a).inv ≫
    (Functor.isoWhiskerRight e (RΓ J A)).inv

open Stacks.Cohomology.SiteCohomologyPresheaf

/-- The exact comparison used on evaluation at the terminal object, retaining
the actual projection from the limit of sections. -/
@[expose] def terminalProjection (ht : IsTerminal t) :
    RΓ J A ≅ totalRightDerived (sheafToPresheaf J (ModuleCat.{1} A)) ⋙
      ((evaluation Cᵒᵖ (ModuleCat.{1} A)).obj (op t)).mapDerivedCategory := by
  letI : HasLimitsOfShape Cᵒᵖ (ModuleCat.{1} A) :=
    hasLimitsOfShape_of_essentiallySmall.{1} _ _
  let : (lim : (Cᵒᵖ ⥤ ModuleCat.{1} A) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  rw [RΓ_def]
  let F := sheafToPresheaf J (ModuleCat.{1} A)
  let V := (evaluation Cᵒᵖ (ModuleCat.{1} A)).obj (op t)
  let d : totalRightDerived (F ⋙ V) ≅ totalRightDerived F ⋙ V.mapDerivedCategory := by
    have := isRightDerivedFunctor_totalRightDerived_comp (homotopyMap F) V.mapDerivedCategory
    refine Functor.rightDerivedNatIso _ _
      ((homotopyMap (F ⋙ V)).totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso (Sheaf J (ModuleCat.{1} A)) (.up ℤ)))
      (totalRightDerivedCompUnit (homotopyMap F) V.mapDerivedCategory)
      (HomotopyCategory.quasiIso (Sheaf J (ModuleCat.{1} A)) (.up ℤ)) ?_
    exact Functor.isoWhiskerRight (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ V))
      (.up ℤ)).symm DerivedCategory.Qh ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ V.mapDerivedCategoryFactorsh.symm ≪≫
      (Functor.associator _ _ _).symm
  refine totalRightDerivedIsoOfIso (F ⋙ lim) (G := F ⋙ V) ?_ ≪≫ d
  refine NatIso.ofComponents (fun M => ?_) ?_
  · have : IsIso (limit.π M.obj (op t)) :=
      (limit.isLimit M.obj).isIso_π_app_of_isInitial _ (IsTerminal.op C ht)
    exact asIso (limit.π M.obj (op t))
  · intro M N f
    exact limMap_π f.hom _

/-- Keep the projection marking in the décalage comparison on sections. -/
theorem etaSections_terminal (ht : IsTerminal t) :
    let R := totalRightDerived (sheafToPresheaf J (ModuleCat.{1} A))
    let V := ((evaluation Cᵒᵖ (ModuleCat.{1} A)).obj (op t)).mapDerivedCategory
    let P := presheafEta C A x
    let a := terminalProjection J A ht
    let u := (derivedSheafificationAdj J A).unit
    let e := PullbackClosure.LηIso A x J
    etaSections J A x ht = (Functor.isoWhiskerRight a (moduleLEta x)).hom ≫
    (Functor.isoWhiskerLeft R (presheafEtaEvaluation x (op t))).inv ≫
    Functor.whiskerLeft (R ⋙ P) (Functor.whiskerRight u V) ≫
    (Functor.isoWhiskerLeft (sheafifiedEta J A x) a).inv ≫
    (Functor.isoWhiskerRight e (RΓ J A)).inv := by
  rfl

end Sheafification

section ChangeRing

variable (R : Type) [CommRing R]

/-- Décalage on large modules over a small ring. The existing
`moduleLEta` uses the same universe for the ring and the modules, so we
conjugate by the canonical equivalence of the two module categories. -/
@[expose] def largeModuleLEta (x : R) :
    DerivedCategory (ModuleCat.{1} R) ⥤ DerivedCategory (ModuleCat.{1} R) :=
  (ModuleCat.restrictScalars.{1} (largeDown R)).mapDerivedCategory ⋙
    moduleLEta (largeUp R x) ⋙ (ModuleCat.restrictScalars.{1} (largeUp R)).mapDerivedCategory

private def cancelChange :
    (ModuleCat.restrictScalars.{1} (largeUp R)).mapDerivedCategory ⋙
      (ModuleCat.restrictScalars.{1} (largeDown R)).mapDerivedCategory ≅ 𝟭 _ :=
  Functor.mapDerivedCategoryCompIso (ModuleCat.restrictScalars.{1} (largeUp R))
    (ModuleCat.restrictScalars.{1} (largeDown R)) ≪≫
    Functor.mapDerivedCategoryIdIso (ModuleCat.{1} (LargeRing R))

/-- Transport back to large coefficients cancels the scalar restriction. -/
def largeModuleLEtaIso (x : LargeRing R) :
    (ModuleCat.restrictScalars.{1} (largeUp R)).mapDerivedCategory ⋙
      largeModuleLEta R (largeDown R x) ≅
      moduleLEta x ⋙ (ModuleCat.restrictScalars.{1} (largeUp R)).mapDerivedCategory :=
  Functor.isoWhiskerRight (cancelChange R)
    (moduleLEta x ⋙ (ModuleCat.restrictScalars.{1} (largeUp R)).mapDerivedCategory)

/-- The two inverse scalar changes as a single natural isomorphism. -/
@[expose] def scalarCancellation :
    (ModuleCat.restrictScalars.{1} (largeUp R)).mapDerivedCategory ⋙
      (ModuleCat.restrictScalars.{1} (largeDown R)).mapDerivedCategory ≅ 𝟭 _ :=
  Functor.mapDerivedCategoryCompIso (ModuleCat.restrictScalars.{1} (largeUp R))
    (ModuleCat.restrictScalars.{1} (largeDown R)) ≪≫
    Functor.mapDerivedCategoryIdIso (ModuleCat.{1} (LargeRing R))

theorem largeModuleLEtaIso_inv_app (x : LargeRing R)
    (X : DerivedCategory (ModuleCat.{1} (LargeRing R))) :
    (largeModuleLEtaIso R x).inv.app X =
      (ModuleCat.restrictScalars.{1} (largeUp R)).mapDerivedCategory.map
        ((moduleLEta x).map ((scalarCancellation R).inv.app X)) := by
  rfl

end ChangeRing

section Formal

private def sectionsIso {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
    (A : Type 1) [CommRing A] :
    RΓ J A ≅ InvertMu.globalSections J A := eqToIso (RΓ_def J A)

private def terminalOpen (T : Type) [TopologicalSpace T] : @IsTerminal (FormalOpens T) _ ⟨⊤⟩ :=
  IsTerminal.ofUniqueHom (fun U => homOfLE (show U.down ≤ ⊤ from le_top))
    (fun _ _ => Subsingleton.elim _ _)

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p)

local notation "A" => LargeRing (Ainf c)
local notation "J" => ProEtale.analyticTopology D.rigid (rigid_analytic D)

/-- Paper: BMS Definition 9.1, p. 69. Pro-étale sections of the derived
p-completed period sheaf before décalage. -/
@[expose] def formalProEtaleSections : DerivedCategory (ModuleCat.{1} (Ainf c)) :=
  (RΓ J A ⋙
    (ModuleCat.restrictScalars.{1} (largeUp (Ainf c))).mapDerivedCategory).obj
      (formalPeriodComplex c D)

variable [AlgebraicGeometry.IsSeparated p]

/-- Derived sections along the formal projection, with the functors used in
the definition of `formalSections`. -/
def formalSectionsIso : RνFormal A D ⋙ RΓ (formalZariski p) A ≅ RΓ J A :=
  Functor.isoWhiskerLeft (RνFormal A D) (sectionsIso (formalZariski p) A) ≪≫
    InvertMu.formalPushSections A D ≪≫ (sectionsIso J A).symm

/-- Paper: BMS Proposition 9.14, pp. 77–78. The final arrow of Theorem
9.4(iii), from décalage of pro-étale sections to formal sections of AΩ.
No smallness or acyclicity hypothesis enters the map. -/
def proEtaleToFormalSections :
    (largeModuleLEta (Ainf c) (periodMu c).down).obj (formalProEtaleSections c D) ⟶
      formalSections c D :=
  (largeModuleLEtaIso (Ainf c) (periodMu c)).hom.app
      ((RΓ J A).obj (formalPeriodComplex c D)) ≫
    (ModuleCat.restrictScalars.{1} (largeUp (Ainf c))).mapDerivedCategory.map
      ((moduleLEta (periodMu c)).map ((formalSectionsIso c D).inv.app (formalPeriodComplex c D)) ≫
      (etaSections (formalZariski p) A (periodMu c) (terminalOpen (formalSpace p))).app
        ((RνFormal A D).obj (formalPeriodComplex c D)))

end Formal

section Kan

variable {C B : Type 1} [Category.{0} C] [Category.{0} B] (A : Type 1) [CommRing A]
  (i : B ⥤ C) [i.Full] [i.Faithful]

local notation "M" => (ModuleCat A : Type 2)

private theorem lanExact (hi : ∀ (b : B) (x : C), (i.obj b ⟶ x) → ∃ a, i.obj a = x) :
    PreservesFiniteLimits (i.lan (H := M)) := by
  apply preservesFiniteLimits_of_evaluation
  intro x
  by_cases hx : ∃ a, i.obj a = x
  · obtain ⟨a, rfl⟩ := hx
    let e : (evaluation B M).obj a ≅ i.lan ⋙ (evaluation C M).obj (i.obj a) :=
      NatIso.ofComponents (fun F => asIso ((i.lanUnit.app F).app a))
        (fun {F G} f => NatTrans.congr_app (i.lanUnit.naturality f) a)
    exact preservesFiniteLimits_of_natIso e
  · let F := i.lan ⋙ (evaluation C M).obj x
    have h : IsZero F := by
      apply (Functor.isZero_iff F).mpr
      intro P
      have hP := i.isPointwiseLeftKanExtensionLeftKanExtensionUnit P x
      rw [IsZero.iff_id_eq_zero]
      apply IsColimit.hom_ext hP
      intro u
      exact False.elim (hx (hi u.left x u.hom))
    exact ⟨fun J _ _ => F.preservesLimitsOfShape_of_isZero h J⟩

end Kan

section Sieve

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) (A : Type 1) [CommRing A]
  {t : C} (S : Sieve t)

local notation "M" => (ModuleCat A : Type 2)
local notation "B" => Presieve.category (Sieve.arrows S)
local notation "U" => Presieve.diagram (Sieve.arrows S)
local notation "P" => sheafToPresheaf J M

local instance diagramLimits (D : Type 1) [Category.{0} D] :
    HasLimitsOfShape D M := hasLimitsOfShape_of_essentiallySmall.{1} _ _

local instance diagramGrothendieck (D : Type 1) [Category.{0} D] :
    IsGrothendieckAbelian.{1} (D ⥤ M) := by
  let e := equivSmallModel.{1} Dᵒᵖ
  have : IsGrothendieckAbelian.{1} ((SmallModel.{1} Dᵒᵖ)ᵒᵖ ⥤ M) :=
    IsGrothendieckAbelian.of_equivalence (sheafBotEquivalence (C := SmallModel.{1} Dᵒᵖ) M)
  exact IsGrothendieckAbelian.of_equivalence (e.rightOp.congrLeft (E := M)).symm

local instance sheafGrothendieck : IsGrothendieckAbelian.{1} (Sheaf J M) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J M

local instance limitAdditive (D : Type 1) [Category.{0} D] :
    (lim : (D ⥤ M) ⥤ M).Additive := Functor.additive_of_preserves_binary_products _

private theorem sieveExact (ht : IsTerminal t) :
    PreservesFiniteLimits ((U).op.lan (H := M)) := by
  have : (U).Full := ⟨fun {a b} f =>
    ⟨ObjectProperty.homMk (Over.homMk f (ht.hom_ext _ _)), rfl⟩⟩
  apply lanExact
  intro b x f
  exact ⟨op (S.arrows.categoryMk (f.unop ≫ b.unop.obj.hom)
    (S.downward_closed b.unop.property f.unop)), rfl⟩

local notation "V" => Functor.obj (Functor.whiskeringLeft Bᵒᵖ Cᵒᵖ M) (Functor.op U)

private theorem preservesInjectives (ht : IsTerminal t) (I : CochainComplex (Sheaf J M) ℤ)
    (hI : I.IsKInjective) :
    CochainComplex.IsKInjective (((P ⋙ V).mapHomologicalComplex (.up ℤ)).obj I) := by
  have := sieveExact A S ht
  let adj := ((U).op.lanAdjunction M).comp (sheafificationAdjunction J M)
  have := adj.isLeftAdjoint
  have := adj.left_adjoint_additive
  exact CochainComplex.isKInjective_mapHomologicalComplex_of_exact _ _ adj I

private def sectionsLimit (hs : S ∈ J t) :
    (P ⋙ V) ⋙ lim ≅ P ⋙ (evaluation Cᵒᵖ M).obj (op t) := by
  let e (F : Sheaf J M) : F.obj.obj (op t) ≅ limit ((U).op ⋙ F.obj) :=
    ((Presheaf.isSheaf_iff_isLimit J F.obj).mp F.property S hs).some.conePointUniqueUpToIso
      (limit.isLimit _)
  refine (NatIso.ofComponents e ?_).symm
  intro F G f
  apply limit.hom_ext
  intro b
  have h (P' : Sheaf J M) :
      (e P').hom ≫ limit.π ((U).op ⋙ P'.obj) b = P'.obj.map b.unop.obj.hom.op :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ _
  change (f.hom.app (op t) ≫ (e G).hom) ≫ limit.π ((U).op ⋙ G.obj) b =
    ((e F).hom ≫ limMap (Functor.whiskerLeft (U).op f.hom)) ≫ limit.π ((U).op ⋙ G.obj) b
  rw [Category.assoc, Category.assoc, limMap_π, h, ← Category.assoc, h]
  exact (f.hom.naturality b.unop.obj.hom.op).symm

/-- Derived limit of a coherent diagram of complexes of modules. -/
def diagramLimit (D : Type 1) [Category.{0} D] :
    DerivedCategory (D ⥤ M) ⥤ DerivedCategory M :=
  totalRightDerived (lim : (D ⥤ M) ⥤ M)

/-- The coherent diagram of derived sections on all opens in a sieve. -/
def sieveSections :
    DerivedCategory (Sheaf J M) ⥤ DerivedCategory (Bᵒᵖ ⥤ M) :=
  totalRightDerived (P ⋙ V)

/-- Evaluation at a member of the sieve recovers the actual derived
sections there, including the restriction maps from the ambient site. -/
def sieveSectionsEvaluation (i : Bᵒᵖ) :
    sieveSections J A S ⋙ ((evaluation Bᵒᵖ M).obj i).mapDerivedCategory ≅
      totalRightDerived (P ⋙ (evaluation Cᵒᵖ M).obj ((U).op.obj i)) :=
  (derivedPostExact (P ⋙ V) ((evaluation Bᵒᵖ M).obj i)).symm

/-- The derived limit over a covering sieve of the terminal object computes
global sections, naturally in the sheaf complex. -/
def sieveDescent (ht : IsTerminal t) (hs : S ∈ J t) :
    RΓ J A ≅ sieveSections J A S ⋙ diagramLimit A Bᵒᵖ := by
  let H := P ⋙ (evaluation Cᵒᵖ M).obj (op t)
  let e := sectionsLimit J A S hs
  have h := derivedComposite_isIso (P ⋙ V) lim H e (preservesInjectives J A S ht)
  exact topSections J A ht ≪≫ (derivedPostExact P ((evaluation Cᵒᵖ M).obj (op t))).symm ≪≫
    @asIso _ _ _ _ _ h

end Sieve

section Charts

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p)

local notation "T" => formalSpace p
local notation "A" => LargeRing (Ainf c)
local notation "J" => formalZariski p

/-- The sieve of all formal opens contained in one of the model charts. -/
@[expose] def modelSieve : Sieve (show FormalOpens T from ⟨⊤⟩) where
  arrows := fun {V} _ => ∃ i : D.I, ∀ y ∈ V.down, y.val ∈ Set.range (D.U i).j
  downward_closed := by
    rintro V W f ⟨i, h⟩ g
    exact ⟨i, fun y hy => h _ (leOfHom ((formalEquiv T).inverse.map g) hy)⟩

theorem modelSieve_mem : modelSieve c D ∈ J ⟨⊤⟩ := by
  intro y _
  obtain ⟨i, hi⟩ := D.cover y.val
  let U := D.U i
  have ho : IsOpen (Set.range U.j) := U.j.isOpenEmbedding.isOpen_range
  let V : TopologicalSpace.Opens T := ⟨Subtype.val ⁻¹' Set.range U.j,
    ho.preimage continuous_subtypeVal⟩
  exact ⟨⟨V⟩, homOfLE le_top, ⟨i, fun _ h => h⟩, hi⟩

variable [AlgebraicGeometry.IsSeparated p]
local notation "I" => (Presieve.category (Sieve.arrows (modelSieve c D)))ᵒᵖ

/-- Derived limit of a diagram over the model cover, returning to the
original coefficient ring. -/
def modelLimit : DerivedCategory (I ⥤ ModuleCat.{1} A) ⥤
    DerivedCategory (ModuleCat.{1} (Ainf c)) :=
  diagramLimit A I ⋙ (ModuleCat.restrictScalars.{1} (largeUp (Ainf c))).mapDerivedCategory

/-- Descent for the covering sieve after returning to the original
coefficient ring, natural in the entire sheaf complex. -/
def modelDescent :
    RΓ J A ⋙ (ModuleCat.restrictScalars.{1} (largeUp (Ainf c))).mapDerivedCategory ≅
      sieveSections J A (modelSieve c D) ⋙ modelLimit c D :=
  Functor.isoWhiskerRight (sieveDescent J A (modelSieve c D) (terminalOpen T)
    (modelSieve_mem c D)) _ ≪≫ Functor.associator _ _ _

/-- The coherent diagram used to recover formal AΩ from the given charts. -/
@[expose] def formalDiagram : DerivedCategory (I ⥤ ModuleCat.{1} A) :=
  (sieveSections J A (modelSieve c D)).obj (AΩ_formal c D)

/-- Paper: Complete I.3.5.3.1, p. 102. Zariski descent for the target over
the actual affine opens of the model, with all their restrictions. -/
def formalSectionsDescent :
    formalSections c D ≅ (modelLimit c D).obj (formalDiagram c D) :=
  (modelDescent c D).app (AΩ_formal c D)

open PullbackClosure

/-- For any map of models, restriction followed by descent is computed
by first taking the inverse image, then applying the map of coefficients
on the covering sieve of the source. -/
theorem formalSectionsDescent_pullback {Z : Scheme.{0}}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[c.C])} (E : ModelCover q)
    [AlgebraicGeometry.IsSeparated q] (f : Y ⟶ Z) (hf : f ≫ q = p) :
    formalSections_pullback c D E f hf ≫ (formalSectionsDescent c D).hom =
      formalSectionsToInverseImage c E f hf ≫
        (modelDescent c D).hom.app ((formalPull A f hf).obj (AΩ_formal c E)) ≫
        (modelLimit c D).map ((sieveSections J A (modelSieve c D)).map
          (AΩ_formal_pullback c D E f hf)) := by
  unfold formalSections_pullback
  erw [Category.assoc]
  exact congrArg (formalSectionsToInverseImage c E f hf ≫ ·)
    ((modelDescent c D).hom.naturality (AΩ_formal_pullback c D E f hf))

/-- Glue a coherent map of diagrams by the unbounded right derived limit. -/
@[expose] def glueFormalSections {K : DerivedCategory (I ⥤ ModuleCat.{1} A)}
    (f : K ⟶ formalDiagram c D) : (modelLimit c D).obj K ⟶ formalSections c D :=
  (modelLimit c D).map f ≫ (formalSectionsDescent c D).inv

/-- A coherent comparison can be checked after evaluation on each open of
the covering sieve. This criterion does not assume a global quasi-isomorphism. -/
theorem glueFormalSections_isIso {K : DerivedCategory (I ⥤ ModuleCat.{1} A)}
    (f : K ⟶ formalDiagram c D)
    (h : ∀ i : I, IsIso (((evaluation I (ModuleCat.{1} A)).obj i).mapDerivedCategory.map f)) :
    IsIso (glueFormalSections c D f) := by
  have hf : IsIso f := by
    apply (DerivedCategory.isIso_iff _ _).mpr
    intro n
    apply (NatTrans.isIso_iff_isIso_app _).mpr
    intro i
    exact (((evaluation I (ModuleCat.{1} A)).obj i).isIso_mapDerivedCategory_map_iff f).mp
      (h i) n
  unfold glueFormalSections
  infer_instance

end Charts

section Unfold

open DerivedCategory

/-- The formula defining `presheafEtaEvaluation`. -/
theorem presheafEtaEvaluation_eq {A : Type 1} [CommRing A] (x : A)
    {C : Type 1} [Category.{0} C] (t : Cᵒᵖ) :
    presheafEtaEvaluation x t =
      let S := AsSmall.{1} Cᵒᵖ
      let i := (Functor.whiskeringLeft S Cᵒᵖ (ModuleCat.{1} A)).obj AsSmall.down
      let r := (Functor.whiskeringLeft Cᵒᵖ S (ModuleCat.{1} A)).obj AsSmall.up
      let V := (evaluation Cᵒᵖ (ModuleCat.{1} A)).obj t
      let W := (evaluation S (ModuleCat.{1} A)).obj (AsSmall.up.obj t)
      let j : etaDiagram S x ⋙ W.mapHomologicalComplex (.up ℤ) ≅
          W.mapHomologicalComplex (.up ℤ) ⋙ leta x := Iso.refl _
      Functor.isoWhiskerLeft (i.mapDerivedCategory ⋙ derivedEtaDiagram S x)
          (Functor.mapDerivedCategoryCompIso r V) ≪≫
        Functor.isoWhiskerLeft i.mapDerivedCategory
          (Localization.liftNatIso Q
            (HomologicalComplex.quasiIso (S ⥤ ModuleCat.{1} A) (.up ℤ))
            (Q ⋙ derivedEtaDiagram S x ⋙ W.mapDerivedCategory)
            (Q ⋙ W.mapDerivedCategory ⋙ moduleLEta x)
            (derivedEtaDiagram S x ⋙ W.mapDerivedCategory)
            (W.mapDerivedCategory ⋙ moduleLEta x)
            ((Functor.associator _ _ _).symm ≪≫
              Functor.isoWhiskerRight (Localization.fac _ (etaDiagram_inverts S x) Q)
                W.mapDerivedCategory ≪≫
              Functor.associator _ _ _ ≪≫
              Functor.isoWhiskerLeft _ W.mapDerivedCategoryFactors ≪≫
              (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight j Q ≪≫
              Functor.associator _ _ _ ≪≫
              Functor.isoWhiskerLeft _ (moduleLEtaResolve x) ≪≫
              (Functor.associator _ _ _).symm ≪≫
              Functor.isoWhiskerRight W.mapDerivedCategoryFactors.symm _ ≪≫
              Functor.associator _ _ _)) ≪≫
        Functor.isoWhiskerRight (Functor.mapDerivedCategoryCompIso i W) (moduleLEta x) := by
  rfl

/-- The formula defining `etaSections`, for the computation of derived sections on a
terminal object chosen in its body. -/
theorem etaSections_eq {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)
    (A : Type 1) [CommRing A] (x : A) {t : C} (ht : IsTerminal t) :
    have : IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} A)) :=
      Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J _
    ∃ a : RΓ J A ≅ totalRightDerived (sheafToPresheaf J (ModuleCat.{1} A)) ⋙
        ((evaluation Cᵒᵖ (ModuleCat.{1} A)).obj (op t)).mapDerivedCategory,
      etaSections J A x ht =
        (Functor.isoWhiskerRight a (moduleLEta x)).hom ≫
          (Functor.isoWhiskerLeft (totalRightDerived (sheafToPresheaf J (ModuleCat.{1} A)))
            (presheafEtaEvaluation x (op t))).inv ≫
          Functor.whiskerLeft (totalRightDerived (sheafToPresheaf J (ModuleCat.{1} A)) ⋙
              presheafEta C A x)
            (Functor.whiskerRight (derivedSheafificationAdj J A).unit
              ((evaluation Cᵒᵖ (ModuleCat.{1} A)).obj (op t)).mapDerivedCategory) ≫
          (Functor.isoWhiskerLeft (sheafifiedEta J A x) a).inv ≫
          (Functor.isoWhiskerRight (PullbackClosure.LηIso A x J) (RΓ J A)).inv :=
  ⟨topSections J A ht, by rfl⟩

/-- The formula defining `proEtaleToFormalSections`. -/
theorem proEtaleToFormalSections_eq {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l)
    [PeriodPair c] {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p)
    [AlgebraicGeometry.IsSeparated p]
    (ht : @IsTerminal (FormalOpens (formalSpace p)) _ ⟨⊤⟩) :
    let R := LargeRing (Ainf c)
    let J := ProEtale.analyticTopology D.rigid (rigid_analytic D)
    let up := (ModuleCat.restrictScalars.{1} (largeUp (Ainf c))).mapDerivedCategory
    proEtaleToFormalSections c D =
      (Functor.isoWhiskerRight
          (Functor.mapDerivedCategoryCompIso (ModuleCat.restrictScalars.{1} (largeUp (Ainf c)))
              (ModuleCat.restrictScalars.{1} (largeDown (Ainf c))) ≪≫
            Functor.mapDerivedCategoryIdIso (ModuleCat.{1} (LargeRing (Ainf c))))
          (moduleLEta (periodMu c) ⋙ up)).hom.app ((RΓ J R).obj (formalPeriodComplex c D)) ≫
        up.map ((moduleLEta (periodMu c)).map
            ((Functor.isoWhiskerLeft (RνFormal R D) (eqToIso (RΓ_def (formalZariski p) R)) ≪≫
              InvertMu.formalPushSections R D ≪≫ (eqToIso (RΓ_def J R)).symm).inv.app
                (formalPeriodComplex c D)) ≫
          (etaSections (formalZariski p) R (periodMu c) ht).app
            ((RνFormal R D).obj (formalPeriodComplex c D))) := by
  rw [Subsingleton.elim ht (terminalOpen (formalSpace p))]
  rfl

end Unfold

end Masullo.Foundations.PrismaticSite.AOmega.GlobalComparison
