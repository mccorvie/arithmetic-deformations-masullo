module

public import StacksFrontier.Algebra.Homology.DerivedCategory.ExactPlusHomologyComposition
public import StacksFrontier.CategoryTheory.Sites.Cohomology.UnboundedDerivedFunctor.BoundedBelowRestriction
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Endpoints
import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Limits_Imports

/-!
# Sections, restriction of scalars and derived inverse limits
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly

open CategoryTheory CategoryTheory.Limits Opposite ProEtale ConstantsArrow
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

open DerivedCategory.Plus Stacks.DerivedFunctor
attribute [local instance] enoughSheaves enoughTowers enoughModuleTowers

section

variable
  {C : Type 2} {D : Type 2}
  [Category.{1} C] [Category.{1} D]
  [Abelian C] [Abelian D]

private def derivedAdj {L : C ⥤ D} {R : D ⥤ C} [L.Additive] [R.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L] [EnoughInjectives D] (a : L ⊣ R) :
    L.mapDerivedCategoryPlus ⊣ R.rightDerivedFunctorPlus := by
  let V := HomotopyCategory.Plus.quasiIso C
  let W := HomotopyCategory.Plus.quasiIso D
  let α := L.mapDerivedCategoryPlusFactorsh
  let β := R.rightDerivedFunctorPlusUnith
  have : L.mapDerivedCategoryPlus.IsLeftDerivedFunctor α.hom V :=
    Functor.isLeftDerivedFunctor_of_inverts _ _ α
  have : (L.mapDerivedCategoryPlus ⋙ R.rightDerivedFunctorPlus).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α.hom R.rightDerivedFunctorPlus) V :=
    Functor.isLeftDerivedFunctor_of_inverts _ _
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight α R.rightDerivedFunctorPlus)
  have : (R.rightDerivedFunctorPlus ⋙ L.mapDerivedCategoryPlus).IsRightDerivedFunctor
      (Functor.whiskerRight β L.mapDerivedCategoryPlus ≫ (Functor.associator _ _ _).hom) W := by
    apply (HomotopyCategory.Plus.localizerMorphism_derives
      ((R.mapHomotopyCategoryPlus ⋙ Qh) ⋙ L.mapDerivedCategoryPlus)).isRightDerivedFunctor_of_isIso
    intro K
    dsimp [β]
    infer_instance
  exact a.mapHomotopyCategoryPlus.derived V W α.hom β

private def derivedIso {L R : C ⥤ D} [L.Additive] [R.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [PreservesFiniteLimits R] [PreservesFiniteColimits R] (e : L ≅ R) :
    L.mapDerivedCategoryPlus ≅ R.mapDerivedCategoryPlus :=
  (DerivedCategory.TStructure.t.plus.fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft ι (InvertMu.derivedIso L R e))

end

section

variable
  {C : Type 2} {D : Type 2}
  [Category.{1} C] [Category.{1} D]
  [Abelian C] [Abelian D]
  [HasLimitsOfShape ℕᵒᵖ C] [HasLimitsOfShape ℕᵒᵖ D]
  [EnoughInjectives (ℕᵒᵖ ⥤ C)] [EnoughInjectives (ℕᵒᵖ ⥤ D)]

local instance limAdd : (lim : (ℕᵒᵖ ⥤ C) ⥤ C).Additive :=
  Functor.additive_of_preserves_binary_products _

local instance diagonalAdd : (Functor.const ℕᵒᵖ : C ⥤ _).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The right derived inverse limit is right adjoint to the derived constant diagram. -/
def limitAdj (C : Type 2) [Category.{1} C] [Abelian C] [HasLimitsOfShape ℕᵒᵖ C]
    [EnoughInjectives (ℕᵒᵖ ⥤ C)] :
    (Functor.const ℕᵒᵖ : C ⥤ _).mapDerivedCategoryPlus ⊣ lim.rightDerivedFunctorPlus :=
  derivedAdj constLimAdj

variable (F : C ⥤ D)

theorem levelLex [PreservesFiniteLimits F] : PreservesFiniteLimits (levelwise F) :=
  ⟨fun I _ _ => preservesLimitsOfShape_of_evaluation _ I fun i =>
    inferInstanceAs (PreservesLimitsOfShape I ((evaluation ℕᵒᵖ C).obj i ⋙ F))⟩

theorem levelRex [PreservesFiniteColimits F] : PreservesFiniteColimits (levelwise F) :=
  ⟨fun I _ _ => preservesColimitsOfShape_of_evaluation _ I fun i =>
    inferInstanceAs (PreservesColimitsOfShape I ((evaluation ℕᵒᵖ C).obj i ⋙ F))⟩

/-- Both composites are right adjoint to taking the constant sheaf and
the constant diagram. The diagonal commutes with termwise application. -/
def commuteLimit [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (G : D ⥤ C) [G.Additive] [EnoughInjectives D] (a : F ⊣ G) :
    (levelwise G).rightDerivedFunctorPlus ⋙ lim.rightDerivedFunctorPlus ≅
      lim.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus := by
  have := levelLex F
  have := levelRex F
  let t : levelwise F ⊣ levelwise G := a.whiskerRight ℕᵒᵖ
  let h := (limitAdj C).comp (derivedAdj t)
  let k := (derivedAdj a).comp (limitAdj D)
  let Δ := (Functor.const ℕᵒᵖ : C ⥤ _)
  let Δ' := (Functor.const ℕᵒᵖ : D ⥤ _)
  let e : Δ ⋙ levelwise F ≅ F ⋙ Δ' :=
    NatIso.ofComponents (fun X => NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro i j f
      change F.map (𝟙 X) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
      rw [F.map_id])) (by
        intro X Y f
        apply NatTrans.ext
        funext i
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
  let E := mapDerivedCategoryPlusCompIso Δ (levelwise F) ≪≫
    derivedIso e ≪≫
    (mapDerivedCategoryPlusCompIso F Δ').symm
  exact (h.ofNatIsoLeft E).rightAdjointUniq k

/-- The comparison is the unique isomorphism of right adjoints obtained from
the degreewise identity between the two constant diagrams. -/
theorem commuteLimit_eq [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (G : D ⥤ C) [G.Additive] [EnoughInjectives D] (a : F ⊣ G) :
    commuteLimit F G a = (by
      let derive {C D : Type 2} [Category.{1} C] [Category.{1} D] [Abelian C] [Abelian D]
          {L : C ⥤ D} {R : D ⥤ C} [L.Additive] [R.Additive]
          [PreservesFiniteLimits L] [PreservesFiniteColimits L] [EnoughInjectives D] (a : L ⊣ R) :
          L.mapDerivedCategoryPlus ⊣ R.rightDerivedFunctorPlus := by
        let V := HomotopyCategory.Plus.quasiIso C
        let W := HomotopyCategory.Plus.quasiIso D
        let α := L.mapDerivedCategoryPlusFactorsh
        let β := R.rightDerivedFunctorPlusUnith
        have : L.mapDerivedCategoryPlus.IsLeftDerivedFunctor α.hom V :=
          Functor.isLeftDerivedFunctor_of_inverts _ _ α
        have : (L.mapDerivedCategoryPlus ⋙ R.rightDerivedFunctorPlus).IsLeftDerivedFunctor
            ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight α.hom R.rightDerivedFunctorPlus) V :=
          Functor.isLeftDerivedFunctor_of_inverts _ _
            ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight α R.rightDerivedFunctorPlus)
        have : (R.rightDerivedFunctorPlus ⋙ L.mapDerivedCategoryPlus).IsRightDerivedFunctor
            (Functor.whiskerRight β L.mapDerivedCategoryPlus ≫ (Functor.associator _ _ _).hom) W := by
          apply (HomotopyCategory.Plus.localizerMorphism_derives
            ((R.mapHomotopyCategoryPlus ⋙ Qh) ⋙ L.mapDerivedCategoryPlus)).isRightDerivedFunctor_of_isIso
          intro K
          dsimp [β]
          infer_instance
        exact a.mapHomotopyCategoryPlus.derived V W α.hom β
      let liftIso {C D : Type 2} [Category.{1} C] [Category.{1} D] [Abelian C] [Abelian D]
          {L R : C ⥤ D} [L.Additive] [R.Additive]
          [PreservesFiniteLimits L] [PreservesFiniteColimits L]
          [PreservesFiniteLimits R] [PreservesFiniteColimits R] (e : L ≅ R) :
          L.mapDerivedCategoryPlus ≅ R.mapDerivedCategoryPlus :=
        (DerivedCategory.TStructure.t.plus.fullyFaithfulι.whiskeringRight _).preimageIso
          (Functor.isoWhiskerLeft ι (InvertMu.derivedIso L R e))
      have := levelLex F
      have := levelRex F
      let t : levelwise F ⊣ levelwise G := a.whiskerRight ℕᵒᵖ
      let h := (derive (constLimAdj (J := ℕᵒᵖ) (C := C))).comp (derive t)
      let k := (derive a).comp (derive (constLimAdj (J := ℕᵒᵖ) (C := D)))
      let Δ := (Functor.const ℕᵒᵖ : C ⥤ _)
      let Δ' := (Functor.const ℕᵒᵖ : D ⥤ _)
      let e : Δ ⋙ levelwise F ≅ F ⋙ Δ' :=
        NatIso.ofComponents (fun X => NatIso.ofComponents (fun _ => Iso.refl _) (by
          intro i j f
          change F.map (𝟙 X) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
          rw [F.map_id])) (by
            intro X Y f
            apply NatTrans.ext
            funext i
            exact (Category.comp_id _).trans (Category.id_comp _).symm)
      let E := mapDerivedCategoryPlusCompIso Δ (levelwise F) ≪≫
        liftIso e ≪≫
        (mapDerivedCategoryPlusCompIso F Δ').symm
      exact (h.ofNatIsoLeft E).rightAdjointUniq k) := by
  rfl

private def commuteUnbounded [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (G : D ⥤ C) [G.Additive] [EnoughInjectives D] (a : F ⊣ G)
    (H : DerivedCategory D ⥤ DerivedCategory C)
    (e : G.rightDerivedFunctorPlus ⋙ ι ≅ ι ⋙ H) :
    derivedSections (levelwise G) ⋙ lim.rightDerivedFunctorPlus ⋙ ι ≅
      inDegreeZero _ ⋙ Q ⋙ lim.rightDerivedFunctorPlus ⋙ ι ⋙ H :=
  Functor.isoWhiskerLeft (inDegreeZero _ ⋙ Q)
    (Functor.isoWhiskerRight (commuteLimit F G a) ι ≪≫
      Functor.isoWhiskerLeft lim.rightDerivedFunctorPlus e)

end

section

variable {B : Type 1} [Category.{0} B] (J : GrothendieckTopology B)
    (A : Type 1) [CommRing A] {X : B}

local instance groth : IsGrothendieckAbelian.{1} (Sheaf J (ModuleCat.{1} A)) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J _

private def sectionsAt (t : IsTerminal X) :
    RΓ J A ≅ totalRightDerived ((sheafSections J (ModuleCat.{1} A)).obj (op X)) := by
  letI : HasLimitsOfShape Bᵒᵖ (ModuleCat.{1} A) :=
    hasLimitsOfShape_of_essentiallySmall.{1} _ _
  let : (lim : (Bᵒᵖ ⥤ ModuleCat.{1} A) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  rw [RΓ_def]
  apply totalRightDerivedIsoOfIso (sheafToPresheaf J _ ⋙ lim)
  refine NatIso.ofComponents (fun M => ?_) ?_
  · have : IsIso (limit.π M.obj (op X)) :=
      (limit.isLimit M.obj).isIso_π_app_of_isInitial _ (IsTerminal.op B t)
    exact asIso (limit.π M.obj (op X))
  · intro M N f
    exact limMap_π f.hom _

/-- Compute the sections of the derived limit, in the unbounded category,
by taking the derived limit of the derived sections of the tower. -/
def sectionsLimit (t : IsTerminal X) :
    (derivedSections (levelwise ((sheafSections J (ModuleCat.{1} A)).obj (op X)))) ⋙
      RlimModules A ⋙ ι ≅
    inDegreeZero _ ⋙ RlimSheaves J A ⋙ RΓ J A := by
  let G := (sheafSections J (ModuleCat.{1} A)).obj (op X)
  let F := constantSheaf J (ModuleCat.{1} A)
  have : PreservesFiniteLimits F := by unfold F constantSheaf; infer_instance
  have : F.Additive := Functor.additive_of_preserves_binary_products _
  have : F.IsLeftAdjoint := (constantSheafAdj J _ t).isLeftAdjoint
  let a : F ⊣ G := constantSheafAdj J _ t
  let : (lim : (ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{1} A)) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact commuteUnbounded F G a (RΓ J A)
    (rightDerivedFunctorPlusCompιIso G ≪≫ Functor.isoWhiskerLeft ι (sectionsAt J A t).symm)

private theorem transportSections {C : Type*} [Category* C] {M N P : C} (h : M = N)
    (a : N ≅ P) : (by rw [h]; exact a : M ≅ P) = eqToIso h ≪≫ a := by
  cases h
  apply Iso.ext
  exact (Category.id_comp _).symm

/-- The sections comparison at a tower, with evaluation written using the
terminal projection of the global sections limit. -/
theorem sectionsLimit_hom_app (t : IsTerminal X) (W : ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{1} A)) :
    let : HasLimitsOfShape Bᵒᵖ (ModuleCat.{1} A) :=
      hasLimitsOfShape_of_essentiallySmall.{1} _ _
    let : (lim : (Bᵒᵖ ⥤ ModuleCat.{1} A) ⥤ _).Additive :=
      Functor.additive_of_preserves_binary_products _
    have : (lim : (ℕᵒᵖ ⥤ Sheaf J (ModuleCat.{1} A)) ⥤ _).Additive :=
      Functor.additive_of_preserves_binary_products _
    have : (lim : (ℕᵒᵖ ⥤ ModuleCat.{1} A) ⥤ _).Additive :=
      Functor.additive_of_preserves_binary_products _
    let G := (sheafSections J (ModuleCat.{1} A)).obj (op X)
    let F := constantSheaf J (ModuleCat.{1} A)
    have : PreservesFiniteLimits F := by unfold F constantSheaf; infer_instance
    have : F.Additive := Functor.additive_of_preserves_binary_products _
    have : F.IsLeftAdjoint := (constantSheafAdj J _ t).isLeftAdjoint
    let a : F ⊣ G := constantSheafAdj J _ t
    let e : sheafToPresheaf J (ModuleCat.{1} A) ⋙ lim ≅ G :=
      NatIso.ofComponents (fun M =>
        have : IsIso (limit.π M.obj (op X)) :=
          (limit.isLimit M.obj).isIso_π_app_of_isInitial _ (IsTerminal.op B t)
        asIso (limit.π M.obj (op X))) (fun {_ _} f => limMap_π f.hom _)
    let g := eqToIso (RΓ_def J A) ≪≫
      totalRightDerivedIsoOfIso (sheafToPresheaf J (ModuleCat.{1} A) ⋙ lim) e
    let T := Q.obj ((inDegreeZero _).obj W)
    ((sectionsLimit J A t).app W).hom =
      ι.map ((commuteLimit F G a).hom.app T) ≫
        (rightDerivedFunctorPlusCompιIso G).hom.app (lim.rightDerivedFunctorPlus.obj T) ≫
        g.inv.app (ι.obj (lim.rightDerivedFunctorPlus.obj T)) := by
  intro _ _ _ _ G F _ _ _ a e g T
  have h : sectionsAt J A t = g := transportSections (RΓ_def J A)
    (totalRightDerivedIsoOfIso (sheafToPresheaf J (ModuleCat.{1} A) ⋙ lim) e)
  unfold sectionsLimit
  rw [h]
  rfl

end

section

variable {R A : Type 1} [CommRing R] [CommRing A] (f : R →+* A)

attribute [local instance] levelLex levelRex

/-- Restricting coefficients along a flat map commutes with the derived limit.
Here restriction is exact, preserves limits and preserves injective diagrams. -/
def restrictLimit (hf : f.Flat) :
    (levelwise (ModuleCat.restrictScalars.{1} f)).mapDerivedCategoryPlus ⋙ RlimModules R ≅
      RlimModules A ⋙ ((ModuleCat.restrictScalars.{1} f)).mapDerivedCategoryPlus := by
  have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} f).isLeftAdjoint
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  have : (levelwise (ModuleCat.restrictScalars.{1} f)).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      ((ModuleCat.extendRestrictScalarsAdj.{1,1,1} f).whiskerRight ℕᵒᵖ)
  let : (lim : (ℕᵒᵖ ⥤ ModuleCat.{1} A) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  let : (lim : (ℕᵒᵖ ⥤ ModuleCat.{1} R) ⥤ _).Additive :=
    Functor.additive_of_preserves_binary_products _
  have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} f).isRightAdjoint
  let e : (lim : (ℕᵒᵖ ⥤ ModuleCat.{1} A) ⥤ _) ⋙ ModuleCat.restrictScalars f ≅
      levelwise (ModuleCat.restrictScalars f) ⋙ lim :=
    preservesLimitNatIso (J := ℕᵒᵖ) (ModuleCat.restrictScalars.{1} f)
  exact (Functor.rightDerivedFunctorPlusExactSquareIso e (fun X _ =>
    Functor.rightAcyclic_of_injective _ _)).symm

/-- On towers of sheaves, restriction of scalars is right adjoint to the
sheafification of pointwise extension, which preserves monomorphisms. -/
theorem restrictInj {B : Type 1} [Category.{0} B] (J : GrothendieckTopology B) (hf : f.Flat) :
    (levelwise (sheafCompose J (ModuleCat.restrictScalars.{1} f))).PreservesInjectiveObjects := by
  let E := ModuleCat.extendScalars.{1,1,1} f
  have := (ModuleCat.extendRestrictScalarsAdj.{1,1,1} f).isLeftAdjoint
  have : PreservesFiniteLimits E := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  let L := Sheaf.composeAndSheafify J E
  have : L.PreservesMonomorphisms := by
    constructor
    intro X Y g hg
    have (i : Bᵒᵖ) : Mono ((Functor.whiskerRight g.hom E).app i) :=
      E.map_mono (((sheafToPresheaf J (ModuleCat.{1} R) ⋙ (evaluation Bᵒᵖ _).obj i)).map g)
    have : Mono (Functor.whiskerRight g.hom E) := NatTrans.mono_of_mono_app _
    exact (presheafToSheaf J (ModuleCat.{1} A)).map_mono (Functor.whiskerRight g.hom E)
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    ((Sheaf.adjunction J (ModuleCat.extendRestrictScalarsAdj.{1,1,1} f)).whiskerRight ℕᵒᵖ)

end

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
