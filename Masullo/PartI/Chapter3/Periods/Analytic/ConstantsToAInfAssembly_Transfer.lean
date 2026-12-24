module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfArrow_Derived
public import StacksFrontier.Algebra.Homology.DerivedCategory.ExactFunctorBoundedBelow
public import StacksFrontier.Algebra.Homology.DerivedCategory.CochainComplexPlusDerivedUnit
public import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution

/-!
# Change of site on sections via acyclic direct images
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly

open CategoryTheory CategoryTheory.Limits Opposite ConstantsArrow
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

open DerivedCategory.Plus

section

variable
  {C : Type 2} {D : Type 2} {M : Type 2}
  [Category.{1} C] [Category.{1} D] [Category.{1} M]
  [Abelian C] [Abelian D] [Abelian M]
  [EnoughInjectives C] [EnoughInjectives D]
  (P : D ⥤ C) [P.Additive] (G : C ⥤ M) [G.Additive]

/-- An additive direct image that takes injectives to objects acyclic for sections. -/
@[expose] def AcyclicImage : Prop :=
  ∀ I, Injective I → G.rightAcyclic (P.obj I)

theorem acyclicImage_inj [P.PreservesInjectiveObjects] : AcyclicImage P G :=
  fun I _ => G.rightAcyclic_of_injective (P.obj I)

theorem unit_iso (h : AcyclicImage P G) (K : CochainComplex.Plus (InjectiveObject D)) :
    IsIso (G.mapCochainComplexPlusDerivedUnit.app
      (P.mapCochainComplexPlus.obj ((InjectiveObject.ι D).mapCochainComplexPlus.obj K))) := by
  let J := P.mapCochainComplexPlus.obj ((InjectiveObject.ι D).mapCochainComplexPlus.obj K)
  have := Functor.isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic G
    ((HomotopyCategory.Plus.quotient C).obj J) (fun n => h _ (K.obj.X n).property)
  rw [G.mapCochainComplexPlusDerivedUnit_app]
  dsimp only [J] at this
  infer_instance

private def composite :
    (P ⋙ G).mapCochainComplexPlus ⋙ Q ⟶
      Q ⋙ P.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
  Functor.whiskerLeft P.mapCochainComplexPlus G.mapCochainComplexPlusDerivedUnit ≫
    Functor.whiskerRight P.rightDerivedFunctorPlusUnit G.rightDerivedFunctorPlus

private theorem composite_derived (h : AcyclicImage P G) :
    (P.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus).IsRightDerivedFunctor
      (composite P G) (CochainComplex.Plus.quasiIso D) := by
  apply (CochainComplex.Plus.localizerMorphism_derives_mapCochainComplexPlus (P ⋙ G)).isRightDerivedFunctor_of_isIso
  intro K
  have := unit_iso P G h K
  dsimp only [CochainComplex.Plus.localizerMorphism_functor, composite, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  infer_instance

variable (R : DerivedCategory.Plus D ⥤ DerivedCategory.Plus M)
  (e : (P ⋙ G).mapCochainComplexPlus ⋙ Q ⟶ Q ⋙ R)

/-- Descend a comparison on complexes, allowing a change of coefficients
on the target side. -/
def transfer (h : AcyclicImage P G) :
    P.mapCochainComplexPlus ⋙ Q ⋙ G.rightDerivedFunctorPlus ⟶ Q ⋙ R := by
  have := composite_derived P G h
  let t := Functor.rightDerivedDesc _ (composite P G) (CochainComplex.Plus.quasiIso D) R e
  exact Functor.whiskerRight P.rightDerivedFunctorPlusUnit G.rightDerivedFunctorPlus ≫
    Functor.whiskerLeft Q t

@[reassoc]
theorem transfer_fac (h : AcyclicImage P G) (K : CochainComplex.Plus D) :
    G.mapCochainComplexPlusDerivedUnit.app (P.mapCochainComplexPlus.obj K) ≫
      (transfer P G R e h).app K = e.app K := by
  have := composite_derived P G h
  rw [transfer, NatTrans.comp_app, ← Category.assoc]
  exact Functor.rightDerived_fac_app _ (composite P G) (CochainComplex.Plus.quasiIso D) R e K

/-- Test a comparison between two changes of site on complexes of injectives. -/
theorem transfer_ext (h : AcyclicImage P G)
    (a b : P.mapCochainComplexPlus ⋙ Q ⋙ G.rightDerivedFunctorPlus ⟶ Q ⋙ R)
    (w : ∀ K, G.mapCochainComplexPlusDerivedUnit.app (P.mapCochainComplexPlus.obj K) ≫ a.app K =
      G.mapCochainComplexPlusDerivedUnit.app (P.mapCochainComplexPlus.obj K) ≫ b.app K) : a = b := by
  apply NatTrans.ext
  funext K
  obtain ⟨n, hn⟩ := K.property
  obtain ⟨L, _, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective K n
  have : IsIso (Q.map i) := Localization.inverts Q (CochainComplex.Plus.quasiIso D) _ hi
  have := unit_iso P G h L
  have hL := (cancel_epi _).mp (w ((InjectiveObject.ι D).mapCochainComplexPlus.obj L))
  apply (cancel_mono (R.map (Q.map i))).mp
  exact (a.naturality i).symm.trans ((congrArg (_ ≫ ·) hL).trans (b.naturality i))

end

section

variable
  {C : Type 2} {D : Type 2} {M : Type 2} {N : Type 2}
  [Category.{1} C] [Category.{1} D] [Category.{1} M] [Category.{1} N]
  [Abelian C] [Abelian D] [Abelian M] [Abelian N]
  [EnoughInjectives C] [EnoughInjectives D]
  (P : D ⥤ C) [P.Additive] (G : C ⥤ M) [G.Additive]
  (H : D ⥤ N) [H.Additive] (W : N ⥤ M) [W.Additive]
  [PreservesFiniteLimits W] [PreservesFiniteColimits W]

/-- The exact change of coefficients on bounded below complexes. -/
def factors : W.mapCochainComplexPlus ⋙ Q ≅ Q ⋙ W.mapDerivedCategoryPlus :=
  NatIso.ofComponents (fun K => ObjectProperty.isoMk _ (W.mapDerivedCategoryFactors.symm.app K.obj))
    (fun f => ObjectProperty.hom_ext _ (W.mapDerivedCategoryFactors.inv.naturality f.hom))

/-- Direct image on sections, with restriction of coefficients. -/
def scalarTransfer (e : P ⋙ G ⟶ H ⋙ W) (h : AcyclicImage P G) :
    P.mapCochainComplexPlus ⋙ Q ⋙ G.rightDerivedFunctorPlus ⟶
      Q ⋙ H.rightDerivedFunctorPlus ⋙ W.mapDerivedCategoryPlus :=
  transfer P G _ (Functor.whiskerRight e.mapCochainComplexPlus Q ≫
    Functor.whiskerLeft H.mapCochainComplexPlus (factors W).hom ≫
    Functor.whiskerRight H.mapCochainComplexPlusDerivedUnit W.mapDerivedCategoryPlus) h

@[reassoc]
theorem scalarTransfer_fac (e : P ⋙ G ⟶ H ⋙ W) (h : AcyclicImage P G)
    (K : CochainComplex.Plus D) :
    G.mapCochainComplexPlusDerivedUnit.app (P.mapCochainComplexPlus.obj K) ≫
      (scalarTransfer P G H W e h).app K =
    Q.map (e.mapCochainComplexPlus.app K) ≫ (factors W).hom.app (H.mapCochainComplexPlus.obj K) ≫
      W.mapDerivedCategoryPlus.map (H.mapCochainComplexPlusDerivedUnit.app K) := by
  rw [scalarTransfer, transfer_fac]
  rfl

/-- Insert a map of objects into the direct image in degree zero. -/
def singleMap {X : C} {Y : D} (f : X ⟶ P.obj Y) :
    (inDegreeZero C).obj X ⟶ P.mapCochainComplexPlus.obj ((inDegreeZero D).obj Y) :=
  (inDegreeZero C).map f ≫ ObjectProperty.homMk
    ((HomologicalComplex.singleMapHomologicalComplex P (.up ℤ) 0).inv.app Y)

theorem singleMap_zero {X : C} {Y : D} (f : X ⟶ P.obj Y) :
    (singleMap P f).hom.f 0 = f := by
  change (((HomologicalComplex.single C (.up ℤ) 0).map f) ≫
    (HomologicalComplex.singleMapHomologicalComplex P (.up ℤ) 0).inv.app Y).f 0 = _
  rw [HomologicalComplex.comp_f, HomologicalComplex.single_map_f_self,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
  change (𝟙 X ≫ f ≫ 𝟙 _) ≫ 𝟙 _ ≫ P.map (𝟙 Y) = _
  rw [P.map_id, Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id]

/-- Change of coefficients and site on an object in degree zero. -/
@[expose] def scalarArrow (e : P ⋙ G ⟶ H ⋙ W) (h : AcyclicImage P G)
    {X : C} {Y : D} (f : X ⟶ P.obj Y) :
    (derivedSections G).obj X ⟶ W.mapDerivedCategoryPlus.obj ((derivedSections H).obj Y) :=
  G.rightDerivedFunctorPlus.map (Q.map (singleMap P f)) ≫
    (scalarTransfer P G H W e h).app _

end

section

variable
  {C : Type 2} {D : Type 2} {M : Type 2}
  [Category.{1} C] [Category.{1} D] [Category.{1} M]
  [Abelian C] [Abelian D] [Abelian M]
  [EnoughInjectives C] [EnoughInjectives D]
  (P : D ⥤ C) [P.Additive] (G : C ⥤ M) [G.Additive]
  (H : D ⥤ M) [H.Additive]

/-- Direct image on sections, keeping the same coefficients. -/
def siteTransfer (e : P ⋙ G ⟶ H) (h : AcyclicImage P G) :
    P.mapCochainComplexPlus ⋙ Q ⋙ G.rightDerivedFunctorPlus ⟶ Q ⋙ H.rightDerivedFunctorPlus :=
  transfer P G _ (Functor.whiskerRight e.mapCochainComplexPlus Q ≫
    H.mapCochainComplexPlusDerivedUnit) h

@[reassoc]
theorem siteTransfer_fac (e : P ⋙ G ⟶ H) (h : AcyclicImage P G)
    (K : CochainComplex.Plus D) :
    G.mapCochainComplexPlusDerivedUnit.app (P.mapCochainComplexPlus.obj K) ≫
      (siteTransfer P G H e h).app K =
    Q.map (e.mapCochainComplexPlus.app K) ≫ H.mapCochainComplexPlusDerivedUnit.app K := by
  rw [siteTransfer, transfer_fac]
  rfl

/-- Change of site on a coefficient in degree zero. -/
@[expose] def siteArrow (e : P ⋙ G ⟶ H) (h : AcyclicImage P G)
    {X : C} {Y : D} (f : X ⟶ P.obj Y) :
    (derivedSections G).obj X ⟶ (derivedSections H).obj Y :=
  G.rightDerivedFunctorPlus.map (Q.map (singleMap P f)) ≫
    (siteTransfer P G H e h).app _

end

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
