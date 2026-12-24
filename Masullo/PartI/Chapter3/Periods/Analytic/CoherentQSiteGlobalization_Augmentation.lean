module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_Affine

/-!
# Restriction to a finite affine cover

The global q-complex maps to the diagram of all intersections by a strict
cone. The target of the augmentation is the right derived functor of the
limit on bounded below complexes of diagrams.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Limits Opposite DerivedCategory AlgebraicGeometry
open Masullo.ADII Hab.TaylorNatural Masullo.Complete.BettiLattices FiniteAffines
attribute [local instance] HasDerivedCategory.standard

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory

section DerivedLimit

variable {J : Type} [SmallCategory J] (A : Type) [CommRing A]
local notation "M" => (ModuleCat A : Type 2)

/-- Move both the index and the coefficient ring to the universe of
large modules to obtain injective resolutions on the original diagram. -/
theorem qDiagramInjectives : EnoughInjectives (J ⥤ M) := by
  let e := (AsSmall.equiv : J ≌ AsSmall.{1} J).congrLeft (E := M)
  let d : M ≌ ModuleCat.{1} (ULift.{1} A) :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv ULift.ringEquiv
  exact EnoughInjectives.of_equivalence (e.trans d.congrRight).functor

local instance qDiagramLimAdditive : (lim : (J ⥤ M) ⥤ M).Additive :=
  preservesFiniteLimits_le_additiveFunctor _ _ _ inferInstance

attribute [local instance] qDiagramInjectives

/-- Bounded below derived limit of a coherent diagram with large values. -/
@[expose] def qDerivedLimit (J : Type) [SmallCategory J] :
    Plus (J ⥤ M) ⥤ DerivedCategory M :=
  (lim : (J ⥤ M) ⥤ M).rightDerivedFunctorPlus ⋙ Plus.ι

variable {A}

/-- A cochain cone induces a map to the degreewise limit. -/
@[expose] def qConeMap {F : J ⥤ CochainComplex M ℤ} (z : Cone F) :
    z.pt ⟶ (lim.mapHomologicalComplex (.up ℤ)).obj (collectQ.obj F) where
  f n := limit.lift _ ((HomologicalComplex.eval _ _ n).mapCone z)
  comm' n m _ := by
    apply limit.hom_ext
    intro i
    erw [Category.assoc, Category.assoc (z.pt.d n m), limMap_π, limit.lift_π_assoc, limit.lift_π]
    exact (z.π.app i).comm n m

/-- The cone map followed by the canonical derived functor unit. -/
def qDerivedConeMap {F : J ⥤ CochainComplex M ℤ} (z : Cone F)
    (h : (collectQ.obj F).IsStrictlyGE 0) :
    Q.obj z.pt ⟶ (qDerivedLimit A J).obj (Plus.Q.obj ⟨collectQ.obj F, 0, h⟩) :=
  Q.map (qConeMap (A := A) z) ≫ Plus.ι.map
    ((lim : (J ⥤ M) ⥤ M).rightDerivedFunctorPlusUnit.app ⟨collectQ.obj F, 0, h⟩)

end DerivedLimit

variable {p : Nat.Primes} [Fact p.val.Prime] (b : QBase p)
local notation "M" => (ModuleCat b.ring : Type 2)

/-- Scheme sections with the original coefficient ring at chain level. -/
@[expose] def qLowerSchemeComplex : SmSchᵒᵖ ⥤ CochainComplex M ℤ :=
  qSchemeComplex b ⋙ (qLower b).mapHomologicalComplex (.up ℤ)

/-- Localization of the lowered complex computes the scheme sections. -/
def qLowerSchemeComplexIso : qLowerSchemeComplex b ⋙ Q ≅ qGlobalSections b :=
  Functor.isoWhiskerLeft (qSchemeComplex b) (qLower b).mapDerivedCategoryFactors.symm ≪≫
    qSchemeComplexIso b

/-- The strict complexes have the same lower bound at every smooth algebra. -/
theorem qLowerComplex_nonnegative (R : smoothZ.FullSubcategory) :
    ((qLowerComplex b).obj R).IsStrictlyGE 0 := by
  apply (CochainComplex.isStrictlyGE_iff _ _).mpr
  intro n hn
  let N := QTest.forget b ⋙ testModules b.P
  let u := PointResolution.projection ((qPoints b).obj (op R))
  have h := (CochainComplex.isStrictlyGE_iff _ _).mp (PointResolution.model_nonnegative N) n hn
  exact (qLower b).map_isZero (lim.map_isZero
    (((Functor.whiskeringLeft _ _ _).obj u).map_isZero h))

variable (Y : SmSch) (U : FiniteAffines Y.obj)

/-- A uniform bound for the complex in the abelian category of diagrams. -/
theorem qCover_nonnegative :
    (collectQ.obj (rings Y U ⋙ qLowerComplex b)).IsStrictlyGE 0 := by
  refine (CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn =>
    (Functor.isZero_iff _).mpr fun i => ?_
  exact (CochainComplex.isStrictlyGE_iff _ _).mp
    (qLowerComplex_nonnegative b ((rings Y U).obj i)) n hn

/-- The bounded below version of the coherent q-diagram. -/
@[expose] def qDiagramPlus : Plus (U.intersections ⥤ M) :=
  Plus.Q.obj ⟨collectQ.obj (rings Y U ⋙ qLowerComplex b), 0, qCover_nonnegative b Y U⟩

/-- Forgetting boundedness recovers the exact diagram used for evaluation. -/
def qDiagramPlusIso : Plus.ι.obj (qDiagramPlus b Y U) ≅ qDiagram b Y U :=
  (Plus.QCompιIso _).app ⟨_, 0, qCover_nonnegative b Y U⟩

/-- The geometric cone, given by the inclusions of affine intersections. -/
@[expose] def qChartCone : Cone (rings Y U ⋙ smoothSpec.rightOp) where
  pt := op Y
  π :=
    { app := fun i => (ObjectProperty.homMk ((charts Y U).obj i).unop.hom).op
      naturality := by
        intro i j f
        erw [Functor.const_obj_map, Category.id_comp]
        apply Quiver.Hom.unop_inj
        apply ObjectProperty.hom_ext
        exact (Masullo.Foundations.ChartSite.EtaleChart.affineEtale_w
          ((charts Y U).map f).unop).symm }

/-- Apply a contravariant cochain functor to a geometric cone,
replace affine values by their canonical models and lower scalars. -/
@[expose] def qTransportCone {I S T C D : Type*} [Category* I] [Category* S] [Category* T]
    [Category* C] [Category* D] (R : I ⥤ S) (u : S ⥤ T) (G : T ⥤ C) (F : S ⥤ C)
    (L : C ⥤ D) (a : u ⋙ G ≅ F) (z : Cone (R ⋙ u)) : Cone (R ⋙ F ⋙ L) :=
  L.mapCone ((Cone.postcompose (Functor.whiskerLeft R a.hom)).obj (G.mapCone z))

/-- The restriction maps of the single resolution, with affine values
identified by the point comparison. -/
@[expose] def qCoverCone (hp : IsLeftRegular (p.val : b.V)) : Cone (rings Y U ⋙ qLowerComplex b) :=
  qTransportCone (rings Y U) smoothSpec.rightOp (qSchemeComplex b) (qComplex b)
    ((qLower b).mapHomologicalComplex (.up ℤ)) (qSchemeComplexAffine b hp) (qChartCone Y U)

/-- The actual augmentation to the derived limit over all intersections. -/
def qCoverAugmentation (hp : IsLeftRegular (p.val : b.V)) :
    (qGlobalSections b).obj (op Y) ⟶
      (qDerivedLimit b.ring U.intersections).obj (qDiagramPlus b Y U) :=
  (qLowerSchemeComplexIso b).inv.app (op Y) ≫
    qDerivedConeMap (A := b.ring) (qCoverCone b Y U hp) (qCover_nonnegative b Y U)

end Masullo.Foundations.PrismaticSite
