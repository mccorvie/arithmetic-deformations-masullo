module

public import Masullo.Foundations.PrismaticSite.BaseChange.Scalars
public import Masullo.PartII.Chapter2.Globalisation.GlobalMaps
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorInjective.Leray
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution

/-!
# Restriction of scalars and derived limits

Let `σ : R → S` be a map of rings, flat or not, and let `K` be an essentially small category.
Restriction of scalars carries injective diagrams of `S`-modules to diagrams which are acyclic for the
limit (`limit_restrict_acyclic`). Therefore derived limits commute with restriction of scalars. The
file gives the resulting map for a change of index category and of scalars (`derivedChange`), for
Complete, Part II, Definition II.3.5.2.1, p. 187, where the base ring `D_c` changes with `c`.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u v

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

attribute [local instance 2000] instHasLimitsModule

section Acyclic

variable (R S : Type u) [CommRing R] [CommRing S] (σ : R →+* S)
variable (K : Type v) [Category.{u} K] [EssentiallySmall.{u} K]

private def smallIndex : ((SmallModel.{u} K)ᵒᵖ)ᵒᵖ ⥤ K :=
  (opOpEquivalence (SmallModel.{u} K)).functor ⋙ (equivSmallModel.{u} K).inverse

private instance smallIndex_equivalence : (smallIndex K).IsEquivalence := by
  unfold smallIndex
  infer_instance

private def toSheaves :
    (K ⥤ ModuleCat.{u} R) ⥤ Sheaf (⊥ : GrothendieckTopology (SmallModel.{u} K)ᵒᵖ) (ModuleCat.{u} R) :=
  (Functor.whiskeringLeft _ _ _).obj (smallIndex K) ⋙ (sheafBotEquivalence _).inverse

private instance toSheaves_equivalence : (toSheaves R K).IsEquivalence := by
  unfold toSheaves
  infer_instance

private def limitSections :
    toSheaves R K ⋙ globalSections R (⊥ : GrothendieckTopology (SmallModel.{u} K)ᵒᵖ) ≅ lim :=
  Functor.Initial.limIso (smallIndex K)

/-- Restriction of scalars carries injective diagrams to diagrams which are acyclic for the limit. -/
theorem limit_restrict_acyclic (I : K ⥤ ModuleCat.{u} S) (h : Injective I) :
    (lim : (K ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R).rightAcyclic
      (((Functor.whiskeringRight K _ _).obj (ModuleCat.restrictScalars.{u} σ)).obj I) := by
  let J : GrothendieckTopology (SmallModel.{u} K)ᵒᵖ := ⊥
  have : PreservesFiniteLimits (globalSections R J) := by
    unfold globalSections
    infer_instance
  have hinj (T : Type u) [CommRing T] (M : K ⥤ ModuleCat.{u} T) [Injective M] :
      Injective ((toSheaves T K).obj M) :=
    (toSheaves T K).asEquivalence.symm.toAdjunction.map_injective M inferInstance
  refine (lim : (K ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R).le_rightAcyclic
    (fun M => (globalSections R J).rightAcyclic ((toSheaves R K).obj M))
    (fun M => ⟨Injective.under M, ?_, Injective.ι M, inferInstance⟩) ?_ _
    (baseChangeAcyclic J R S σ ((toSheaves S K).obj I) (hinj S I))
  · have := hinj R (Injective.under M)
    exact (globalSections R J).rightAcyclic_of_injective _
  · intro L hL h₁ h₂
    obtain ⟨h₃, hm⟩ := ((globalSections R J).rightAcyclic_and_shortExact_map_of_shortExact
      (L.map (toSheaves R K)) (hL.map_of_exact _)).2.1 h₁ h₂
    exact ⟨h₃, ShortComplex.shortExact_of_iso (L.mapNatIso (limitSections R K)) hm⟩

end Acyclic

section Change

private theorem cancel_iso {D : Type*} [Category* D] {a b c d e : D} (p : a ⟶ b) (q : b ⟶ c)
    (i : d ⟶ c) [IsIso i] (r : d ⟶ e) (x : a ⟶ d) (h : x ≫ i = p ≫ q) :
    p ≫ q ≫ inv i ≫ r = x ≫ r := by
  rw [← Category.assoc, ← h, Category.assoc, IsIso.hom_inv_id_assoc]

private theorem cancel_last {D : Type*} [Category* D] {a b c d : D} (p : a ⟶ b) (q : b ⟶ c)
    (i : c ⟶ d) (j : d ⟶ c) (h : i ≫ j = 𝟙 c) : (p ≫ q ≫ i) ≫ j = p ≫ q := by
  rw [Category.assoc, Category.assoc, h, Category.comp_id]

private theorem change_paste {D : Type*} [Category* D] {a b c d e x y z t : D}
    (u₁ : a ⟶ b) (t₁ : b ⟶ c) (m : c ⟶ d) (r : d ⟶ e) (p : a ⟶ x) (u₂ : x ⟶ c) (m' : x ⟶ y)
    (u₃ : y ⟶ d) (q : a ⟶ z) (i : z ⟶ y) (f : z ⟶ t) (g : t ⟶ e)
    (h₁ : u₁ ≫ t₁ = p ≫ u₂) (h₂ : u₂ ≫ m = m' ≫ u₃) (h₃ : i ≫ u₃ ≫ r = f ≫ g)
    (h₄ : q ≫ i = p ≫ m') : u₁ ≫ t₁ ≫ m ≫ r = q ≫ f ≫ g := by
  rw [← h₃, ← Category.assoc, h₁, Category.assoc, ← Category.assoc u₂, h₂, Category.assoc,
    ← Category.assoc p, ← h₄, Category.assoc]

variable {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S)
variable {C : Type v} [Category.{u} C] [EssentiallySmall.{u} C]
variable {C' : Type v} [Category.{u} C'] [EssentiallySmall.{u} C']

variable (C') in
/-- Restriction of scalars of diagrams. -/
@[expose] def restrictDiagram : (C' ⥤ ModuleCat.{u} S) ⥤ (C' ⥤ ModuleCat.{u} R) :=
  (Functor.whiskeringRight C' _ _).obj (ModuleCat.restrictScalars.{u} σ)

/-- Restriction of scalars of diagrams is additive. -/
instance instRestrictDiagramAdditive : (restrictDiagram σ C').Additive where
  map_add := by intros; rfl

/-- Restriction of scalars of diagrams preserves finite limits. -/
instance instRestrictDiagramLimits : PreservesFiniteLimits (restrictDiagram σ C') where
  preservesFiniteLimits J _ _ := by
    exact whiskeringRight_preservesLimitsOfShape (ModuleCat.restrictScalars.{u} σ)

/-- Restriction of scalars of diagrams preserves finite colimits. -/
instance instRestrictDiagramColimits : PreservesFiniteColimits (restrictDiagram σ C') := by
  unfold restrictDiagram
  infer_instance

variable (C') in
/-- Restriction of scalars preserves limits over essentially small categories. -/
theorem restrict_preservesLimits :
    PreservesLimitsOfShape C' (ModuleCat.restrictScalars.{u} σ) := by
  have : (ModuleCat.restrictScalars.{u} σ).IsRightAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj.{u} σ).isRightAdjoint
  have : PreservesLimitsOfSize.{u, u} (ModuleCat.restrictScalars.{u} σ) :=
    (ModuleCat.extendRestrictScalarsAdj.{u} σ).rightAdjoint_preservesLimits
  exact preservesLimitsOfShape_of_equiv (equivSmallModel.{u} C').symm _

variable (C') in
/-- Restriction of scalars commutes with limits. -/
@[expose] def restrictLim :
    (lim : (C' ⥤ ModuleCat.{u} S) ⥤ ModuleCat.{u} S) ⋙ ModuleCat.restrictScalars.{u} σ ≅
      restrictDiagram σ C' ⋙ (lim : (C' ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R) :=
  haveI := restrict_preservesLimits σ C'
  preservesLimitNatIso (ModuleCat.restrictScalars.{u} σ)

/-- The comparison of the derived functor of restricted limits with the derived limit of restricted
diagrams. -/
@[expose] def restrictTransfer (L : CochainComplex.Plus (C' ⥤ ModuleCat.{u} S)) :
    ((lim : (C' ⥤ ModuleCat.{u} S) ⥤ ModuleCat.{u} S) ⋙
        ModuleCat.restrictScalars.{u} σ).rightDerivedFunctorPlus.obj (Plus.Q.obj L) ⟶
      (derivedLimit R C').obj (Plus.Q.obj ((restrictDiagram σ C').mapCochainComplexPlus.obj L)) :=
  (transfer _ _ (restrictDiagram σ C') (restrictLim σ C').hom).app L

/-- The comparison `restrictTransfer` is an isomorphism. -/
theorem restrictTransfer_isIso (L : CochainComplex.Plus (C' ⥤ ModuleCat.{u} S)) :
    IsIso (restrictTransfer σ L) :=
  transfer_iso _ _ _ (restrictLim σ C') (limit_restrict_acyclic R S σ C') L

/-- Derived limits commute with restriction of scalars. The direction of the map is fixed by the
derived units, see `derivedRestrict_unit`. -/
@[expose] def derivedRestrict (L : CochainComplex.Plus (C' ⥤ ModuleCat.{u} S)) :
    (derivedLimit R C').obj (Plus.Q.obj ((restrictDiagram σ C').mapCochainComplexPlus.obj L)) ⟶
      (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus.obj
        ((derivedLimit S C').obj (Plus.Q.obj L)) :=
  haveI := restrictTransfer_isIso σ L
  inv (restrictTransfer σ L) ≫
    (postDerived lim (ModuleCat.restrictScalars.{u} σ)).app (Plus.Q.obj L)

/-- On complexes of limits the map `derivedRestrict` is the isomorphism of `restrictLim`. -/
theorem derivedRestrict_unit (L : CochainComplex.Plus (C' ⥤ ModuleCat.{u} S)) :
    Plus.Q.map ((restrictLim σ C').hom.mapCochainComplexPlus.app L) ≫
        (lim : (C' ⥤ ModuleCat.{u} R) ⥤ _).rightDerivedFunctorPlusUnit.app
          ((restrictDiagram σ C').mapCochainComplexPlus.obj L) ≫ derivedRestrict σ L =
      (plusFactors (ModuleCat.restrictScalars.{u} σ)).inv.app
          ((lim : (C' ⥤ ModuleCat.{u} S) ⥤ _).mapCochainComplexPlus.obj L) ≫
        (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus.map
          ((lim : (C' ⥤ ModuleCat.{u} S) ⥤ _).rightDerivedFunctorPlusUnit.app L) := by
  refine Eq.trans ?_ (postDerived_unit lim (ModuleCat.restrictScalars.{u} σ) L)
  exact @cancel_iso _ _ _ _ _ _ _ _ _ _ (restrictTransfer_isIso σ L) _ _ (transfer_unit _ _ (restrictDiagram σ C') (restrictLim σ C').hom L)

variable (w : C' ⥤ C)

/-- Restriction of diagrams along a functor. -/
@[expose] def pullDiagram (R : Type u) [CommRing R] :
    (C ⥤ ModuleCat.{u} R) ⥤ (C' ⥤ ModuleCat.{u} R) :=
  (Functor.whiskeringLeft _ _ _).obj w

/-- Restriction of diagrams along a functor is additive. -/
instance instPullDiagramAdditive : (pullDiagram w R).Additive where
  map_add := by intros; rfl

/-- Restriction of diagrams along a functor preserves finite limits. -/
instance instPullDiagramLimits : PreservesFiniteLimits (pullDiagram w R) := by
  unfold pullDiagram
  infer_instance

/-- Restriction of diagrams along a functor preserves finite colimits. -/
instance instPullDiagramColimits : PreservesFiniteColimits (pullDiagram w R) := by
  unfold pullDiagram
  infer_instance

variable {w σ}
variable {L : CochainComplex.Plus (C ⥤ ModuleCat.{u} R)} {L' : CochainComplex.Plus (C' ⥤ ModuleCat.{u} S)}

/-- Let `w : C' ⥤ C` and `σ : R → S`. A map of complexes of diagrams from the restriction of `L` along
`w` to the restriction of scalars of `L'` induces a map of derived limits `Rlim_C L → Rlim_{C'} L'`
over `σ`. -/
@[expose] def derivedChange (s : (pullDiagram w R).mapCochainComplexPlus.obj L ⟶
      (restrictDiagram σ C').mapCochainComplexPlus.obj L') :
    (derivedLimit R C).obj (Plus.Q.obj L) ⟶
      (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus.obj
        ((derivedLimit S C').obj (Plus.Q.obj L')) :=
  (transfer lim lim (pullDiagram w R) (Masullo.PartII.Chapter2.limitRestriction w)).app L ≫
    (derivedLimit R C').map (Plus.Q.map s) ≫ derivedRestrict σ L'

/-- On complexes of limits the map `derivedChange` is the restriction of compatible families along
`w`, followed by the map `s`. -/
theorem derivedChange_unit (s : (pullDiagram w R).mapCochainComplexPlus.obj L ⟶
      (restrictDiagram σ C').mapCochainComplexPlus.obj L') :
    (lim : (C ⥤ ModuleCat.{u} R) ⥤ _).rightDerivedFunctorPlusUnit.app L ≫ derivedChange s =
      Plus.Q.map ((Masullo.PartII.Chapter2.limitRestriction w).mapCochainComplexPlus.app L ≫
          (lim : (C' ⥤ ModuleCat.{u} R) ⥤ _).mapCochainComplexPlus.map s ≫
            (restrictLim σ C').inv.mapCochainComplexPlus.app L') ≫
        (plusFactors (ModuleCat.restrictScalars.{u} σ)).inv.app
            ((lim : (C' ⥤ ModuleCat.{u} S) ⥤ _).mapCochainComplexPlus.obj L') ≫
          (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus.map
            ((lim : (C' ⥤ ModuleCat.{u} S) ⥤ _).rightDerivedFunctorPlusUnit.app L') := by
  have e : (restrictLim σ C').inv.mapCochainComplexPlus.app L' ≫
      (restrictLim σ C').hom.mapCochainComplexPlus.app L' = 𝟙 _ := by
    apply ObjectProperty.hom_ext
    apply HomologicalComplex.hom_ext
    intro n
    exact (restrictLim σ C').inv_hom_id_app _
  have h := (lim : (C' ⥤ ModuleCat.{u} R) ⥤ _).rightDerivedFunctorPlusUnit.naturality s
  exact change_paste _ _ _ _ _ _ _ _ _ _ _ _
    (transfer_unit lim lim (pullDiagram w R) (Masullo.PartII.Chapter2.limitRestriction w) L) h.symm
    (derivedRestrict_unit σ L') ((Plus.Q.map_comp _ _).symm.trans
      ((congrArg Plus.Q.map (cancel_last _ _ _ _ e)).trans (Plus.Q.map_comp _ _)))

end Change

end Masullo.PartII.Chapter3.EtaleMixed
