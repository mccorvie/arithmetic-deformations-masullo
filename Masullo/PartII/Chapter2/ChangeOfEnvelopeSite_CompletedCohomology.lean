module

public import Masullo.PartII.Chapter2.ChangeOfEnvelopeSite_Completed
public import Masullo.PartII.Chapter2.ChangeOfEnvelopeSite_Scalars
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsThetaUnit
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsThetaClose

/-!
# The completed cohomology under an isomorphism of diagrams of rings

Complete, Part II, Corollary II.1.4.1.3, p. 147: "In either case the identifications ... give the
same site, crystals and comparison maps", for the completed cohomology `C_A(X) = RΓ(Ô)` of
Lemma II.3.3.3.1, p. 179, and for the two forms of its comparison map: the `A`-linear map
`θ : RΓ(O) → RΓ(Ô)` and its adjoint transpose `RΓ(O) ⊗^L_A S → RΓ(Ô)`.

For a diagram `D` of `A`-algebras, a flat `A`-algebra `S` and an element `b` of `S` the three
objects are `completedCohomologyOf`, `thetaOf` and `completionMapOf`. For the diagram of Chapter 2
and the completion of `A` they are `completedSiteCohomology`, `completionTheta` and `completionMap`.
An isomorphism `e : D ≅ D'` of diagrams induces an isomorphism of the completed cohomologies which
commutes with both maps (`thetaOf_change`, `completionMapOf_change`).
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2.ChangeOfEnvelope

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations Masullo.PartII.Chapter3.EtaleRestriction
open Masullo.ADIV.PrimewiseComparisonUncompleted Masullo.ADIV.StringCobar
open DerivedCategory.Plus (Q)

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

universe u

variable {A : Type u} [CommRing A]

/-! ### Restriction of scalars of sheaves -/

section Scalars

variable {I : Type (u + 1)} [Category.{u} I] [EssentiallySmall.{u} I] (D : I ⥤ CommAlgCat.{u} A)
  (S : Type u) [CommRing S] [Algebra A S]

/-- Restriction of scalars of modules preserves limits. -/
instance instPreservesLimitsScalars :
    PreservesLimitsOfSize.{u, u + 1} (ModuleCat.restrictScalars.{u} (algebraMap A S)) :=
  (ModuleCat.extendRestrictScalarsAdj.{u} (algebraMap A S)).rightAdjoint_preservesLimits

/-- Restriction of scalars of sheaves preserves finite limits. -/
theorem scalarSheafOf_preservesFiniteLimits : PreservesFiniteLimits (scalarSheafOf D S) := by
  have := (scalarSheafAdj D S).isRightAdjoint
  infer_instance

private instance cec_hasSheafCompose : (ChartSite.EtaleChart.topology D).HasSheafCompose
    (ModuleCat.coextendScalars.{u, u, u} (algebraMap A S)) :=
  letI : PreservesLimitsOfSize.{0, u + 1}
      (ModuleCat.coextendScalars.{u, u, u} (algebraMap A S)) :=
    (ModuleCat.restrictCoextendScalarsAdj.{u, u, u} (algebraMap A S)).rightAdjoint_preservesLimits
  ⟨fun P hP => Presheaf.isSheaf_comp_of_isSheaf _ P _ hP⟩

private def cec_coextendAdj : scalarSheafOf D S ⊣ sheafCompose (ChartSite.EtaleChart.topology D)
    (ModuleCat.coextendScalars.{u, u, u} (algebraMap A S)) :=
  ((ModuleCat.restrictCoextendScalarsAdj.{u, u, u}
    (algebraMap A S)).whiskerRight (ChartSite.EtaleChart D)ᵒᵖ).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf _ _) (fullyFaithfulSheafToPresheaf _ _) (Iso.refl _) (Iso.refl _)

/-- Restriction of scalars of sheaves preserves finite colimits. -/
theorem scalarSheafOf_preservesFiniteColimits : PreservesFiniteColimits (scalarSheafOf D S) :=
  have := (cec_coextendAdj D S).isLeftAdjoint
  inferInstance

attribute [local instance] scalarSheafOf_preservesFiniteLimits scalarSheafOf_preservesFiniteColimits

/-- Restriction of scalars of sheaves is additive. -/
instance instAdditiveScalarSheafOf : (scalarSheafOf D S).Additive :=
  have := preservesBinaryBiproducts_of_preservesBinaryProducts (scalarSheafOf D S)
  Functor.additive_of_preservesBinaryBiproducts (scalarSheafOf D S)

private theorem cec_extendLimits (hS : Module.Flat A S) : PreservesFiniteLimits
    (extendScalarsSheaf.{0} (ChartSite.EtaleChart.topology D) A S (algebraMap A S)) := by
  unfold extendScalarsSheaf
  have h1 : PreservesFiniteLimits
      (sheafToPresheaf (ChartSite.EtaleChart.topology D) (ModuleCat.{u} A)) := inferInstance
  have h2 : PreservesFiniteLimits ((Functor.whiskeringRight (ChartSite.EtaleChart D)ᵒᵖ
      (ModuleCat.{u} A) (ModuleCat.{u} S)).obj
        (ModuleCat.extendScalars.{u, u, u} (algebraMap A S))) := by
    have : PreservesFiniteLimits (ModuleCat.extendScalars.{u, u, u} (algebraMap A S)) :=
      ModuleCat.preservesFiniteLimits_extendScalars_of_flat (RingHom.flat_algebraMap_iff.2 hS)
    exact ⟨fun J _ _ => preservesLimitsOfShape_of_evaluation _ J (fun K =>
      preservesLimitsOfShape_of_natIso (F := (evaluation (ChartSite.EtaleChart D)ᵒᵖ
        (ModuleCat.{u} A)).obj K ⋙ ModuleCat.extendScalars.{u, u, u} (algebraMap A S))
          (Iso.refl _))⟩
  have h3 : PreservesFiniteLimits (presheafToSheaf (ChartSite.EtaleChart.topology D)
      (ModuleCat.{u} S)) := inferInstance
  infer_instance

/-- For a flat algebra restriction of scalars of sheaves carries injectives to injectives. -/
theorem scalarSheafOf_injective (hS : Module.Flat A S)
    (M : Sheaf (ChartSite.EtaleChart.topology D) (ModuleCat.{u} S)) (hM : Injective M) :
    Injective ((scalarSheafOf D S).obj M) := by
  have := cec_extendLimits D S hS
  have : (extendScalarsSheaf.{0} (ChartSite.EtaleChart.topology D) A S
    (algebraMap A S)).PreservesMonomorphisms := inferInstance
  exact (scalarSheafAdj D S).map_injective M hM

/-- For a flat algebra restriction of scalars of sheaves carries injectives to acyclic sheaves. -/
theorem scalarSheafOf_rightAcyclic (hS : Module.Flat A S)
    (M : Sheaf (ChartSite.EtaleChart.topology D) (ModuleCat.{u} S)) (hM : Injective M) :
    (ChartSite.globalSections A (ChartSite.EtaleChart.topology D)).rightAcyclic
      ((scalarSheafOf D S).obj M) :=
  have := scalarSheafOf_injective D S hS M hM
  Functor.rightAcyclic_of_injective _ _

end Scalars

/-! ### The completed cohomology and its comparison maps -/

section Objects

variable {I : Type (u + 1)} [Category.{u} I] [EssentiallySmall.{u} I] (D : I ⥤ CommAlgCat.{u} A)
  (S : Type u) [CommRing S] [Algebra A S] (b : S)

attribute [local instance] scalarSheafOf_preservesFiniteLimits scalarSheafOf_preservesFiniteColimits

/-- Paper: Complete Lemma II.3.3.3.1, p. 179, for a general diagram `D`. The completed cohomology
`RΓ(Ô_D)`. -/
@[expose] def completedCohomologyOf : DerivedCategory.Plus (ModuleCat.{u} S) :=
  (ChartSite.derivedGlobalSections S (ChartSite.EtaleChart.topology D)).obj
    (Q.obj (ChartSite.inDegreeZero (completedSheafOf D S b)))

/-- Paper: Complete Lemma II.3.3.3.1, p. 179, for a general diagram `D`. The `A`-linear map
`θ : RΓ(O_D) → RΓ(Ô_D)` induced by the completion map of sheaves. -/
@[expose] def thetaOf (hS : Module.Flat A S) : ChartSite.siteCohomology D ⟶
    (ModuleCat.restrictScalars.{u} (algebraMap A S)).mapDerivedCategoryPlus.obj
      (completedCohomologyOf D S b) :=
  scalarMap (scalarSheafOf D S) (ModuleCat.restrictScalars.{u} (algebraMap A S))
    (ChartSite.globalSections S (ChartSite.EtaleChart.topology D))
    (ChartSite.globalSections A (ChartSite.EtaleChart.topology D))
    (sectionsScalars (ChartSite.EtaleChart.topology D)) (scalarSheafOf_rightAcyclic D S hS)
    (completionSheafMapOf D S b)

/-- Paper: Complete Lemma II.3.3.3.1, p. 179, for a general diagram `D`. The `S`-linear map
`RΓ(O_D) ⊗^L_A S → RΓ(Ô_D)`, the adjoint transpose of `thetaOf`. -/
@[expose] def completionMapOf (hS : Module.Flat A S) :
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
      (algebraMap A S)).functor.obj (DerivedCategory.Plus.ι.obj (ChartSite.siteCohomology D)) ⟶
      DerivedCategory.Plus.ι.obj (completedCohomologyOf D S b) :=
  ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
    (algebraMap A S)).adjunction.homEquiv _ _).symm (DerivedCategory.Plus.ι.map (thetaOf D S b hS))

end Objects

section Paste

variable {M : Type*} [Category* M]

private theorem paste_sections {X₀ X₁ X₂ X₃ X₄ X₅ : M} {a : X₀ ⟶ X₁} {r : X₁ ⟶ X₂}
    {i : X₂ ⟶ X₃} {p : X₃ ⟶ X₄} {q : X₂ ⟶ X₄} {p' : X₁ ⟶ X₄} {l : X₀ ⟶ X₄} {r' : X₀ ⟶ X₅}
    {a' : X₅ ⟶ X₂} {l' : X₅ ⟶ X₄} (hi : i ≫ p = q) (h₁ : r ≫ q = p') (h₂ : a ≫ p' = l)
    (h₃ : r' ≫ l' = l) (h₄ : a' ≫ q = l') : ((a ≫ r) ≫ i) ≫ p = ((r' ≫ a') ≫ i) ≫ p := by
  simp only [Category.assoc]
  rw [hi, h₁, h₂, h₄, h₃]

end Paste

/-! ### Restriction of sections and restriction of scalars -/

section Sections

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {C T : Type (u + 1)} [Category.{u} C] [Category.{u} T] [EssentiallySmall.{u} C]
  [EssentiallySmall.{u} T] (v : T ⥤ C) (J : GrothendieckTopology C) (K : GrothendieckTopology T)
  [v.IsContinuous K J]

/-- Restriction of global sections commutes with restriction of scalars. -/
theorem sectionsScalars_restrict (M : Sheaf J (ModuleCat.{u} S)) :
    (sectionsScalars (R := R) J).hom.app M ≫ (ModuleCat.restrictScalars.{u} (algebraMap R S)).map
        ((sectionsRestriction S v J K).app M) =
      (sectionsRestriction R v J K).app
          ((sheafCompose J (ModuleCat.restrictScalars.{u} (algebraMap R S))).obj M) ≫
        (sectionsScalars (R := R) K).hom.app ((sheafRestriction S v J K).obj M) := by
  let β := ModuleCat.restrictScalars.{u} (algebraMap R S)
  let M' := (sheafRestriction S v J K).obj M
  have h₁ (t : Cᵒᵖ) : (sectionsScalars (R := R) J).hom.app M ≫ β.map (limit.π M.obj t) =
      limit.π (M.obj ⋙ β) t := preservesLimitIso_inv_π β M.obj t
  have h₂ (t : Tᵒᵖ) : (sectionsScalars (R := R) K).hom.app M' ≫ β.map (limit.π M'.obj t) =
      limit.π (M'.obj ⋙ β) t := preservesLimitIso_inv_π β M'.obj t
  apply (cancel_mono (preservesLimitIso β M'.obj).hom).mp
  refine limit.hom_ext fun t => ?_
  have h₃ := (β.map_comp _ _).symm.trans (congrArg β.map (sectionsRestriction_π v J K M t))
  have h₄ := sectionsRestriction_π v J K ((sheafCompose J β).obj M) t
  exact paste_sections (preservesLimitIso_hom_π β M'.obj t) h₃ (h₁ (v.op.obj t)) h₄ (h₂ t)

end Sections

/-! ### The comparison -/

section Change

variable {I : Type (u + 1)} [Category.{u} I] [EssentiallySmall.{u} I] {D D' : I ⥤ CommAlgCat.{u} A}
  (S : Type u) [CommRing S] [Algebra A S] (b : S)

attribute [local instance] scalarSheafOf_preservesFiniteLimits scalarSheafOf_preservesFiniteColimits

/-- Restriction of the completed cohomology along the change of charts. -/
@[expose] def completedCohomologyMap (e : D ≅ D') :
    completedCohomologyOf D S b ⟶ completedCohomologyOf D' S b :=
  derivedRestriction (chartsMap e) (ChartSite.EtaleChart.topology D)
    (ChartSite.EtaleChart.topology D')
    (Q.map (zeroMap (scalarRestriction S e) (completedSheafIso S b e).hom))

/-- The map of completed cohomologies is an isomorphism. -/
theorem completedCohomologyMap_isIso (e : D ≅ D') : IsIso (completedCohomologyMap S b e) :=
  have := zeroMap_isIso (scalarRestriction S e) (completedSheafIso S b e).hom (Iso.isIso_hom _)
  have h : IsIso (Q.map (zeroMap (scalarRestriction S e) (completedSheafIso S b e).hom)) :=
    Functor.map_isIso Q _
  derivedRestriction_isIso _ _ _ (instIsEquivalenceScalarRestriction S e) _ h

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, for the completed cohomology of
Lemma II.3.3.3.1, p. 179. The completed cohomologies of isomorphic diagrams are isomorphic. -/
@[expose] def completedCohomologyIso (e : D ≅ D') :
    completedCohomologyOf D S b ≅ completedCohomologyOf D' S b :=
  haveI := completedCohomologyMap_isIso S b e
  asIso (completedCohomologyMap S b e)

/-- The unit square: on ordinary global sections of `Ô_D` the isomorphism of completed cohomologies
is restriction along the change of charts, followed by the isomorphism of completed sheaves. -/
theorem unit_completedCohomologyIso (e : D ≅ D') :
    (ChartSite.globalSections S (ChartSite.EtaleChart.topology D)).rightDerivedFunctorPlusUnit.app
        (ChartSite.inDegreeZero (completedSheafOf D S b)) ≫ (completedCohomologyIso S b e).hom =
      Q.map ((sectionsRestriction S (chartsMap e) (ChartSite.EtaleChart.topology D)
          (ChartSite.EtaleChart.topology D')).mapCochainComplexPlus.app
            (ChartSite.inDegreeZero (completedSheafOf D S b)) ≫
        (ChartSite.globalSections S (ChartSite.EtaleChart.topology D')).mapCochainComplexPlus.map
          (zeroMap (scalarRestriction S e) (completedSheafIso S b e).hom)) ≫
        (ChartSite.globalSections S
          (ChartSite.EtaleChart.topology D')).rightDerivedFunctorPlusUnit.app
            (ChartSite.inDegreeZero (completedSheafOf D' S b)) :=
  unit_derivedRestriction _ _ _ _

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, for the map `θ : RΓ(O) → RΓ(Ô)` of
Lemma II.3.3.3.1, p. 179. The isomorphisms of the cohomologies and of the completed cohomologies
commute with `θ`. -/
theorem thetaOf_change (hS : Module.Flat A S) (e : D ≅ D') :
    thetaOf D S b hS ≫ (ModuleCat.restrictScalars.{u} (algebraMap A S)).mapDerivedCategoryPlus.map
        (completedCohomologyIso S b e).hom =
      (cohomologyIso e).hom ≫ thetaOf D' S b hS := by
  let J := ChartSite.EtaleChart.topology D
  let K := ChartSite.EtaleChart.topology D'
  let β := ModuleCat.restrictScalars.{u} (algebraMap A S)
  have hsec (M : Sheaf J (ModuleCat.{u} S)) :
      (sectionsScalars (R := A) J).hom.app M ≫
          β.map ((sectionsRestriction S (chartsMap e) J K).app M) =
        (sectionsRestriction A (chartsMap e) J K).app ((scalarSheafOf D S).obj M) ≫
          (ChartSite.globalSections A K).map ((scalarSheafChange S e).hom.app M) ≫
            (sectionsScalars (R := A) K).hom.app ((scalarRestriction S e).obj M) := by
    have h₁ := sectionsScalars_restrict (R := A) (chartsMap e) J K M
    have h₂ : (ChartSite.globalSections A K).map ((scalarSheafChange S e).hom.app M) = 𝟙 _ :=
      (ChartSite.globalSections A K).map_id _
    rw [h₂]
    exact h₁.trans (congrArg (_ ≫ ·) (Category.id_comp _).symm)
  have h := scalarMap_restrict (scalarSheafOf D S) (scalarSheafOf D' S) β
    (ChartSite.globalSections S J) (ChartSite.globalSections A J)
    (ChartSite.globalSections S K) (ChartSite.globalSections A K)
    (scalarRestriction S e) (sheafRestriction A (chartsMap e) J K)
    (sectionsScalars J) (sectionsScalars K) (scalarSheafOf_rightAcyclic D S hS)
    (scalarSheafOf_rightAcyclic D' S hS) (scalarSheafOf_injective D S hS)
    (scalarSheafChange S e).hom (sectionsRestriction S (chartsMap e) J K)
    (sectionsRestriction A (chartsMap e) J K) (restrictionArrow (chartsMap e) J K)
    (restrictionArrow (chartsMap e) J K) (restrictionArrow_fac (chartsMap e) J K)
    (restrictionArrow_fac (chartsMap e) J K) (sheafRestriction_inverts (chartsMap e) J K)
    hsec
    (completionSheafMapOf D S b) (completionSheafMapOf D' S b) (completedSheafIso S b e).hom
    (structureSheafIso e).hom
    ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (completionSheafMapOf_iso S b e))
  have h₁ : (completedCohomologyIso S b e).hom = _ := derivedRestriction_eq (chartsMap e) J K
    (Q.map (zeroMap (scalarRestriction S e) (completedSheafIso S b e).hom))
  have h₂ : (cohomologyIso e).hom = _ := derivedRestriction_eq (chartsMap e) J K
    (Q.map (structureComplexMap e))
  rw [h₁, h₂]
  exact h

/-- Paper: Complete Corollary II.1.4.1.3, p. 147, for the map `RΓ(O) ⊗^L_A S → RΓ(Ô)` of
Lemma II.3.3.3.1, p. 179. The isomorphisms of the cohomologies and of the completed cohomologies
commute with this map. -/
theorem completionMapOf_change (hS : Module.Flat A S) (e : D ≅ D') :
    completionMapOf D S b hS ≫ DerivedCategory.Plus.ι.map (completedCohomologyIso S b e).hom =
      (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
        (algebraMap A S)).functor.map (DerivedCategory.Plus.ι.map (cohomologyIso e).hom) ≫
          completionMapOf D' S b hS := by
  let L := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
    (algebraMap A S)
  have h := congrArg DerivedCategory.Plus.ι.map (thetaOf_change S b hS e)
  refine (L.adjunction.homEquiv_naturality_right_symm _ _).symm.trans
    (Eq.trans ?_ (L.adjunction.homEquiv_naturality_left_symm _ _))
  exact congrArg (L.adjunction.homEquiv _ _).symm
    ((DerivedCategory.Plus.ι.map_comp _ _).symm.trans (h.trans
      (DerivedCategory.Plus.ι.map_comp _ _)))

end Change

/-! ### The objects of Chapters 2 and 3 -/

section Named

variable {G : ADIV.AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : ADIV.AllOrders.Normalized G)
  (k : ADIV.AllOrders.Choice)

include N in
/-- The completion of `A` at the ideal of a normalized prism is flat. -/
theorem flat_completion : Module.Flat A (AdicCompletion G.I A) :=
  have := N.noetherian
  AdicCompletion.flat_of_isNoetherian (R := A) G.I

/-- For the diagram of Chapter 2 the completed cohomology is `completedSiteCohomology`. -/
theorem completedCohomologyOf_levelFunctor :
    completedCohomologyOf (levelFunctor f N k) (AdicCompletion G.I A)
      (algebraMap A (AdicCompletion G.I A) (ADIV.UncompletedSiteCompletion.generator N)) =
        ADIV.UncompletedSiteCompletion.completedSiteCohomology f N k := by rfl

/-- For the diagram of Chapter 2 the map `thetaOf` is `completionTheta`. -/
theorem thetaOf_levelFunctor :
    thetaOf (levelFunctor f N k) (AdicCompletion G.I A)
      (algebraMap A (AdicCompletion G.I A) (ADIV.UncompletedSiteCompletion.generator N))
        (flat_completion N) =
      ADIV.UncompletedSiteCompletion.completionTheta f N k := by
  refine Eq.trans ?_ (completionTheta_eq_thetaModel f N k).symm
  rfl

/-- For the diagram of Chapter 2 the map `completionMapOf` is `completionMap`. -/
theorem completionMapOf_levelFunctor :
    completionMapOf (levelFunctor f N k) (AdicCompletion G.I A)
      (algebraMap A (AdicCompletion G.I A) (ADIV.UncompletedSiteCompletion.generator N))
        (flat_completion N) =
      ADIV.UncompletedSiteCompletion.completionMap f N k :=
  congrArg (fun t => ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, 0}
    (algebraMap A (AdicCompletion G.I A))).adjunction.homEquiv _ _).symm
      (DerivedCategory.Plus.ι.map t)) (thetaOf_levelFunctor f N k)

end Named

end Masullo.PartII.Chapter2.ChangeOfEnvelope
