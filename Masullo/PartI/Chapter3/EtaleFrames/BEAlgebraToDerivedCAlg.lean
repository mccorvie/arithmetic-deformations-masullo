module

public import Masullo.PartI.Chapter3.EtaleFrames.BEAlgebraToDerivedCAlg_Operators
public import Masullo.PartI.Chapter3.EtaleFrames.BEAlgebraToDerivedCAlg_Discrete
public import Masullo.PartI.Chapter3.EtaleFrames.BEAlgebraToDerivedCAlg_Global
public import Masullo.PartI.Chapter3.EtaleFrames.BEAlgebraToDerivedCAlg_Cones
public import Masullo.PartI.Chapter3.Relative.RelativeBERealization

/-!
# Singleton evaluation, Barratt–Eccles operations and relative comparisons

Paper: Complete I.3.5.4.1 and I.3.5.5.1, pp. 106–107.

The strict relative maps induce coherent diagrams for any lift of the BE
diagram to inert sections. The cone here is a vertex of the quasicategorical
slice. The two universal properties from the strict models are stated in
their original localizations. The existence of a lift and the limit
property in the slice are separate questions.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.CAlgEndpoint

open CategoryTheory Limits Opposite HomologicalComplex SSet TauCeti MonoidalClosed
open Masullo.ADII Hab Higher Scholze
open Masullo.Complete.Relative RelativeTotal RelativeNerve HabiroRelativeComplex
open DerivedCategory (Q)
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat
  uliftCategory

section FlatFamilies
open Masullo.ADII Masullo.ADII.Hab Masullo.ADII.Affine

variable {R : CommRingCat.{0}} {C : Type 1} [Category.{0} C]
  (F : C ⥤ SimplexCategory ⥤ CommAlgCat.{0} R)

/-- Simultaneous lift, keeping the parameter maps of cosimplicial rings. -/
@[expose] def flatFamilies (hF : ∀ c n, Module.Flat R ((F.obj c).obj n)) :
    C ⥤ ULift.{1} SimplexCategory ⥤ (flatAlgebras R).FullSubcategory where
  obj c := flatDiagram (F.obj c) (hF c)
  map f := {
    app n := ObjectProperty.homMk ((F.map f).app n.down)
    naturality _ _ g := InducedCategory.hom_ext ((F.map f).naturality g) }
  map_id c := NatTrans.ext (funext fun n ↦ InducedCategory.hom_ext
    (NatTrans.congr_app (F.map_id c) n.down))
  map_comp f g := NatTrans.ext (funext fun n ↦ InducedCategory.hom_ext
    (NatTrans.congr_app (F.map_comp f g) n.down))

/-- The ordinary nerve map with a large functor category as target. -/
@[expose] def familyNerve {D : Type 1} [Category.{1} D] (G : C ⥤ D) :
    nerve C ⟶ nerve D where
  app _ := ↾fun x ↦ x ⋙ G
  naturality _ _ _ := rfl

theorem familyNerve_at {D : Type 1} [Category.{1} D] (G : C ⥤ D) (c : C) :
    (familyNerve G).app (.op ⦋0⦌) (nerveEquiv.symm c) = nerveEquiv.symm (G.obj c) :=
  ComposableArrows.ext₀ rfl

/-- The whole family of cosimplicial objects in the quasicategory of algebras. -/
@[expose] def flatFamilyCAlg (hF : ∀ c n, Module.Flat R ((F.obj c).obj n))
    (h : PreservesOperators R) (hl : LocalizesTuples R) :
    nerve C ⟶ (ihom (nerve (ULift.{1} SimplexCategory))).obj (derivedCAlg R h hl).obj :=
  familyNerve (flatFamilies F hF) ≫ mapFamilies (flatToCAlg R h hl) (ULift.{1} SimplexCategory)

theorem flatFamilyCAlg_at (hF : ∀ c n, Module.Flat R ((F.obj c).obj n))
    (h : PreservesOperators R) (hl : LocalizesTuples R) (c : C) :
    (flatFamilyCAlg F hF h hl).app (.op ⦋0⦌) (nerveEquiv.symm c) =
      (ihomObj₀Equiv _ _).symm (cosimplicialCAlg (F.obj c) (hF c) h hl) := by
  erw [flatFamilyCAlg, NatTrans.comp_app_apply, familyNerve_at, mapFamilies_at]
  rfl

local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "Sm" => smoothRings.FullSubcategory

/-- Paper: Complete I.1.6.4.1, p. 45. The completed polynomial diagram
with its affine parameters, given termwise flatness. -/
def commonCAlg (hF : ∀ c n, Module.Flat Sh ((Affine.commonFunctor.obj c).obj n))
    (hop : PreservesOperators Sh) (hl : LocalizesTuples Sh) :
    nerve (Sm) ⟶ (ihom (nerve (ULift.{1} SimplexCategory))).obj (derivedCAlg Sh hop hl).obj :=
  flatFamilyCAlg (R := CommRingCat.of Sh) Affine.commonFunctor hF hop hl

/-- Paper: Complete I.1.6.1.2, p. 42. The Habiro version of the same construction. -/
def habiroCommonCAlg (P : EnvelopeData)
    (hF : ∀ c n, Module.Flat Habiro (((Hab.commonFunctor P).obj c).obj n))
    (hop : PreservesOperators Habiro) (hl : LocalizesTuples Habiro) :
    nerve (Sm) ⟶ (ihom (nerve (ULift.{1} SimplexCategory))).obj (derivedCAlg Habiro hop hl).obj :=
  flatFamilyCAlg (R := CommRingCat.of Habiro) (Hab.commonFunctor P) hF hop hl

end FlatFamilies

section Towers

variable {R : CommRingCat.{0}} (L : Lift R) {C : Type 1} [Category.{0} C]
  {D : ℕᵒᵖ ⥤ C ⥤ BEAlgebra R} (c : Cone D) (E : C)

/-- A tower of strict algebra diagrams gives a coherent cone at each parameter. -/
def towerCone : (slice (nerveMap (towerIndex ⋙ D.flip.obj E) ≫ L.functor)) _⦋0⦌ :=
  mapTower L.functor (((evaluation C _).obj E).mapCone c)

theorem towerCone_apex :
    (slice.π _).app _ (towerCone L c E) =
      L.functor.app (.op ⦋0⦌) (nerveEquiv.symm (c.pt.obj E)) :=
  mapTower_apex L.functor (((evaluation C _).obj E).mapCone c)

theorem towerCone_leg (r : ℕ) :
    SSet.join.map (𝟙 Δ[0]) (SSet.yonedaEquiv.symm
        (nerveEquiv.symm (ULift.up (op r)) : (nerve (ULift.{1} ℕᵒᵖ)) _⦋0⦌)) ≫
      (slice.objEquiv (towerCone L c E)).val =
    (SSet.join.coneIso 0).hom ≫
      SSet.yonedaEquiv.symm (nerve.edgeMk ((c.π.app (op r)).app E)).edge ≫ L.functor :=
  mapCone_leg L.functor ((((evaluation C _).obj E).mapCone c).whisker towerIndex) (ULift.up (op r))

end Towers

section Taylor

open Masullo.ADII.Affine Masullo.Complete.CrystallineSite CrystallineSite.QOmegaAlgebra
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "Sm" => smoothRings.FullSubcategory
variable (L : Lift (CommRingCat.of Sh))
  {D : ℕᵒᵖ ⥤ Sm ⥤ IAlgebra} (c : Cone D) (B : Sm)

/-- Paper: Complete I.3.5.1.1, p. 98. Apply to the regular tower of
`taylorMaps` with its prescribed quotient projections. -/
def taylorCone : (slice (nerveMap (towerIndex ⋙ D.flip.obj B ⋙ completedBEFunctor) ≫
    L.functor)) _⦋0⦌ :=
  towerCone L (((Functor.whiskeringRight Sm _ _).obj completedBEFunctor).mapCone c) B

theorem taylorCone_apex :
    (slice.π _).app _ (taylorCone L c B) = L.functor.app (.op ⦋0⦌)
      (nerveEquiv.symm (completedBEFunctor.obj (c.pt.obj B))) :=
  towerCone_apex L (((Functor.whiskeringRight Sm _ _).obj completedBEFunctor).mapCone c) B

/-- The same cone, with all smooth affines as coherent parameters. -/
def taylorFamily : (slice (nerveMap ((AsSmall.down : AsSmall.{1} ℕᵒᵖ ⥤ ℕᵒᵖ) ⋙
    D ⋙ (Functor.whiskeringRight Sm _ _).obj completedBEFunctor) ≫
    mapFamilies L.functor Sm)) _⦋0⦌ :=
  mapFamilyTower L.functor (((Functor.whiskeringRight Sm _ _).obj completedBEFunctor).mapCone c)

theorem taylorFamily_apex :
    (slice.π _).app _ (taylorFamily L c) =
      (ihomObj₀Equiv _ _).symm (nerveMap (c.pt ⋙ completedBEFunctor) ≫ L.functor) :=
  mapFamilyTower_apex L.functor
    (((Functor.whiskeringRight Sm _ _).obj completedBEFunctor).mapCone c)

end Taylor

section Completion
open Masullo.Complete.Relative.BERealization

variable {d : ℕ} {R : Type} [CommRing R] {F : ZFrame d R}
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "B" => Masullo.System.limit (baseSystem d)
local notation "W" => HomologicalComplex.quasiIso (ModuleCat B : Type 1) (ComplexShape.up ℤ)
variable (L : Lift (CommRingCat.of (Masullo.System.limit (baseSystem d))))
  (M : AlgebraCompletion F)

/-- The completion unit as a coherent morphism of algebra diagrams. -/
def habiroUnit :
    Edge ((ihomObj₀Equiv _ _).symm (nerveMap (resolution M) ≫ L.functor))
      ((ihomObj₀Equiv _ _).symm (nerveMap (habiro M) ≫ L.functor)) :=
  mapTransformation L.functor (complete M)

/-- The resolution represents the original total even as a diagram of algebras. -/
theorem resolution_comparison :
    (mapTransformation L.functor (comparison M)).IsEquivalence :=
  L.equivalence_of_components _ (comparison_weak M)

/-- The tower of actual algebra maps after realization. -/
def habiroCone (E : Sm) :
    (slice (nerveMap (towerIndex ⋙ (tower M).flip.obj E) ≫ L.functor)) _⦋0⦌ :=
  towerCone L (⟨habiro M, projections M⟩ : Cone (tower M)) E

/-- Paper: Complete I.3.5.4.1, p. 106. The coherent cone of families
indexed by the whole category of smooth algebras. -/
def habiroFamily : (slice (nerveMap ((AsSmall.down : AsSmall.{1} ℕᵒᵖ ⥤ ℕᵒᵖ) ⋙ tower M) ≫
    mapFamilies L.functor Sm)) _⦋0⦌ :=
  mapFamilyTower L.functor (⟨habiro M, projections M⟩ : Cone (tower M))

theorem habiroFamily_apex :
    (slice.π _).app _ (habiroFamily L M) =
      (ihomObj₀Equiv _ _).symm (nerveMap (habiro M) ≫ L.functor) :=
  mapFamilyTower_apex L.functor (⟨habiro M, projections M⟩ : Cone (tower M))

/-- The specified completion unit followed by any projection is the
quotient map, as morphisms in the homotopy category of algebras. -/
theorem completion_projects (E : Sm) (r : ℕ) :
    (diagram L.functor).map ((complete M).app E) ≫
      (diagram L.functor).map (((projections M).app (op r)).app E) =
    (diagram L.functor).map (((reduce M).app (op r)).app E) := by
  rw [← Functor.map_comp]
  exact congrArg (diagram L.functor).map
    (NatTrans.congr_app (NatTrans.congr_app (complete_projects M) (op r)) E)

/-- The scalar map agrees with functoriality and commutes with every projection. -/
theorem completion_action (E : Sm) (r : ℕ) :
    (diagram L.functor).map ((baseAction M).app E) =
      (diagram L.functor).map ((habiro M).map (fromBase E)) ∧
    (diagram L.functor).map ((baseAction M).app E) ≫
      (diagram L.functor).map (((projections M).app (op r)).app E) =
    (diagram L.functor).map (((projections M).app (op r)).app (baseObject R)) ≫
      (diagram L.functor).map (((tower M).obj (op r)).map (fromBase E)) := by
  refine ⟨congrArg _ (action_eq M E).1, ?_⟩
  rw [← Functor.map_comp, ← Functor.map_comp, (action_eq M E).2.1 r]

/-- Paper: Complete I.3.5.4.1, p. 106. One resolution gives the two
strict localization properties and the coherent cones with the specified
apex and unit. -/
theorem completion_exists (F : ZFrame d R) :
    ∃ N : AlgebraCompletion F,
      IAlgebra.IsHomotopyLimitCone
        (IAlgebra.diagramEquivalences (RelativeAlgebra.weakEquivalences B) Sm) N.cone ∧
      IAlgebra.IsHomotopyLimitCone (IAlgebra.diagramEquivalences (W) Sm) (underlyingCone N).π ∧
      ∀ E : Sm, IAlgebra.IsHomotopyLimitCone (W) (coneAt N E).π ∧
        (slice.π _).app _ (habiroCone L N E) =
          L.functor.app (.op ⦋0⦌) (nerveEquiv.symm ((habiro N).obj E)) ∧
        ((habiroUnit L N).map (evalAt (nerveEquiv.symm E) _)).edge =
          ((nerve.edgeMk ((complete N).app E)).map L.functor).edge := by
  obtain ⟨N, ha, hc⟩ := exists_completion F
  exact ⟨N, ha, hc, fun E ↦ ⟨habiro_limit N E,
    towerCone_apex L (⟨habiro N, projections N⟩ : Cone (tower N)) E,
    mapTransformation_at _ _ E⟩⟩

end Completion

section Special
open Masullo.Complete.Relative.BERealization CochainComplex.DerivedExtensionScalars SpecialComparison
open Masullo.ADI.Scholze Masullo.ADI.Scholze.Construction

variable {d : ℕ} {R : Type} [CommRing R] (F : ZFrame d R)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothAlgebras R)
local notation "S" => Polynomial ℤ
local notation "A" => AdicCompletion (Ideal.span {algebraMap S (S ⊗[ℤ] R) h}) (S ⊗[ℤ] R)
local notation "D" => totalDerivedExtensionScalars (constAug R)
local notation "G" => TotalDerivedExtensionScalars.functor (D)
local notation "U" => ModuleCat.restrictScalars (constAug R)
local notation "ι" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat R : Type 1)
variable (L : Lift (CommRingCat.of
    (AdicCompletion (Ideal.span {algebraMap (Polynomial ℤ) (Polynomial ℤ ⊗[ℤ] R) h})
      (Polynomial ℤ ⊗[ℤ] R)))) (J : Lift (CommRingCat.of R))

/-- The strict scalar map, as a coherent arrow into the restricted fibre. -/
def specializationMap :
    Edge ((ihomObj₀Equiv _ _).symm (nerveMap (qOmega F) ≫ L.functor))
      ((ihomObj₀Equiv _ _).symm (nerveMap (restrictedFibre F) ≫ L.functor)) :=
  mapTransformation L.functor (specialize F)

/-- The derived scalar comparison in the coordinates of both lifted diagrams. -/
def specializationIso :
    (qOmega F ⋙ diagram L.functor ⋙ forgetDerived (A) L.operators L.localizes) ⋙ (G) ≅
      fibre F ⋙ diagram J.functor ⋙ forgetDerived R J.operators J.localizes :=
  Functor.isoWhiskerRight (Functor.isoWhiskerLeft (qOmega F) L.underlyingIso) (G) ≪≫
    derivedSpecialization F ≪≫ (Functor.isoWhiskerLeft (fibre F) J.underlyingIso).symm

/-- Paper: Complete I.3.5.5.1, p. 107. The scalar arrow realizes the
adjoint of the prescribed derived reduction. -/
theorem specialization_scalar (E : Sm) :
    (D).adjunction.homEquiv _ _ ((derivedSpecialization F).hom.app E) =
      L.onComplexes ((specialize F).app E) ≫ (fibreRestriction F).hom.app E ≫
        (U).mapDerivedCategoryFactors.inv.app ((fibre F).obj E).X := by
  rw [L.onComplexes_eq, specialization_adjoint]

/-- Paper: Complete I.3.5.5.1, p. 107. The normalized reduction square on
the underlying objects of the two algebra diagrams. -/
theorem reduction_square (E : Sm) :
    (specializationIso F L J).hom.app E ≫ J.underlyingIso.hom.app ((fibre F).obj E) ≫
      (fibreIso F).hom.app E =
    (G).map (L.underlyingIso.hom.app ((qOmega F).obj E)) ≫
      (G).map ((qOmegaIso F).hom.app E) ≫ (relativeDerivedReduction F).hom.app E ≫
        ((ι) ⋙ Q).map ((specialToForms F).app E) := by
  dsimp only [specializationIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Iso.symm_hom,
    Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id_app_assoc, relativeDerivedReduction_square]

/-- The identification through the lifted special fibre carries the BE
unit to one and the product to wedge on all classes. -/
theorem reduction_products (E : Sm) :
    WedgeComparison E ((fibre F).obj E)
      (J.underlyingIso.inv.app ((fibre F).obj E) ≫ (specializationIso F L J).inv.app E ≫
        (G).map (L.underlyingIso.hom.app ((qOmega F).obj E)) ≫
        (G).map ((qOmegaIso F).hom.app E) ≫ (specialFibre F).hom.app E) := by
  dsimp only [specializationIso, Iso.trans_inv, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_inv, Iso.symm_inv,
    Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id_app_assoc,
    ← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  exact specialFibre_products F E

end Special
end Masullo.Complete.EInfinity.CAlgEndpoint
