module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteNaturality_Reduction
import Masullo.PartII.Chapter3.Comparisons.CompletedSupplements.ModeledChainExact_Generators
import Masullo.PartII.Chapter1.Factorial.ICrystallineCriterion
import StacksFrontier.Homology.DerivedComplete.NakayamaModule
import StacksFrontier.Algebra.Homology.DerivedCategory.KInjective.AdjointAndProducts
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
import Mathlib.Algebra.Category.ModuleCat.AB
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.Reduction
import Mathlib.AlgebraicTopology.DoldKan.Degeneracies
import StacksFrontier.Homology.DerivedComplete.LeftOrthogonal
import StacksFrontier.Homology.KFlat.Bifunctor
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Masullo.PartII.Chapter2.Globalisation
import StacksFrontier.Homology.KFlat.Resolution
import Mathlib.Algebra.Homology.Functor
import StacksFrontier.CategoryTheory.Sites.Cocontinuous.LowerShriekExactness

/-!
# Smooth tests and the two sites

Paper: Complete Theorem II.3.7.1.4, p. 205.

A smooth test of a smooth `A₀`-scheme `X` is a smooth affine `A₀`-scheme with a finite generating
set and an arbitrary map to `X`. The derived limit of the presentation complexes over the smooth
tests maps to `C_A^et(X)` (`testsToEtale`). Here it is also mapped to `C_A^fac(X)`, by restriction
to the affine étale charts (`testsToSite`). The two maps are compatible with `C_A^fac(X) →
C_A^et(X)` before completion, and both become isomorphisms after derived `(p, I)`-completion, for
every smooth `X` and without `I`-crystallinity. `CompletedSiteNaturality` uses this to define the
pullback of `C_A^fac` along arbitrary maps.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedEtaleComparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open Masullo.PartII.Chapter3.CompletedFunctoriality
open CompletedSupplements UncompletedSiteCompletion
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

section Diagram

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) [Smooth f]

/-- Paper: Complete Lemma II.2.1.2.1, p. 159. The normalized cochains of the presentation
`(Γ(U, O_U), V)` and those of the chart `(U, V)` of the site. -/
@[expose] def chartCochains :
    ((reindex A (Chart.toPresentation (f := f))).mapHomologicalComplex (.up ℕ)).obj
      (presentationCochains N k) ≅ normalizedCochains (completedLevels f N k) := by
  have := completedComparison_isIso f N k
  let e := asIso (completedComparison f N k)
  refine HomologicalComplex.Hom.isoOfComponents (fun n =>
    { hom := (normalizedMap e.hom).f n
      inv := (normalizedMap e.inv).f n
      hom_inv_id := NatTrans.ext (funext fun C => ModuleCat.hom_ext (LinearMap.ext fun x =>
        Subtype.ext (ConcreteCategory.congr_hom
          (NatTrans.congr_app (e.hom_inv_id_app C) (.mk n)) x.val)))
      inv_hom_id := NatTrans.ext (funext fun C => ModuleCat.hom_ext (LinearMap.ext fun x =>
        Subtype.ext (ConcreteCategory.congr_hom
          (NatTrans.congr_app (e.inv_hom_id_app C) (.mk n)) x.val))) }) ?_
  intro i j hij
  obtain rfl : i + 1 = j := hij
  exact NatTrans.ext (funext fun C => (presentationComparison f N k C).comm i (i + 1))

/-- Characterizing lemma for `chartCochains`: at each chart it is the comparison of
Theorem II.2.3.2.1. -/
theorem chartCochains_app (n : ℕ) (C : Chart f) :
    ((chartCochains f N k).hom.f n).app C = (presentationComparison f N k C).f n := by
  rfl

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. The restriction to the affine étale charts of the
complexes of all smooth presentations is the Čech diagram of the factorial site. -/
@[expose] def chartDiagramIso :
    (reindex A (Chart.toPresentation (f := f))).mapCochainComplexPlus.obj (beforeCompletion N k) ≅
      cechDiagram f N k :=
  ObjectProperty.isoMk _
    ((HomologicalComplex.mapHomologicalComplexExtendIso (reindex A (Chart.toPresentation (f := f)))
      (presentationCochains N k) ComplexShape.embeddingUpNat).symm ≪≫
      (ComplexShape.embeddingUpNat.extendFunctor _).mapIso (chartCochains f N k))

end Diagram

section Square

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (X : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I))))

attribute [local instance] SmoothOver.smooth

-- The composite in degree `n` of an extended map followed by the exchange with a functor.
private theorem extend_f {B D : Type*} [Category* B] [Category* D] [HasZeroObject B]
    [HasZeroObject D] [HasZeroMorphisms B] [HasZeroMorphisms D] (F : B ⥤ D)
    [F.PreservesZeroMorphisms] (K : CochainComplex B ℕ) {L : CochainComplex D ℕ}
    (φ : L ⟶ (F.mapHomologicalComplex _).obj K) (n : ℕ) :
    (HomologicalComplex.extendMap φ ComplexShape.embeddingUpNat ≫
      (HomologicalComplex.mapHomologicalComplexExtendIso F K
        ComplexShape.embeddingUpNat).hom).f (n : ℤ) =
      (L.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).hom ≫ φ.f n ≫
        F.map (K.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).inv :=
  HomologicalComplex.extendMap_mapHomologicalComplexExtendIso_f F K φ
    ComplexShape.embeddingUpNat (i := n) rfl

-- The transport of the affine complex used in `smallToBigUnit`, before extension by zero.
private def affineTransport :
    (((Chart.toAffineEtale X.structureMap).lan :
      (_ ⥤ ModuleCat.{u} A) ⥤ _).mapHomologicalComplex (.up ℕ)).obj
        (normalizedCochains (completedLevels X.structureMap N k)) ⟶
      ((reindex A (toSmoothAlgebra X.structureMap)).mapHomologicalComplex (.up ℕ)).obj
        (smoothCochains N k) where
  f i :=
    { app U := ((affineComplex_restriction X.structureMap N k).choose.inv.app U).f i
      naturality _ _ g := HomologicalComplex.congr_hom
        ((affineComplex_restriction X.structureMap N k).choose.inv.naturality g) i }
  comm' i j _ := NatTrans.ext (funext fun U =>
    ((affineComplex_restriction X.structureMap N k).choose.inv.app U).comm i j)

private theorem unit_transport (n : ℕ) (C : Chart X.structureMap) :
    ((presentationToSmooth N k).app ((Chart.toPresentation (f := X.structureMap)).obj C)).f n =
      (presentationComparison X.structureMap N k C).f n ≫
        (chartToAffineNat (completedLevels X.structureMap N k) C).f n ≫
          ((affineTransport N k X).f n).app (op C.U) := by
  have h := (affineComplex_restriction X.structureMap N k).choose_spec C
  let ω := (affineComplex_restriction X.structureMap N k).choose
  have h' : (presentationToSmooth N k).app
      ((Chart.toPresentation (f := X.structureMap)).obj C) =
      presentationComparison X.structureMap N k C ≫
        chartToAffineNat (completedLevels X.structureMap N k) C ≫ ω.inv.app (op C.U) := by
    have e := congrArg (· ≫ ω.inv.app (op C.U)) h
    refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (ω.hom_inv_id_app (op C.U))).trans (Category.comp_id _))).symm.trans
        (e.trans (Category.assoc _ _ _))
  exact HomologicalComplex.congr_hom h' n

local notation "upN" => ComplexShape.embeddingUpNat

/-- Characterizing lemma for `chartDiagramIso`: in degree `n` it is `chartCochains`, up to the
identifications of the terms of a complex extended by zero. -/
theorem chartDiagramIso_f (n : ℕ) :
    ((reindex A (Chart.toPresentation (f := X.structureMap))).map
      ((presentationCochains N k).extendXIso upN (i := n) rfl).inv) ≫
      (chartDiagramIso X.structureMap N k).hom.hom.f (n : ℤ) =
      (chartCochains X.structureMap N k).hom.f n ≫
        ((normalizedCochains (completedLevels X.structureMap N k)).extendXIso upN
          (i := n) rfl).inv := by
  let F := reindex A (Chart.toPresentation (f := X.structureMap))
  let K := presentationCochains N k
  let φ := (chartCochains X.structureMap N k).hom
  have h : (upN).f n = (n : ℤ) := rfl
  have he : F.map (K.extendXIso upN h).inv =
      (((F.mapHomologicalComplex _).obj K).extendXIso upN h).inv ≫
        (HomologicalComplex.mapHomologicalComplexExtendIso F K upN).hom.f (n : ℤ) := by
    rw [HomologicalComplex.mapHomologicalComplexExtendIso_hom_f F K upN h, Iso.inv_hom_id_assoc]
  change F.map (K.extendXIso upN h).inv ≫
    ((HomologicalComplex.mapHomologicalComplexExtendIso F K upN).inv ≫
      HomologicalComplex.extendMap φ upN).f (n : ℤ) = _
  rw [he, HomologicalComplex.comp_f, HomologicalComplex.extendMap_f φ upN h, Category.assoc,
    ← Category.assoc ((HomologicalComplex.mapHomologicalComplexExtendIso F K upN).hom.f (n : ℤ)),
    ← HomologicalComplex.comp_f, Iso.hom_inv_id, HomologicalComplex.id_f, Category.id_comp,
    Iso.inv_hom_id_assoc]

private theorem assemble {D : Type*} [Category* D] {P P' Z Z' W W' Y Y' : D} (x : P ≅ P')
    (z : Z ≅ Z') (w : W ≅ W') {y : Y' ⟶ Y} {a : P ⟶ Y} {c : P ⟶ Z} {d : Z ⟶ W} {e : W ⟶ Y}
    {u : P' ⟶ Y'} {s : P' ⟶ Z'} {v : Z' ⟶ W'} {t : W' ⟶ Y'} (e₁ : a = x.hom ≫ u ≫ y)
    (e₂ : x.inv ≫ c = s ≫ z.inv) (e₃ : d = z.hom ≫ v ≫ w.inv) (e₄ : e = w.hom ≫ t ≫ y)
    (e₅ : u = s ≫ v ≫ t) : a = c ≫ d ≫ e := by
  rw [Iso.inv_comp_eq] at e₂
  subst e₁ e₂ e₃ e₄ e₅
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

-- The two maps from a presentation complex to the affine complexes, in all degrees.
private theorem square_f (i : ℤ) (C : Chart X.structureMap) :
    ((HomologicalComplex.extendMap
      ((NatTrans.mapHomologicalComplex
        ((Presentation.projection (A ⧸ G.I)).lanAdjunction (ModuleCat.{u} A)).unit (.up ℕ)).app
          (presentationCochains N k)) upN ≫
     (HomologicalComplex.mapHomologicalComplexExtendIso
       (reindex A (Presentation.projection (A ⧸ G.I)))
       (smoothCochains N k) upN).hom).f i).app
        ((Chart.toPresentation (f := X.structureMap)).obj C) =
      ((chartDiagramIso X.structureMap N k).hom.hom.f i).app C ≫
        ((chartsToAffine X.structureMap (completedLevels X.structureMap N k)).hom.f i).app C ≫
        ((HomologicalComplex.extendMap (affineTransport N k X) upN ≫
          (HomologicalComplex.mapHomologicalComplexExtendIso
            (reindex A (toSmoothAlgebra X.structureMap)) (smoothCochains N k) upN).hom).f i).app
              (op C.U) := by
  let D := (Chart.toPresentation (f := X.structureMap)).obj C
  let K := presentationCochains N k
  by_cases hi : ∃ n : ℕ, (upN).f n = i
  · obtain ⟨n, rfl⟩ := hi
    have h : (upN).f n = (n : ℤ) := rfl
    have e₁ := NatTrans.congr_app (extend_f (reindex A (Presentation.projection (A ⧸ G.I)))
      (smoothCochains N k) ((NatTrans.mapHomologicalComplex
        ((Presentation.projection (A ⧸ G.I)).lanAdjunction (ModuleCat.{u} A)).unit
          (.up ℕ)).app K) n) D
    have e₂ := NatTrans.congr_app (chartDiagramIso_f N k X n) C
    have e₃ := chartsToAffine_app X.structureMap (completedLevels X.structureMap N k) C n
    have e₄ := NatTrans.congr_app (extend_f (reindex A (toSmoothAlgebra X.structureMap))
      (smoothCochains N k) (affineTransport N k X) n) (op C.U)
    have e₅ := unit_transport N k X n C
    exact assemble (((evaluation _ (ModuleCat.{u} A)).obj D).mapIso (K.extendXIso upN h))
      (((evaluation _ (ModuleCat.{u} A)).obj C).mapIso
        ((normalizedCochains (completedLevels X.structureMap N k)).extendXIso upN h))
      (((evaluation _ (ModuleCat.{u} A)).obj (op C.U)).mapIso
        ((((Chart.toAffineEtale X.structureMap).lan.mapHomologicalComplex (.up ℕ)).obj
          (normalizedCochains (completedLevels X.structureMap N k))).extendXIso upN h))
      e₁ e₂ e₃ e₄ e₅
  · have hz : IsZero ((K.extend upN).X i) := K.isZero_extend_X upN i (by
      intro n hn
      exact hi ⟨n, hn⟩)
    exact (((evaluation _ (ModuleCat.{u} A)).obj D).map_isZero hz).eq_of_src _ _

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. On the affine étale charts of `X` the map from the
presentations to the big étale hypersheaf is the map of the charts to the affine complex of the
small site, followed by the comparison `smallToBigUnit` of the two étale sites. -/
theorem presentationToEtale_charts :
    (reindex A (Chart.toPresentation (f := X.structureMap))).mapCochainComplexPlus.map
        (presentationToEtale N k) =
      (chartDiagramIso X.structureMap N k).hom ≫
        chartsToAffine X.structureMap (completedLevels X.structureMap N k) ≫
        (restrictToPresentations X.structureMap).mapCochainComplexPlus.map
          (smallToBigUnit N k X) := by
  refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun i =>
    NatTrans.ext (funext fun C => ?_))
  let D := (Chart.toPresentation (f := X.structureMap)).obj C
  let η := ((bigEtaleUnit N k).hom.f i).app D.R
  have h := congrArg (· ≫ η) (square_f N k X i C)
  exact h.trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))

-- The two étale units agree on the small site.
private theorem unit_identity {C D E D' : Type*} [Category* C] [Category* D] [Category* E]
    [Category* D'] (a : C ⥤ D) (b : D ⥤ C) (F : C ⥤ E) (L : D ⥤ D') (H : D' ⥤ E)
    (η : 𝟭 C ⟶ a ⋙ b) (τ : b ⋙ F ⟶ L ⋙ H) {U V : C} (i : U ⟶ V) {T : D} (t : a.obj U ⟶ T)
    [IsIso (L.map (a.map i))] [IsIso (τ.app T)] :
    F.map i ≫ F.map (η.app V) ≫ τ.app (a.obj V) ≫ H.map (inv (L.map (a.map i))) ≫
      (H.map (L.map t) ≫ inv (τ.app T)) = F.map (η.app U ≫ b.map t) := by
  have e₁ : F.map i ≫ F.map (η.app V) = F.map (η.app U) ≫ F.map (b.map (a.map i)) :=
    (F.map_comp i (η.app V)).symm.trans
      ((congrArg F.map (η.naturality i)).trans (F.map_comp _ _))
  have e₂ : F.map (b.map (a.map i)) ≫ τ.app (a.obj V) =
      τ.app (a.obj U) ≫ H.map (L.map (a.map i)) := τ.naturality (a.map i)
  have e₃ : F.map (b.map t) ≫ τ.app T = τ.app (a.obj U) ≫ H.map (L.map t) := τ.naturality t
  rw [← Category.assoc (F.map i), e₁, Category.assoc,
    ← Category.assoc (F.map (b.map (a.map i))), e₂, Category.assoc,
    ← Category.assoc (H.map (L.map (a.map i))), ← H.map_comp, IsIso.hom_inv_id, H.map_id,
    Category.id_comp, ← Category.assoc (τ.app (a.obj U)), ← e₃, Category.assoc,
    IsIso.hom_inv_id, Category.comp_id, ← F.map_comp]

-- Adapted from the private computation of the units in `SmoothSiteEtalePullback`.
private theorem units : DerivedCategory.Plus.Q.map
      ((restrictToPresentations (A := A) X.structureMap).mapCochainComplexPlus.map
        (smallToBigUnit N k X)) ≫ bigToSmallCharts N k X =
      DerivedCategory.Plus.Q.map
        ((restrictToPresentations (A := A) X.structureMap).mapCochainComplexPlus.map
          (affineToDerivedSections X.structureMap (completedLevels X.structureMap N k))) := by
  let J := Scheme.AffineEtale.topology X.scheme
  let R := sheafToPresheaf J (ModuleCat.{u} A) ⋙ restrictToPresentations (A := A) X.structureMap
  let S := etaleSheafComplex X.structureMap N k
  have hi := smallToBigUnit_isIso N k X
  have ht := isIso_Q_toInjectiveModel S
  have hu := isIso_unit_injectiveModel R S
  exact unit_identity (presheafToSheaf J (ModuleCat.{u} A)).mapCochainComplexPlus
    (sheafToPresheaf J (ModuleCat.{u} A)).mapCochainComplexPlus
    ((restrictToPresentations (A := A) X.structureMap).mapCochainComplexPlus ⋙
      DerivedCategory.Plus.Q) DerivedCategory.Plus.Q R.rightDerivedFunctorPlus
    (sheafificationAdjunction J (ModuleCat.{u} A)).unit.mapCochainComplexPlus
    R.rightDerivedFunctorPlusUnit (smallToBigUnit N k X) (toInjectiveModel S)

/-- Paper: Complete Theorem II.3.5.1.2, p. 187. On the charts of `X` the map of the presentations to
the big étale hypersheaf agrees with the map of the charts to the derived sections on the small
étale site, which defines `C_A^fac(X) → C_A^et(X)`. -/
theorem presentationToEtale_small :
    DerivedCategory.Plus.Q.map
        ((reindex A (Chart.toPresentation (f := X.structureMap))).mapCochainComplexPlus.map
          (presentationToEtale N k)) ≫ bigToSmallCharts N k X =
      DerivedCategory.Plus.Q.map (chartDiagramIso X.structureMap N k).hom ≫
        DerivedCategory.Plus.Q.map (chartsToDerivedSections X.structureMap N k) := by
  let q := DerivedCategory.Plus.Q (C := Chart X.structureMap ⥤ ModuleCat.{u} A)
  let a := (chartDiagramIso X.structureMap N k).hom
  let c := chartsToAffine X.structureMap (completedLevels X.structureMap N k)
  let R := (restrictToPresentations (A := A) X.structureMap).mapCochainComplexPlus
  let i := R.map (smallToBigUnit N k X)
  let j := R.map (affineToDerivedSections X.structureMap (completedLevels X.structureMap N k))
  have h₁ : q.map ((reindex A (Chart.toPresentation
      (f := X.structureMap))).mapCochainComplexPlus.map (presentationToEtale N k)) =
      q.map a ≫ q.map c ≫ q.map i :=
    (congrArg q.map (presentationToEtale_charts N k X)).trans
      ((q.map_comp _ _).trans (congrArg (_ ≫ ·) (q.map_comp _ _)))
  have h₂ : q.map (chartsToDerivedSections X.structureMap N k) = q.map c ≫ q.map j :=
    q.map_comp c j
  have h₃ : q.map i ≫ bigToSmallCharts N k X = q.map j := units N k X
  refine (congrArg (· ≫ bigToSmallCharts N k X) h₁).trans ?_
  refine Eq.trans ?_ (congrArg (q.map a ≫ ·) h₂).symm
  exact (Category.assoc _ _ _).trans (congrArg (q.map a ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg (q.map c ≫ ·) h₃)))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The map from the derived limit over all smooth tests
of `X` to `C_A^fac(X)`: restrict to the affine étale charts, and use the comparison of
Lemma II.2.1.2.1 chosen in `facToEt`. It is defined before completion. -/
@[expose] def testsToSite : (testLimit X).obj (beforeCompletion N k) ⟶
    siteCohomology X.structureMap N k :=
  (limitPullback A (SmoothChart.ofEtale X.structureMap)).app
    ((reindex A (SmoothChart.toPresentation X.structureMap)).mapCochainComplexPlus.obj
      (beforeCompletion N k)) ≫
  (derivedLimit A (Chart X.structureMap)).map
    (DerivedCategory.Plus.Q.map (chartDiagramIso X.structureMap N k).hom) ≫
  ((comparison_natural N k).choose X.structureMap).inv

private theorem paste_triangle {C : Type*} [Category* C] {T T' S S' P D E F : C} {t : T ⟶ T'}
    {v : T ⟶ S} {v' : T' ⟶ S'} {w : S ⟶ S'} {a : S ⟶ P} (e : F ≅ P) {c : P ⟶ D} {b : S' ⟶ D}
    {z : D ⟶ E} (h₁ : w ≫ b = a ≫ c) (h₂ : t ≫ v' = v ≫ w) :
    (v ≫ a ≫ e.inv) ≫ e.hom ≫ c ≫ z = t ≫ v' ≫ b ≫ z := by
  rw [← Category.assoc t, h₂, Category.assoc v w, ← Category.assoc w, h₁]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. The maps from the smooth tests to the two sites are
compatible with `C_A^fac(X) → C_A^et(X)`, before completion. -/
theorem testsToSite_facToEt :
    testsToSite N k X ≫ facToEt X.structureMap N k = testsToEtale N k X := by
  have hi := etaleToPresentations_isIso X.structureMap N k
  let K := (reindex A (SmoothChart.toPresentation X.structureMap)).mapCochainComplexPlus
  let v := limitPullback A (SmoothChart.ofEtale X.structureMap)
  let Λ := derivedLimit A (Chart X.structureMap)
  let e := (comparison_natural N k).choose X.structureMap
  let a := Λ.map (DerivedCategory.Plus.Q.map (chartDiagramIso X.structureMap N k).hom)
  let c := Λ.map (DerivedCategory.Plus.Q.map (chartsToDerivedSections X.structureMap N k))
  let b := Λ.map (bigToSmallCharts N k X)
  let z := inv (etaleToPresentations X.structureMap N k)
  let w := Λ.map (DerivedCategory.Plus.Q.map
    ((reindex A (Chart.toPresentation (f := X.structureMap))).mapCochainComplexPlus.map
      (presentationToEtale N k)))
  have h₁ : w ≫ b = a ≫ c := (Λ.map_comp _ _).symm.trans
    ((congrArg Λ.map (presentationToEtale_small N k X)).trans (Λ.map_comp _ _))
  have h₂ : (testLimit X).map (presentationToEtale N k) ≫ v.app _ = v.app _ ≫ w :=
    v.naturality (K.map (presentationToEtale N k))
  exact paste_triangle e h₁ h₂

end Square

section Affine

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

-- Pull the labels of a terminal chart back to every chart and adjoin them.
private theorem exists_enlargement (C : Chart f) (hC : IsTerminal C.U) :
    ∃ (t : Chart f ⥤ Chart f) (a : 𝟭 _ ⟶ t) (b : (Functor.const _).obj C ⟶ t),
      b.app C = a.app C ∧ ∀ P : ∀ {D E : Chart f}, (D ⟶ E) → Prop,
        (∀ (U : X.AffineEtale) (V V' : GeneratingSet f U) (g : V ⟶ V'),
          P ((GeneratingSet.toChart U).map g)) → ∀ D, P (a.app D) := by
  classical
  let W (D : Chart f) := D.V ∪ C.V.image (hC.from D.U).left.unop
  have sub (D : Chart f) : D.V ⊆ W D := Finset.subset_union_left
  have gen (D : Chart f) : Function.Surjective (MvPolynomial.eval₂Hom (chartScalars f D.U)
      (Subtype.val : W D → D.U.left.unop)) := by
    intro y
    obtain ⟨x, rfl⟩ := D.generates y
    exact ⟨MvPolynomial.rename (fun i : D.V => (⟨i.val, sub D i.property⟩ : W D)) x,
      MvPolynomial.eval₂Hom_rename _ _ _ _⟩
  let t : Chart f ⥤ Chart f :=
    { obj D := ⟨D.U, W D, gen D⟩
      map := fun {D E} g => ⟨g.base, by
        intro v hv
        rcases Finset.mem_union.mp hv with h | h
        · exact sub E (g.labels v h)
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
        apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨x, hx, ?_⟩
        exact ConcreteCategory.congr_hom
          (congrArg (fun l : E.U ⟶ C.U => l.left.unop)
            (hC.hom_ext (hC.from E.U) (g.base ≫ hC.from D.U))) x⟩
      map_id _ := Chart.Hom.ext rfl
      map_comp _ _ := Chart.Hom.ext rfl }
  let a : 𝟭 _ ⟶ t :=
    { app D := ⟨𝟙 D.U, fun _ hx => sub D hx⟩
      naturality D E g := Chart.Hom.ext ((Category.id_comp g.base).trans
        (Category.comp_id g.base).symm) }
  let b : (Functor.const _).obj C ⟶ t :=
    { app D := ⟨hC.from D.U, fun _ hx => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)⟩
      naturality _ _ _ := Chart.Hom.ext (hC.hom_ext _ _) }
  exact ⟨t, a, b, Chart.Hom.ext (hC.hom_ext _ _), fun P h D =>
    h D.U ⟨D.V, D.generates⟩ ⟨W D, gen D⟩ (homOfLE (sub D))⟩

section

variable [Smooth f] (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes)

-- On a terminal chart the projection of the derived limits of both diagrams is an isomorphism
-- after completion.
private theorem projection_source (C : Chart f) (hC : IsTerminal C.U) :
    IsIso ((completeAtPrime G p).map ((limitProjection A C).app
      ((reindex A (Chart.toPresentation (f := f))).mapCochainComplexPlus.obj
        (beforeCompletion N k)))) := by
  obtain ⟨t, a, b, hb, ha⟩ := exists_enlargement f C hC
  have h := completion_projection_isIso N p a b hb (cechDiagram f N k) (fun D =>
    ha (fun g => IsIso ((Residue.reduction G p).map (DerivedCategory.Q.map
      ((cechDiagram f N k).obj.asFunctor.map g))))
      (fun U _ _ g => Fractions.DividedPower.generators f N k U p g) D)
  let B := completeAtPrime G p
  let i := chartDiagramIso f N k
  have e := (B.map_comp _ _).symm.trans ((congrArg B.map
    ((limitProjection A C).naturality i.hom)).trans (B.map_comp _ _))
  have h₁ : IsIso (B.map ((DerivedCategory.Plus.Q ⋙ derivedLimit A (Chart f)).map i.hom)) :=
    inferInstance
  have h₂ : IsIso (B.map (((valueAt A (Chart f) C).mapCochainComplexPlus ⋙
    DerivedCategory.Plus.Q).map i.hom)) := inferInstance
  exact (isIso_comp_right_iff _ _).mp ((congrArg IsIso e).mp (IsIso.comp_isIso' h₁ h))

omit [Smooth f] in
include N in
private theorem projection_target (C : Chart f) (hC : IsTerminal C.U)
    (K : CochainComplex.Plus (X.AffineEtaleᵒᵖ ⥤ ModuleCat.{u} A)) :
    IsIso ((completeAtPrime G p).map ((limitProjection A C).app
      ((restrictToPresentations f).mapCochainComplexPlus.obj K))) := by
  obtain ⟨t, a, b, hb, ha⟩ := exists_enlargement f C hC
  refine completion_projection_isIso N p a b hb _ (fun D => ?_)
  have h : IsIso ((Chart.toAffineEtale f).map (a.app D)) :=
    ha (fun g => IsIso ((Chart.toAffineEtale f).map g))
      (fun U _ _ _ => inferInstanceAs (IsIso (𝟙 (op U)))) D
  have h' : IsIso (K.obj.asFunctor.map ((Chart.toAffineEtale f).map (a.app D))) := inferInstance
  exact (Residue.reduction G p).map_isIso (DerivedCategory.Q.map
    (K.obj.asFunctor.map ((Chart.toAffineEtale f).map (a.app D))))

end

end Affine

section Pointwise

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes)

attribute [local instance] SmoothOver.smooth

section Cancellation

variable {C D : Type*} [Category* C] [Category* D]

private theorem middle_isIso {P Q R S : C} {a : P ⟶ Q} {b : Q ⟶ R} {c : R ⟶ S}
    (h : IsIso (a ≫ b ≫ c)) (ha : IsIso a) (hc : IsIso c) : IsIso b :=
  (isIso_comp_right_iff b c).mp ((isIso_comp_left_iff a (b ≫ c)).mp h)

private theorem left_isIso (F : C ⥤ D) {P Q R S : C} {w : P ⟶ Q} {b : Q ⟶ S} {a : P ⟶ R}
    {c : R ⟶ S} (h : w ≫ b = a ≫ c) (ha : IsIso (F.map a)) (hb : IsIso (F.map b))
    (hc : IsIso (F.map c)) : IsIso (F.map w) := by
  have e : F.map w ≫ F.map b = F.map a ≫ F.map c := by rw [← F.map_comp, h, F.map_comp]
  exact (isIso_comp_right_iff _ (F.map b)).mp ((congrArg IsIso e).mpr (IsIso.comp_isIso' ha hc))

private theorem right_isIso (F : C ⥤ D) {P Q R S : C} {w : P ⟶ Q} {b : Q ⟶ S} {a : P ⟶ R}
    {c : R ⟶ S} (h : w ≫ b = a ≫ c) (ha : IsIso (F.map a)) (hb : IsIso (F.map b))
    (hw : IsIso (F.map w)) : IsIso (F.map c) := by
  have e : F.map w ≫ F.map b = F.map a ≫ F.map c := by rw [← F.map_comp, h, F.map_comp]
  exact (isIso_comp_left_iff (F.map a) _).mp ((congrArg IsIso e).mp (IsIso.comp_isIso' hw hb))

end Cancellation

section

variable (X : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I))))

-- The restriction of `presentationToEtale` to the charts of `X` is a completed isomorphism on the
-- derived limit: this is the first equivalence of (II.3.7.1.10) for `X`.
private theorem charts_isIso : IsIso ((completeAtPrime G p).map
    ((derivedLimit A (Chart X.structureMap)).map (DerivedCategory.Plus.Q.map
      ((reindex A (Chart.toPresentation (f := X.structureMap))).mapCochainComplexPlus.map
        (presentationToEtale N k))))) := by
  let Λ := derivedLimit A (Chart X.structureMap)
  let B := completeAtPrime G p
  have h₀ := etaleToPresentations_isIso X.structureMap N k
  have hf := completeAtPrime_facToEt_isIso X.structureMap N k p
  let e := (comparison_natural N k).choose X.structureMap
  let c := Λ.map (DerivedCategory.Plus.Q.map (chartsToDerivedSections X.structureMap N k))
  have hc : IsIso (B.map c) :=
    right_isIso B (facToEt_comp_etaleToPresentations X.structureMap N k)
      (B.map_isIso e.hom) (B.map_isIso _) hf
  have hb : IsIso (Λ.map (bigToSmallCharts N k X)) :=
    middle_isIso (bigToEtale_isIso N k X) (bigEtaleLimit_restrict_isIso N k X)
      (IsIso.inv_isIso (f := etaleToPresentations X.structureMap N k))
  exact left_isIso (Λ ⋙ B) (presentationToEtale_small N k X)
    ((Λ ⋙ B).map_isIso (DerivedCategory.Plus.Q.map (chartDiagramIso X.structureMap N k).hom))
    (@Functor.map_isIso _ _ _ _ _ _ B _ hb) hc

private theorem reduction_chart (C : Chart X.structureMap) (hC : IsTerminal C.U) :
    IsIso ((Residue.reduction G p).map (DerivedCategory.Q.map
      ((((evaluation _ (ModuleCat.{u} A)).obj
        ((Chart.toPresentation (f := X.structureMap)).obj C)).mapHomologicalComplex _).map
          (presentationToEtale N k).hom))) := by
  let B := completeAtPrime G p
  let g := (reindex A (Chart.toPresentation (f := X.structureMap))).mapCochainComplexPlus.map
    (presentationToEtale N k)
  have h₁ := projection_source X.structureMap N k p C hC
  have h₂ := projection_target X.structureMap N p C hC
    ((reindex A (toSmoothAlgebra X.structureMap)).mapCochainComplexPlus.obj
      (bigEtaleSections N k))
  have h₃ := charts_isIso N k p X
  have h : IsIso (B.map (((valueAt A (Chart X.structureMap) C).mapCochainComplexPlus ⋙
      DerivedCategory.Plus.Q).map g)) :=
    right_isIso B ((limitProjection A C).naturality g) h₁ h₂ h₃
  exact reduction_isIso_of_completion p _ h

end

private def whole_terminal (R : Type u) [CommRing R] :
    IsTerminal (AffineEtale.whole (CommRingCat.of R)) := by
  let U := AffineEtale.whole (CommRingCat.of R)
  have : IsIso U.hom := inferInstanceAs (IsIso (𝟙 (Spec (CommRingCat.of R))))
  refine IsTerminal.ofUniqueHom (fun V =>
    MorphismProperty.CostructuredArrow.homMk (Spec.preimage V.hom).op trivial
      ((Category.comp_id _).trans (Spec.map_preimage _))) ?_
  intro V m
  apply MorphismProperty.CostructuredArrow.Hom.ext
  apply Quiver.Hom.unop_inj
  apply Spec.map_injective
  apply (cancel_mono U.hom).mp
  exact (Foundations.ChartSite.EtaleChart.affineEtale_w m).trans
    ((Category.comp_id _).trans (Spec.map_preimage _)).symm

-- Every presentation is the one of a terminal chart on the spectrum of its algebra.
private theorem exists_whole_chart (P : Presentation (A ⧸ G.I)) :
    ∃ (X : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I)))) (C : Chart X.structureMap),
      Nonempty (IsTerminal C.U) ∧
        Nonempty ((Chart.toPresentation (f := X.structureMap)).obj C ≅ P) := by
  let R := P.R
  let f := Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R.ring))
  have hs : Smooth f := (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (show (algebraMap (A ⧸ G.I) R.ring).Smooth from RingHom.smooth_algebraMap.mpr R.property)
  let X : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I))) := ⟨Over.mk f, hs⟩
  let U := AffineEtale.whole (CommRingCat.of R.ring)
  have ea : chartScalars X.structureMap U = algebraMap (A ⧸ G.I) R.ring := by
    refine congrArg CommRingCat.Hom.hom (Spec.map_injective ?_ :
      CommRingCat.ofHom (chartScalars X.structureMap U) =
        CommRingCat.ofHom (algebraMap (A ⧸ G.I) R.ring))
    exact (chartScalars_map X.structureMap U).trans (Category.id_comp f)
  let C : Chart X.structureMap := ⟨U, P.V, by rw [ea]; exact P.generates⟩
  let _ : Algebra (A ⧸ G.I) U.left.unop := (chartScalars X.structureMap U).toAlgebra
  refine ⟨X, C, ⟨whole_terminal R.ring⟩, ⟨
    { hom := ⟨ObjectProperty.homMk (CommAlgCat.ofHom
        { RingHom.id R.ring with commutes' := RingHom.congr_fun ea }), fun _ h => h⟩
      inv := ⟨ObjectProperty.homMk (CommAlgCat.ofHom
        { RingHom.id R.ring with commutes' := RingHom.congr_fun ea.symm }), fun _ h => h⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }⟩⟩

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206 (proof). For every presentation `(R, V)` of a
smooth `A₀`-algebra the map from `C_{H_A,V}(R)` to the derived sections over `Spec R` of the big
étale hypersheaf is an equivalence modulo `I` and `p`. No crystallinity of the prism is assumed. -/
theorem presentationToEtale_reduction (P : Presentation (A ⧸ G.I)) :
    IsIso ((Residue.reduction G p).map (DerivedCategory.Q.map
      ((((evaluation _ (ModuleCat.{u} A)).obj P).mapHomologicalComplex _).map
        (presentationToEtale N k).hom))) := by
  obtain ⟨X, C, ⟨hC⟩, ⟨i⟩⟩ := exists_whole_chart P
  let F := DerivedCategory.Q ⋙ Residue.reduction G p
  let K := (beforeCompletion N k).obj.asFunctor
  let M := ((reindex A (Presentation.projection (A ⧸ G.I))).mapCochainComplexPlus.obj
    (bigEtaleSections N k)).obj.asFunctor
  let t : K ⟶ M :=
    HomologicalComplex.complexOfFunctorsToFunctorToComplex.map (presentationToEtale N k).hom
  have h₁ : IsIso (F.map (K.map i.hom)) := (F.mapIso (K.mapIso i)).isIso_hom
  have h₂ : IsIso (F.map (M.map i.hom)) := (F.mapIso (M.mapIso i)).isIso_hom
  exact right_isIso F (t.naturality i.hom).symm h₁ h₂ (reduction_chart N k p X C hC)

variable (X : SmoothOver (Spec (CommRingCat.of (A ⧸ G.I))))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. For `X` smooth over `A₀` the map from the derived
limit over all smooth tests of `X` to `C_A^et(X)` is an isomorphism after derived
`(p, I)`-completion. -/
theorem completeAtPrime_testsToEtale_isIso :
    IsIso ((completeAtPrime G p).map (testsToEtale N k X)) := by
  let B := completeAtPrime G p
  have h := completion_derivedLimit_isIso N p
    ((reindex A (SmoothChart.toPresentation X.structureMap)).mapCochainComplexPlus.map
      (presentationToEtale N k))
    fun T => presentationToEtale_reduction N k p T.presentation
  have h' := bigToEtale_isIso N k X
  exact (congrArg IsIso (B.map_comp ((testLimit X).map (presentationToEtale N k))
    (bigToEtale N k X))).mpr (IsIso.comp_isIso' h (@Functor.map_isIso _ _ _ _ _ _ B _ h'))

/-- Paper: Complete Theorem II.3.7.1.4, p. 205. For `X` smooth over `A₀` the map from the derived
limit over all smooth tests of `X` to `C_A^fac(X)` is an isomorphism after derived
`(p, I)`-completion. -/
theorem completeAtPrime_testsToSite_isIso :
    IsIso ((completeAtPrime G p).map (testsToSite N k X)) := by
  let B := completeAtPrime G p
  have h₁ := completeAtPrime_facToEt_isIso X.structureMap N k p
  have h₂ := completeAtPrime_testsToEtale_isIso N k p X
  have e := (B.map_comp _ _).symm.trans (congrArg B.map (testsToSite_facToEt N k X))
  exact (isIso_comp_right_iff _ (B.map (facToEt X.structureMap N k))).mp
    ((congrArg IsIso e).mpr h₂)

end Pointwise

end Masullo.ADIV.CompletedEtaleComparison
