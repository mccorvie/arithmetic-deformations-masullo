module

public import Masullo.PartI.Chapter3.EtaleFrames.BEAlgebraToDerivedCAlg_Folds
public import Masullo.PartI.Chapter3.EtaleFrames.BEAlgebraToDerivedCAlg_Descent
public import Masullo.PartI.Chapter3.EtaleFrames.GlobalBEComparisonClosure

/-!
# From the strict global comparisons to diagrams of coherent algebras

The product computation is unconditional. The remaining results use
a lift of the BE diagram with specified singleton, over the rings indicated.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.CAlgEndpoint

open CategoryTheory Limits Opposite SSet HomologicalComplex
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab Masullo.ADII.Higher Masullo.ADII.Scholze
open Masullo.Complete.CrystallineSite CrystallineSite.Comparison
open Masullo.Complete.Globalisation Masullo.Complete.Crystals PairedSite RawSitePullback
open PrimePower PrimePower.SiteProduct PrimePower.CosimplicialCup TaylorNatural SiteMultiplication
open IAlgebra QOmegaAlgebra TaylorGlobal
open DerivedCategory (Q)
open scoped Simplicial TensorProduct
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "Sm" => smoothRings.FullSubcategory
local notation "Sch" => Descent.smoothSchemes.FullSubcategory
local notation "Sp" => TaylorNatural.smoothSpec.rightOp
local notation "X(" B ")" => TaylorNatural.smoothSpec.obj (op B)
local notation "RH" => CommRingCat.of Habiro
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "RS" => CommRingCat.of Sh
local notation "CA" => ChainAlgebra RH
local notation "BEF" => realizationBEFunctor RH

section Products
open External MonoidalCategory

/-- Paper: Complete I.2.1.2.1, pp. 55–56, c4. The cochain operation
used for the binary fold computes the prescribed site product. -/
theorem siteCup (Y : Sch) (p q : ℤ)
    {a : (siteBEAlgebra Y).X.homology p} {b : (siteBEAlgebra Y).X.homology q}
    {x : (siteBEAlgebra Y).X.X p} {y : (siteBEAlgebra Y).X.X q}
    (hx : Represents (X := (siteBEAlgebra Y).X) a x)
    (hy : Represents (X := (siteBEAlgebra Y).X) b y) :
    ∃ z : (siteBEAlgebra Y).X.homology (p+q),
      Represents (X := (siteBEAlgebra Y).X) z ((cup (siteBEAlgebra Y)).f (p+q)
        (ιTensorObj (siteBEAlgebra Y).X (siteBEAlgebra Y).X p q _ rfl (x ⊗ₜ[Habiro] y))) ∧
      siteRealizedClass Y (p+q) z = cupH (μsite Y) p q
        (siteRealizedClass Y p a) (siteRealizedClass Y q b) := by
  refine ⟨_, ?_, siteBE_product Y p q a b⟩
  erw [cup_apply]
  exact (siteBEAlgebra Y).product_rep p q hx hy

end Products

variable (H : Lift RH) (L : Lift RS)

/-- Paper: Complete I.2.1.2.1, pp. 55–56. The affine comparison is an
equivalence in the algebra quasicategory with the prescribed underlying map. -/
theorem chartAffine (B : Sm) (hs : ChartResolutionWith X(B) (model X(B)) True) :
    ∃ j : chartBEAlgebra X(B) ⟶ affineBEFunctor.obj B,
      ((nerve.edgeMk j).map H.functor).IsEquivalence ∧
      (siteBarIso X(B)).inv ≫ H.onComplexes (geometricBEMap X(B)) ≫
        H.onComplexes j ≫ (affineBarIso B).hom = (rawChartAffineIso B).hom := by
  obtain ⟨j, hj, e⟩ := chartAffineBE_of_split B hs
  exact ⟨j, (H.equivalence_iff _).mpr hj, by rw [H.onComplexes_eq, H.onComplexes_eq, e]⟩

/-- Paper: Complete I.3.2.1.4, pp. 84–85. Both global cospans are
equivalences on the entire categories of covers and smooth affines. -/
theorem globalModels {P : DiscreteModel} (T : Totalization P) :
    ∃ (G : Descent.GlobalModel T)
      (C : Descent.Coveredᵒᵖ ⥤ IAlgebra) (u : Descent.baseScheme.op ⋙ G.value ⟶ C)
      (v : Descent.coverDiagram ⋙ T.total ⟶ C)
      (D : Sm ⥤ IAlgebra) (l : (Sp) ⋙ G.value ⟶ D) (r : algebraFunctor T ⟶ D),
      (mapTransformation L.functor (Functor.whiskerRight u completedBEFunctor)).IsEquivalence ∧
      (mapTransformation L.functor (Functor.whiskerRight v completedBEFunctor)).IsEquivalence ∧
      (mapTransformation H.functor (Functor.whiskerRight u restrictedBEFunctor)).IsEquivalence ∧
      (mapTransformation H.functor (Functor.whiskerRight v restrictedBEFunctor)).IsEquivalence ∧
      (mapTransformation L.functor (Functor.whiskerRight l completedBEFunctor)).IsEquivalence ∧
      (mapTransformation L.functor (Functor.whiskerRight r completedBEFunctor)).IsEquivalence ∧
      (mapTransformation H.functor (Functor.whiskerRight l restrictedBEFunctor)).IsEquivalence ∧
      (mapTransformation H.functor (Functor.whiskerRight r restrictedBEFunctor)).IsEquivalence ∧
      ∀ Y : Sch, Nonempty ((forgetDerived Sh L.operators L.localizes).obj
        ((diagram L.functor).obj (completedBEFunctor.obj (G.value.obj (op Y)))) ≅
          Descent.etaleSections Y cochains) := by
  obtain ⟨G,C,u,v,D,l,r,a,b,e⟩ := completedBE_models T
  exact ⟨G,C,u,v,D,l,r, L.equivalence_of_components _ (fun X ↦ (a X).1),
    L.equivalence_of_components _ (fun X ↦ (a X).2.1),
    H.equivalence_of_components _ (fun X ↦ (a X).2.2.1),
    H.equivalence_of_components _ (fun X ↦ (a X).2.2.2),
    L.equivalence_of_components _ (fun B ↦ (b B).1),
    L.equivalence_of_components _ (fun B ↦ (b B).2.1),
    H.equivalence_of_components _ (fun B ↦ (b B).2.2.1),
    H.equivalence_of_components _ (fun B ↦ (b B).2.2.2),
    fun Y ↦ ⟨L.underlyingIso.app _ ≪≫ (e Y).some⟩⟩

section Taylor
local notation "Res" => Functor.mapDerivedCategory (ModuleCat.restrictScalars taylor)
local notation "ResA" => IAlgebra.presentation.functor ⋙ restrictTaylor
local notation "Poly" => RelativeTotal.tensorTower RelativeTotal.polynomialTower
local notation "hs" => algebraMap S Sh h
local notation "V" => underlying ⋙ Q ⋙ Res
/-- Paper: Complete I.3.5.1.1, p. 98. Both legs of the Taylor comparison,
and the underlying completion unit for the same resolution and tower. -/
theorem taylorMaps {P : DiscreteModel} (T : Totalization P) :
    let K := algebraFunctor T
    ∃ (C : Sm ⥤ CA) (w : C ⟶ habiroAlgebraFunctor) (Y : Sm ⥤ IAlgebra) (r : Y ⟶ K)
      (η : C ⟶ Y ⋙ ResA) (b : K ⋙ underlying ⋙ Q ≅ qOmegaSh) (a : K ⋙ V ≅ qOmega)
      (D : ℕᵒᵖ ⥤ Sm ⥤ IAlgebra) (π : (Functor.const ℕᵒᵖ).obj Y ⟶ D),
      a = Functor.isoWhiskerRight b (Res) ≪≫ qOmegaSh_restrict_iso ∧
      IsHomotopyLimitCone (diagramEquivalences weakEquivalences Sm) π ∧
      (∀ (n : ℕ) B I i,
        let p := ((presentation.functor.map ((π.app (op n)).app B)).app I).f i
        Function.Surjective p ∧ ∀ x, p x = 0 ↔ ∃ y, x = (hs)^n • y) ∧
      (mapTransformation H.functor (Functor.whiskerRight w (BEF))).IsEquivalence ∧
      (mapTransformation L.functor (Functor.whiskerRight r completedBEFunctor)).IsEquivalence ∧
      (mapTransformation H.functor (Functor.whiskerRight r restrictedBEFunctor)).IsEquivalence ∧
      ∀ B : Sm,
        IsIso ((Poly).map (H.onComplexes ((BEF).map (η.app B)))) ∧
        H.onComplexes ((BEF).map ((η ≫ Functor.whiskerRight r (ResA)).app B)) ≫
          (restrictedComparison (K.obj B)).hom ≫ a.hom.app B =
        H.onComplexes ((BEF).map (w.app B)) ≫ (singletonDerived (habiroAlgebraFunctor.obj B)).inv ≫
          habiroAlgebraToCohomology.app B ≫ taylorCompletionUnit.app (habiroCohomology.obj B) := by
  intro K
  obtain ⟨C,w,Y,r,η,b,a,D,π,e,hπ,hq,hB⟩ := affineBETaylor T
  refine ⟨C,w,Y,r,η,b,a,D,π,e,hπ,hq, H.equivalence_of_components _ (fun B ↦ (hB B).1),
    L.equivalence_of_components _ (fun B ↦ (hB B).2.1),
    H.equivalence_of_components _ (fun B ↦ (hB B).2.2.1), fun B ↦ ?_⟩
  simp only [Lift.onComplexes_eq]
  exact (hB B).2.2.2

end Taylor

section Frobenius
local notation "Cos" => SimplexCategory ⥤ (CommAlgCat Sh : Type 1)
local notation "E" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh)
local notation "Qh" => E ⋙ Q
local notation "Norm" => Affine.normalization ⋙ E
local notation "Rw(" G ")" => Functor.obj (Functor.whiskeringRight SimplexCategory _ _) G
local notation "Tw(" σ ")" => Rw(restrictAlg σ)
local notation "Rs(" σ ")" => ModuleCat.restrictScalars σ
local notation "Real" => completedBEFunctor ⋙ BEAlgebra.forget RS ⋙ Q

/-- Paper: Complete I.3.5.2.2, p. 101, c2. The underlying maps of
the two algebra arrows give prime completion and semilinear Frobenius. -/
theorem frobeniusMaps {M : DiscreteModel} (T : Totalization M) (p : Nat.Primes) :
    let σ := qPow (p : ℕ)
    let D := Affine.commonFunctor ⋙ Rw(primeCompletionFunctor p)
    let Dσ := D ⋙ Tw(σ)
    let K := D ⋙ T.total
    let Kσ := Dσ ⋙ T.total
    ∃ (F : Frobenius p) (η : algebraFunctor T ⋙ completedBEFunctor ⟶ K ⋙ completedBEFunctor)
      (φ : K ⋙ completedBEFunctor ⟶ Kσ ⋙ completedBEFunctor)
      (u : Tw(σ) ⋙ Affine.normalization ≅ Affine.normalization ⋙
        Functor.mapHomologicalComplex (Rs(σ)) (ComplexShape.up ℕ))
      (τ : T.total ⋙ Real ≅ (Norm) ⋙ Q),
      (∀ (C : Cos) (n : ℕ) (x : (normalize (C ⋙ restrictAlg σ)).X n),
        ((u.hom.app C).f n x).val = (x.val : C.obj ⦋n⦌)) ∧
      ∀ A : Sm,
        η.app A = completedBEFunctor.map (T.total.map (toCompletedCommon p A)) ∧
        φ.app A = completedBEFunctor.map (F.onTotalization T A) ∧
        L.onComplexes (η.app A) ≫ τ.hom.app (D.obj A) =
          τ.hom.app (Affine.common A) ≫ qOmegaShIsoCochains.inv.app A ≫ qOmegaShToPrimeCompletion p A ∧
        L.onComplexes (φ.app A) ≫ τ.hom.app (Dσ.obj A) ≫ (Qh).map (u.hom.app (D.obj A)) ≫
          Q.map (HomologicalComplex.mapHomologicalComplexExtendIso
            (Rs(σ)) (normalize (D.obj A)) ComplexShape.embeddingUpNat).hom ≫
          (Rs(σ)).mapDerivedCategoryFactors.inv.app
            ((normalize (D.obj A)).extend ComplexShape.embeddingUpNat) =
          τ.hom.app (D.obj A) ≫ qOmegaShFrobenius F A := by
  intro σ D Dσ K Kσ
  obtain ⟨F,η,φ,u,τ,hu,he⟩ := completedBE_frobenius T p
  refine ⟨F,η,φ,u,τ,hu,fun A ↦ ?_⟩
  simp only [Lift.onComplexes_eq]
  exact he A

end Frobenius

end Masullo.Complete.EInfinity.CAlgEndpoint
