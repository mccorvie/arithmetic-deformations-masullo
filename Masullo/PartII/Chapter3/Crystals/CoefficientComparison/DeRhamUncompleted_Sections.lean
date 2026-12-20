module

public import Masullo.PartII.Chapter3.Crystals.CompletedCrystalsUncompleted
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparisonUncompleted
public import Masullo.PartII.Chapter2.UncompletedCrystals.EtaleDeRham
public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_Precision
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusComparisons
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import StacksFrontier.CategoryTheory.Abelian.RightDerivedPostcompose
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Sites.LeftExact
import Masullo.PartII.Chapter2.Crystals.CartesianEquivalence
public import Masullo.Foundations.ChartSite.FibreAcyclicity
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction.Affine
import Masullo.PartII.Chapter3.Crystals.CompletedCrystals.Lifts
import Mathlib.RingTheory.TensorProduct.Quotient

import StacksFrontier.Algebra.Homology.DerivedCategory.InverseLimitHelpers
import StacksFrontier.Homology.DerivedCategory.InverseSystem.Rlim
import Mathlib.Algebra.Category.Grp.AB
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction.Precision

/-!
# Derived sections of completed coefficients on whole charts

The sections of finite coefficients are acyclic on each affine étale object.
The Mittag-Leffler argument passes this to the completed coefficient sheaf.
Restriction to whole charts then computes derived global sections. Finally
the counit of the truncation equivalence identifies the tower of chart values
with the finite scalar extensions of the crystal's stratification.
-/

noncomputable section
namespace Masullo.ADIV.UncompletedCoefficientComparison.ChartComparison
open AlgebraicGeometry CategoryTheory Limits Opposite Masullo.PartII.Chapter2 CompletionBridge
open AdicComparison ChartDescent
open scoped AlgebraicGeometry TensorProduct
attribute [local instance] HasDerivedCategory.standard
universe u

section
open ModuleCat
variable {A : Type u} [CommRing A]

private def unitIso {R S : CommRingCat.{u}} (e : R ≅ S) (M : ModuleCat.{u} R)
    (a : A →+* R) (b : A →+* S) (h : e.hom.hom.comp a = b) :
    (restrictScalars a).obj M ≅ (restrictScalars b).obj ((extendScalars e.hom.hom).obj M) := by
  let T := extendRestrictScalarsAdj e.hom.hom
  have : (restrictScalars.{u} e.hom.hom).IsEquivalence :=
    inferInstanceAs (restrictScalars.{u} e.commRingCatIsoToRingEquiv.toRingHom).IsEquivalence
  have := T.isEquivalence_left_of_isEquivalence_right
  exact (restrictScalars a).mapIso (asIso (T.unit.app M)) ≪≫
    (restrictScalarsComp' a e.hom.hom b h.symm).symm.app _

end

local notation "Cart(" R ")" => ObjectProperty.FullSubcategory (FiniteCartesian R)
section
variable {C D : Type*} [Category* C] [Category* D] {R : Cᵒᵖ ⥤ CommRingCat.{u}}
  {S : Dᵒᵖ ⥤ CommRingCat.{u}} {A : Type u} [CommRing A]

private def scalarIso (a : Foundations.ChartSite.ScalarAction A (R ⋙ forget₂ _ RingCat))
    (b : Foundations.ChartSite.ScalarAction A (S ⋙ forget₂ _ RingCat)) (V : Dᵒᵖ ⥤ Cᵒᵖ)
    (e : V ⋙ R ≅ S) (h : ∀ i, (e.hom.app i).hom.comp (a.hom (V.obj i)) = b.hom i) :
    ObjectProperty.ι (FiniteCartesian R) ⋙ a.presheaf ⋙
        (Functor.whiskeringLeft _ _ _).obj V ≅
      changeSystem V e.hom ⋙ ObjectProperty.ι (FiniteCartesian S) ⋙ b.presheaf := by
  refine NatIso.ofComponents (fun M => NatIso.ofComponents (fun i =>
    unitIso (e.app i) (M.obj.obj (V.obj i)) _ _ (h i)) ?_) ?_
  · intro i j g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (changeSystem_gen V e.hom M g x).symm
  · intro M L g
    apply NatTrans.ext
    funext i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (AdicComparison.map_gen (e.hom.app i).hom (g.hom.app (V.obj i)) x).symm
end

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice)
local notation "Site" => EtaleChart f N k
local notation "Pairs" => Chart f × SimplexCategory
local notation "Fact" => ℕ+ᵒᵈ
local notation "Grid" => Index f × Fact
local notation "Powers" => (ℕ+ᵒᵈ)ᵒᵖᵒᵖ
local notation "Finite" => finiteRings f N k
local notation "Whole" => wholeWithPrecision f N k
local notation "Rings" => siteQuotients f N k
local notation "Crystals" => ObjectProperty.FullSubcategory (IsCompletedCrystal f N k)

/-- Scalar actions on the finite quotient rings. -/
@[expose] public def finiteAction : Foundations.ChartSite.ScalarAction A
    ((Finite) ⋙ forget₂ CommRingCat RingCat) where
  hom i := algebraMap A ((finiteAlgebras f N k).obj i.unop.unop)
  map {_ _} g := RingHom.ext ((finiteAlgebras f N k).map g.unop.unop).hom.commutes

/-- The scalar action induced by the quotient algebras. -/
@[expose] public def action : Foundations.ChartSite.ScalarAction A
    ((Rings) ⋙ forget₂ CommRingCat RingCat) where
  hom i := algebraMap A ((coefficientQuotient G.I).obj
    ((siteAlgebras f N k).obj (op i.unop.1),i.unop.2.unop))
  map {_ _} g := RingHom.ext (((coefficientQuotient G.I).map
    (X := ((siteAlgebras f N k).obj _,_)) (Y := ((siteAlgebras f N k).obj _,_))
    ((siteAlgebras f N k).map g.unop.1.op,g.unop.2.unop)).hom.commutes)

private theorem whole_scalars (i : Gridᵒᵖᵒᵖ) :
    ((wholeRingComparison_exists f N k).choose.hom.app i).hom.comp
        ((action f N k).hom ((Whole).op.obj i)) = (finiteAction f N k).hom i := by
  let e := (wholeRingComparison_exists f N k).choose.app i
  let W := op ((wholeDiagram f N k).obj (op i.unop.unop.1))
  let B := (levelFunctor f N k).obj i.unop.unop.1
  apply RingHom.ext
  intro a
  apply (ConcreteCategory.bijective_of_isIso e.inv).injective
  refine (ConcreteCategory.congr_hom e.hom_inv_id _).trans ?_
  have h := (wholeRingComparison_exists f N k).choose_spec i (algebraMap A B a)
  refine Eq.trans ?_ h.symm
  exact congrArg (Ideal.Quotient.mk (coefficientIdeal G.I (siteAlgebra f N k W) i.unop.unop.2))
    (RingHom.congr_fun (Foundations.ChartSite.EtaleChart.scalars_whole
      (levelFunctor f N k) i.unop.unop.1) a)

/-- Move the power coordinate to the last position. -/
@[expose] public def swapOrders : Powers × Index f ⥤ Gridᵒᵖᵒᵖ :=
  CategoryTheory.Prod.swap _ _ ⋙ (𝟭 (Index f)).prod (opOpEquivalence (Fact)).functor ⋙
    (opOpEquivalence (Grid)).inverse

/-- Read a diagram as a tower of diagrams on the factorial charts. -/
@[expose] public def curryLevels :
    (Gridᵒᵖᵒᵖ ⥤ ModuleCat.{u} A) ⥤ Powers ⥤ Index f ⥤ ModuleCat.{u} A :=
  (Functor.whiskeringLeft _ _ _).obj (swapOrders f) ⋙ Functor.curry

/-- Underlying modules of a finite stratification at each precision. -/
@[expose] public def finiteValues : Cart(Finite) ⥤ Powers ⥤ Index f ⥤ ModuleCat.{u} A :=
  ObjectProperty.ι (FiniteCartesian (Finite)) ⋙ (finiteAction f N k).presheaf ⋙ curryLevels f

private def gridValues : Crystals ⥤ Powers ⥤ Index f ⥤ ModuleCat.{u} A :=
  (IsCompletedCrystal f N k).ι ⋙ (action f N k).presheaf ⋙
    (Functor.whiskeringLeft _ _ _).obj (Whole).op ⋙ curryLevels f

private def evaluated : gridValues f N k ≅ evaluateCrystal f N k ⋙ finiteValues f N k :=
  Functor.isoWhiskerRight (Functor.isoWhiskerLeft
    (ObjectProperty.ιOfLE (show IsCompletedCrystal f N k ≤ FiniteCartesian (Rings)
      from fun _ h => h.1)) (scalarIso (action f N k) (finiteAction f N k)
        (Whole).op (wholeRingComparison_exists f N k).choose (whole_scalars f N k))) (curryLevels f)

-- The action on the factorial site first displayed as a family of presheaves.
/-- Organize affine sections by crystal and then by coefficient power. -/
@[expose] public def onSite : Crystals ⥤ Powers ⥤ (Site)ᵒᵖ ⥤ ModuleCat.{u} A :=
  (IsCompletedCrystal f N k).ι ⋙ (action f N k).presheaf ⋙
    (Functor.whiskeringLeft _ _ _).obj
      (CategoryTheory.Prod.swap Powers (Site)ᵒᵖ ⋙ (prodOpEquiv (Site) (Fact)ᵒᵖ).inverse) ⋙ Functor.curry

private def wholeFunctor : Index f ⥤ (Site)ᵒᵖ :=
  (opOpEquivalence _).inverse ⋙ (wholeDiagram f N k).op

private def raw : Crystals ⥤ Powers ⥤ Index f ⥤ ModuleCat.{u} A :=
  onSite f N k ⋙ (Functor.whiskeringRight _ _ _).obj
    ((Functor.whiskeringLeft _ _ _).obj (wholeFunctor f N k))

private def readGrid : raw f N k ≅ gridValues f N k := by
  refine NatIso.ofComponents (fun F => NatIso.ofComponents (fun m =>
    NatIso.ofComponents (fun i => Iso.refl _) ?_) ?_) ?_
  · intro i j g
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · intro m n a
    apply NatTrans.ext
    funext i
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    let W := EtaleChart.whole N k i
    let D := (action f N k).presheaf.obj F.obj
    exact congrArg (fun g : W ⟶ W => D.map (X := op (W,m.unop)) (Y := op (W,n.unop))
      (Quiver.Hom.op (g,a.unop))) (wholeMap_id f N k i).symm
  · intro F L b
    apply NatTrans.ext
    funext m
    apply NatTrans.ext
    funext i
    exact (Category.comp_id _).trans (Category.id_comp _).symm

private def readFinite :
    (Functor.curry.obj (Functor.uncurry.obj (onSite f N k))) ⋙
        (Functor.whiskeringRight _ _ _).obj
          ((Functor.whiskeringLeft _ _ _).obj (wholeFunctor f N k)) ≅
      evaluateCrystal f N k ⋙ finiteValues f N k :=
  Functor.isoWhiskerRight (Functor.currying.unitIso.symm.app (onSite f N k)) _ ≪≫
    readGrid f N k ≪≫ evaluated f N k

/-- The completed modules of a stratification, computed on its finite scalar extensions. -/
@[expose] public def completedValues :
    Cart(completedQuotients f N k) ⥤ Pairs ⥤ ModuleCat.{u} A :=
  truncateStratification f N k ⋙ finiteValues f N k ⋙ Precision.both (Pairs) A

private def identify [Smooth f] (hc : G.IsICrystalline) :
    (Functor.curry.obj (Functor.uncurry.obj (onSite f N k))) ⋙
      (Functor.whiskeringRight _ _ _).obj
        ((Functor.whiskeringLeft _ _ _).obj (wholeFunctor f N k)) ⋙
          Precision.both (Pairs) A ≅
    crystalStratification f N k hc ⋙ completedValues f N k := by
  have := truncateStratification_isEquivalence f N k hc
  let e := (truncateStratification f N k).asEquivalence
  exact Functor.isoWhiskerRight (readFinite f N k) (Precision.both (Pairs) A) ≪≫
    Functor.isoWhiskerLeft (evaluateCrystal f N k)
      (Functor.isoWhiskerRight e.counitIso.symm (finiteValues f N k ⋙ Precision.both (Pairs) A))

local notation "J" => EtaleChart.topology f N k

private def levels : Crystals × Powers ⥤ (Site)ᵒᵖ ⥤ ModuleCat.{u} A :=
  Functor.uncurry.obj (onSite f N k)

private theorem sheaf (p : Crystals × Powers) :
    Presheaf.IsSheaf J ((levels f N k).obj p) :=
  Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u})
    (p.1.property.2 (OrderDual.ofDual p.2.unop.unop))

private def completion : Crystals ⥤ Sheaf J (ModuleCat.{u} A) :=
  Functor.curry.obj (ObjectProperty.lift (Presheaf.IsSheaf J) (levels f N k) (sheaf f N k)) ⋙ lim

attribute [local instance 2000] Foundations.ChartSite.instHasSheafifyModule
  Foundations.ChartSite.instHasLimitsModule Foundations.ChartSite.instGrothendieckSheaf
attribute [local instance 2000] CategoryTheory.IsGrothendieckAbelian.hasExt

private def reduced : Crystals ⥤ DerivedCategory (ModuleCat.{u} (A ⧸ G.I)) :=
  completion f N k ⋙ DerivedCategory.Plus.singleFunctor (Sheaf J (ModuleCat.{u} A)) 0 ⋙ derivedGlobalSections A J ⋙
    reduceToBase G.I

end Masullo.ADIV.UncompletedCoefficientComparison.ChartComparison

namespace Masullo.ADIV.UncompletedCoefficientComparison.ChartComparison
open CategoryTheory Limits Opposite
universe u
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] HasDerivedCategory.standard

-- Adapted from StacksFrontier's mapCyclesIsoClean and the proof of 0BKY.
private def dru1972_cycles {C D : Type _} [Category C] [Category D] [Abelian C] [Abelian D]
    (S : ShortComplex C) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [Limits.PreservesLimit (Limits.parallelPair S.g 0) F] :
    (S.map F).cycles ≅ F.obj S.cycles :=
  (S.map F).cyclesIsoKernel ≪≫ (Limits.PreservesKernel.iso F S.g).symm ≪≫
    (F.mapIso S.cyclesIsoKernel).symm

/-- Compatibility of `dru1972_cycles` with `iCycles`: it intertwines the cycle inclusions. -/
private theorem dru1972_cycles_hom_iCycles {C D : Type _} [Category C] [Category D] [Abelian C] [Abelian D]
    (S : ShortComplex C) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [Limits.PreservesLimit (Limits.parallelPair S.g 0) F] :
    (dru1972_cycles S F).hom ≫ F.map S.iCycles = (S.map F).iCycles := by
  have hRHS : (S.map F).iCycles
      = (S.map F).cyclesIsoKernel.hom ≫ Limits.kernel.ι ((S.map F).g) := by
    rw [(S.map F).cyclesIsoKernel_hom, Limits.kernel.lift_ι]
  rw [hRHS]
  unfold dru1972_cycles
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Category.assoc]
  rw [← F.map_comp]
  rw [show S.cyclesIsoKernel.inv ≫ S.iCycles = Limits.kernel.ι S.g from by
    rw [S.cyclesIsoKernel_inv]; simp [ShortComplex.liftCycles_i]]
  congr 1
  rw [Iso.inv_comp_eq, Limits.PreservesKernel.iso_hom]
  exact (Limits.kernelComparison_comp_ι S.g F).symm

section
variable {C : Type*} [Category* C] [Abelian C] {ι : Type*} (G : ι → C ⥤ Ab.{u})
  [∀ i, (G i).Additive] [∀ i, PreservesFiniteLimits (G i)]
  [∀ i, PreservesLimitsOfShape (Discrete ℕ) (G i)]

private theorem dru1972_exact
    (detect : ∀ {X Y : C} (f : X ⟶ Y), (∀ i, Epi ((G i).map f)) → Epi f)
    (S : ShortComplex C) (hS : ∀ i, (S.map (G i)).Exact) : S.Exact := by
  rw [ShortComplex.exact_iff_epi_toCycles]
  apply detect
  intro i
  have : Epi (S.map (G i)).toCycles := (hS i).epi_toCycles
  have heq : (G i).map S.toCycles = (S.map (G i)).toCycles ≫ (dru1972_cycles S (G i)).hom := by
    apply (cancel_mono ((G i).map S.iCycles)).mp
    simp only [Category.assoc, dru1972_cycles_hom_iCycles, ShortComplex.toCycles_i,
      ← (G i).map_comp]
    rfl
  rw [heq]
  infer_instance

variable [HasProductsOfShape ℕ C]

-- Use the cokernel clause of Stacks 07KW, as in MilnorAmplitude.
private theorem dru1972_epiDelta (T : ℕᵒᵖ ⥤ Ab.{u})
    (h : ∀ {i j} (g : i ⟶ j), Function.Surjective (T.map g)) : Epi (Rlim.delta T) := by
  have hT : (T ⋙ forget Ab.{u}).IsMittagLeffler :=
    Functor.isMittagLeffler_of_surjective _ (fun {_ _} g => h g)
  obtain ⟨RF, α, -, -, -, hML, -, -, -, hcoker, -⟩ :=
    Rlim.lim_hasRightDerivedFunctor_and_computations.{u}
  obtain ⟨e⟩ := hcoker T
  exact (Preadditive.epi_iff_isZero_cokernel _).2 (e.isZero_iff.1 (hML T hT))

private theorem dru1972_epiSeq (F : ℕᵒᵖ ⥤ C) [HasLimit F] (i : ι)
    (h : Epi (Rlim.delta (F ⋙ G i))) :
    Epi ((G i).map (inverseLimitSequence F).g) := by
  let G := G i
  have hdiff : Epi (Pi.lift (fun n : ℕ => Pi.π (fun n : ℕ => (F ⋙ G).obj ⟨n⟩) n -
      Pi.π (fun n : ℕ => (F ⋙ G).obj ⟨n⟩) (n + 1) ≫
        (F ⋙ G).map (homOfLE (Nat.le_succ n)).op)) := by
    rw [← Rlim.delta_eq_lift (F ⋙ G)]
    exact h
  have : Epi (G.map (inverseLimitSequence F).g ≫
      piComparison G (fun n : ℕ => F.obj ⟨n⟩)) := by
    rw [map_inverseLimitSequence_g]
    change Epi (piComparison G _ ≫ Pi.lift (fun n : ℕ =>
      Pi.π (fun n : ℕ => (F ⋙ G).obj ⟨n⟩) n -
        Pi.π (fun n : ℕ => (F ⋙ G).obj ⟨n⟩) (n + 1) ≫
          (F ⋙ G).map (homOfLE (Nat.le_succ n)).op))
    exact epi_comp' inferInstance hdiff
  exact (epi_comp_iff_of_isIso _ (piComparison G (fun n : ℕ => F.obj ⟨n⟩))).mp inferInstance

variable [EnoughInjectives C]

private theorem dru1972_prod
    (detect : ∀ {X Y : C} (f : X ⟶ Y), (∀ i, Epi ((G i).map f)) → Epi f)
    (M : ℕ → C) (hcoh : ∀ i n p, 0 < p → IsZero (((G i).rightDerived p).obj (M n)))
    (i : ι) (p : ℕ) (hp : 0 < p) :
    IsZero (((G i).rightDerived p).obj (∏ᶜ M)) := by
  let I := fun n => InjectiveResolution.of (M n)
  let J : InjectiveResolution (∏ᶜ M) :=
    CategoryTheory.productInjectiveResolution M I fun q hq =>
      dru1972_exact G detect _ fun j =>
        (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
          (isZero_homology_mapHomologicalComplex_productResolution
            (G j) M I q (fun n => hcoh j n q hq))
  exact (isZero_homology_mapHomologicalComplex_productResolution
    (G i) M I p (fun n => hcoh i n p hp)).of_iso (J.isoRightDerivedObj (G i) p)

private theorem dru1972_tower
    (detect : ∀ {X Y : C} (f : X ⟶ Y), (∀ i, Epi ((G i).map f)) → Epi f)
    (F : ℕᵒᵖ ⥤ C) [HasLimit F]
    (hf : ∀ i n, (G i).rightAcyclic (F.obj n))
    (hs : ∀ i, ∀ {m n : ℕᵒᵖ} (g : m ⟶ n), Function.Surjective ((F ⋙ G i).map g))
    (i : ι) : (G i).rightAcyclic (limit F) := by
  have hδ (j : ι) := dru1972_epiSeq G F j (dru1972_epiDelta _ (hs j))
  have hS : (inverseLimitSequence F).ShortExact :=
    { exact := (inverseLimitSequence_exact_and_mono F).1
      mono_f := (inverseLimitSequence_exact_and_mono F).2
      epi_g := detect _ hδ }
  have hprod := dru1972_prod G detect (fun n : ℕ => F.obj (op n))
    (fun j n => (CategoryTheory.rightAcyclic_iff_isZero_rightDerived _ _).mp (hf j (op n))) i
  exact (CategoryTheory.rightAcyclic_iff_isZero_rightDerived _ _).mpr
    (CategoryTheory.isZero_rightDerived_kernel (G i) _ hS (hδ i) hprod hprod)

end
end Masullo.ADIV.UncompletedCoefficientComparison.ChartComparison

namespace Masullo.ADIV.UncompletedCoefficientComparison.ChartComparison
open AlgebraicGeometry CategoryTheory Limits Opposite
open Masullo.PartII.Chapter2
open scoped AlgebraicGeometry TensorProduct
universe u

section BaseChange

-- Over a quotient R/I, base extension to B/IB still computes B ⊗[R] M.
private theorem dru1866_tensor {R B : Type u} [CommRing R] [CommRing B]
    (i : R →+* B) (J : Ideal R) (K : Ideal B) (hk : J.map i = K)
    (j : (R ⧸ J) →+* (B ⧸ K)) (hj : ∀ x, j (Ideal.Quotient.mk J x) = Ideal.Quotient.mk K (i x))
    (M : ModuleCat.{u} (R ⧸ J)) (P : ModuleCat.{u} (B ⧸ K))
    (t : M ⟶ (ModuleCat.restrictScalars j).obj P)
    (ht : IsIso (((ModuleCat.extendRestrictScalarsAdj j).homEquiv _ _).symm t)) :
    letI := i.toAlgebra
    let L := (ModuleCat.restrictScalars (Ideal.Quotient.mk J)).obj M
    ∃ e : B ⊗[R] L ≃+ P, ∀ b (m : M), e (b ⊗ₜ[R] (show L from m)) =
      (Ideal.Quotient.mk K b) • (show P from t m) := by
  let := i.toAlgebra
  let := j.toAlgebra
  let : Module R M := Module.compHom M (Ideal.Quotient.mk J)
  have : IsScalarTower R (R ⧸ J) M :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let a : (B ⧸ J.map (algebraMap R B)) ≃ₐ[R ⧸ J] (B ⧸ K) :=
    AlgEquiv.ofCommutes (Ideal.quotEquivOfEq hk) fun z => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact (hj x).symm
  let d := Algebra.TensorProduct.quotIdealMapEquivQuotTensor B J
  let l := (d.symm.trans a).toLinearEquiv
  have hl (b : B) : l (1 ⊗ₜ[R] b) = Ideal.Quotient.mk K b :=
    congrArg a (d.symm_apply_apply (Ideal.Quotient.mk _ b))
  obtain ⟨e, he⟩ := DiagonalChart.scalar_extension_tmul j t ht
  let u := (TensorProduct.comm R B M).toAddEquiv
  let v := (TensorProduct.AlgebraTensorModule.cancelBaseChange R (R ⧸ J) (R ⧸ J) M B).symm
  let w := (l.lTensor M).trans (TensorProduct.comm (R ⧸ J) M (B ⧸ K))
  refine ⟨u.trans (v.toAddEquiv.trans (w.toAddEquiv.trans e.toAddEquiv)), fun b m => ?_⟩
  exact (congrArg (fun z => e (z ⊗ₜ[R ⧸ J] m)) (hl b)).trans (he _ _)

end BaseChange

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice)
local notation "Site" => EtaleChart f N k
local notation "Crystals" => ObjectProperty.FullSubcategory (IsCompletedCrystal f N k)
local notation "Prec" => ℕ+ᵒᵈ
local notation "Levels" => (ℕ+ᵒᵈ)ᵒᵖ
local notation "D" => levelFunctor f N k
local notation "Rings" => siteQuotients f N k
local notation "Coef" => levels f N k

section Surjective

private theorem dru1866_surj (F : Crystals) {V W : Site} (g : V ⟶ W)
    (hg : Function.Surjective g.pullback) {m n : Prec} (v : m ⟶ n) :
    Function.Surjective (F.obj.map (X := op (W, op m)) (Y := op (V, op n)) (Quiver.Hom.op (g, v.op))) := by
  apply CoefficientReduction.restriction_surjective F.property.1
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨b, hb⟩ := hg x
  exact ⟨Ideal.Quotient.mk _ b, congrArg (Ideal.Quotient.mk _) hb⟩

private theorem dru1866_power (F : Crystals) (W : Site) {m n : Levelsᵒᵖ} (v : m ⟶ n) :
    Function.Surjective (((Coef).map (X := (F, m)) (Y := (F, n)) (𝟙 F, v)).app (op W)) :=
  dru1866_surj f N k F (𝟙 W) Function.surjective_id v.unop.unop

end Surjective

section OnAffines

open Masullo.Foundations.ChartSite (fibreQC fibreQCSection fibreQCSection_map fibreQC_tensor)

variable {R : CommRingCat.{u}} (M : ModuleCat.{u} R) (Q : (Spec R).AffineEtaleᵒᵖ ⥤ Ab.{u})
  (s : ∀ U : (Spec R).AffineEtale, U.left.unop → M → Q.obj (op U))

private theorem dru1866_component (U : (Spec R).AffineEtale)
    (hs : letI := (Spec.preimage U.hom).hom.toAlgebra
          ∃ e : U.left.unop ⊗[R] M ≃+ Q.obj (op U), ∀ b x, e (b ⊗ₜ[R] x) = s U b x) :
    let B := U.left.unop
    let V := (Scheme.AffineEtale.Spec _).obj U
    let r := fun b x => fibreQCSection M V ((Scheme.ΓSpecIso B).inv b) x
    ∃ t : (fibreQC M).obj.obj (op V) ≅ Q.obj (op U),
      (∀ b x, t.hom (r b x) = s U b x) ∧
      ∀ (E : Ab.{u}) (p q : (fibreQC M).obj.obj (op V) ⟶ E),
        (∀ b x, p (r b x) = q (r b x)) → p = q := by
  let B := U.left.unop
  let f := Spec.preimage U.hom
  have : Etale U.hom := U.prop
  let := f.hom.toAlgebra
  obtain ⟨e, h⟩ := fibreQC_tensor M f U.hom (Spec.map_preimage _)
  obtain ⟨v, hv⟩ := hs
  let w : AddCommGrpCat.of (B ⊗[R] M) ≅ Q.obj (op U) := v.toAddCommGrpIso
  refine ⟨e.symm ≪≫ w, fun b x => ?_, fun E p q he => ?_⟩
  · exact (congrArg (fun z => w.hom (e.inv z)) (h b x).symm).trans
      ((congrArg w.hom (ConcreteCategory.congr_hom e.hom_inv_id _)).trans (hv b x))
  · apply (cancel_epi e.hom).mp
    apply AddCommGrpCat.hom_ext
    ext z
    induction (z : B ⊗[R] M) using TensorProduct.inductionOn with
    | add x y hx hy => exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans
        (map_add _ _ _).symm)
    | tmul b x => exact (congrArg p (h b x)).trans ((he b x).trans (congrArg q (h b x)).symm)

/-- Identify the sheaf associated to a module on the affine basis by
its sections on pure tensors and their restriction law. -/
public theorem tensorSectionsIso
    (hs : ∀ U : (Spec R).AffineEtale, letI := (Spec.preimage U.hom).hom.toAlgebra
          ∃ e : U.left.unop ⊗[R] M ≃+ Q.obj (op U), ∀ b x, e (b ⊗ₜ[R] x) = s U b x)
    (hn : ∀ {U W : (Spec R).AffineEtale} (g : W ⟶ U) (b : U.left.unop) (x : M),
      Q.map g.op (s U b x) = s W (g.left.unop b) x) :
    Nonempty ((Scheme.AffineEtale.Spec (Spec R)).op ⋙ (fibreQC M).obj ≅ Q) := by
  choose t ht hex using fun U => dru1866_component M Q s U (hs U)
  refine ⟨NatIso.ofComponents (fun U => t U.unop) ?_⟩
  intro U W g
  let u := (Scheme.AffineEtale.Spec _).map g.unop
  let p := g.unop.left.unop
  apply hex U.unop
  intro b x
  have h := fibreQCSection_map M u ((Scheme.ΓSpecIso U.unop.left.unop).inv b) x
  have h' : u.left.appTop ((Scheme.ΓSpecIso U.unop.left.unop).inv b) =
      (Scheme.ΓSpecIso W.unop.left.unop).inv (p b) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality p) b).symm
  rw [h'] at h
  refine (congrArg (t W.unop).hom h).trans ((ht W.unop (p b) x).trans ?_)
  exact (hn g.unop b x).symm.trans (congrArg (Q.map g) (ht U.unop b x)).symm

end OnAffines
end Masullo.ADIV.UncompletedCoefficientComparison.ChartComparison

namespace Masullo.Foundations.ChartSite
open AlgebraicGeometry CategoryTheory Opposite Limits
open Masullo.ADIV.UncompletedCoefficientComparison.ChartComparison
open scoped AlgebraicGeometry TensorProduct
open EtaleChart
universe u v

variable {A : Type u} [CommRing A] {I : Type v} [Category.{u} I]
variable (D : I ⥤ CommAlgCat.{u} A) [EssentiallySmall.{u} I]

attribute [local instance 2000] instHasSheafifyModule instHasLimitsModule instGrothendieckSheaf
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] CategoryTheory.IsGrothendieckAbelian.hasExt
attribute [local instance] HasDerivedCategory.standard

private theorem dru1866_acyclic (W : EtaleChart D)
    (X : Sheaf (topology D) (ModuleCat.{u} A))
    (M : ModuleCat.{u} (CommRingCat.of (D.obj W.index)))
    (h : let Q := (atIndex D W.index).op ⋙ X.obj ⋙ forget₂ (ModuleCat.{u} A) Ab.{u}
         ∃ s : ∀ U : (chartScheme D W.index).AffineEtale, U.left.unop → M → Q.obj (op U),
           (∀ U : (chartScheme D W.index).AffineEtale,
             letI := (Spec.preimage U.hom).hom.toAlgebra
             ∃ e : U.left.unop ⊗[D.obj W.index] M ≃+ Q.obj (op U), ∀ b x,
               e (b ⊗ₜ[D.obj W.index] x) = s U b x) ∧
           (∀ {U V : (chartScheme D W.index).AffineEtale} (g : V ⟶ U) (b : U.left.unop) (x : M),
             Q.map g.op (s U b x) = s V (g.left.unop b) x)) :
    ((sheafToPresheaf (topology D) (ModuleCat.{u} A) ⋙
      (evaluation _ _).obj (op W)) ⋙ forget₂ _ Ab.{u}).rightAcyclic X := by
  let i := W.index
  let S := chartScheme D i
  let F := (atIndex D i).sheafPushforwardContinuous (ModuleCat.{u} A)
    (Scheme.AffineEtale.topology _) (topology D)
  let e := Scheme.AffineEtale.sheafEquiv S (ModuleCat.{u} A)
  let G := sheafToPresheaf (Scheme.AffineEtale.topology S) (ModuleCat.{u} A) ⋙
    (Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{u} A) Ab.{u})
  let H := (Scheme.AffineEtale.sheafEquiv S Ab.{u}).inverse ⋙ sheafToPresheaf _ _
  let u : (F ⋙ G).obj X ≅ H.obj ((fibreTransfer D i).obj X) := G.mapIso (e.unitIso.app (F.obj X))
  obtain ⟨s, hs, hn⟩ := h
  obtain ⟨v⟩ := tensorSectionsIso M ((F ⋙ G).obj X) s hs hn
  exact chartSite_fibreTransfer_rightAcyclic D W X M (H.preimageIso (u.symm ≪≫ v.symm))

end Masullo.Foundations.ChartSite

namespace Masullo.ADIV.UncompletedCoefficientComparison.ChartComparison
open AlgebraicGeometry CategoryTheory Limits Opposite
open Masullo.PartII.Chapter2
open scoped AlgebraicGeometry TensorProduct
universe u

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice)
local notation "Site" => EtaleChart f N k
local notation "Crystals" => ObjectProperty.FullSubcategory (IsCompletedCrystal f N k)
local notation "Prec" => ℕ+ᵒᵈ
local notation "Levels" => (ℕ+ᵒᵈ)ᵒᵖ
local notation "D" => levelFunctor f N k
local notation "Rings" => siteQuotients f N k
local notation "Coef" => levels f N k

variable (C : Chart f) (a : SimplexCategory)
private theorem dru1933_all {r s : ℕ+} (h : s ≤ r) :
    Function.Surjective (Chart.levelMap N k (𝟙 C) (𝟙 a) h).hom := by
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨Ideal.Quotient.mk _ x, ?_⟩
  refine (Chart.levelMap_mk N k (𝟙 C) (𝟙 a) h x).trans
    (congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_))
  exact RingHom.congr_fun (N.renameLocalization_id (σ := C.Variables a.len)) x.val

section Fibre
variable (m : Levelsᵒᵖ)
private def dru1933_ideal (W : Site) : Ideal W.W.left.unop :=
  coefficientIdeal G.I (siteAlgebra f N k (op W)) m.unop.unop

private theorem dru1933_mapIdeal {U V : Site} (g : V ⟶ U) :
    (dru1933_ideal f N k m U).map g.pullback.hom = dru1933_ideal f N k m V := by
  exact (Ideal.map_map (f := EtaleChart.scalars N k U)
    (g := g.pullback.hom) (I := G.I ^ (OrderDual.ofDual m.unop.unop).val)).trans
    (congrArg (fun p => (G.I ^ (OrderDual.ofDual m.unop.unop).val).map p)
      (EtaleChart.scalars_comp g))

local notation "J" => dru1933_ideal f N k m

private def dru1933_mk (U : Site) : U.W.left.unop →+* ((Rings).obj (op (U, m.unop))) :=
  by
    let b := Ideal.Quotient.mk (J U)
    exact b

private def dru1933_mod (F : Crystals) (m : Levelsᵒᵖ) (U : Site) :
    ModuleCat.{u} ((Rings).obj (op (U, m.unop))) := by
  exact F.obj.obj (op (U, m.unop))

private def dru1933_arr {U V : Site} (g : V ⟶ U) :
    op (U,m.unop) ⟶ op (V,m.unop) := Quiver.Hom.op (g, 𝟙 _)

private def dru1933_s (F : Crystals) (m : Levelsᵒᵖ) {U V : Site} (g : V ⟶ U) (b : V.W.left.unop) (x : dru1933_mod f N k F m U) : dru1933_mod f N k F m V :=
  by
    let y : dru1933_mod f N k F m V := F.obj.map (dru1933_arr f N k m g) x
    exact dru1933_mk f N k m V b • y

private theorem dru1933_tmul (F : Crystals) (m : Levelsᵒᵖ) {U V : Site} (g : V ⟶ U) :
    letI := g.pullback.hom.toAlgebra
    let L := (ModuleCat.restrictScalars (dru1933_mk f N k m U)).obj (dru1933_mod f N k F m U)
    ∃ e : V.W.left.unop ⊗[U.W.left.unop] L ≃+ dru1933_mod f N k F m V,
      ∀ b (x : L), e (b ⊗ₜ[U.W.left.unop] x) = dru1933_s f N k F m g b x := by
  let j := ((Rings).map (dru1933_arr f N k m g)).hom
  let t := F.obj.map (dru1933_arr f N k m g)
  have ht := F.property.1.2 (dru1933_arr f N k m g)
  rw [chartPullback_eq] at ht
  exact dru1866_tensor g.pullback.hom (dru1933_ideal f N k m U) (dru1933_ideal f N k m V) (dru1933_mapIdeal f N k m g)
    j (fun _ => rfl) (dru1933_mod f N k F m U) (dru1933_mod f N k F m V) t ht

private theorem dru1933_s_res (F : Crystals) (m : Levelsᵒᵖ) {U V W : Site} (g : V ⟶ U) (h : W ⟶ V)
    (l : W ⟶ U) (eq : h ≫ g = l) (b : V.W.left.unop) (x : dru1933_mod f N k F m U) :
    F.obj.map (dru1933_arr f N k m h) (dru1933_s f N k F m g b x) =
      dru1933_s f N k F m l (h.pullback b) x := by
  have hw : dru1933_arr f N k m g ≫ dru1933_arr f N k m h = dru1933_arr f N k m l := by
    subst l
    apply Quiver.Hom.unop_inj
    exact Prod.ext rfl (Category.id_comp _)
  have he : F.obj.map (dru1933_arr f N k m h) (F.obj.map (dru1933_arr f N k m g) x) = F.obj.map (dru1933_arr f N k m l) x :=
    (F.obj.map_comp_apply (dru1933_arr f N k m g) (dru1933_arr f N k m h) x).symm.trans
      (congrArg (fun p : op (U,m.unop) ⟶ op (W,m.unop) => F.obj.map p x) hw)
  exact (F.obj.map_smul (dru1933_arr f N k m h) (dru1933_mk f N k m V b) (F.obj.map (dru1933_arr f N k m g) x)).trans
    (congrArg (fun z : dru1933_mod f N k F m W => dru1933_mk f N k m W (h.pullback b) • z) he)

private theorem dru1933_over (i : Index f) {U V : (chartScheme N k i).AffineEtale} (g : V ⟶ U) :
    (EtaleChart.atIndex N k i).map g ≫ EtaleChart.toWhole ((EtaleChart.atIndex N k i).obj U) =
      EtaleChart.toWhole ((EtaleChart.atIndex N k i).obj V) :=
  EtaleChart.hom_ext_of_open (inferInstanceAs (IsOpenImmersion (𝟙 (chartScheme N k i))))
    (Category.id_comp _)

private def dru1933_finite (F : Crystals) (m : Levelsᵒᵖ) : Sheaf (EtaleChart.topology f N k) (ModuleCat.{u} A) :=
  ⟨(Coef).obj (F,m), sheaf f N k (F,m)⟩

attribute [local instance 2000] Foundations.ChartSite.instHasSheafifyModule
  Foundations.ChartSite.instHasLimitsModule Foundations.ChartSite.instGrothendieckSheaf
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] CategoryTheory.IsGrothendieckAbelian.hasExt
attribute [local instance] HasDerivedCategory.standard

private theorem dru1933_finite_acyclic (F : Crystals) (m : Levelsᵒᵖ) (W : Site) :
    ((sheafToPresheaf (EtaleChart.topology f N k) (ModuleCat.{u} A) ⋙
      (evaluation _ _).obj (op W)) ⋙ forget₂ _ Ab.{u}).rightAcyclic
        (dru1933_finite f N k F m) := by
  let i := W.index
  let Y := EtaleChart.whole N k i
  let L : ModuleCat.{u} Y.W.left.unop :=
    (ModuleCat.restrictScalars (dru1933_mk f N k m Y)).obj (dru1933_mod f N k F m Y)
  let P : Sheaf (Foundations.ChartSite.EtaleChart.topology (D)) (ModuleCat.{u} A) :=
    dru1933_finite f N k F m
  let r (U : (chartScheme N k i).AffineEtale) : (EtaleChart.atIndex N k i).obj U ⟶ Y :=
    EtaleChart.toWhole _
  refine Foundations.ChartSite.dru1866_acyclic (D) W P L ?_
  refine ⟨fun U b x => dru1933_s f N k F m (r U) b x, fun U => ?_, ?_⟩
  · exact dru1933_tmul f N k F m (r U)
  · intro U V g b x
    exact dru1933_s_res f N k F m (r U) ((EtaleChart.atIndex N k i).map g)
      (r V) (dru1933_over f N k i g) b x

end Fibre

end Masullo.ADIV.UncompletedCoefficientComparison.ChartComparison

namespace Masullo.ADIV.UncompletedCoefficientComparison.ChartComparison
open AlgebraicGeometry CategoryTheory Limits Opposite
open Masullo.PartII.Chapter2
universe u
section Completion
attribute [local instance 2000] Foundations.ChartSite.instHasSheafifyModule
  Foundations.ChartSite.instHasLimitsModule Foundations.ChartSite.instGrothendieckSheaf
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] CategoryTheory.IsGrothendieckAbelian.hasExt
attribute [local instance] HasDerivedCategory.standard
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice)
local notation "Crystals" => ObjectProperty.FullSubcategory (IsCompletedCrystal f N k)
local notation "Levels" => (ℕ+ᵒᵈ)ᵒᵖ
local notation "J" => EtaleChart.topology f N k
local notation "Site" => EtaleChart f N k

private def dru1972_index : ℕᵒᵖ ≌ (ℕ+ᵒᵈ)ᵒᵖᵒᵖ :=
  ((orderDualEquivalence ℕ).symm.trans OrderIso.pnatIsoNat.symm.dual.equivalence).trans
    (opOpEquivalence _).symm

private theorem dru1972_detect {C : Type*} [Category* C] {K : GrothendieckTopology C}
    {Y Z : Sheaf K (ModuleCat.{u} A)} (b : Y ⟶ Z)
    (h : ∀ i : C, Epi (((forget₂ (ModuleCat.{u} A) Ab.{u})).map (b.hom.app (op i)))) : Epi b := by
  constructor
  intro W v w he
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext i
  apply ((forget₂ (ModuleCat.{u} A) Ab.{u})).map_injective
  have : Epi (((forget₂ (ModuleCat.{u} A) Ab.{u})).map (b.hom.app i)) := h i.unop
  apply (cancel_epi (((forget₂ (ModuleCat.{u} A) Ab.{u})).map (b.hom.app i))).mp
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun a : Y ⟶ W => ((forget₂ (ModuleCat.{u} A) Ab.{u})).map (a.hom.app i)) he

private theorem dru1972_posTower {B : Type*} [Category* B] [Abelian B]
    [EnoughInjectives B] [HasProductsOfShape ℕ B] {ι : Type*} (E : ι → B ⥤ Ab.{u})
    [∀ V, (E V).Additive] [∀ V, PreservesFiniteLimits (E V)]
    [∀ V, PreservesLimitsOfShape (Discrete ℕ) (E V)]
    (det : ∀ {Y Z : B} (b : Y ⟶ Z), (∀ V, Epi ((E V).map b)) → Epi b)
    (L : Levelsᵒᵖ ⥤ B) [HasLimit L] (h : ∀ V n, (E V).rightAcyclic (L.obj n))
    (s : ∀ V, ∀ {m n : Levelsᵒᵖ} (g : m ⟶ n), Function.Surjective ((L ⋙ E V).map g))
    (W : ι) : (E W).rightAcyclic (limit L) := by
  let d := dru1972_index.functor
  exact (E W).rightAcyclic.prop_of_iso (Functor.Initial.limitIso d L)
    (dru1972_tower E det (d ⋙ L) (fun V n => h V (d.obj n))
      (fun V {_ _} g => s V (d.map g)) W)

private theorem dru1972_completed_acyclic (F : Crystals) (W : Site) :
    ((sheafToPresheaf J (ModuleCat.{u} A) ⋙ (evaluation _ _).obj (op W)) ⋙
      (forget₂ (ModuleCat.{u} A) Ab.{u})).rightAcyclic ((completion f N k).obj F) := by
  let L : Levelsᵒᵖ ⥤ Sheaf J (ModuleCat.{u} A) :=
    (Functor.curry.obj (ObjectProperty.lift (Presheaf.IsSheaf J)
      (levels f N k) (sheaf f N k))).obj F
  let E (V : Site) : Sheaf J (ModuleCat.{u} A) ⥤ Ab.{u} :=
    (sheafToPresheaf J (ModuleCat.{u} A) ⋙ (evaluation (Site)ᵒᵖ (ModuleCat.{u} A)).obj (op V)) ⋙
      (forget₂ (ModuleCat.{u} A) Ab.{u})
  have det : ∀ {Y Z : Sheaf J (ModuleCat.{u} A)} (b : Y ⟶ Z), (∀ V : Site, Epi ((E V).map b)) → Epi b :=
    fun {_ _} b => dru1972_detect b
  have h : ∀ (V : Site) (n : Levelsᵒᵖ), (E V).rightAcyclic (L.obj n) :=
    fun V n => dru1933_finite_acyclic f N k F n V
  have s : ∀ V : Site, ∀ {m n : Levelsᵒᵖ} (g : m ⟶ n), Function.Surjective ((L ⋙ E V).map g) :=
    fun V {_ _} g => dru1866_power f N k F V g
  have : HasLimitsOfSize.{0,0} (ModuleCat.{u} A) := ModuleCat.hasLimitsOfSize.{0,0,u,u} (R := A)
  have : HasLimitsOfShape (Discrete ℕ) ((Site)ᵒᵖ ⥤ ModuleCat.{u} A) :=
    functorCategoryHasLimitsOfShape
  have : HasProductsOfShape ℕ (Sheaf J (ModuleCat.{u} A)) :=
    hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (sheafToPresheaf J (ModuleCat.{u} A))
  have : ∀ V, (E V).Additive := fun _ => by dsimp only [E]; infer_instance
  have : ∀ V, PreservesFiniteLimits (E V) := fun _ => by dsimp only [E]; infer_instance
  have : ∀ V, PreservesLimitsOfShape (Discrete ℕ) (E V) := fun _ => by
    dsimp only [E]
    infer_instance
  have hz : (E W).rightAcyclic (limit L) :=
    dru1972_posTower (B := Sheaf J (ModuleCat.{u} A)) (ι := Site) E det L h s W
  exact hz

attribute [local instance 2000] Foundations.ChartSite.instGrothendieckDiagram
  Foundations.ChartSite.instLimAdditive

private def dru2034_indices : (Site)ᵒᵖ ⥤ Index f where
  obj Y := Y.unop.index
  map g := g.unop.indices
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem dru2034_ext {i : Index f} {Y : (Site)ᵒᵖ}
    {a b : (wholeFunctor f N k).obj i ⟶ Y}
    (h : a.unop.indices = b.unop.indices) : a = b :=
  Quiver.Hom.unop_inj (EtaleChart.hom_ext_of_open
    (inferInstanceAs (IsOpenImmersion (𝟙 (Spec _)))) h)

private def dru2034_adj : wholeFunctor f N k ⊣ dru2034_indices f N k :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun i Y =>
        { toFun := fun g => g.unop.indices
          invFun := fun h => (EtaleChart.toWhole Y.unop ≫ EtaleChart.wholeMap N k h).op
          left_inv := fun g => dru2034_ext f N k (i := i) (Y := Y) (Category.comp_id g.unop.indices)
          right_inv := fun h => Category.comp_id h }
      homEquiv_naturality_left_symm := by
        intro i j Y g h
        apply dru2034_ext f N k (i := i) (Y := Y)
        exact Category.assoc g h (𝟙 _)
      homEquiv_naturality_right := fun _ _ => rfl }

local notation "W" => wholeFunctor f N k

private def dru2034_sections : Sheaf J (ModuleCat.{u} A) ⥤ (Index f) ⥤ (ModuleCat.{u} A) :=
  sheafToPresheaf J (ModuleCat.{u} A) ⋙ (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (W)

local notation "R" => dru2034_sections f N k

private theorem dru2034_add : (R).Additive := ⟨by intros; rfl⟩
private theorem dru2034_right : (R).IsRightAdjoint :=
  (((dru2034_adj f N k).whiskerLeft (ModuleCat.{u} A)).comp (sheafificationAdjunction J (ModuleCat.{u} A))).isRightAdjoint

private theorem dru2034_inj : (R).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (((dru2034_adj f N k).whiskerLeft (ModuleCat.{u} A)).comp (sheafificationAdjunction J (ModuleCat.{u} A)))

attribute [local instance] dru2034_add dru2034_right dru2034_inj

private def dru2034_global : globalSections A J ≅ (R) ⋙ (lim : ((Index f) ⥤ (ModuleCat.{u} A)) ⥤ (ModuleCat.{u} A)) :=
  have : (W).Initial := Functor.initial_of_adjunction (dru2034_adj f N k)
  let e : (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (W) ⋙ lim ≅
      (lim : ((Site)ᵒᵖ ⥤ ModuleCat.{u} A) ⥤ ModuleCat.{u} A) := Functor.Initial.limIso (W)
  Functor.isoWhiskerLeft (sheafToPresheaf J (ModuleCat.{u} A)) e.symm

private def dru2034_derived : derivedGlobalSections A J ≅
    (R).rightDerivedFunctorPlus ⋙ derivedLimit A (Index f) :=
  Functor.rightDerivedFunctorPlusNatIso (dru2034_global f N k) ≪≫
    Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic (R) (lim : ((Index f) ⥤ (ModuleCat.{u} A)) ⥤ (ModuleCat.{u} A))
      (fun E hE => by
        have : Injective ((R).obj E) := (R).injective_obj_of_injective hE
        exact Functor.rightAcyclic_of_injective _ ((R).obj E))

/-- Detect acyclicity for a diagram of modules after evaluating at
every index and forgetting the scalars. -/
public theorem acyclic_of_evaluations {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
    {D : Type*} [Category* D] (T : C ⥤ D ⥤ (ModuleCat.{u} A)) [T.Additive] [PreservesFiniteLimits T]
    (x : C) (h : ∀ i : D,
      (T ⋙ (evaluation D (ModuleCat.{u} A)).obj i ⋙ forget₂ (ModuleCat.{u} A) Ab.{u}).rightAcyclic x) : T.rightAcyclic x := by
  apply (CategoryTheory.rightAcyclic_iff_isZero_rightDerived T x).mpr
  intro n hn
  apply (IsZero.iff_id_eq_zero _).mpr
  apply NatTrans.ext
  funext i
  let U := forget₂ (ModuleCat.{u} A) Ab.{u}
  let E := (evaluation D (ModuleCat.{u} A)).obj i ⋙ U
  have he : E.PreservesHomology := Functor.preservesHomologyOfExact E
  have hz := (CategoryTheory.rightAcyclic_iff_isZero_rightDerived (T ⋙ E) x).mp (h i) n hn
  apply U.map_injective
  exact (hz.of_iso ((T.rightDerivedCompIso E n).app x).symm).eq_of_src _ _

local notation "H" => completion f N k

private theorem dru2034_acyclic (F : Crystals) : (R).rightAcyclic ((H).obj F) :=
  acyclic_of_evaluations (R) ((H).obj F) (fun i => dru1972_completed_acyclic f N k F (EtaleChart.whole N k i))

private def dru2034_comparison :
    (H) ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedGlobalSections A J ≅
    (H) ⋙ (R) ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedLimit A (Index f) :=
  Functor.isoWhiskerLeft ((H) ⋙ DerivedCategory.Plus.singleFunctor _ 0) (dru2034_derived f N k) ≪≫
    Functor.isoWhiskerRight (Precision.single (H) (R) (dru2034_acyclic f N k)) (derivedLimit A (Index f))

-- Restriction preserves the ordinary power limit in the entire diagram category.
private def dru2034_powers : Crystals ⥤ Levelsᵒᵖ ⥤ Sheaf J (ModuleCat.{u} A) :=
  Functor.curry.obj (ObjectProperty.lift (Presheaf.IsSheaf J)
    (levels f N k) (sheaf f N k))

private def dru2034_finiteDiagram : Crystals ⥤ Levelsᵒᵖ ⥤ (Index f) ⥤ ModuleCat.{u} A :=
  dru2034_powers f N k ⋙ (Functor.whiskeringRight Levelsᵒᵖ _ _).obj (R)

private theorem dru2034_levelLim : HasLimitsOfShape (Levelsᵒᵖ) ((Index f) ⥤ ModuleCat.{u} A) :=
  functorCategoryHasLimitsOfShape

attribute [local instance 2000] dru2034_levelLim

private def dru2034_limit : (H) ⋙ (R) ≅ dru2034_finiteDiagram f N k ⋙ lim :=
  Functor.isoWhiskerLeft (dru2034_powers f N k) (preservesLimitNatIso (R))

private def dru2034_source : Crystals ⥤ DerivedCategory (ModuleCat.{u} (A ⧸ G.I)) :=
  dru2034_finiteDiagram f N k ⋙ lim ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙
    derivedLimit A (Index f) ⋙ reduceToBase G.I

private def dru2034_reduced : reduced f N k ≅ dru2034_source f N k :=
  Functor.isoWhiskerRight (dru2034_comparison f N k) (reduceToBase G.I) ≪≫
    Functor.isoWhiskerRight (dru2034_limit f N k)
      (DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedLimit A (Index f) ⋙ reduceToBase G.I)

local notation "Pairs" => Chart f × SimplexCategory

-- Index f is a product with the factorial precision. Keep the other two
-- coordinates fixed when testing the transition maps.
/-- The presentation and simplex indices form an essentially small category. -/
public theorem smallPairs : EssentiallySmall.{u} (Chart f × SimplexCategory) := by
  let e := equivSmallModel.{u} (Chart f)
  rw [essentiallySmall_iff]
  let s (x : SmallModel.{u} (Chart f) × ℕ) : Chart f × SimplexCategory :=
    (e.inverse.obj x.1, .mk x.2)
  refine ⟨small_of_surjective (f := fun x => toSkeleton (s x)) fun y => ?_, inferInstance⟩
  let i := (fromSkeleton (Chart f × SimplexCategory)).obj y
  refine ⟨(e.functor.obj i.1, i.2.len), toSkeleton_eq_iff.mpr ⟨?_⟩⟩
  exact (Iso.prod (e.unitIso.app i.1) (Iso.refl _)).symm

attribute [local instance] smallPairs

private theorem dru2123_factorial (F : Crystals) (m : Levelsᵒᵖ) (i : Pairs)
    {r s : ℕ+ᵒᵈ} (b : r ⟶ s) :
    Function.Surjective ((((dru2034_finiteDiagram f N k).obj F).obj m).map
      (X := (i,r)) (Y := (i,s)) (𝟙 i,b)) := by
  let g : (i,r) ⟶ (i,s) := (𝟙 i,b)
  exact dru1866_surj f N k F (EtaleChart.wholeMap N k g)
    (dru1933_all f N k i.1 i.2 (r := OrderDual.ofDual r) (s := OrderDual.ofDual s) (leOfHom b))
    (𝟙 m.unop.unop)

private def dru2123_diagram : Crystals ⥤ Pairs ⥤ ModuleCat.{u} A :=
  dru2034_finiteDiagram f N k ⋙ Precision.both (Pairs) A

private def dru2123_limits :
    reduced f N k ≅
      dru2123_diagram f N k ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙
        derivedLimit A (Pairs) ⋙ reduceToBase G.I := by
  have : IsAddTorsionFree A := N.torsionFree
  let e := Precision.comparison (Pairs) A (dru2034_finiteDiagram f N k)
    (fun F {_ _} a i => dru1866_power f N k F (EtaleChart.whole N k i) a)
    (fun F m i {_ _} b => dru2123_factorial f N k F m i b)
  exact dru2034_reduced f N k ≪≫ Functor.isoWhiskerRight e (reduceToBase G.I)

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. Take the two ordinary precision
limits on the stratification before deriving the remaining limit over the
presentations and cosimplicial variables. -/
public def stratificationSections [Smooth f] (hc : G.IsICrystalline)
    (h : ∀ p, Presheaf.IsSheaf J ((Functor.uncurry.obj (onSite f N k)).obj p)) :
    Functor.curry.obj (ObjectProperty.lift (Presheaf.IsSheaf J)
      (Functor.uncurry.obj (onSite f N k)) h) ⋙ lim ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙
        derivedGlobalSections A J ⋙ reduceToBase G.I ≅
      crystalStratification f N k hc ⋙ completedValues f N k ⋙
        DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedLimit A (Pairs) ⋙ reduceToBase G.I :=
  dru2123_limits f N k ≪≫ Functor.isoWhiskerRight (identify f N k hc)
    (DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedLimit A (Pairs) ⋙ reduceToBase G.I)

end Completion
end Masullo.ADIV.UncompletedCoefficientComparison.ChartComparison
