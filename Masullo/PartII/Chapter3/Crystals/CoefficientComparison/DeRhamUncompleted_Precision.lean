module

public import Masullo.PartII.Chapter2.UncompletedSite.Cohomology
public import Mathlib.CategoryTheory.Functor.Currying
import StacksFrontier.Algebra.Homology.DerivedCategory.CompositionOfRightDerivedFunctors
import StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow
import StacksFrontier.Algebra.Homology.DerivedCategory.InverseLimitHelpers
import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.Reduction.Precision
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Fubini
import Mathlib.Algebra.Category.ModuleCat.AB
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusComparisons
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import StacksFrontier.CategoryTheory.Abelian.RightDerivedPostcompose

/-!
# Two precision indices in derived limits

A family of diagrams on an essentially small category has a derived limit in each
variable. Evaluate an injective resolution on the precision fibres. Surjectivity
of both transition systems makes the two-parameter limit acyclic on those fibres.
We derive the Fubini isomorphism before using this acyclicity, retaining the maps
in the coefficient, chart, and simplex indices.
-/

noncomputable section
namespace Masullo.ADIV.UncompletedCoefficientComparison.Precision
open CategoryTheory Limits Opposite Masullo.PartII.Chapter2
attribute [local instance 2000] Foundations.ChartSite.instHasLimitsModule
  Foundations.ChartSite.instGrothendieckDiagram
  HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
  CategoryTheory.IsGrothendieckAbelian.hasExt
attribute [local instance] HasDerivedCategory.standard
universe u w z

/-- Compute the derived functor naturally on a family of acyclic objects in degree zero. -/
public def single {B C D : Type*} [Category* B] [Category* C] [Category* D]
    [Abelian C] [Abelian D] [EnoughInjectives C] (H : B ⥤ C)
    (T : C ⥤ D) [T.Additive] (h : ∀ b, T.rightAcyclic (H.obj b)) :
    H ⋙ DerivedCategory.Plus.singleFunctor C 0 ⋙ T.rightDerivedFunctorPlus ≅
    H ⋙ T ⋙ DerivedCategory.Plus.singleFunctor D 0 := by
  let η := Functor.whiskerLeft (H ⋙ HomotopyCategory.Plus.singleFunctor C 0)
    T.rightDerivedFunctorPlusUnith
  have hu (b : B) : IsIso (η.app b) := by
    apply T.isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic
    intro i
    by_cases hi : i = 0
    · subst i
      exact T.rightAcyclic.prop_of_iso
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (H.obj b)).symm (h b)
    · have := (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (H.obj b) i hi).injective
      exact T.rightAcyclic_of_injective ((HomologicalComplex.single C _ (0 : ℤ)).obj (H.obj b) |>.X i)
  have : IsIso η := NatIso.isIso_of_isIso_app η
  exact Functor.isoWhiskerLeft H (Functor.isoWhiskerRight
      (DerivedCategory.Plus.singleFunctorIsoCompQh C 0) T.rightDerivedFunctorPlus) ≪≫
    (asIso η).symm ≪≫ Functor.isoWhiskerLeft H T.mapSingleFunctorPlusCompQhIso

section
variable (C : Type (u+1)) [Category.{u} C] (P : Type) [SmallCategory P]
    (A : Type u) [CommRing A]
/-- Take the limit along the second coordinate at each fixed object of C. -/
@[expose] public def fibreLimit :
    (C × P ⥤ ModuleCat.{u} A) ⥤ C ⥤ ModuleCat.{u} A :=
  Functor.curry ⋙ (Functor.whiskeringRight C _ _).obj lim

/-- Taking the limit is right adjoint to ignoring the precision indices. -/
public def fibreAdjunction :
    (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (CategoryTheory.Prod.fst C P) ⊣
      fibreLimit C P A := by
  let a := (constLimAdj (J := P) (C := ModuleCat.{u} A)).whiskerRight C
  let b : (Functor.uncurry : (C ⥤ P ⥤ ModuleCat.{u} A) ⥤ _) ⊣ Functor.curry :=
    Functor.currying.toAdjunction
  refine (a.comp b).ofNatIsoLeft (NatIso.ofComponents (fun M =>
    NatIso.ofComponents (fun i => Iso.refl (M.obj i.1)) ?_) ?_)
  · intro i j g
    exact (Category.comp_id _).trans ((Category.comp_id _).trans (Category.id_comp _).symm)
  · intro M M' g
    ext i : 2
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Limits in the precision directions are additive. -/
theorem fibreLimit_additive : (fibreLimit C P A).Additive :=
  (fibreAdjunction C P A).right_adjoint_additive

/-- The precision limit preserves injectives in the category of diagrams. -/
theorem fibreLimit_injectives : (fibreLimit C P A).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (fibreAdjunction C P A)

private theorem eval_fibre_injectives (c : C) :
    ((evaluation C (P ⥤ ModuleCat.{u} A)).obj c).PreservesInjectiveObjects := by
  have : (evaluationLeftAdjoint (P ⥤ ModuleCat.{u} A) c).PreservesMonomorphisms := by
    constructor
    intro M M' g hg
    have (j : C) : Mono (((evaluationLeftAdjoint (P ⥤ ModuleCat.{u} A) c).map g).app j) := by
      let D := Discrete (c ⟶ j)
      let t := (Functor.const D).map g
      have : Mono t := NatTrans.mono_of_mono_app _
      exact inferInstanceAs (Mono ((colim (J := D) (C := P ⥤ ModuleCat.{u} A)).map t))
    exact NatTrans.mono_of_mono_app _
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (evaluationAdjunctionRight _ c)

/-- A global injective diagram restricts to an injective tower at each
chart and simplex. This is evaluation in a category of tower-valued functors. -/
theorem fibreTower_injectives (c : C) :
    ((Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj
      (CategoryTheory.Prod.sectR c P)).PreservesInjectiveObjects := by
  have : (Functor.curry : (C × P ⥤ ModuleCat.{u} A) ⥤ _).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      Functor.currying.toAdjunction
  have := eval_fibre_injectives C P A c
  exact inferInstanceAs (((Functor.curry : (C × P ⥤ ModuleCat.{u} A) ⥤ _) ⋙
    (evaluation C (P ⥤ ModuleCat.{u} A)).obj c).PreservesInjectiveObjects)

attribute [local instance] fibreLimit_additive fibreLimit_injectives fibreTower_injectives

private theorem fibreRight : (fibreLimit C P A).IsRightAdjoint :=
  ⟨_, ⟨fibreAdjunction C P A⟩⟩

attribute [local instance] fibreRight
variable [EssentiallySmall.{u} C]
private instance smallProd : EssentiallySmall.{u} (C × P) := by
  let e := equivSmallModel.{u} C
  rw [essentiallySmall_iff]
  let s (x : SmallModel.{u} C × P) : C × P := (e.inverse.obj x.1, x.2)
  refine ⟨small_of_surjective (f := fun x => toSkeleton (s x)) fun y => ?_, inferInstance⟩
  let i := (fromSkeleton (C × P)).obj y
  refine ⟨(e.functor.obj i.1, i.2), toSkeleton_eq_iff.mpr ⟨?_⟩⟩
  exact (Iso.prod (e.unitIso.app i.1) (Iso.refl _)).symm

private def fubini : (lim (J := C × P) (C := ModuleCat.{u} A)) ≅
    fibreLimit C P A ⋙ lim :=
  NatIso.ofComponents (fun D => limitIsoLimitCurryCompLim D) (by
    intro D E f
    refine limit.hom_ext (fun L => limit.hom_ext (fun i => ?_))
    let g := Functor.whiskerRight (Functor.curry.map f) lim
    change ((lim.map f ≫ (limitIsoLimitCurryCompLim E).hom) ≫
        limit.π (Functor.curry.obj E ⋙ lim) L) ≫ _ =
      (((limitIsoLimitCurryCompLim D).hom ≫ lim.map g) ≫
        limit.π (Functor.curry.obj E ⋙ lim) L) ≫ _
    simp only [Category.assoc, limitIsoLimitCurryCompLim_hom_π_π, limit.map_π]
    change _ = _ ≫ _ ≫ lim.map ((Functor.curry.map f).app L) ≫ _
    rw [limit.map_π, limitIsoLimitCurryCompLim_hom_π_π_assoc]
    rfl)

private theorem fibre_acyclic [EnoughInjectives (P ⥤ ModuleCat.{u} A)]
    (T : C × P ⥤ ModuleCat.{u} A)
    (h : ∀ c, let L := lim (J := P) (C := ModuleCat.{u} A)
              letI : L.Additive := Functor.additive_of_preserves_binary_products _
              ∀ n : ℕ, 0 < n → IsZero ((L.rightDerived n).obj ((Functor.curry.obj T).obj c))) :
    (fibreLimit C P A).rightAcyclic T := by
  apply (CategoryTheory.rightAcyclic_iff_isZero_rightDerived _ _).mpr
  intro n hn
  apply (IsZero.iff_id_eq_zero _).mpr
  apply NatTrans.ext
  funext c
  let U := (evaluation C (ModuleCat.{u} A)).obj c
  let E := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj (CategoryTheory.Prod.sectR c P)
  let L := lim (J := P) (C := ModuleCat.{u} A)
  have : L.Additive := Functor.additive_of_preserves_binary_products _
  have : U.PreservesHomology := Functor.preservesHomologyOfExact U
  let e := ((fibreLimit C P A).rightDerivedCompIso U n).app T
  let i := E.rightDerivedCompIsoOfPreservesInjectiveObjects L T n
  exact ((h c n hn).of_iso (e.symm ≪≫ i)).eq_of_src _ _

end

section
variable {B : Type w} [Category.{z} B] {I J : Type (u+1)} [Category.{u} I] [Category.{u} J]
  [EssentiallySmall.{u} I] [EssentiallySmall.{u} J] {A : Type u} [CommRing A]

private def push (T : B ⥤ I ⥤ ModuleCat.{u} A)
    (U : (I ⥤ ModuleCat.{u} A) ⥤ J ⥤ ModuleCat.{u} A)
    [U.Additive] [U.PreservesInjectiveObjects]
    (e : lim ≅ U ⋙ (lim : (J ⥤ ModuleCat.{u} A) ⥤ ModuleCat.{u} A))
    (h : ∀ b, U.rightAcyclic (T.obj b)) :
    T ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedLimit A I ≅
      T ⋙ U ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedLimit A J :=
  let i : derivedLimit A I ≅ U.rightDerivedFunctorPlus ⋙ derivedLimit A J :=
    Functor.rightDerivedFunctorPlusNatIso e ≪≫
      Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic U
        (lim : (J ⥤ ModuleCat.{u} A) ⥤ ModuleCat.{u} A)
        (fun E hE => by
          have : Injective (U.obj E) := U.injective_obj_of_injective hE
          exact Functor.rightAcyclic_of_injective _ _)
  Functor.isoWhiskerLeft (T ⋙ DerivedCategory.Plus.singleFunctor _ 0) i ≪≫
    Functor.isoWhiskerRight (single T U h) (derivedLimit A J)

private def reindex (T : B ⥤ I ⥤ ModuleCat.{u} A)
    (e : J ≌ I) :
    T ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedLimit A I ≅
      T ⋙ (Functor.whiskeringLeft _ _ _).obj e.functor ⋙
        DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedLimit A J := by
  let W := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj e.functor
  have : W.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (e.toAdjunction.whiskerLeft (ModuleCat.{u} A))
  exact push T W (Functor.Initial.limIso e.functor).symm (fun _ => W.rightAcyclic_of_exact _)

end

local notation "Grid" => (ℕ+ × ℕ+)ᵒᵈ
local notation "Powers" => (ℕ+ᵒᵈ)ᵒᵖᵒᵖ
local notation "Fact" => ℕ+ᵒᵈ

section

private theorem powerAdj :
    ∃ (p : Grid ⥤ Powers) (q : Powers ⥤ Grid), Nonempty (p ⊣ q) := by
  let l : Grid → Fact := fun x => OrderDual.toDual x.2
  let r : Fact → Grid := fun x => OrderDual.toDual (1, OrderDual.ofDual x)
  have h : GaloisConnection l r :=
    fun _ _ => ⟨fun a => ⟨one_le, a⟩, fun a => a.2⟩
  exact ⟨_,_,⟨h.adjunction.comp (opOpEquivalence _).symm.toAdjunction⟩⟩

variable {A : Type u} [CommRing A]

private instance enoughPower : EnoughInjectives (Powers ⥤ ModuleCat.{u} A) := by
  let : AB5OfSize.{u, u} (Powers ⥤ ModuleCat.{u} A) := ⟨fun _ _ _ => inferInstance⟩
  let : HasSeparator (Powers ⥤ ModuleCat.{u} A) := HasSeparator.of_equivalence
    ((opOpEquivalence (Powers)).congrLeft (E := ModuleCat.{u} A))
  let : IsGrothendieckAbelian.{u} (Powers ⥤ ModuleCat.{u} A) := {}
  exact IsGrothendieckAbelian.enoughInjectives.{u}

attribute [local instance] CoefficientReduction.precision_injectives

private theorem power_acyclic [IsAddTorsionFree A] (T : Powers ⥤ ModuleCat.{u} A)
    (hT : ∀ {i j} (g : i ⟶ j), Function.Surjective (T.map g)) :
    let L := lim (J := Powers) (C := ModuleCat.{u} A)
    letI : L.Additive := Functor.additive_of_preserves_binary_products _
    ∀ n : ℕ, 0 < n → IsZero ((L.rightDerived n).obj T) := by
  intro L n hn
  have : L.Additive := Functor.additive_of_preserves_binary_products _
  obtain ⟨p,q,⟨a⟩⟩ := powerAdj
  have : p.Initial := Functor.initial_of_adjunction a
  let W := (Functor.whiskeringLeft _ _ (ModuleCat.{u} A)).obj p
  let K := lim (J := Grid) (C := ModuleCat.{u} A)
  have : K.Additive := Functor.additive_of_preserves_binary_products _
  have : W.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (a.whiskerLeft (ModuleCat.{u} A))
  let e : W ⋙ K ≅ L := Functor.Initial.limIso p
  let i := (Functor.rightDerivedIsoOfNatIso e n).app T
  let j := W.rightDerivedCompIsoOfPreservesInjectiveObjects K T n
  have h := CoefficientReduction.precision_acyclic (p ⋙ T) (fun {_ _} g => hT (p.map g)) n hn
  exact h.of_iso (i.symm ≪≫ j)

end

section
variable {B : Type w} [Category.{z} B]
variable (C : Type (u+1)) [Category.{u} C] [EssentiallySmall.{u} C] (A : Type u) [CommRing A]

/-- Collect the two precision indices above a common chart and simplex. -/
@[expose] public def arrange : C × Grid ⥤ (C × Fact) × Powers where
  obj x := ((x.1, OrderDual.toDual x.2.1), op (op (OrderDual.toDual x.2.2)))
  map f := ((f.1, homOfLE (leOfHom f.2).1), (homOfLE (leOfHom f.2).2).op.op)
  map_id _ := rfl
  map_comp _ _ := rfl

private def unarrange : (C × Fact) × Powers ⥤ C × Grid where
  obj x := (x.1.1, OrderDual.toDual (OrderDual.ofDual x.1.2, OrderDual.ofDual x.2.unop.unop))
  map f := (f.1.1, homOfLE ⟨leOfHom f.1.2, leOfHom f.2.unop.unop⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

private def positions : C × Grid ≌ (C × Fact) × Powers where
  functor := arrange C
  inverse := unarrange C
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Y g
    exact (Category.comp_id _).trans (Category.id_comp _).symm)
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Y g
    exact (Category.comp_id _).trans (Category.id_comp _).symm)
  functor_unitIso_comp x := Category.id_comp (𝟙 ((arrange C).obj x))

local notation "D" => (C × Fact) × Powers
/-- Display the power tower as a diagram over the product category. -/
@[expose] public def byPower : (Powers ⥤ C × Fact ⥤ ModuleCat.{u} A) ⥤ D ⥤ ModuleCat.{u} A :=
  flipFunctor _ _ _ ⋙ Functor.uncurry

private def byPowerIso :
    (lim : (Powers ⥤ C × Fact ⥤ ModuleCat.{u} A) ⥤ C × Fact ⥤ ModuleCat.{u} A) ≅
      byPower C A ⋙ fibreLimit (C × Fact) Powers A :=
  limIsoFlipCompWhiskerLim ≪≫
    Functor.isoWhiskerLeft (flipFunctor _ _ _)
      (Functor.isoWhiskerRight Functor.currying.unitIso
        ((Functor.whiskeringRight _ _ _).obj lim))

/-- Reindex the product diagram by chart, simplex and the pair of precisions. -/
@[expose] public def gridRestriction : (D ⥤ ModuleCat.{u} A) ⥤ C × Grid ⥤ ModuleCat.{u} A :=
  (Functor.whiskeringLeft _ _ _).obj (arrange C)

/-- The diagram of ordinary inverse limits in both precisions. -/
@[expose] public def both : (Powers ⥤ C × Fact ⥤ ModuleCat.{u} A) ⥤ C ⥤ ModuleCat.{u} A :=
  byPower C A ⋙ gridRestriction C A ⋙ fibreLimit C Grid A

attribute [local instance] CoefficientReduction.precision_injectives
attribute [local instance] fibreLimit_additive fibreLimit_injectives fibreRight

private theorem power_surj (F : Powers ⥤ C × Fact ⥤ ModuleCat.{u} A)
    (hm : ∀ {m n} (a : m ⟶ n) (i : C × Fact), Function.Surjective ((F.map a).app i))
    (i : C × Fact) {m n : Powers} (a : m ⟶ n) :
    Function.Surjective (((Functor.curry.obj ((byPower C A).obj F)).obj i).map a) := by
  let H := (flipFunctor Powers (C × Fact) (ModuleCat.{u} A)).obj F
  change Function.Surjective ((H.map (𝟙 i)).app m ≫ (H.obj i).map a)
  rw [H.map_id, NatTrans.id_app, Category.id_comp]
  exact hm a i

private theorem both_surj (F : Powers ⥤ C × Fact ⥤ ModuleCat.{u} A)
    (hm : ∀ {m n} (a : m ⟶ n) (i : C × Fact), Function.Surjective ((F.map a).app i))
    (hr : ∀ (m : Powers) (i : C) {r s : Fact} (a : r ⟶ s),
      Function.Surjective ((F.obj m).map (X := (i,r)) (Y := (i,s)) (𝟙 i, a)))
    (i : C) {p q : Grid} (a : p ⟶ q) :
    Function.Surjective (((Functor.curry.obj
      ((byPower C A ⋙ gridRestriction C A).obj F)).obj i).map a) := by
  let m := op (op (OrderDual.toDual p.2))
  let n := op (op (OrderDual.toDual q.2))
  let v : m ⟶ n := (homOfLE (leOfHom a).2).op.op
  let u : OrderDual.toDual p.1 ⟶ OrderDual.toDual q.1 := homOfLE (leOfHom a).1
  intro y
  obtain ⟨z, rfl⟩ := hm v (i, OrderDual.toDual q.1) y
  obtain ⟨x, rfl⟩ := hr m i u z
  exact ⟨x, rfl⟩

/-- Paper: Complete Corollary II.3.4.1.4, p. 184. For a family with surjective
transitions in both precisions, the derived limit over the remaining indices
can be taken after the ordinary two-parameter inverse limit. -/
public def comparison [EssentiallySmall.{u} (C × Fact)] [IsAddTorsionFree A]
    (T : B ⥤ Powers ⥤ C × Fact ⥤ ModuleCat.{u} A)
    (hm : ∀ b {m n} (a : m ⟶ n) (i : C × Fact), Function.Surjective (((T.obj b).map a).app i))
    (hr : ∀ b (m : Powers) (i : C) {r s : Fact} (a : r ⟶ s),
      Function.Surjective (((T.obj b).obj m).map (X := (i,r)) (Y := (i,s)) (𝟙 i, a))) :
    T ⋙ lim ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedLimit A (C × Fact) ≅
      T ⋙ both C A ⋙ DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedLimit A C :=
  let W := T ⋙ byPower C A
  let Z := W ⋙ gridRestriction C A
  let i := Functor.isoWhiskerRight (Functor.isoWhiskerLeft T (byPowerIso C A))
    (DerivedCategory.Plus.singleFunctor _ 0 ⋙ derivedLimit A (C × Fact))
  let j := push W (fibreLimit (C × Fact) Powers A) (fubini _ _ _)
    (fun b => fibre_acyclic _ _ _ _ (fun x =>
      power_acyclic _ (fun {_ _} g => power_surj _ _ (T.obj b) (hm b) x g)))
  let k := push Z (fibreLimit C Grid A) (fubini _ _ _)
    (fun b => fibre_acyclic _ _ _ _ (fun x =>
      CoefficientReduction.precision_acyclic _
        (fun {_ _} g => both_surj _ _ (T.obj b) (hm b) (hr b) x g)))
  i ≪≫ j.symm ≪≫ reindex W (positions C) ≪≫ k

end
end Masullo.ADIV.UncompletedCoefficientComparison.Precision
