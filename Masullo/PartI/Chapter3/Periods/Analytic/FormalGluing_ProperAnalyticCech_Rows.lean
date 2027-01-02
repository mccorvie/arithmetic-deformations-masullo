module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_Cech
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Cech.ComplexOfAFamily
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcEvaluationRow
import StacksFrontier.CategoryTheory.Sites.Cohomology.Cech.ToSheafCohomology
import StacksFrontier.CategoryTheory.Sites.Hypercovering.HomComplexAugmentation

/-!
# Ordered Čech cochains for a covering family
Paper: Complete I.3.5.3.2, p. 103. We retain the products over tuples at cochain level.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.ProperAnalytic
open CategoryTheory Limits Opposite HomologicalComplex AlgebraicTopology Stacks.CechSite
open Masullo.ADIV.Interpolation.NearbyCycles.Descent Generic
open scoped Simplicial
local notation "Ab" => (AddCommGrpCat : Type 2)
variable {C : Type 1} [Category.{0} C] [HasFiniteLimits C] {U : C}
  (E : PreZeroHypercover.{0} U)

/-- Fibre product over the ordered tuple, retaining repetitions. -/
@[expose] def overlap {n : ℕ} (x : Fin (n+1) → E.I₀) : Over U :=
  ∏ᶜ fun i => Over.mk (E.f (x i))

section
variable {A : Type*} [Category* A] [HasProducts.{0} A] (P : Cᵒᵖ ⥤ A)

/-- All ordered intersections with their coface and codegeneracy maps. -/
@[expose] def diagram : CosimplicialObject A :=
  (FormalCoproduct.cosimplicialObjectFunctor (cechSimplicialObject E)).obj
    ((Over.forget U).op ⋙ P)

/-- Projection onto one intersection. -/
@[expose] def component (n : SimplexCategory) (x : Fin (n.len+1) → E.I₀) :
    (diagram E P).obj n ⟶ P.obj (op (overlap E x).left) :=
  Pi.π (fun y : Fin (n.len+1) → E.I₀ => P.obj (op (overlap E y).left)) x

/-- The map of intersections associated to an order preserving map. -/
@[expose] def face {n m : SimplexCategory} (f : n ⟶ m) (x : Fin (m.len+1) → E.I₀) :
    overlap E x ⟶ overlap E (x ∘ f.toOrderHom) :=
  (cechFormalCoproductMap E f.toOrderHom.toFun).φ x

theorem map_component {n m : SimplexCategory} (f : n ⟶ m) (x : Fin (m.len+1) → E.I₀) :
    (diagram E P).map f ≫ component E P m x =
      component E P n (x ∘ f.toOrderHom) ≫ P.map (face E f x).left.op := by
  exact Pi.lift_comp_π _ _

theorem component_ext (n : SimplexCategory) {X : A} {a b : X ⟶ (diagram E P).obj n}
    (h : ∀ x, a ≫ component E P n x = b ≫ component E P n x) : a = b :=
  Pi.hom_ext _ _ h

private def toLevel (n : SimplexCategory) : P.obj (op U) ⟶ (diagram E P).obj n :=
  Pi.lift (fun x : Fin (n.len+1) → E.I₀ => P.map (overlap E x).hom.op)

private theorem toLevel_component (n : SimplexCategory) (x : Fin (n.len+1) → E.I₀) :
    toLevel E P n ≫ component E P n x = P.map (overlap E x).hom.op :=
  Pi.lift_comp_π _ _

/-- The coaugmentation restricts from the covered object to every tuple. -/
def augmentation :
    (Functor.const SimplexCategory).obj (P.obj (op U)) ⟶ diagram E P where
  app n := toLevel E P n
  naturality n m f := by
    dsimp only [Functor.const_obj_obj, Functor.const_obj_map]
    rw [Category.id_comp]
    refine component_ext E P m fun x => ?_
    rw [Category.assoc, map_component, ← Category.assoc, toLevel_component, toLevel_component,
      ← P.map_comp, ← op_comp, Over.w]

theorem augmentation_component (n : SimplexCategory) (x : Fin (n.len+1) → E.I₀) :
    (augmentation E P).app n ≫ component E P n x = P.map (overlap E x).hom.op :=
  toLevel_component E P n x

end

theorem complexProducts : HasProducts.{0} (CochainComplex Ab ℕ) := ⟨fun _ => inferInstance⟩
attribute [local instance] complexProducts

section
variable (P : Cᵒᵖ ⥤ CochainComplex Ab ℕ) (i : ℕ)
local notation "V" => eval Ab (ComplexShape.up ℕ) i

private def termIso (n : SimplexCategory) :
    (V).obj ((diagram E P).obj n) ≅ (diagram E (P ⋙ V)).obj n :=
  PreservesProduct.iso V (fun x : Fin (n.len+1) → E.I₀ => P.obj (op (overlap E x).left))

private theorem termIso_component (n : SimplexCategory) (x : Fin (n.len+1) → E.I₀) :
    (termIso E P i n).hom ≫ component E (P ⋙ V) n x = (V).map (component E P n x) :=
  piComparison_comp_π V (fun y : Fin (n.len+1) → E.I₀ => P.obj (op (overlap E y).left)) x

private def rowIso : diagram E P ⋙ V ≅ diagram E (P ⋙ V) :=
  NatIso.ofComponents (termIso E P i) (by
    intro n m f
    refine component_ext E (P ⋙ V) m fun x => ?_
    dsimp only [Functor.comp_map, Functor.comp_obj]
    rw [Category.assoc, termIso_component, ← Functor.map_comp, map_component,
      Functor.map_comp, Category.assoc, map_component, ← Category.assoc, termIso_component]
    rfl)

end

variable {J : GrothendieckTopology C} [HasSheafify J Ab]

private theorem row (h : E.sieve₀ ∈ J U) (I : Sheaf J Ab) [Injective I]
    (f : (CochainComplex.single₀ Ab).obj (I.obj.obj (op U)) ⟶ cechComplex E I.obj)
    (hf : f.f 0 = cechAugmentationPre.{0} E I.obj) : QuasiIso f := by
  let a := cechAugmentationPre.{0} E I.obj
  have ha : ∀ k, (ComplexShape.up ℕ).Rel 0 k → a ≫ (cechComplex E I.obj).d 0 k = 0 := by
    rintro _ rfl
    exact cechAugmentationPre_comp_d.{0} E I.obj
  have e : f = mkHomFromSingle a ha := by
    apply from_single_hom_ext
    rw [mkHomFromSingle_f, hf]
    exact (Category.id_comp _).symm
  rw [e]
  refine CochainComplex.quasiIso_mkHomFromSingle_zero _ _ _ ?_ fun n hn => ?_
  · obtain ⟨hl⟩ := nonempty_isLimit_kernelFork_cechAugmentationPre.{0} J E h I
    exact isIso_kernelLift_of_isLimit _ _ _ hl
  · exact (exactAt_iff_isZero_homology _ n).mpr
      (injective_sheaf_cechCohomology_isZero.{0,0,0,1} E I n (Nat.pos_of_ne_zero hn))

/-- Paper: Complete I.3.5.3.2, p. 103. The Čech augmentation to the alternating
total of sections of an injective complex is a quasi-isomorphism. -/
theorem augmentation_quasi (h : E.sieve₀ ∈ J U)
    (K : CochainComplex (Sheaf J Ab) ℕ) [∀ n, Injective (K.X n)] :
    QuasiIso (totalAugmentation (augmentation E (Support.sect K))) := by
  refine totalAugmentation_quasiIso _ fun i => ?_
  let P := Support.sect K
  let a := augmentation E P
  let u := ArcResolution.evaluateRow (diagram E P) i
  let v := (alternatingCofaceMapComplex Ab).mapIso (rowIso E P i)
  refine (quasiIso_iff_comp_right _ u.hom).mp ((quasiIso_iff_comp_right _ v.hom).mp ?_)
  refine row E h (K.X i) _ ?_
  rw [comp_f, ArcResolution.evaluateRow_zero]
  change (eval Ab (.up ℕ) i).map (a.app ⦋0⦌) ≫ (rowIso E P i).hom.app ⦋0⦌ = _
  refine component_ext E (P ⋙ eval Ab (.up ℕ) i) ⦋0⦌ fun x => ?_
  rw [Category.assoc, show (rowIso E P i).hom.app ⦋0⦌ = (termIso E P i ⦋0⦌).hom from rfl,
    termIso_component, ← Functor.map_comp, augmentation_component]
  refine Eq.trans ?_ (cechAugmentationPre_π.{0} E (K.X i).obj x).symm
  have e := Over.w (Over.mkIdTerminal.from (overlap E x))
  change _ ≫ 𝟙 U = _ at e
  rw [Category.comp_id] at e
  exact congrArg (fun f => (K.X i).obj.map f.op) e.symm

end Masullo.Complete.BettiLattices.FormalGluing.ProperAnalytic
