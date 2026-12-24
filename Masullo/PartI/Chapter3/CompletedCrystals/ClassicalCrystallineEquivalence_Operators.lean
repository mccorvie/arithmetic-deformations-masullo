module

public import Masullo.PartI.Chapter3.CompletedCrystals.ClassicalCrystallineEquivalence_Descent

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory Opposite Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Site.Lifting
open Masullo.ADII.Site (Frame classicalBundles)
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
open Masullo.ADII.Site.Frame Masullo.ADII.Site.Frame.TaylorEquivalence
open Masullo.Complete.UncompletedCrystalline
open scoped Simplicial TensorProduct NewtonTensor
local notation "Sm" => smoothRings.FullSubcategory
local notation "A(" F ")" => PowerSeries (ObjectProperty.FullSubcategory.obj (Frame.R F) : CommRingCat)
local notation "B(" F "," n ")" => (CategoryTheory.Functor.obj (completedDiagonal F) ⦋n⦌ : CommRingCat)
local notation "CrisLF(" U ")" => ObjectProperty.FullSubcategory (classicalBundles
  (integralSituation (AlgebraicGeometry.Spec (ObjectProperty.FullSubcategory.obj U))))
local notation "Hat(" U ")" => HatCrys (smoothSpec.obj (op U))

section First
variable {F : Frame}
open FrameChange

private theorem readTaylor (M : F.Connection) (i : Fin F.dim)
    (z : B(F,1) ⊗[A(F)] M.M) :
    (jacksonCoefficient F i).withModule (stratify M).M (asPull (coord F M.M) 1 z) =
    coord F M.M (coeff₀ z (lastSucc i (0 : Fin 1 → Fin F.dim → ℕ) 0)) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => erw [map_add, map_add, hx, hy, coeff_add, map_add]; rfl
  | tmul b x =>
    have h (μ : Fin 1 → Fin F.dim → ℕ) : (fun _ : Fin 1 => μ 0) = μ := by
      funext j
      exact congrArg μ (Subsingleton.elim _ _)
    erw [asPull_tmul, pt_eq, EdgeCoefficient.withModule_pure, jacksonCoefficient_taylor,
      coeff_tmul, h, map_smulₛₗ]
    rfl

/-- Paper: Complete (I.3.4.2.4), p. 94. The natural Taylor coordinates
of the braided equivalence satisfy the first-coefficient identity. -/
def taylorData (M : F.Connection) :
    FramedTaylorData M ((taylorEquiv F).inverse.obj M) where
  vertex := (coord F M.M).toAddEquiv
  scalar := (coord F M.M).map_smulₛₗ
  first i v := by
    rw [edgeOperator_apply]
    have h := coord_edge M v
    rw [pt_eq] at h
    erw [h, readTaylor, E_coeff, ordered_step M.D M.commute]
    exact congrArg (coord F M.M) (ordered_zero M.D _).symm

theorem taylorData_natural {M N : F.Connection} (f : M ⟶ N) (x : (ordinaryObj M).M) :
    (taylorData N).special ((((reduce F).reduce).map f).linear x) =
      ((redFrame F).map ((taylorEquiv F).inverse.map f)).hom ((taylorData M).special x) :=
  (taylorData M).special_natural (taylorData N) f _ (fun v => (coord_natural f v).symm) x

end First

section Edge
variable {B : SimplexCategory ⥤ CommRingCat.{0}} {X Y : Strat B}
local notation "p₀" => SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)
local notation "p₁" => SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)

private theorem coefficient_natural (c : EdgeCoefficient B) (f : X ⟶ Y)
    (z : pull B (0 : Fin 2) X.M) :
    c.withModule Y.M (pullMap (B := B) (0 : Fin 2) f.hom z) = f.hom (c.withModule X.M z) := by
  let p := (B.map p₀).hom
  let := p.toAlgebra
  change TensorProduct (B.obj ⦋0⦌) (B.obj ⦋1⦌) X.M at z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => erw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul b x =>
    have hb : b • gen p x = (b ⊗ₜ[B.obj ⦋0⦌] x : TensorProduct (B.obj ⦋0⦌) (B.obj ⦋1⦌) X.M) := by
      rw [gen, ModuleCat.extendRestrictScalarsAdj_unit_app_apply]
      exact (TensorProduct.smul_tmul' b (1 : B.obj ⦋1⦌) x).trans (by rw [smul_eq_mul, mul_one])
    erw [← hb, map_smul, Step.map_gen p f.hom, c.withModule_pure, c.withModule_pure, map_smul]

/-- A horizontal map commutes with extraction of any linear edge coefficient. -/
theorem edgeOperator_natural (c : EdgeCoefficient B) (f : X ⟶ Y) (x : X.M) :
    f.hom (edgeOperator c X x) = edgeOperator c Y (f.hom x) := by
  rw [edgeOperator_apply, edgeOperator_apply, ← coefficient_natural]
  apply congrArg (c.withModule Y.M)
  have h := CategoryTheory.congr_fun f.comm (gen (B.map p₁).hom x)
  exact h.symm.trans (congrArg Y.σ.ε.hom (Step.map_gen _ f.hom x))

end Edge

section Diagram
variable (F : Frame) (V : generatingSets F.R.obj)

/-- The chosen list evaluates the actual completed affine crystal. -/
@[expose] def hatListEquiv (U : Sm) (W : generatingSets U.obj) :
    Hat(U) ≌ Strat (forgetAlg (DV U W)) :=
  letI := evalList_isEquivalence U W
  (evalList U W).asEquivalence

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. The framed comparison on
completed crystals on the smooth affine. -/
@[expose] def hatFramedEquiv (hV : HasCoords F V) : Hat(F.R) ≌ F.Connection :=
  (hatListEquiv F.R V).trans (framedListEquiv F V hV)

/-- Paper: Complete Theorem I.3.4.2.1, pp. 92, 96. At q = 1 specialize
each simplex of the list by the actual quotient by h, then descend the PD
stratification to the small crystalline site. -/
@[expose] def specializeCrystal (hV : HasCoords F V) : Hat(F.R) ⥤ CrisLF(F.R) :=
  evalList F.R V ⋙ redList F.R V ⋙ (classicalListEquiv F V hV).inverse

/-- Evaluating the specialized crystal on the list recovers the specified
quotient functor, including its action on horizontal maps. -/
def specializeCrystal_list (hV : HasCoords F V) :
    specializeCrystal F V hV ⋙ (classicalListEquiv F V hV).functor ≅
      evalList F.R V ⋙ redList F.R V :=
  Functor.isoWhiskerLeft (evalList F.R V ⋙ redList F.R V) (classicalListEquiv F V hV).counitIso ≪≫
    Functor.rightUnitor _

/-- Paper: Complete Theorem I.3.4.2.1, pp. 92–96. The specialization
square on the identity presentation, with the actual small site on the left. -/
def specializeCrystal_frame (hV : HasCoords F V) :
    specializeCrystal F V hV ⋙ (classicalEquiv F.R).functor ≅
    (hatFramedEquiv F V hV).functor ⋙ (taylorEquiv F).inverse ⋙ redFrame F :=
  Functor.isoWhiskerLeft
    (evalList F.R V ⋙ redList F.R V ⋙ (classicalFrameEquiv F V hV).inverse)
    (classicalEquiv F.R).counitIso ≪≫ Functor.rightUnitor _ ≪≫
      Functor.isoWhiskerLeft (evalList F.R V) (framedListEquiv_special_frame F V hV)

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. Reduction on the operator side
lands in finite projective, integrable, PD quasi-nilpotent connections. -/
@[expose] def specializeConnection (hV : HasCoords F V) : Hat(F.R) ⥤ F.Ordinary :=
  (hatFramedEquiv F V hV).functor ⋙ (reduce F).reduce

local notation "N(" hV "," X ")" => (Functor.obj (specializeConnection F V hV) X)
local notation "S(" hV "," X ")" =>
  (Functor.obj (specializeCrystal F V hV ⋙ Equivalence.functor (classicalEquiv (Frame.R F))) X)

/-- The comparison of the two underlying modules. -/
def specialVertex (hV : HasCoords F V) (X : Hat(F.R)) : (N(hV,X)).M ≃+ (S(hV,X)).M :=
  (taylorData ((hatFramedEquiv F V hV).functor.obj X)).special.trans
    (show (S(hV,X)).M ≅ _ from (Strat.forget _).mapIso
      ((specializeCrystal_frame F V hV).app X)).toLinearEquiv.symm.toAddEquiv

private theorem specialVertex_eq (hV : HasCoords F V) (X : Hat(F.R)) (v : (N(hV,X)).M) :
    specialVertex F V hV X v = ((specializeCrystal_frame F V hV).inv.app X).hom
      ((taylorData ((hatFramedEquiv F V hV).functor.obj X)).special v) := rfl

theorem specialVertex_smul (hV : HasCoords F V) (X : Hat(F.R)) (r : F.R.obj) (v : (N(hV,X)).M) :
    specialVertex F V hV X (r • v) = pdVertex F r • specialVertex F V hV X v := by
  erw [specialVertex_eq, FramedTaylorData.special_smul, map_smul, specialVertex_eq]

/-- Paper: Complete Theorem I.3.4.2.1, p. 92. On the actual classical
diagonal, extraction in the direction yᵢ − xᵢ gives the operator induced
by Dᵢ modulo h. -/
theorem specialVertex_nabla (hV : HasCoords F V) (X : Hat(F.R)) (i : Fin F.dim) (v : (N(hV,X)).M) :
    specialVertex F V hV X ((N(hV,X)).nabla i v) =
      edgeOperator (pdCoefficient F i) (S(hV,X)) (specialVertex F V hV X v) := by
  erw [specialVertex_eq, FramedTaylorData.special_nabla, specialVertex_eq]
  exact edgeOperator_natural _ ((specializeCrystal_frame F V hV).inv.app X) _

theorem specialVertex_natural (hV : HasCoords F V) {X Y : Hat(F.R)} (f : X ⟶ Y) (v : (N(hV,X)).M) :
    specialVertex F V hV Y (((specializeConnection F V hV).map f).linear v) =
      ((classicalEquiv F.R).functor.map ((specializeCrystal F V hV).map f)).hom
        (specialVertex F V hV X v) := by
  rw [specialVertex_eq, specialVertex_eq]
  erw [taylorData_natural ((hatFramedEquiv F V hV).functor.map f)]
  exact congrArg (fun g => g.hom ((taylorData ((hatFramedEquiv F V hV).functor.obj X)).special v))
    ((specializeCrystal_frame F V hV).inv.naturality f)

end Diagram
end Masullo.Complete.Crystals
