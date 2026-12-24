module

public import Masullo.PartI.Chapter3.CompletedCrystals.ClassicalCrystallineEquivalence_Descent

/-! # Tensor comparison through finite-order descent

The tensor on the small site is computed on the underlying cartesian
modules. We compare it with scalar extension at every order and with
the tensor of the two endpoint maps on a stratification. -/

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

open MonoidalCategory ListDescent ModuleCat
open Masullo.ADII.Site (finiteCartesian)
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)
local notation "Δ" => SimplexCategory

namespace ClassicalSite
section Push
variable {K : Type} [SmallCategory K] {A B : Kᵒᵖ ⥤ CommRingCat.{0}}
  {f : A ⟶ B} (P : Extension f) (X Y : Cart A)

private def atPoint (i : Kᵒᵖ) :
    (extendScalars (f.app i).hom).obj (X.obj.obj i) ≅ (P.push.obj X).obj.obj i :=
  ((Move.unit P X).base i).choose

private def tensorPoint (i : Kᵒᵖ) :
    (extendScalars (f.app i).hom).obj ((X ⊗ Y).obj.obj i) ≅
      (P.push.obj X ⊗ P.push.obj Y).obj.obj i :=
  (Functor.Monoidal.μIso (extendScalars (f.app i).hom) (X.obj.obj i) (Y.obj.obj i)).symm ≪≫
    tensorIso (atPoint P X i) (atPoint P Y i)

private def pairGen (i : Kᵒᵖ) (x : (X ⊗ Y).obj.obj i) :
    (P.push.obj X ⊗ P.push.obj Y).obj.obj i :=
  (tensorPoint P X Y i).hom (gen (f.app i).hom x)

private theorem pairGen_tmul (i : Kᵒᵖ) (x : X.obj.obj i) (y : Y.obj.obj i) :
    pairGen P X Y i (x ⊗ₜ[A.obj i] y) =
      (P.unit X i x ⊗ₜ[B.obj i] P.unit Y i y :
        (P.push.obj X).obj.obj i ⊗[B.obj i] (P.push.obj Y).obj.obj i) := by
  have e := ((Move.unit P X).base i).choose_spec x
  have d := ((Move.unit P Y).base i).choose_spec y
  exact congrArg₂ (fun a b => a ⊗ₜ[B.obj i] b :
    (P.push.obj X).obj.obj i → (P.push.obj Y).obj.obj i → _) e d

private theorem pairGen_add (i : Kᵒᵖ) (x y : (X ⊗ Y).obj.obj i) :
    pairGen P X Y i (x + y) = pairGen P X Y i x + pairGen P X Y i y := by
  rw [pairGen, Step.gen_add, map_add]; rfl

private def pairMove : Move f (X ⊗ Y) (P.push.obj X ⊗ P.push.obj Y) where
  app := pairGen P X Y
  base i := ⟨tensorPoint P X Y i, fun _ => rfl⟩
  nat {i j} g z := by
    change X.obj.obj i ⊗[A.obj i] Y.obj.obj i at z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy =>
      let l := (P.push.obj X ⊗ P.push.obj Y).obj.map g
      let r := (X ⊗ Y).obj.map g
      exact (congrArg l (pairGen_add P X Y i x y)).trans ((l.hom.map_add _ _).trans
        ((congrArg₂ (· + ·) hx hy).trans ((pairGen_add P X Y j (r x) (r y)).symm.trans
          (congrArg (pairGen P X Y j) (r.hom.map_add x y).symm))))
    | tmul x y =>
      refine (congrArg ((P.push.obj X ⊗ P.push.obj Y).obj.map g)
        (pairGen_tmul P X Y i x y)).trans ?_
      refine Eq.trans ?_ (pairGen_tmul P X Y j (X.obj.map g x) (Y.obj.map g y)).symm
      exact congrArg₂ (fun a b => a ⊗ₜ[B.obj j] b :
        (P.push.obj X).obj.obj j → (P.push.obj Y).obj.obj j → _)
        (P.natural X g x) (P.natural Y g y)

/-- Extension along a map of diagrams commutes with tensor. -/
def pushTensor : P.push.obj (X ⊗ Y) ≅ P.push.obj X ⊗ P.push.obj Y :=
  ((Move.unit P (X ⊗ Y)).compare (pairMove P X Y)).choose

theorem pushTensor_gen (i : Kᵒᵖ) (x : X.obj.obj i) (y : Y.obj.obj i) :
    (pushTensor P X Y).hom.hom.app i (P.unit (X ⊗ Y) i (x ⊗ₜ[A.obj i] y)) =
      (P.unit X i x ⊗ₜ[B.obj i] P.unit Y i y :
        (P.push.obj X).obj.obj i ⊗[B.obj i] (P.push.obj Y).obj.obj i) :=
  (((Move.unit P (X ⊗ Y)).compare (pairMove P X Y)).choose_spec i _).trans
    (pairGen_tmul P X Y i x y)

end Push


section Nerve
variable {B : Δ ⥤ CommRingCat.{0}} (X Y T : Strat B)
local notation "N(" M ")" => (Functor.obj (Equivalence.functor (Site.Lifting.nerveEquiv _)) M)
local notation "pt(" n ")" => (op (op ⦋n⦌))
local notation "pos(" i ")" => (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)

private def fibreAt {Z W : Cart (onNerve B)} (k : Z ≅ W) (n : ℕ) :
    fiber B Z ⦋n⦌ ≅ fiber B W ⦋n⦌ :=
  ((finiteCartesian (onNerve B)).ι ⋙ PresheafOfModules.evaluation
    (onNerve B ⋙ forget₂ _ RingCat) pt(n)).mapIso k

variable (k : N(T) ≅ N(X) ⊗ N(Y))

private def tensorVertex : (X ⊗ Y).M ≅ T.M :=
  tensorIso (nerveVertex X) (nerveVertex Y) ≪≫
    (nerveVertex T ≪≫ fibreAt k 0).symm

private theorem tensorVertex_gen (x : X.M) (y : Y.M) :
    k.hom.hom.app pt(0) ((nerveVertex T).hom
      ((tensorVertex X Y T k).hom (x ⊗ₜ[B.obj ⦋0⦌] y))) =
        ((nerveVertex X).hom x ⊗ₜ[B.obj ⦋0⦌] (nerveVertex Y).hom y :
          fiber B N(X) ⦋0⦌ ⊗[B.obj ⦋0⦌] fiber B N(Y) ⦋0⦌) :=
  CategoryTheory.congr_fun (Iso.inv_hom_id (nerveVertex T ≪≫ fibreAt k 0))
    ((tensorIso (nerveVertex X) (nerveVertex Y)).hom (x ⊗ₜ[B.obj ⦋0⦌] y))

private theorem tensorEndpoint (i : Fin 2) :
    pullMap (B := B) i (tensorVertex X Y T k).hom ≫ (nerveAt T i).hom ≫ (fibreAt k 1).hom =
      (pullTensor B X.M Y.M i).hom ≫ ((nerveAt X i).hom ⊗ₘ (nerveAt Y i).hom) := by
  apply ((extendRestrictScalarsAdj (B.map pos(i)).hom).homEquiv _ _).injective
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro x y
  let p := (B.map pos(i)).hom
  let a := (tensorVertex X Y T k).hom
  let v := (nerveVertex T).hom (a (x ⊗ₜ[B.obj ⦋0⦌] y))
  refine (congrArg ((nerveAt T i).hom ≫ (fibreAt k 1).hom)
    (Step.map_gen p a (x ⊗ₜ[B.obj ⦋0⦌] y))).trans ?_
  refine (congrArg (fibreAt k 1).hom (nerveAt_gen T i _)).trans ?_
  refine (PresheafOfModules.naturality_apply k.hom.hom pos(i).op.op v).trans ?_
  refine (congrArg ((N(X) ⊗ N(Y)).obj.map pos(i).op.op) (tensorVertex_gen X Y T k x y)).trans ?_
  exact congrArg₂ (fun a b => a ⊗ₜ[B.obj ⦋1⦌] b :
    fiber B N(X) ⦋1⦌ → fiber B N(Y) ⦋1⦌ → _)
    (nerveAt_gen X i x).symm (nerveAt_gen Y i y).symm

private theorem tensorEdge :
    (X ⊗ Y).σ.ε.hom ≫ (pullTensor B X.M Y.M (0 : Fin 2)).hom ≫
      ((nerveAt X 0).hom ⊗ₘ (nerveAt Y 0).hom) =
    (pullTensor B X.M Y.M (1 : Fin 2)).hom ≫ ((nerveAt X 1).hom ⊗ₘ (nerveAt Y 1).hom) := by
  change ((pullTensor B X.M Y.M (1 : Fin 2)).hom ≫
    (X.σ.ε.hom ⊗ₘ Y.σ.ε.hom) ≫ (pullTensor B X.M Y.M (0 : Fin 2)).inv) ≫ _ = _
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, tensorHom_comp_tensorHom,
    nerveAt_edge, nerveAt_edge]

private def tensorIsoOf (k : N(T) ≅ N(X) ⊗ N(Y)) :
    X ⊗ Y ≅ T :=
  Strat.isoMk (tensorVertex X Y T k) (by
    erw [← cancel_mono ((nerveAt T (0 : Fin 2)).hom ≫ (fibreAt k 1).hom),
      Category.assoc, ← Category.assoc T.σ.ε.hom, nerveAt_edge, tensorEndpoint,
      Category.assoc, tensorEndpoint, tensorEdge])

/-- The tensor of stratifications describes the pointwise tensor on the entire nerve. -/
def nerveTensor : N(X ⊗ Y) ≅ N(X) ⊗ N(Y) :=
  let k := (Site.Lifting.nerveEquiv B).counitIso.app (N(X) ⊗ N(Y))
  (Site.Lifting.nerveEquiv B).functor.mapIso (tensorIsoOf X Y _ k) ≪≫ k

end Nerve


section Descent
open Limits

/-- The comparison with the tensor at all levels of the tower. -/
def reduceToTensor (B : (ℕ+)ᵒᵖ ⥤ Δ ⥤ CommRingCat.{0}) (hs : SurjSteps B) (hn : NilKernels B)
    (X Y : Strat (limit B)) :
    (reduceTo B hs hn).functor.obj (X ⊗ Y) ≅
      (reduceTo B hs hn).functor.obj X ⊗ (reduceTo B hs hn).functor.obj Y :=
  let P := (exists_extension (piMap B)).some
  let D := diagonal B
  (D ⋙ P.push).mapIso (nerveTensor X Y) ≪≫
    pushTensor P (D.obj ((Site.Lifting.nerveEquiv _).functor.obj X))
      (D.obj ((Site.Lifting.nerveEquiv _).functor.obj Y))

private def descendTensor {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [MonoidalCategory B] [MonoidalCategory C]
    (e : B ≌ C) (F : A ⥤ B) (G : A ⥤ C) (i : F ⋙ e.functor ≅ G)
    (t : ∀ X Y, e.functor.obj (X ⊗ Y) ≅ e.functor.obj X ⊗ e.functor.obj Y)
    (X Y Z : A) (k : G.obj Z ≅ G.obj X ⊗ G.obj Y) :
    F.obj Z ≅ F.obj X ⊗ F.obj Y :=
  e.functor.preimageIso (i.app Z ≪≫ k ≪≫ tensorIso (i.symm.app X) (i.symm.app Y) ≪≫
    (t (F.obj X) (F.obj Y)).symm)

open Masullo.ADII.Site.ChartLabels

private def rowTensor (U : Sm) (V : generatingSets U.obj) (X Y : Hat(U)) :
    let R := etaleRings (smoothSpec.obj (op U))
    let D := equalOrders R ⋙ atRow (levels R) (identityLabel U V)
    D.obj (X ⊗ Y) ≅ D.obj X ⊗ D.obj Y := by
  intro R D
  exact Iso.refl _

/-- The tensor comparison for evaluation of actual completed crystals. -/
def evalListTensor (U : Sm) (V : generatingSets U.obj) (X Y : Hat(U)) :
    (evalList U V).obj (X ⊗ Y) ≅ (evalList U V).obj X ⊗ (evalList U V).obj Y :=
  let R := etaleRings (smoothSpec.obj (op U))
  let D := equalOrders R ⋙ atRow (levels R) (identityLabel U V)
  let P := identityExtension U V
  descendTensor (reduceTo (diagonalTower U V) (diagonalTower_surj U V) (diagonalTower_nil U V))
    (evalList U V) (D ⋙ P.push) (evalList_quotients U V)
    (reduceToTensor _ _ _) X Y (X ⊗ Y)
    (P.push.mapIso (rowTensor U V X Y) ≪≫ pushTensor P (D.obj X) (D.obj Y))

variable (H : GlobalCris.Situation.{0})

/-- The tensor product on the GB site, formed on the underlying systems. -/
def bundleTensor (X Y : (classicalBundles H).FullSubcategory) :
    (classicalBundles H).FullSubcategory :=
  letI := forgetSheaf_equivalence H
  (forgetSheaf H).inv.obj ((forgetSheaf H).obj X ⊗ (forgetSheaf H).obj Y)

/-- The underlying modules are the pointwise tensor products on all PD thickenings. -/
def bundleTensorIso (X Y : (classicalBundles H).FullSubcategory) :
    (forgetSheaf H).obj (bundleTensor H X Y) ≅ (forgetSheaf H).obj X ⊗ (forgetSheaf H).obj Y :=
  letI := forgetSheaf_equivalence H
  (forgetSheaf H).asEquivalence.counitIso.app _

local notation "site(" U ")" => integralSituation (AlgebraicGeometry.Spec
  (ObjectProperty.FullSubcategory.obj U))
variable (U : Sm)

private def readTensor (X Y : CrisLF(U)) :
    (readTower U).functor.obj (bundleTensor site(U) X Y) ≅
      (readTower U).functor.obj X ⊗ (readTower U).functor.obj Y :=
  let P := (exists_extension (towerRings U).hom).some
  let D := Site.restrictCrystal (diagram U) (coefficients site(U))
  (D ⋙ P.push).mapIso (bundleTensorIso site(U) X Y) ≪≫
    pushTensor P ((evaluate U).obj X) ((evaluate U).obj Y)

private def reduceTensor (X Y : Strat (PDnerve U U)) :
    (reduceTower U).functor.obj (X ⊗ Y) ≅
      (reduceTower U).functor.obj X ⊗ (reduceTower U).functor.obj Y :=
  let e := reduceTo (tower U) (tower_surj U) (tower_nil U)
  e.functor.mapIso (FrameChange.bcTensor (toLimit U) X Y) ≪≫
    reduceToTensor _ _ _ ((bc (toLimit U)).obj X) ((bc (toLimit U)).obj Y)

/-- The tensor on the entire classical site gives the tensor on the PD diagonal. -/
def classicalTensor (X Y : CrisLF(U)) :
    (classicalEquiv U).functor.obj (bundleTensor site(U) X Y) ≅
      (classicalEquiv U).functor.obj X ⊗ (classicalEquiv U).functor.obj Y :=
  descendTensor (reduceTower U) (classicalEquiv U).functor (readTower U).functor
    (classicalEquiv_orders U) (reduceTensor U) X Y _ (readTensor U X Y)

end Descent

end ClassicalSite
end Masullo.Complete.Crystals
