module

public import Masullo.PartI.Chapter3.Periods.BettiLatticesExact_Descent
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Colimits.CohomologyPullbackMap

/-! # Functorial pullbacks on finite and integral étale cohomology

Paper: Complete, proof of Theorem I.3.5.3.2, p. 103. Finite-coefficient étale pullbacks
via `Stacks.EtaleCohomology.smallEtalePullbackAbConstantIso` and contravariant pullbacks
on `etaleCohomology` characterized on the actual limit coordinates `actualPi`.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.IntegralEtale

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Masullo.ADI.Scholze

attribute [local instance] HasExt.standard HasDerivedCategory.standard

local notation "B(" N ")" => Localization.Away ((N : ℕ+) : ℤ)
local notation "Base(" N ")" => Spec (CommRingCat.of B(N))
local notation "padicSpec(" p "," N ")" => Spec.map (CommRingCat.ofHom
  (RingHom.comp (algebraMap ℚ ℂ_[p]) (bettiToRat N)))

section FinitePullback

open Stacks.EtaleCohomology CategoryTheory.Abelian

/-- Pullback on finite-coefficient étale cohomology along `f : U ⟶ V`, using
`Stacks.EtaleCohomology.smallEtalePullbackAbConstantIso`. -/
public def finiteEtaleMap {U V : Scheme.{0}} (f : U ⟶ V) (i : ℕ) :
    etaleFunctor V i ⟶ etaleFunctor U i where
  app A := AddCommGrpCat.ofHom {
    toFun := fun x => (Ext.mk₀.{2} ((smallEtalePullbackAbConstantIso f).inv.app
      (AddCommGrpCat.of (ULift.{1} ℤ)))).comp
        ((Ext.mapExactFunctor.{2, 2} (smallEtalePullbackAb f) x).comp
          (Ext.mk₀.{2} ((smallEtalePullbackAbConstantIso f).hom.app A)) (add_zero i)) (zero_add i)
    map_zero' := by simp only [Ext.mapExactFunctor_zero, Ext.zero_comp, Ext.comp_zero]
    map_add' := by
      intros
      simp only [Ext.mapExactFunctor_add, Ext.add_comp, Ext.comp_add] }
  naturality := by
    intro A B r
    apply AddCommGrpCat.ext
    intro x
    let e := smallEtalePullbackAbConstantIso f
    let d := Ext.mk₀.{2} (e.inv.app (AddCommGrpCat.of (ULift.{1} ℤ)))
    let F := smallEtalePullbackAb f
    let a := (constantSheaf V.smallEtaleTopology AddCommGrpCat.{1}).map r
    let b := (constantSheaf U.smallEtaleTopology AddCommGrpCat.{1}).map r
    let y : Sheaf.H.{2} ((constantSheaf V.smallEtaleTopology _).obj A) i := x
    change d.comp (((Ext.mapExactFunctor.{2, 2} F (y.comp (Ext.mk₀.{2} a) (add_zero i)))).comp
      (Ext.mk₀.{2} (e.hom.app B)) (add_zero i)) (zero_add i) =
        (d.comp (((Ext.mapExactFunctor.{2, 2} F y)).comp (Ext.mk₀.{2} (e.hom.app A))
          (add_zero i)) (zero_add i)).comp (Ext.mk₀.{2} b) (add_zero i)
    have h : F.map a ≫ e.hom.app B = e.hom.app A ≫ b := e.hom.naturality r
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero,
      Ext.mk₀_comp_mk₀, h, Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero,
      Ext.mk₀_comp_mk₀]

/-- Formula on Ext classes, with the constant sheaf identified at both endpoints. -/
public theorem finiteEtaleMap_apply {U V : Scheme.{0}} (f : U ⟶ V) (i : ℕ)
    (A : AddCommGrpCat.{1}) (x : Sheaf.H.{2} ((constantSheaf V.smallEtaleTopology _).obj A) i) :
    ((finiteEtaleMap f i).app A x : Sheaf.H.{2} ((constantSheaf U.smallEtaleTopology _).obj A) i) =
      (Ext.mk₀.{2} ((smallEtalePullbackAbConstantIso f).inv.app
        (AddCommGrpCat.of (ULift.{1} ℤ)))).comp
        ((Ext.mapExactFunctor.{2, 2} (smallEtalePullbackAb f) x).comp
          (Ext.mk₀.{2} ((smallEtalePullbackAbConstantIso f).hom.app A)) (add_zero i)) (zero_add i) := by
  rfl

/-- Functoriality of `finiteEtaleMap` on compositions (Ext universe 2). -/
public theorem finiteEtaleMap_comp {U V W : Scheme.{0}} (g : U ⟶ V) (f : V ⟶ W) (i : ℕ) :
    finiteEtaleMap (g ≫ f) i = finiteEtaleMap f i ≫ finiteEtaleMap g i := by
  refine NatTrans.ext (funext fun A => AddCommGrpCat.ext fun x => ?_)
  let C := smallEtalePullbackAbComp' g f (g ≫ f) rfl
  let Z₀ : AddCommGrpCat.{1} := AddCommGrpCat.of (ULift.{1} ℤ)
  have hcomp : Ext.mapExactFunctor.{2, 2} (smallEtalePullbackAb f ⋙ smallEtalePullbackAb g) x =
      Ext.mapExactFunctor.{2, 2} (smallEtalePullbackAb g)
        (Ext.mapExactFunctor.{2, 2} (smallEtalePullbackAb f) x) :=
    Ext.comp_mapExactFunctor.{2, 2, 2} x (smallEtalePullbackAb f) (smallEtalePullbackAb g)
  have hnat := Ext.mapExactFunctor_comp_mk₀_natTransApp.{2, 2} x C.hom
  have hx : Ext.mapExactFunctor.{2, 2} (smallEtalePullbackAb g)
        (Ext.mapExactFunctor.{2, 2} (smallEtalePullbackAb f) x) =
      (Ext.mk₀.{2} (C.hom.app ((constantSheaf W.smallEtaleTopology _).obj Z₀))).comp
        ((Ext.mapExactFunctor.{2, 2} (smallEtalePullbackAb (g ≫ f)) x).comp
          (Ext.mk₀.{2} (C.inv.app ((constantSheaf W.smallEtaleTopology _).obj A))) (add_zero i))
        (zero_add i) := by
    rw [← hcomp, ← Ext.comp_assoc_of_third_deg_zero, ← hnat, Ext.comp_assoc_of_third_deg_zero,
      Ext.mk₀_comp_mk₀, Iso.hom_inv_id_app, Ext.comp_mk₀_id]
  have hinv := smallEtalePullbackAbConstantIso_comp_inv_app g f (g ≫ f) rfl Z₀
  have hhom : (smallEtalePullbackAbConstantIso (g ≫ f)).hom.app A =
      C.inv.app ((constantSheaf W.smallEtaleTopology _).obj A) ≫
        (smallEtalePullbackAb g).map ((smallEtalePullbackAbConstantIso f).hom.app A) ≫
        (smallEtalePullbackAbConstantIso g).hom.app A := by
    have h := congrArg (fun e => e.hom.app A) (smallEtalePullbackAbConstantIso_comp g f (g ≫ f) rfl)
    simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
      Functor.whiskerLeft_app, Iso.symm_hom, Functor.isoWhiskerRight_hom,
      Functor.whiskerRight_app, Functor.associator_inv_app, Category.id_comp] at h
    exact (Iso.eq_inv_comp (C.app _)).mpr h
  rw [NatTrans.comp_app, AddCommGrpCat.comp_apply]
  erw [finiteEtaleMap_apply, finiteEtaleMap_apply, finiteEtaleMap_apply]
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  rw [hx, hinv, hhom]
  simp only [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀_assoc, Category.assoc]
  rfl

/-- Pullback by the identity is idempotent by composition. It is also injective,
since the comparison of the inverse image with the identity recovers the class. -/
public theorem finiteEtaleMap_id (U : Scheme.{0}) (i : ℕ) :
    finiteEtaleMap (𝟙 U) i = 𝟙 (etaleFunctor U i) := by
  have hidem : finiteEtaleMap (𝟙 U) i ≫ finiteEtaleMap (𝟙 U) i = finiteEtaleMap (𝟙 U) i := by
    rw [← finiteEtaleMap_comp, Category.id_comp]
  refine NatTrans.ext (funext fun A => AddCommGrpCat.ext fun x => ?_)
  let D := smallEtalePullbackAbIdOf (𝟙 U) rfl
  let C := smallEtalePullbackAbConstantIso (𝟙 U)
  let Z₀ : AddCommGrpCat.{1} := AddCommGrpCat.of (ULift.{1} ℤ)
  let K := constantSheaf U.smallEtaleTopology AddCommGrpCat.{1}
  -- Undo the two constant-sheaf identifications to recover the action of inverse image.
  let strip (z : Sheaf.H.{2} (K.obj A) i) :=
    (Ext.mk₀.{2} (C.hom.app Z₀)).comp
      (z.comp (Ext.mk₀.{2} (C.inv.app A)) (add_zero i)) (zero_add i)
  have hstrip (y : Sheaf.H.{2} (K.obj A) i) :
      strip ((finiteEtaleMap (𝟙 U) i).app A y) =
        Ext.mapExactFunctor.{2, 2} (smallEtalePullbackAb (𝟙 U)) y := by
    dsimp only [strip, C]
    rw [finiteEtaleMap_apply, Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero,
      ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀,
      Iso.hom_inv_id_app, Iso.hom_inv_id_app, Ext.mk₀_id_comp]
    exact Ext.comp_mk₀_id _
  -- Transport along the comparison with the identity functor.
  let undo (z : Sheaf.H.{2} (K.obj A) i) : Sheaf.H.{2} (K.obj A) i :=
    (Ext.mk₀.{2} (D.inv.app (K.obj Z₀))).comp
      ((strip z).comp (Ext.mk₀.{2} (D.hom.app (K.obj A))) (add_zero i)) (zero_add i)
  have left : Function.LeftInverse undo ((finiteEtaleMap (𝟙 U) i).app A) := by
    intro y
    have hnat := Ext.mapExactFunctor_comp_mk₀_natTransApp.{2, 2} y D.hom
    dsimp only [undo]
    rw [hstrip, hnat, Ext.id_mapExactFunctor, ← Ext.comp_assoc_of_second_deg_zero,
      Ext.mk₀_comp_mk₀, Iso.inv_hom_id_app, Ext.mk₀_id_comp]
  exact left.injective (congrArg (fun t => t.app A x) hidem)

end FinitePullback

section Pullback

variable (p : Nat.Primes) [Fact p.val.Prime] {N : ℕ+} {X Y Z : Over Base(N)}

/-- The map of geometric generic fibres induced by a morphism over the base. -/
@[expose] public def padicFiberMap (f : X ⟶ Y) : padicFiber p X.hom ⟶ padicFiber p Y.hom :=
  ((Over.pullback padicSpec(p.val, N)).map f).left

public theorem padicFiberMap_id (X : Over Base(N)) :
    padicFiberMap p (𝟙 X) = 𝟙 (padicFiber p X.hom) :=
  congrArg Over.Hom.left ((Over.pullback padicSpec(p.val, N)).map_id X)

public theorem padicFiberMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    padicFiberMap p (f ≫ g) = padicFiberMap p f ≫ padicFiberMap p g :=
  congrArg Over.Hom.left ((Over.pullback padicSpec(p.val, N)).map_comp f g)

/-- Paper: Complete proof of Theorem I.3.5.3.2, p. 103. Pullback of integral étale
classes on the geometric generic fibres. Naturality in the coefficients gives
both compatibility with reduction and linearity over the p-adic integers. -/
public def etalePullback (n : ℕ) (f : X ⟶ Y) :
    etaleCohomology p Y.hom n →ₗ[ℤ_[p.val]] etaleCohomology p X.hom n where
  toFun x := ofCompatible p X.hom n
    (fun k => (finiteEtaleMap (padicFiberMap p f) n).app (coefficients p k)
      (actualPi p Y.hom n k x))
    (fun k => by rw [← NatTrans.naturality_apply, actualPi_reduce])
  map_add' x y := by
    apply actualPi_ext p X.hom n
    intro k
    simp only [actualPi_ofCompatible, map_add]
  map_smul' a x := by
    apply actualPi_ext p X.hom n
    intro k
    simp only [RingHom.id_apply, actualPi_ofCompatible, actualPi_smul, NatTrans.naturality_apply]

/-- The integral pullback induces the specified finite pullback in each coordinate. -/
public theorem actualPi_etalePullback (n : ℕ) (f : X ⟶ Y) (k : ℕ)
    (x : etaleCohomology p Y.hom n) :
    actualPi p X.hom n k (etalePullback p n f x) =
      (finiteEtaleMap (padicFiberMap p f) n).app (coefficients p k) (actualPi p Y.hom n k x) := by
  exact actualPi_ofCompatible p X.hom n _ _ k

/-- The identity acts identically on integral étale cohomology. -/
public theorem etalePullback_id (n : ℕ) (X : Over Base(N)) :
    etalePullback p n (𝟙 X) = LinearMap.id := by
  refine LinearMap.ext fun x => actualPi_ext p X.hom n fun k => ?_
  rw [actualPi_etalePullback, padicFiberMap_id, finiteEtaleMap_id]
  rfl

/-- Integral étale pullbacks compose contravariantly. -/
public theorem etalePullback_comp (n : ℕ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    etalePullback p n (f ≫ g) = (etalePullback p n f).comp (etalePullback p n g) := by
  refine LinearMap.ext fun x => actualPi_ext p X.hom n fun k => ?_
  simp only [LinearMap.comp_apply, actualPi_etalePullback, padicFiberMap_comp,
    finiteEtaleMap_comp, NatTrans.comp_app, AddCommGrpCat.comp_apply]

end Pullback

end Masullo.Complete.BettiLattices.IntegralEtale
