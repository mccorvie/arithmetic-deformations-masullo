module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebras_Completion
public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebras_EtaleFibre
import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebras_Enlargement

/-!
# The completed étale rings and the map from the factorial rings

Paper: Complete Theorem II.3.7.1.4, pp. 205–206. The étale rings on the chart diagram are completed
at the joint ideal. Completion of the map of rings from the factorial site to the étale site is a
map of diagrams of algebras over the completed base `B`. It commutes strictly with the completion
maps on the original rings.
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction StringCobar
open CompletedSupplements PrimeComparison UncompletedSiteCompletion UncompletedProper
open PrimewiseComparisonUncompleted PrimewiseComparisonUncompleted.FactorialProduct
attribute [local instance] HasDerivedCategory.standard

universe u

section Modules
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {𝒞 : Type (u+1)} [Category.{u} 𝒞]
  (T : 𝒞 ⥤ CommAlgCat.{u} A) (N : AllOrders.Normalized G) (p : Nat.Primes)
  (J : JointCompletion N)

local notation "B" => CompletedBase J.prism p
local notation "Â" => AdicCompletion G.I A
local notation "α" => RingHom.comp (toCompletedBase J.prism p) (algebraMap A Â)
local notation "W" => projectionLift A
local notation "Y(" i ")" => (Functor.obj T i : CommAlgCat A)
local notation "Z(" i ")" => jointRing G T p i
local notation "ι(" i ")" => jointUnit G T p i

/-- The underlying modules of the completed rings over the original base. -/
@[expose] def jointModules : 𝒞 ⥤ ModuleCat.{u+1} A :=
  algebraModules (toCompletedBase J.prism p) (jointRings T N p J) ⋙
    ModuleCat.restrictScalars (algebraMap A Â)

private def extendUnit (i : 𝒞) :
    (T ⋙ algebraModule A ⋙ W).obj i ⟶ (jointModules T N p J).obj i :=
  ModuleCat.ofHom (X := (T ⋙ algebraModule A ⋙ W).obj i) (Y := (jointModules T N p J).obj i)
    { toFun := fun x => ULift.up (ι(i) x.down)
      map_add' := fun x y => congrArg ULift.up (map_add ι(i) x.down y.down)
      map_smul' := fun a x => by
        apply ULift.ext
        let y : Y(i) := x.down
        change ι(i) (a • y) = jointScalars T N p J i (α a) * ι(i) y
        rw [Algebra.smul_def a y, map_mul]
        exact congrArg (· * ι(i) y) (jointScalars_apply T N p J i a).symm }

/-- The completion maps, on underlying modules over the original base. -/
def jointModuleUnit : T ⋙ algebraModule A ⋙ W ⟶ jointModules T N p J where
  app i := extendUnit T N p J i
  naturality _ _ g := ModuleCat.hom_ext (LinearMap.ext fun x =>
    congrArg ULift.up (jointRingMap_apply N p (T.map g) x.down).symm)

theorem jointModuleUnit_apply (i : 𝒞) (x : Y(i)) :
    ((jointModuleUnit T N p J).app i).hom (ULift.up x) = ULift.up (ι(i) x) := by rfl

/-- On regular rings the completion map is an isomorphism on the joint fibre. -/
theorem jointModuleUnit_fibre (i : 𝒞)
    (h : JointRegular (UncompletedSiteCompletion.generator N) (p.val : A)
      ((T ⋙ algebraModule A ⋙ W).obj i)) :
    JointFibre (UncompletedSiteCompletion.generator N) (p.val : A)
      ((jointModuleUnit T N p J).app i) := by
  refine completion_fibre _ (algebraMap A Y(i)) (H := jointIdeal G T p i) ?_
    (AddEquiv.ulift.symm : Y(i) ≃+ ULift.{u+1} Y(i))
    (AddEquiv.ulift.symm : Z(i) ≃+ ULift.{u+1} Z(i)) ?_ ?_ ?_ h
  · rw [jointIdeal, (UncompletedSiteCompletion.generator_spec N).1]
  · intro a x
    exact congrArg ULift.up (Algebra.smul_def a x).symm
  · intro a x
    exact congrArg (fun z : Z(i) => ULift.up (z * (show Z(i) from x)))
      (jointScalars_apply T N p J i a).symm
  · intro x
    rfl

end Modules

section First
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (N : AllOrders.Normalized G)
  (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)

local notation "L" => Masullo.PartII.Chapter2.Chart f × SimplexCategory
local notation "B" => CompletedBase J.prism p
local notation "Â" => AdicCompletion G.I A
local notation "R" => rings f N k
local notation "E" => etaleRings f N k

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. The completed étale rings on the chart
diagram, as algebras over the completed base `B`. -/
@[expose] def etaleCompletedRings : L ⥤ CommAlgCat.{u} B := jointRings E N p J

/-- The first arrow on one chart and in one simplicial degree. -/
def firstRing (i : L) : completedRing f N k p i →+* jointRing G E p i :=
  jointRingMap (T := R) (T' := E) N p ((etaleUnit f N k).app i)

theorem firstRing_unit (i : L) :
    (firstRing f N k p i).comp (FactorialProduct.completionUnit f N k p i) =
      (jointUnit G E p i).comp ((etaleUnit f N k).app i).hom.toRingHom :=
  jointRingMap_unit (T := R) (T' := E) N p ((etaleUnit f N k).app i)

/-- On elements of a factorial ring the first arrow is the map to the étale ring. -/
theorem firstRing_apply (i : L) (x : (R).obj i) :
    firstRing f N k p i (FactorialProduct.completionUnit f N k p i x) =
      jointUnit G E p i (((etaleUnit f N k).app i).hom x) :=
  RingHom.congr_fun (firstRing_unit f N k p i) x

/-- The first arrow on one chart is the only ring map that extends the map of original rings. -/
theorem firstRing_unique (i : L) (u : completedRing f N k p i →+* jointRing G E p i)
    (hu : u.comp (FactorialProduct.completionUnit f N k p i) =
      (jointUnit G E p i).comp ((etaleUnit f N k).app i).hom.toRingHom) :
    u = firstRing f N k p i :=
  (jointMap_exists (T := R) (T' := E) N p ((etaleUnit f N k).app i)).unique hu
    (firstRing_unit f N k p i)

theorem firstRing_scalars (i : L) :
    (firstRing f N k p i).comp (scalars f N k p J i) = jointScalars E N p J i := by
  refine (jointScalars_exists E N p J i).unique ?_ (jointScalars_base E N p J i)
  refine RingHom.ext fun x => ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, scalars_apply, firstRing_apply, AlgHom.commutes]
  rfl

theorem firstRing_natural {i j : L} (g : i ⟶ j) :
    (firstRing f N k p j).comp (ringTransition f N k p g) =
      (jointRingMap N p ((E).map g)).comp (firstRing f N k p i) := by
  have := jointRing_complete E N p j
  refine (extension (joint_fg f N k p i) (K := (jointIdeal G E p j).map (jointUnit G E p j))
    (jointIdeal_map (T := R) (T' := E) G p ((R).map g ≫ (etaleUnit f N k).app j)).le).unique
      ?_ ?_
  · refine RingHom.ext fun x => ?_
    exact (congrArg (firstRing f N k p j) (ringTransition_apply f N k p g x)).trans
      (firstRing_apply f N k p j _)
  · refine RingHom.ext fun x => ?_
    refine (congrArg (jointRingMap N p ((E).map g)) (firstRing_apply f N k p i x)).trans ?_
    refine (jointRingMap_apply N p ((E).map g) _).trans ?_
    exact congrArg (jointUnit G E p j)
      (ConcreteCategory.congr_hom ((etaleUnit f N k).naturality g) x).symm

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. The first arrow on the completed rings, as a
map of diagrams of algebras over the completed base `B`. -/
@[expose] def firstRings : completedRings f N k p J ⟶ etaleCompletedRings f N k p J where
  app i :=
    letI := jointRingAlgebra E N p J i
    CommAlgCat.ofHom { firstRing f N k p i with
      commutes' := RingHom.congr_fun (firstRing_scalars f N k p J i) }
  naturality _ _ g := CommAlgCat.hom_ext (AlgHom.ext
    (RingHom.congr_fun (firstRing_natural f N k p g)))

theorem firstRings_apply (i : L) (x : completedRing f N k p i) :
    ((firstRings f N k p J).app i).hom x = firstRing f N k p i x := by rfl

/-- The completion map of the étale rings, on underlying modules over the original base. -/
@[expose] def etaleCompletion : etaleModules f N k ⟶ jointModules E N p J :=
  jointModuleUnit E N p J

/-- The first arrow on underlying modules over the adic completion of the original base. -/
@[expose] def firstModules :
    algebraModules (toCompletedBase J.prism p) (completedRings f N k p J) ⟶
      algebraModules (toCompletedBase J.prism p) (etaleCompletedRings f N k p J) :=
  Functor.whiskerRight (firstRings f N k p J)
    ((modules B ⋙ ModuleCat.uliftFunctor.{u+1,u} B) ⋙
      ModuleCat.restrictScalars (toCompletedBase J.prism p))

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206. Completion commutes with the map from the
factorial rings to the étale rings, as a strict square of diagrams of modules. -/
theorem firstModules_square :
    diagramUnit f N k p J ≫ Functor.whiskerRight (firstModules f N k p J)
        (ModuleCat.restrictScalars (algebraMap A Â)) =
      etaleModuleUnit f N k ≫ etaleCompletion f N k p J := by
  refine NatTrans.ext (funext fun i => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  obtain ⟨x⟩ := x
  obtain ⟨y, rfl⟩ := (asIso ((underlying f N k).hom.app i)).toLinearEquiv.surjective x
  refine (congrArg (Functor.whiskerRight (firstModules f N k p J)
    (ModuleCat.restrictScalars (algebraMap A Â)) |>.app i |>.hom)
      (diagramUnit_apply f N k p J i y)).trans ?_
  refine Eq.trans ?_ (congrArg ((etaleCompletion f N k p J).app i).hom
    (etaleModuleUnit_apply f N k i y)).symm
  exact congrArg ULift.up (firstRing_apply f N k p i y)

variable [Smooth f]

/-- The completion map of the étale rings is an isomorphism on the joint fibre. -/
theorem etaleCompletion_fibre (i : L) :
    JointFibre (UncompletedSiteCompletion.generator N) (p.val : A)
      ((etaleCompletion f N k p J).app i) :=
  jointModuleUnit_fibre E N p J i (etale_regular f N k p J i)

/-- The completion map of the factorial rings is an isomorphism on the joint fibre. -/
theorem diagramUnit_fibre (i : L) :
    JointFibre (UncompletedSiteCompletion.generator N) (p.val : A)
      ((diagramUnit f N k p J).app i) := by
  let e := ((underlying f N k).app i).toLinearEquiv
  refine completion_fibre _ (algebraMap A ((R).obj i)) (H := jointIdeal G R p i) ?_
    (e.toAddEquiv.trans (AddEquiv.ulift.{u,u+1}.symm))
    (AddEquiv.ulift.symm : completedRing f N k p i ≃+ ULift.{u+1} (completedRing f N k p i))
    ?_ ?_ ?_ (orig_regular f N k p J i)
  · rw [jointIdeal, (UncompletedSiteCompletion.generator_spec N).1]
  · intro a x
    refine congrArg ULift.up ?_
    exact (congrArg e (Algebra.smul_def a x).symm).trans (map_smul e a x)
  · intro a x
    exact congrArg (fun z : completedRing f N k p i =>
      ULift.up (z * (show completedRing f N k p i from x))) (scalars_apply f N k p J i a).symm
  · intro x
    exact diagramUnit_apply f N k p J i x

end First

end Masullo.ADIV.CompletedSiteAlgebras
