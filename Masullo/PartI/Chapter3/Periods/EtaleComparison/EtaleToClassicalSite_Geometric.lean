module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite_BaseChange
public import Mathlib.Topology.Sheaves.Functors

/-!
# Geometric naturality of the étale-to-classical morphism

Paper: Complete Theorem I.3.5.3.2, p. 104. Apply the two base change
isomorphisms of sites to sheaves. The dense inclusion of opens is an
equivalence on sheaves, so the square descends to classical direct images.
Taking adjoints gives the corresponding square of inverse images.
-/

noncomputable section
namespace Masullo.Complete.EtaleToClassicalSite
open CategoryTheory Limits TopologicalSpace AlgebraicGeometry
open Masullo.ADI.Scholze Stacks.EtaleCohomology

local notation "pt" => Spec (CommRingCat.of ℂ)
local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "J(" T ")" => Opens.grothendieckTopology T
local notation "C(" s ")" => complexPointSpace s
local notation "R(" T ")" =>
  Functor.sheafPushforwardContinuous (openBasis T) Ab₁ J(T) (localTopology T)
local notation "E(" T ")" => Equivalence.inverse (Functor.asEquivalence R(T))
local notation "L(" f "," T "," W ")" =>
  Functor.sheafPushforwardContinuous (localBaseChange f) Ab₁ (localTopology W) (localTopology T)
local notation "A(" s ")" =>
  Functor.sheafPushforwardContinuous (realize s) Ab₁
    (Scheme.smallEtaleTopology _) (localTopology C(s))

section Classical

variable {T W : TopCat.{0}} (f : T ⟶ W)

private def onBasis :
    L(f,T,W) ⋙ R(W) ≅ R(T) ⋙ TopCat.Sheaf.pushforward Ab₁ f := by
  have := Functor.isContinuous_comp (openBasis W) (localBaseChange f)
    J(W) (localTopology W) (localTopology T)
  have := Functor.isContinuous_comp (Opens.map f) (openBasis T)
    J(W) J(T) (localTopology T)
  exact Functor.sheafPushforwardContinuousIso (openBaseChangeIso f).symm
    Ab₁ J(W) (localTopology T)

private def extendBasis :
    TopCat.Sheaf.pushforward Ab₁ f ⋙ E(W) ≅ E(T) ⋙ L(f,T,W) :=
  let G := TopCat.Sheaf.pushforward Ab₁ f
  let e := R(T).asEquivalence
  let d := R(W).asEquivalence
  let i : G ≅ E(T) ⋙ L(f,T,W) ⋙ R(W) :=
    (Functor.leftUnitor G).symm ≪≫ Functor.isoWhiskerRight e.counitIso.symm G ≪≫
      Functor.isoWhiskerLeft E(T) (onBasis f).symm
  Functor.isoWhiskerRight i E(W) ≪≫
    Functor.isoWhiskerLeft (E(T) ⋙ L(f,T,W)) d.unitIso.symm ≪≫
    Functor.rightUnitor _

/-- Inverse image on classical sheaves in the étale coefficient universe. -/
@[expose] public def classicalPullback : Sheaf J(W) Ab₁ ⥤ Sheaf J(T) Ab₁ :=
  Functor.sheafPullbackConstruction.sheafPullback (Opens.map f) Ab₁ J(W) J(T)

/-- The classical inverse-image/direct-image adjunction. -/
public def classicalAdjunction :
    classicalPullback f ⊣ TopCat.Sheaf.pushforward Ab₁ f :=
  Functor.sheafPullbackConstruction.sheafAdjunctionContinuous (Opens.map f) Ab₁ J(W) J(T)

public instance classicalLeft : (classicalPullback f).IsLeftAdjoint :=
  (classicalAdjunction f).isLeftAdjoint

public instance classicalColimits : PreservesFiniteColimits (classicalPullback f) := by
  infer_instance

public instance classicalLimits : PreservesFiniteLimits (classicalPullback f) := by
  unfold classicalPullback
  infer_instance

public instance classicalAdditive : (classicalPullback f).Additive := by
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (classicalPullback f)
  exact Functor.additive_of_preservesBinaryBiproducts _

end Classical

variable {X Y : Scheme.{0}} {s : X ⟶ pt} {t : Y ⟶ pt}

private def onRealizations (g : X ⟶ Y) (hg : g ≫ t = s) :
    L(pointMap g hg,C(s),C(t)) ⋙ A(t) ≅ A(s) ⋙ smallEtalePushforwardAb g := by
  have := Functor.isContinuous_comp (realize t) (localBaseChange (pointMap g hg))
    Y.smallEtaleTopology (localTopology C(t)) (localTopology C(s))
  have := Functor.isContinuous_comp (smallEtaleBaseChange g) (realize s)
    Y.smallEtaleTopology X.smallEtaleTopology (localTopology C(s))
  exact Functor.sheafPushforwardContinuousIso (realizeBaseChangeIso g hg).symm
    Ab₁ Y.smallEtaleTopology (localTopology C(s))

/-- Commutation of the direct images for a morphism over ℂ. -/
public def directImageIso (g : X ⟶ Y) (hg : g ≫ t = s) :
    TopCat.Sheaf.pushforward Ab₁ (pointMap g hg) ⋙ directImage t ≅
      directImage s ⋙ smallEtalePushforwardAb g :=
  Functor.isoWhiskerRight (extendBasis (pointMap g hg)) A(t) ≪≫
    Functor.isoWhiskerLeft E(C(s)) (onRealizations g hg)

/-- Paper: Complete Theorem I.3.5.3.2, p. 104. Pulling back on the small
étale site commutes with the comparison inverse image. -/
public def inverseImageIso (g : X ⟶ Y) (hg : g ≫ t = s) :
    smallEtalePullbackAb g ⋙ inverseImage s ≅
      inverseImage t ⋙ classicalPullback (pointMap g hg) :=
  (conjugateIsoEquiv
    ((adjunction t).comp (classicalAdjunction (pointMap g hg)))
    ((smallEtaleAdjunctionAb g).comp (adjunction s))).symm (directImageIso g hg)

end Masullo.Complete.EtaleToClassicalSite
