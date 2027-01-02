module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralChangeContinuous

/-!
# Identification with the right derived formal direct image
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Change

open CategoryTheory Category Limits Opposite AlgebraicGeometry ArcTopology

universe u

variable {p : ℕ} [Fact p.Prime] {P Q : BP.{u} p} (a : P ⟶ Q)
local notation "R" => P.obj.carrier ⧸ P.obj.prism.ideal
local notation "S" => Q.obj.carrier ⧸ Q.obj.prism.ideal

variable {X : PadicFormalTarget P} {Y : PadicFormalTarget Q}
    (g : (forgetBase a).obj Y ⟶ X)

open DerivedCategory
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] etale_continuous

/-- Direct image before derivation, as restriction of a presheaf followed
by formal étale sheafification. -/
@[expose] def direct :=
  sheafToPresheaf (JEt Y) AddCommGrpCat.{u+1} ⋙ restrictPresheaf (etale a g) ⋙
    presheafToSheaf (JEt X) AddCommGrpCat.{u+1}

instance directAdditive : (direct a g).Additive := by
  unfold direct
  infer_instance

/-- This is the ordinary direct image on sheaves for the continuous
pullback of charts. -/
@[expose] def directIso :
    direct a g ≅ (etale a g).sheafPushforwardContinuous AddCommGrpCat.{u+1} (JEt X) (JEt Y) :=
  let H := (etale a g).sheafPushforwardContinuous AddCommGrpCat.{u+1} (JEt X) (JEt Y)
  let j := sheafificationAdjunction (JEt X) AddCommGrpCat.{u+1}
  Functor.isoWhiskerLeft H (asIso j.counit) ≪≫ H.rightUnitor

/-- The direct image used for naturality is the right derived functor of
the direct image on formal étale sheaves. -/
@[expose] def pushIso : (direct a g).rightDerivedFunctor ≅ push a g :=
  let U := sheafToPresheaf (JEt Y) AddCommGrpCat.{u+1}
  let H := restrictPresheaf.{u+1} (etale a g)
  let L := presheafToSheaf (JEt X) AddCommGrpCat.{u+1}
  U.rightDerivedFunctorCompMapDerivedCategoryIso (H ⋙ L) ≪≫
    Functor.isoWhiskerLeft U.rightDerivedFunctor (Functor.mapDerivedCategoryCompIso H L).symm

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Change
