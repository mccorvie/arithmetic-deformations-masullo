module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeSupport

/-!
# Descent of sections inside an open chart

Paper: Complete I.3.5.3.2, p. 104. Use the sites of the open chart
and the ambient model, with extension of opens left adjoint to inverse
image. A diagram directed on the chart stays directed in the ambient site.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple

open CategoryTheory Limits Opposite DerivedCategory
open PullbackClosure PullbackFinal ProperPullback FormalLeg FormalLeg.PushComposition
attribute [local instance] HasDerivedCategory.standard pushModuleGrothendieck
attribute [local instance 10000] directSheafify

variable {C L : Type 1} [Category.{0} C] [Category.{0} L]
  {J : Type} [SmallCategory J] {A : Type 1} [CommRing A] {R : Type} [CommRing R]
  (ψ : R ≃+* A) (U : GrothendieckTopology C) (V : GrothendieckTopology L)
  (P : L ⥤ C) (v : J ⥤ Lᵒᵖ)

theorem post_directed {G : C ⥤ L} (a : P ⊣ G)
    (hc : ∀ {W : C} {T : L}, (W ⟶ P.obj T) → IsIso (a.counit.app W))
    (hd : ∀ (W : Lᵒᵖ) (i j : J) (_ : v.obj i ⟶ W) (_ : v.obj j ⟶ W),
      ∃ (k : J) (_ : i ⟶ k) (_ : j ⟶ k), Nonempty (v.obj k ⟶ W))
    (W : Cᵒᵖ) (i j : J) (f : (v ⋙ P.op).obj i ⟶ W) (g : (v ⋙ P.op).obj j ⟶ W)
    [IsIso a.unit] :
    ∃ (k : J) (_ : i ⟶ k) (_ : j ⟶ k), Nonempty ((v ⋙ P.op).obj k ⟶ W) := by
  have := hc f.unop
  obtain ⟨k, p, q, ⟨t⟩⟩ := hd (op (G.obj W.unop)) i j
    (G.map f.unop ≫ inv (a.unit.app (v.obj i).unop)).op
    (G.map g.unop ≫ inv (a.unit.app (v.obj j).unop)).op
  exact ⟨k, p, q, ⟨(inv (a.counit.app W.unop) ≫ P.map t.unop).op⟩⟩

local notation "M" => (ModuleCat A : Type 2)
local notation "N" => (ModuleCat R : Type 2)
local notation "low" => (ModuleCat.restrictScalars (RingEquiv.toRingHom ψ) : M ⥤ N)

/-- Supply the diagram of supports in the ambient site using ordinary
sheaf descent on the chart. -/
@[expose] def postSupport [P.IsContinuous V U] {X : Lᵒᵖ} (hi : IsInitial X)
    (hlim : ∀ Q : Sheaf V M, IsIso (limit.pre Q.obj v))
    (hlan : PreservesFiniteLimits ((v ⋙ P.op).lan : (J ⥤ M) ⥤ (Cᵒᵖ ⥤ M))) :
    SupportData ψ U (P.op.obj X) (v ⋙ P.op) where
  face j := P.op.map (hi.to (v.obj j))
  exactLan := hlan
  read T := by
    let B := (P.sheafPushforwardContinuous M V U).obj T
    have := isIso_π_of_isInitial hi B.obj
    exact (low).mapIso (asIso (limit.π B.obj X)).symm ≪≫ (coverLimitIso V A v ψ hlim).symm.app B
  proj T j := by
    let B := (P.sheafPushforwardContinuous M V U).obj T
    have := isIso_π_of_isInitial hi B.obj
    change ((low).map (inv (limit.π B.obj X)) ≫ (coverLimitIso V A v ψ hlim).inv.app B) ≫ _ = _
    erw [Category.assoc, coverLimitIso_inv_app_π, ← Functor.map_comp,
      ← limit.w B.obj (hi.to (v.obj j)), IsIso.inv_hom_id_assoc]
    rfl

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple
