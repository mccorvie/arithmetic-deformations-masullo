module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover_Rigid
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeColumn
public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeImage

/-!
# The analytic image of an arbitrary chart support

Paper: Complete I.3.5.3.2, pp. 103–104. Both the open chart on the
analytic generic fibre and the corresponding rigid open represent the
inverse image of the same formal support. This identifies the left
mate of the specialization square on the whole site of the chart.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.GlobalCover.Chart

open CategoryTheory Limits Opposite TauCeti
open Masullo.ADII Masullo.Complete.BettiLattices
open Analytification AnalyticSite AnalyticEtale ProEtale PrincipalOpens GlobalComparison
open IntegralQPeriod IntegralQPeriod.Principal Tuple
open scoped NormedField Valued TensorProduct
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section Mates

open Functor NatTrans

variable {C D E B : Type*} [Category* C] [Category* D] [Category* E] [Category* B]
  {L : C ⥤ D} {U : D ⥤ C} {P : E ⥤ B} {Q : B ⥤ E}
  {G : C ⥤ E} {H : D ⥤ B} (d : L ⊣ U) (e : P ⊣ Q) (s : H ⋙ Q ≅ U ⋙ G)

/-- Compute the left mate using the formal unit and the analytic counit. -/
private theorem leftMate_app (W : C) :
    ((mateEquiv d e).symm s.inv).app W =
      P.map (G.map (d.unit.app W) ≫ s.inv.app (L.obj W)) ≫
        e.counit.app (H.obj (L.obj W)) := by
  simp only [mateEquiv_symm_apply, comp_app, leftUnitor_inv_app, whiskerRight_app, id_obj,
    comp_obj, associator_inv_app, associator_hom_app, whiskerLeft_app, Functor.comp_map, map_comp,
    CategoryTheory.Functor.map_id, rightUnitor_hom_app, Category.comp_id, Category.id_comp,
    Category.assoc]

theorem leftMate_iso [IsIso d.unit]
    (h : ∀ W, IsIso (e.counit.app (H.obj (L.obj W)))) :
    IsIso ((mateEquiv d e).symm s.inv) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun W => ?_
  rw [leftMate_app]
  have := h W
  infer_instance

end Mates

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
variable {p : Nat.Primes} [Fact p.val.Prime] {c : Cyclo p}
  {Y : SmSch} {R : smoothZ.FullSubcategory}
  (A : Chart Y R) (D : QIntegralModel c Y)

local notation "M" => smoothModel c R
local notation "N" => QIntegralModel.atlas D
local notation "j" => model A D
local notation "hj" => model_over A D
local notation "n" => formalMap M N j hj
local notation "hN" => rigid_analytic N
local notation "hM" => rigid_analytic M
attribute [local instance] opensFormal embed_open

/-- The specified analytic open over a marked factor. -/
@[expose] def column (X : Factor) (B : Chart Y (Factor.rings.obj X)) :
    Ambient.Column c (Ambient.rigid c D.atlas) where
  factor := X
  projection := ⟨B.embed D, B.embed_scalars D⟩
  immersion := B.embed_open D

/-- Identify the constant chart with the analytic image of the formal open. -/
@[expose] def columnIso (X : Factor) (B : Chart Y (Factor.rings.obj X)) :
    (ν_formal N).obj (B.support D) ≅ (column D X B).analyticProObject := by
  let W := (column D X B).analyticObject
  refine (ν_X _ hN).mapIso (immersionIso (W := W)
    (openChart_immersion hN (specialization N) (B.support D).down) (B.embed_open D) ?_)
  exact (openChart_range hN (specialization N) (B.support D).down).trans
    (Set.ext (B.embed_range D)).symm

theorem formal_range (z : D.atlas.rigid.obj) :
    z ∈ Set.range (n).hom.base ↔ specialization D.atlas z ∈ (A.support D).down := by
  have := A.model_open D
  rw [SchemeCentres.formal_range M N j hj, A.model_range D]
  rfl

local notation "P" => analyticProPost n hN hM
local notation "adj" => analyticProPostAdj n hN hM
local notation "changePro" => formalMap_νChange M N j hj
local notation "Raw" => 𝒪[c.C] ⊗[ℤ] CommRingCat.carrier (ObjectProperty.FullSubcategory.obj R)
local notation "FS" => FormalOpens (formalSpace (Analytification.sp (algebraMap 𝒪[c.C] Raw)))

/-- The rigid open identifies with the image of the terminal pro-object. -/
@[expose] def rigidChart :
    (ν_formal N).obj (A.support D) ≅
      (P).obj ((ν_X _ hM).obj (AnalyticEtale.base hM)) := by
  refine Iso.trans ?_ (analyticProPostTerminal n hN hM
    ((baseIsTerminal hM).isTerminalObj (ν_X _ hM) _)).symm
  refine (ν_X _ hN).mapIso (immersionIso
    (openChart_immersion hN (specialization N) (A.support D).down) (A.opensFormal D) ?_)
  exact (openChart_range hN (specialization N) (A.support D).down).trans
    (Set.ext (A.formal_range D)).symm

theorem post_counit_analytic (W : FS) :
    IsIso ((adj).counit.app ((ν_formal N).obj ((A.post D).obj W))) := by
  let i : W ⟶ (⟨⊤⟩ : FS) := homOfLE (show W.down ≤ ⊤ from le_top)
  exact analyticProPost_counit_iso n hN hM
    ((ν_formal N).map ((A.post D).map i ≫ eqToHom (A.post_top D)) ≫
      (A.rigidChart D).hom)

/-- Specialization commutes with extension along this chart. -/
@[expose] def postIso : A.post D ⋙ ν_formal N ≅ ν_formal M ⋙ P := by
  have := A.post_unit D
  have := leftMate_iso (A.postAdj D) adj changePro (A.post_counit_analytic D)
  exact (asIso ((mateEquiv (A.postAdj D) adj).symm (changePro).inv)).symm

end Masullo.Foundations.PrismaticSite.AOmega.GlobalCover.Chart
