module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_GlobalCover_Centres

/-!
# The analytic embedding of a smooth affine open

Paper: Complete I.3.5.3.2, pp. 103–104. The rigid generic fibre of an affine chart maps by
an open immersion to the ambient rigid space. Identify its range and the induced map on
scalars.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.GlobalCover.Chart

open CategoryTheory Limits Opposite TauCeti
open Masullo.ADII Masullo.Complete.BettiLattices
open Analytification AnalyticSite ProEtale PrincipalOpens GlobalComparison PullbackClosure
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued TensorProduct
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
variable {p : Nat.Primes} [Fact p.val.Prime] {c : Cyclo p}
  {X Y : SmSch} {R T : smoothZ.FullSubcategory}
  (A : Chart Y R) (D : QIntegralModel c Y)

local notation "M" => smoothModel c R
local notation "N" => QIntegralModel.atlas D
local notation "j" => model A D
local notation "hj" => model_over A D

private theorem equalMap {B C : Scheme.{0}} {a : B ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    {b : C ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    (S : ModelCover a) (L : ModelCover b) [AlgebraicGeometry.IsSeparated b]
    {f g : B ⟶ C} {hf : f ≫ b = a} {hg : g ≫ b = a} (h : f = g) :
    formalMap S L f hf = formalMap S L g hg := by subst g; rfl

private theorem openOfIso {B C E : AdicSpace.{0}} (i : B ≅ C) (f : C ⟶ E)
    (h : PreAdicSpace.IsOpenImmersion (i.hom ≫ f).hom) :
    PreAdicSpace.IsOpenImmersion f.hom := by
  have ht : PreAdicSpace.IsOpenImmersion (i.inv.hom ≫ (i.hom ≫ f).hom) :=
    @PreAdicSpace.IsOpenImmersion.comp _ _ _ _ _
      (inferInstanceAs (PreAdicSpace.IsOpenImmersion i.inv.hom)) h
  erw [← ObjectProperty.FullSubcategory.comp_hom _ i.inv (i.hom ≫ f), i.inv_hom_id_assoc] at ht
  exact ht

/-- The formal morphism out of the smooth model is an open immersion. -/
theorem opensFormal : PreAdicSpace.IsOpenImmersion (formalMap M N j hj).hom := by
  have := A.model_open D
  apply openOfIso (rigidChange c (chartCover c R) M)
  have e : (rigidChange c (chartCover c R) M).hom ≫ formalMap M N j hj =
      formalMap (chartCover c R) N j hj :=
    (formalMap_comp (chartCover c R) M N _ _ (Category.id_comp _) hj).trans
      (equalMap (c := c) _ _ (Category.id_comp _))
  rw [e]
  apply openOfIso (chartRigidIso c R)
  erw [ObjectProperty.FullSubcategory.comp_hom, chartRigidIso_hom, Category.assoc]
  exact @PreAdicSpace.IsOpenImmersion.comp _ _ _ _ _
    (inferInstanceAs (PreAdicSpace.IsOpenImmersion (chartOpen c R).chartIso.hom.hom))
    (SchemeCentres.inclusion_open (chartCover c R) N j hj ())

/-- The specified analytic chart map. -/
@[expose] def embed : affineGeneric c R ⟶ D.atlas.rigid :=
  (smoothModelRigidIso c R).inv ≫ formalMap M N j hj

theorem embed_open : PreAdicSpace.IsOpenImmersion (A.embed D).hom :=
  @PreAdicSpace.IsOpenImmersion.comp _ _ _ _ _
    (inferInstanceAs (PreAdicSpace.IsOpenImmersion (smoothModelRigidIso c R).inv.hom))
    (A.opensFormal D)

theorem embed_range (z : D.atlas.rigid.obj) :
    z ∈ Set.range (A.embed D).hom.base ↔ specialization D.atlas z ∈ (A.support D).down := by
  have := A.model_open D
  rw [mem_support]
  change _ ↔ Specialization.point N z ∈ D.π ⁻¹' Set.range A.j
  rw [← A.model_range D, ← SchemeCentres.formal_range M N j hj]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(smoothModelRigidIso c R).inv.hom.base x, rfl⟩
  · rintro ⟨x, rfl⟩
    refine ⟨(smoothModelRigidIso c R).hom.hom.base x, ?_⟩
    unfold embed
    erw [← PreAdicSpace.comp_base_apply, ← ObjectProperty.FullSubcategory.comp_hom _
      (smoothModelRigidIso c R).hom _, Iso.hom_inv_id_assoc]

theorem embed_scalars :
    (adicPlus.map (A.embed D).op).hom.comp (Specialization.scalars D.atlas) =
      affineGenericScalars c R := by
  unfold embed
  erw [op_comp, adicPlus.map_comp, CommRingCat.hom_comp, RingHom.comp_assoc,
    formalMap_scalars c M N j hj, ← smoothModelRigidIso_scalars c R,
    ← RingHom.comp_assoc, ← CommRingCat.hom_comp, ← adicPlus.map_comp, ← op_comp,
    Iso.inv_hom_id, op_id, adicPlus.map_id]
  rfl

theorem embed_map (B : Chart X T) (E : QIntegralModel c X)
    (u : R ⟶ T) (f : X.obj ⟶ Y.obj) (v : E.Z ⟶ D.Z)
    (ha : v ≫ D.a = E.a) (hπ : v ≫ D.π = E.π ≫ f)
    (h : Spec.map u.hom ≫ A.j = B.j ≫ f) :
    affineGenericMap c u ≫ A.embed D = B.embed E ≫ formalMap E.atlas D.atlas v ha := by
  apply (cancel_epi (smoothModelRigidIso c T).hom).mp
  unfold embed
  erw [← Category.assoc, ← smoothModelRigidIso_natural, Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc (smoothModelRigidIso c T).hom, Iso.hom_inv_id_assoc]
  exact (formalMap_comp (smoothModel c T) M N _ _ (smoothModelMap_over c u) hj).trans
    ((equalMap (c := c) _ _ (A.model_map D B E u f v ha hπ h)).trans
      (formalMap_comp (smoothModel c T) E.atlas N _ _ (B.model_over E) ha).symm)

end Masullo.Foundations.PrismaticSite.AOmega.GlobalCover.Chart
