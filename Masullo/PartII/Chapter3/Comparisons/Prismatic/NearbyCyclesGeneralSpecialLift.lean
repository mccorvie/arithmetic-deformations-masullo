module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralRedPoint
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralGeometricPoint

/-!
# Formal lift of the specified pointed map
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic

open CategoryTheory Category Limits Opposite Filter

open AdicConstants

universe u

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p}
local notation "k" => P.obj.carrier ⧸ P.obj.prism.ideal
local notation:max "Sp" A:arg => Functor.obj (models P) (op A)
local notation:max "sp" f:arg => CategoryTheory.Functor.map (models P) (Quiver.Hom.op f)
variable {W D : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
    [TauCeti.IsCell p W] {X Y Z : PadicFormalTarget P}

variable {A B C L R S T E F G : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}

local notation:max "res" D:arg => D ⧸ levelIdeal D 0
local notation:max "red" D:arg => Ideal.Quotient.mk (levelIdeal D 0)

open AlgebraicGeometry NearbyCoverage

theorem lift_level {Z T : Scheme.{u}} (v : T ⟶ Z) [Etale v]
    (j : Spec (CommRingCat.of (res A)) ⟶ Z)
    (x : A ⟶ W) (y : Spec (CommRingCat.of (res W)) ⟶ T)
    (e : y ≫ v = Spec.map (CommRingCat.ofHom (redMap x)) ≫ j) :
    ∃ (B : CommAlgCat.{u} k) (f : A ⟶ B) (z : B ⟶ W)
      (b : Spec (CommRingCat.of (res B)) ⟶ T),
      Chain f ∧ f ≫ z = x ∧ b ≫ v = Spec.map (CommRingCat.ofHom (redMap f)) ≫ j ∧
      Spec.map (CommRingCat.ofHom (redMap z)) ≫ b = y := by
  have := (red_local W).1
  obtain ⟨R, i, t, g, hi, ht, hg, hy⟩ := pointed_etale v j _ y e
  obtain ⟨B, f, z, b, hf, hz, hb, he⟩ := red_point x i hi t ht
  refine ⟨B, f, z, Spec.map (CommRingCat.ofHom b) ≫ g, hf, hz, ?_, ?_⟩
  · rw [assoc, hg, ← hb, CommRingCat.ofHom_comp, Spec.map_comp, assoc]
  · rw [← he, CommRingCat.ofHom_comp, Spec.map_comp, assoc] at hy
    exact hy

theorem special_lift (v : Y ⟶ X) [Etale (v.app 0)] (j : Sp A ⟶ X)
    (x : A ⟶ W) (y : Sp W ⟶ Y) (e : y ≫ v = sp x ≫ j) :
    ∃ (B : CommAlgCat.{u} k) (f : A ⟶ B) (z : B ⟶ W)
      (b : (Sp B).level 0 ⟶ Y.level 0), Chain f ∧ f ≫ z = x ∧
      b ≫ v.app 0 = (sp f).app 0 ≫ j.app 0 ∧ (sp z).app 0 ≫ b = y.app 0 := by
  have e1 : y.app 0 ≫ v.app 0 = (sp x).app 0 ≫ j.app 0 := congrArg (fun l => l.app 0) e
  obtain ⟨B, f, z, b, hf, hz, hb, he⟩ := lift_level (v.app 0) ((levelPoint A 0).hom ≫ j.app 0)
    x ((levelPoint W 0).hom ≫ y.app 0) (by rw [assoc, e1, levelPoint_redMap_assoc])
  refine ⟨B, f, z, (levelPoint B 0).inv ≫ b, hf, hz, ?_, ?_⟩
  · rw [assoc, hb, levelPoint_redMap_assoc, Iso.inv_hom_id_assoc]
  · apply (cancel_epi (levelPoint W 0).hom).mp
    rw [← he, ← assoc, ← levelPoint_redMap, assoc, Iso.hom_inv_id_assoc]

theorem formal_lift (v : Y ⟶ X) (hv : ∀ n, Etale (v.app n)) (j : Sp A ⟶ X)
    (x : A ⟶ W) (y : Sp W ⟶ Y) (e : y ≫ v = sp x ≫ j) :
    ∃ (B : CommAlgCat.{u} k) (f : A ⟶ B) (z : B ⟶ W) (t : Sp B ⟶ Y),
      Chain f ∧ f ≫ z = x ∧ t ≫ v = sp f ≫ j ∧ sp z ≫ t = y := by
  have := hv 0
  obtain ⟨B, f, z, b, hf, hz, hb, he⟩ := special_lift v j x y e
  let V : FormalEt X := ⟨Y, v, hv⟩
  obtain ⟨t, ⟨ht, ht0⟩, _⟩ := existsUnique_chart_lift V (sp f ≫ j) b hb
  have h1 : sp z ≫ t ≫ v = sp x ≫ j := by
    exact (congrArg (sp z ≫ ·) ht).trans ((sp_comp_assoc f z j).symm.trans
      (congrArg (fun d => sp d ≫ j) hz))
  have h2 : (sp z).app 0 ≫ t.app 0 = y.app 0 := (congrArg ((sp z).app 0 ≫ ·) ht0).trans he
  refine ⟨B, f, z, t, hf, hz, ht, ?_⟩
  exact (existsUnique_chart_lift V (sp x ≫ j) (y.app 0) (congrArg (fun l => l.app 0) e)).unique
    ⟨(assoc _ _ _).trans h1, h2⟩ ⟨e, rfl⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
