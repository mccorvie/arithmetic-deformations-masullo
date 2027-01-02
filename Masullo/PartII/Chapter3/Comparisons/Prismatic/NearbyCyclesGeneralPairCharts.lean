module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralPairStages
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralPairOpen
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralChartEqualizer

/-!
# Common analytic neighbourhoods of two charts at a point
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
    [TauCeti.IsCell p W] [TauCeti.IsCell p D] {X Y Z : PadicFormalTarget P}

variable {A B C L R S T E F G : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}

@[expose] def Basis (v : Sp A ⟶ X) : Prop :=
  (eta X).basis ((eta X).points.elementsMk A v)

/-- Common affinoid neighbourhood of two pointed charts, over their specified base. -/
theorem pair_basis {v : Sp A ⟶ X} {w : Sp B ⟶ X} (hv : Basis v) (hw : Basis w)
    (x : A ⟶ W) (y : B ⟶ W) (h : sp y ≫ w = sp x ≫ v) :
    ∃ (R : CommAlgCat.{u} k) (s : A ⟶ R) (t : B ⟶ R) (z : R ⟶ W),
      Basis (sp s ≫ v) ∧ sp t ≫ w = sp s ≫ v ∧ s ≫ z = x ∧ t ≫ z = y := by
  obtain ⟨S, V, D, j, hS, hj, a, b, c, ha, hb, hc, hj1⟩ := hv
  obtain ⟨T, L, E, l, _, hl, d, e, f, hd, he, hf, hl1⟩ := hw
  change sp (a ≫ b ≫ c) ≫ j = v at hj1
  change sp (d ≫ e ≫ f) ≫ l = w at hl1
  rw [← hj1, ← hl1] at h ⊢
  rw [← sp_comp_assoc, ← sp_comp_assoc, assoc, assoc, assoc, assoc] at h
  obtain ⟨R, i, q, u, hi, hq, h1, h2⟩ := pair_open ha hd j l hl (b ≫ c ≫ x) (e ≫ f ≫ y) h
  obtain ⟨M, N, r, g, s, t, z, hr, hg, hs, ht, hx, hy⟩ :=
    pair_tail hb he hc hf hi.1 i q u x y h1.symm h2.symm
  have eq : sp s ≫ sp (a ≫ b ≫ c) ≫ j = sp ((a ≫ i) ≫ r ≫ g) ≫ j := by
    rw [← sp_comp_assoc, assoc, assoc, hs, assoc]
  refine ⟨N, s, t, z, ⟨S, R, M, j, hS, hj, a ≫ i, r, g, hi, hr, hg, eq.symm⟩, ?_, hx, hy⟩
  rw [eq, ← sp_comp_assoc, assoc, assoc, ht, ← assoc d q, sp_comp_assoc (d ≫ q),
    hq, sp_comp_assoc (a ≫ i)]

theorem pair_charts (w : Sp W ⟶ X) (U V : AdicEt (eta X))
    (x : model w ⟶ (inclusion X).obj U) (y : model w ⟶ (inclusion X).obj V) :
    ∃ (Y : AdicEt (eta X)) (a : Y ⟶ U) (b : Y ⟶ V) (z : model w ⟶ (inclusion X).obj Y),
      z ≫ (inclusion X).map a = x ∧ z ≫ (inclusion X).map b = y := by
  let A := (ULift.down U.unop).obj.obj
  let B := (ULift.down V.unop).obj.obj
  let v : Sp A ⟶ X := (ULift.down U.unop).obj.val
  let u : Sp B ⟶ X := (ULift.down V.unop).obj.val
  obtain ⟨r, hr⟩ := models_map_surjective (P := P) (S := A) (cell_plus p W).1 x.down.left
  obtain ⟨l, hl⟩ := models_map_surjective (P := P) (S := B) (cell_plus p W).1 y.down.left
  have h1 : sp r ≫ v = w := (congrArg (· ≫ v) hr).trans (Over.w x.down)
  have h2 : sp l ≫ u = w := (congrArg (· ≫ u) hl).trans (Over.w y.down)
  obtain ⟨R, s, t, z, hR, he, hs, ht⟩ := pair_basis (v := v) (w := u)
    (ULift.down U.unop).property (ULift.down V.unop).property r l (h2.trans h1.symm)
  let Y : AdicEt (eta X) := op (ULift.up ⟨_, hR⟩)
  let a : Y ⟶ U := Quiver.Hom.op (ULift.up (ObjectProperty.homMk (Functor.Elements.homMk s rfl)))
  let b : Y ⟶ V := Quiver.Hom.op (ULift.up (ObjectProperty.homMk (Functor.Elements.homMk t he)))
  have hz : sp z ≫ sp s ≫ v = w := by rw [← sp_comp_assoc, hs, h1]
  have hx : sp z ≫ sp s = x.down.left := by rw [← sp_comp, hs, hr]
  have hy : sp z ≫ sp t = y.down.left := by rw [← sp_comp, ht, hl]
  exact ⟨Y, a, b, ULift.up (Over.homMk (sp z) hz), ULift.ext (Over.OverMorphism.ext hx),
    ULift.ext (Over.OverMorphism.ext hy)⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
