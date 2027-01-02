module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralChangeRational

/-!
# Combining charts whose affine open bases may differ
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

open AlgebraicGeometry

theorem pair_open {a : A ⟶ B} {b : C ⟶ L}
    (ha : RationalChart (P := P) a) (hb : RationalChart (P := P) b)
    (j : Sp A ⟶ X) (l : Sp C ⟶ X) (hl : ∀ n, IsOpenImmersion (l.app n))
    (x : B ⟶ W) (y : L ⟶ W)
    (h : sp (b ≫ y) ≫ l = sp (a ≫ x) ≫ j) :
    ∃ (R : CommAlgCat.{u} k) (s : B ⟶ R) (t : L ⟶ R) (z : R ⟶ W),
      RationalChart (P := P) (a ≫ s) ∧ sp (b ≫ t) ≫ l = sp (a ≫ s) ≫ j ∧
      s ≫ z = x ∧ t ≫ z = y := by
  have : IsDomain W := TauCeti.IsCell.toIsDomain (p := p)
  have : ValuationRing W := TauCeti.IsCell.toValuationRing (p := p)
  obtain ⟨g, hg, hne⟩ := open_near (TauCeti.IsCell.not_isUnit_p (p := p))
    hl (sp a ≫ j) x (sp (b ≫ y)) (h.trans (sp_comp_assoc _ _ _))
  obtain ⟨D, u, w, hu, hw, hgu⟩ := refine_bound ha x (n := 0) (g := g) hg.dvd
  obtain ⟨v, hv⟩ := hne u (isUnit_of_dvd_one (by rwa [pow_zero] at hgu))
  obtain ⟨d, rfl⟩ := models_map_surjective hu.1.1 v
  have he : b ≫ y = d ≫ w := by
    apply models_map_injective (cell_plus p W).1.toIsHausdorff
    apply open_ext hl
    rw [h, sp_comp_assoc d w, hv, ← sp_comp_assoc u w, hw, sp_comp_assoc]
  obtain ⟨R, r, t, z, hr, ht, hz, ht1⟩ := rational_change hu hb d w y he
  refine ⟨R, u ≫ r, t, z, by rwa [← assoc], ?_, by rw [assoc, hz, hw], ht1⟩
  rw [ht, sp_comp_assoc d, hv, sp_comp_assoc a, sp_comp_assoc u]

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
