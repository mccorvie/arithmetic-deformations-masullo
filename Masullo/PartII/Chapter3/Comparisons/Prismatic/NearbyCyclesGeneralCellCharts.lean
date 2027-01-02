module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralPairCharts
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralCellLift

/-!
# Cofilteredness and covering sieves at all complete cells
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

/-- Every complete cell over a smooth formal target lies in a formal affine open. -/
theorem cell_open (hX : SmoothPadic P X) (w : Sp W ⟶ X) :
    ∃ (A : CommAlgCat.{u} k) (_ : IsAdicComplete (Ideal.span {(p : A)}) A)
      (j : Sp A ⟶ X) (x : A ⟶ W), (∀ n, IsOpenImmersion (j.app n)) ∧ sp x ≫ j = w := by
  have : IsDomain W := TauCeti.IsCell.toIsDomain (p := p)
  have : ValuationRing W := TauCeti.IsCell.toValuationRing (p := p)
  obtain ⟨z, hz⟩ := centre (P := P) (A := W) (TauCeti.IsCell.not_isUnit_p (p := p))
  obtain ⟨A, hA, j, _, _, hj, he⟩ := hX.2 (w.app 0 z)
  have := hj 0
  obtain ⟨g, hg, h⟩ := basic_neighbourhood (P := P) (A := W)
    ((w.app 0) ⁻¹' Set.range (j.app 0))
    ((IsOpenImmersion.isOpen_range _).preimage (w.app 0).continuous) (x := z) he
  rw [hz] at hg
  have hu : IsUnit g := not_not.mp hg
  have hall (y : (Sp W).level 0) : w.app 0 y ∈ Set.range (j.app 0) :=
    h (𝟙 W) hu ⟨y, congrArg (fun l => l.app 0 y) ((models P).map_id (op W))⟩
  obtain ⟨t, ht⟩ := lift_open j hj w (by rintro _ ⟨y, rfl⟩; exact hall y)
  obtain ⟨x, hx⟩ := models_map_surjective (P := P) (S := A) (cell_plus p W).1 t
  exact ⟨A, hA, j, x, hj, (congrArg (· ≫ j) hx).trans ht⟩

/-- The whole neighbourhood of a cell can be presented by the bound on 1. -/
theorem initial_rational (x : A ⟶ W) :
    ∃ (B : CommAlgCat.{u} k) (f : A ⟶ B) (y : B ⟶ W),
      RationalChart (P := P) f ∧ f ≫ y = x := by
  obtain ⟨B, f, hf⟩ := exists_bound (P := P) (T := A) 1 0
  obtain ⟨y, hy, _⟩ := hf.2.2 W (cell_plus p W) x (by rw [map_one]; exact one_dvd _)
  exact ⟨B, f, y, hf.rational, hy⟩

theorem alone (hX : SmoothPadic P X) (w : Sp W ⟶ X) :
    ∃ U, Nonempty (model w ⟶ (inclusion X).obj U) := by
  obtain ⟨A, hA, j, x, hj, hx⟩ := cell_open hX w
  obtain ⟨B, f, y, hf, hy⟩ := initial_rational x
  have hb : Basis (sp f ≫ j) := ⟨A, B, B, j, hA, hj, f, 𝟙 B, 𝟙 B, hf,
    finiteEtaleChart_id P B hf.1, rationalChart_id P B hf.1, by rw [id_comp, comp_id]⟩
  let U : AdicEt (eta X) := op (ULift.up ⟨_, hb⟩)
  have he : sp y ≫ sp f ≫ j = w := by rw [← sp_comp_assoc, hy, hx]
  exact ⟨U, ⟨ULift.up (Over.homMk (sp y) he)⟩⟩

theorem cell_refines (hX : SmoothPadic P X) (w : Sp W ⟶ X) :
    Refines (inclusion X) (model w) :=
  ⟨alone hX w, pair_charts w, fun Y =>
    BoundEq.equalizes w (V := (inclusion X).obj Y) (chart_boundEq Y)⟩

theorem charts_of_factors (hX : SmoothPadic P X) {V : AsSmall.{u+1} (Over X)}
    (hj : ∀ n, Etale ((ULift.down V).hom.app n))
    (hf : ∀ (W : CommAlgCat.{u} k) [TauCeti.IsCell p W] (w : Sp W ⟶ X),
      Factors (inclusion X) (model w) V) : Charts X V := by
  apply AtCells.charts _ (etale_separates hj)
  intro W c w
  have hr := cell_refines hX w
  exact ⟨hr, cell_lifts w hr, hf W w, BoundEq.equalizes w (etale_boundEq hj)⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
