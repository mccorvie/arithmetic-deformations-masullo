module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralNeighbourhood
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralPatchRational

/-!
# Germs of actual analytic charts on a family of valuation points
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

open AlgebraicGeometry

variable {X Y : PadicFormalTarget P}

variable {ι : Type u} {T : ι → CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
    [∀ i, TauCeti.IsCell p (T i)] {U : Ultrafilter ι}
    {W : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)} [TauCeti.IsCell p W]

theorem AtLimit.invert {a : family T ⟶ W} (ha : AtLimit (T := fun i => T i) p U a.hom.toRingHom)
    {g : family T} (hg : IsUnit (a.hom g)) : ∃ s ∈ U, IsUnit ((proj T s).hom g) := by
  have : IsDomain W := TauCeti.IsCell.toIsDomain (p := p)
  let s := {i | IsUnit ((g : ∀ i, T i) i)}
  have hs : s ∈ U := ha.unit (x := g) hg
  have h (i : s) : IsUnit ((g : ∀ i, T i) i.val) := i.property
  exact ⟨s, hs, Pi.isUnit_iff.mpr h⟩

theorem open_spreads {j : Y ⟶ X} (hj : ∀ n, IsOpenImmersion (j.app n)) :
    Spreads j := by
  intro ι T c U W hW a ha x y e
  have : IsDomain W := TauCeti.IsCell.toIsDomain (p := p)
  have : ValuationRing W := TauCeti.IsCell.toValuationRing (p := p)
  obtain ⟨g, hg, h⟩ := open_near (TauCeti.IsCell.not_isUnit_p (p := p)) hj x a y e
  obtain ⟨s, hs, hu⟩ := ha.invert hg
  obtain ⟨t, ht⟩ := h _ hu
  refine ⟨s, hs, t, ht, fun b hb => open_ext hj ?_⟩
  rw [assoc, ht, ← sp_comp_assoc, hb, e]

theorem etale_separates {j : Y ⟶ X} (hj : ∀ n, Etale (j.app n)) :
    Separates j := by
  intro ι T c U W hW a ha x y e g
  have : IsDomain W := TauCeti.IsCell.toIsDomain (p := p)
  have : ValuationRing W := TauCeti.IsCell.toValuationRing (p := p)
  obtain ⟨t, ht, h⟩ := etale_near (TauCeti.IsCell.not_isUnit_p (p := p)) hj x y e.symm a g
  obtain ⟨s, hs, hu⟩ := ha.invert ht
  exact ⟨s, hs, h _ hu⟩

/-- Maps to any actual adic chart spread, and agreement at the separated
limit is agreement on a smaller subproduct. -/
theorem chart_neighbourhood (U : AdicEt (eta X)) :
    Spreads ((adicModel X).obj U).hom ∧ Separates ((adicModel X).obj U).hom := by
  obtain ⟨S, V, B, j, _, hj, a, b, c, ha, hb, hc, he⟩ := (ULift.down U.unop).property
  change Spreads (ULift.down U.unop).obj.val ∧ Separates (ULift.down U.unop).obj.val
  rw [← he, sp_comp, sp_comp, assoc, assoc]
  have hj1 : ∀ n, Etale (j.app n) := fun n => by have := hj n; infer_instance
  exact ⟨Spreads.comp (Spreads.comp (Spreads.comp (open_spreads hj) (rational_spreads ha))
    (finite_spreads hb)) (rational_spreads hc), Separates.comp
      (Separates.comp (Separates.comp (etale_separates hj1) (rational_separates ha))
        (finite_separates hb)) (rational_separates hc)⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic
