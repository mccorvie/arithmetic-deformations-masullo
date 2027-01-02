module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedCrystallineTower_Terms
import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Diagonal

/-!
# The diagram of marked terms on charts and simplices

Complete, Theorem II.3.7.1.2, p. 204, and Theorem II.3.8.2.1, pp. 208–209.

Choose any marked Adams diagonal on each chart of `f`. The restrictions of
`evaluation_restriction` are unique once their values on the unraised variables are fixed.
Therefore they compose, and the chosen diagonals form a functor on
`DiagonalChart f × SimplexCategory` with values in algebras over the completed base.
Its reduction modulo `IB` is the functor of completed ordinary PD envelopes.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Marked

open CategoryTheory AlgebraicGeometry Crystalline
open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open scoped Simplicial

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  (N : Normalization G)
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. A choice of a marked Adams diagonal on every
chart. No relation between the choices is imposed. -/
structure MarkedFamily where
  /-- The marked diagram on a chart. -/
  diagram (C : DiagonalChart f) : MarkedDiagram N (Finite.chart N C) p
  /-- Each marked diagram is a completed Adams diagonal. -/
  adams (C : DiagonalChart f) : (diagram C).IsAdamsDiagonal

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. Such choices exist. -/
theorem markedFamily_nonempty : Nonempty (MarkedFamily p N f) :=
  ⟨⟨fun C => (markedDiagram_exists p N C).choose, fun C => (markedDiagram_exists p N C).choose_spec⟩⟩

namespace MarkedFamily

variable {p N f} (M : MarkedFamily p N f)

/-- Paper: Complete Theorem II.3.7.1.2, p. 204. Two maps of marked terms over the
same arrow are equal. The comparison is made before reduction modulo `IB`. -/
theorem substitution_unique {i j : DiagonalChart f × SimplexCategory} (g : i ⟶ j)
    {k l : (M.diagram i.1).algebras.obj i.2 ⟶ (M.diagram j.1).algebras.obj j.2}
    (hk : IsMarkedSubstitution _ (M.adams i.1) _ (M.adams j.1) g k)
    (hl : IsMarkedSubstitution _ (M.adams i.1) _ (M.adams j.1) g l) : k = l :=
  Interpolation.HodgeTateSpectral.adams_ext (M.diagram i.1) (M.diagram j.1)
    (M.adams i.1) (M.adams j.1) i.2 j.2 (j.1.envelope_flat j.2.len N)
    fun v => (hk v).trans (hl v).symm

/-- The restriction of functions takes labels of variables to labels of variables. -/
theorem restriction_generators {C C' : DiagonalChart f} (g : C ⟶ C') :
    ∀ v ∈ (Finite.chart N C).generators, restriction g v ∈ (Finite.chart N C').generators :=
  (show C.Refines C' from leOfHom g).members

private theorem refine_exists {C C' : DiagonalChart f} (g : C ⟶ C') :
    ∃ d : (M.diagram C).algebras ⟶ (M.diagram C').algebras,
      (∃ r : adamsPullback G (sections C) p →ₐ[B ⧸ Ideal.map (algebraMap A B) (G.J p)]
          adamsPullback G (sections C') p,
        (∀ x, r (pullbackCoordinate G (sections C) p x) =
          pullbackCoordinate G (sections C') p (restriction g x)) ∧
        Restricts (restriction g) (restriction_generators g) r (M.diagram C) (M.diagram C') d) ∧
      ∀ (a : SimplexCategory) (v : Fin (a.len+1) × C.V),
        (d.app a).hom ((M.diagram C).polynomialMap (M.adams C) a (MvPolynomial.X v)) =
          (M.diagram C').polynomialMap (M.adams C') a (MvPolynomial.X
            (v.1, ⟨restriction g v.2.val, restriction_generators (N := N) g _ v.2.property⟩)) := by
  obtain ⟨F, _, hF, _⟩ := resolutions_exist N (Finite.chart N C) p
  obtain ⟨F', _, hF', _⟩ := resolutions_exist N (Finite.chart N C') p
  obtain ⟨α, hα, _⟩ := evaluation_existsUnique F (M.diagram C) hF
  obtain ⟨β, hβ, _⟩ := evaluation_existsUnique F' (M.diagram C') hF'
  obtain ⟨r, _, d, hr, _, hd, hx, _⟩ := evaluation_restriction (restriction g)
    (restriction_generators g) F (M.diagram C) F' (M.diagram C') hF (M.adams C) hF' (M.adams C')
    α hα β hβ
  exact ⟨d, ⟨r, hr, hd⟩, hx⟩

/-- Paper: Complete Theorem II.3.7.1.2, p. 204. Restriction of the chosen marked diagrams
along a refinement of charts, in all simplicial degrees. -/
def refine {C C' : DiagonalChart f} (g : C ⟶ C') :
    (M.diagram C).algebras ⟶ (M.diagram C').algebras :=
  (M.refine_exists g).choose

/-- Paper: Complete Theorem II.3.7.1.2, p. 204. The restriction commutes with `δ`, carries the
marked point along the Adams pullback and preserves the marked lifts. -/
theorem refine_restricts {C C' : DiagonalChart f} (g : C ⟶ C') :
    ∃ r : adamsPullback G (sections C) p →ₐ[B ⧸ Ideal.map (algebraMap A B) (G.J p)]
        adamsPullback G (sections C') p,
      (∀ x, r (pullbackCoordinate G (sections C) p x) =
        pullbackCoordinate G (sections C') p (restriction g x)) ∧
      Restricts (restriction g) (restriction_generators g) r (M.diagram C) (M.diagram C')
        (M.refine g) :=
  (M.refine_exists g).choose_spec.1

/-- The restriction on unraised variables. -/
theorem refine_variable {C C' : DiagonalChart f} (g : C ⟶ C') (a : SimplexCategory)
    (v : Fin (a.len+1) × C.V) :
    ((M.refine g).app a).hom ((M.diagram C).polynomialMap (M.adams C) a (MvPolynomial.X v)) =
      (M.diagram C').polynomialMap (M.adams C') a (MvPolynomial.X
        (v.1, ⟨restriction g v.2.val, restriction_generators (N := N) g _ v.2.property⟩)) :=
  (M.refine_exists g).choose_spec.2 a v

/-- Restriction followed by a simplex map lies over the corresponding arrow of pairs. -/
theorem refine_simplex {i j : DiagonalChart f × SimplexCategory} (g : i ⟶ j) :
    IsMarkedSubstitution _ (M.adams i.1) _ (M.adams j.1) g
      ((M.refine g.1).app i.2 ≫ (M.diagram j.1).algebras.map g.2) := fun v =>
  (congrArg ((M.diagram j.1).algebras.map g.2).hom (M.refine_variable g.1 i.2 v)).trans
    ((M.adams j.1).choose_spec.2.2.2.2 g.2 _)

private theorem refine_unique {C C' : DiagonalChart f}
    {d d' : (M.diagram C).algebras ⟶ (M.diagram C').algebras}
    (h : ∀ (a : SimplexCategory) (v : Fin (a.len+1) × C.V),
      (d.app a).hom ((M.diagram C).polynomialMap (M.adams C) a (MvPolynomial.X v)) =
        (d'.app a).hom ((M.diagram C).polynomialMap (M.adams C) a (MvPolynomial.X v))) : d = d' :=
  NatTrans.ext (funext fun a => Interpolation.HodgeTateSpectral.adams_ext (M.diagram C)
    (M.diagram C') (M.adams C) (M.adams C') a a (C'.envelope_flat a.len N) (h a))

private theorem restriction_id (C : DiagonalChart f) (x : sections C) :
    restriction (𝟙 C) x = x := by
  change X.presheaf.map (𝟙 (Opposite.op C.U)) x = x
  rw [X.presheaf.map_id]
  rfl

private theorem restriction_comp {C C' C'' : DiagonalChart f} (g : C ⟶ C') (h : C' ⟶ C'')
    (x : sections C) : restriction (g ≫ h) x = restriction h (restriction g x) := by
  let b := (show C.Refines C' from leOfHom g).subset
  let c := (show C'.Refines C'' from leOfHom h).subset
  change X.presheaf.map ((homOfLE b).op ≫ (homOfLE c).op) x = _
  rw [X.presheaf.map_comp]
  rfl

private theorem refine_id (C : DiagonalChart f) : M.refine (𝟙 C) = 𝟙 _ := by
  refine M.refine_unique fun a v => (M.refine_variable (𝟙 C) a v).trans ?_
  exact congrArg (fun z => (M.diagram C).polynomialMap (M.adams C) a (MvPolynomial.X z))
    (Prod.ext rfl (Subtype.ext (restriction_id C v.2.val)))

private theorem refine_comp {C C' C'' : DiagonalChart f} (g : C ⟶ C') (h : C' ⟶ C'') :
    M.refine (g ≫ h) = M.refine g ≫ M.refine h := by
  refine M.refine_unique fun a v => (M.refine_variable (g ≫ h) a v).trans ?_
  refine Eq.trans ?_ ((congrArg ((M.refine h).app a).hom (M.refine_variable g a v)).trans
    (M.refine_variable h a _)).symm
  exact congrArg (fun z => (M.diagram C'').polynomialMap (M.adams C'') a (MvPolynomial.X z))
    (Prod.ext rfl (Subtype.ext (restriction_comp g h v.2.val)))

/-- Paper: Complete Theorem II.3.7.1.2, p. 204. The marked diagonals and their restrictions
form a diagram of cosimplicial algebras on the charts. -/
@[expose] def charts : DiagonalChart f ⥤ CosimplicialObject (CommAlgCat.{u} B) where
  obj C := (M.diagram C).algebras
  map g := M.refine g
  map_id C := by exact M.refine_id C
  map_comp g h := by exact M.refine_comp g h

/-- Paper: Complete Theorem II.3.7.1.2, p. 204. The marked terms on all pairs of charts and
simplices, over the completed base. -/
@[expose] def algebras : DiagonalChart f × SimplexCategory ⥤ CommAlgCat.{u} B :=
  Functor.uncurry.obj M.charts

/-- The arrows of the diagram move the labels of the unraised variables. -/
theorem algebras_substitution {i j : DiagonalChart f × SimplexCategory} (g : i ⟶ j) :
    IsMarkedSubstitution _ (M.adams i.1) _ (M.adams j.1) g (M.algebras.map g) :=
  M.refine_simplex g

/-- The arrows of the diagram move the labels of the marked lifts. -/
theorem algebras_lift {i j : DiagonalChart f × SimplexCategory} (g : i ⟶ j)
    (v : Fin (i.2.len+1) × i.1.V) :
    (M.algebras.map g).hom ((M.diagram i.1).lift i.2 v) =
      (M.diagram j.1).lift j.2 (movedVariable g v) :=
  IsMarkedSubstitution.lift _ _ _ _ (M.algebras_substitution g) v

/-- Every map over an arrow of pairs is the arrow of the diagram. -/
theorem algebras_map_unique {i j : DiagonalChart f × SimplexCategory} (g : i ⟶ j)
    {k : (M.diagram i.1).algebras.obj i.2 ⟶ (M.diagram j.1).algebras.obj j.2}
    (hk : IsMarkedSubstitution _ (M.adams i.1) _ (M.adams j.1) g k) : k = M.algebras.map g :=
  M.substitution_unique g hk (M.algebras_substitution g)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Reduction of the marked terms modulo `IB`. -/
@[expose] def fibre : DiagonalChart f × SimplexCategory ⥤ CommAlgCat.{u} S :=
  M.algebras ⋙ cartierFibre IB

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. On all charts and simplices, the marked terms
modulo `IB` are naturally the `p`-completions of the ordinary PD envelopes. -/
@[expose] def fibreIso : M.fibre ≅ completedPDAlgebras p N f :=
  NatIso.ofComponents
    (fun i => CommAlgCat.isoMk (markedTermEquiv (M.diagram i.1) (M.adams i.1) i.2))
    (fun g => by exact markedTermEquiv_square _ _ _ _ g _ (M.algebras_substitution g))

/-- The components are the identifications of the individual terms. -/
theorem fibreIso_apply (i : DiagonalChart f × SimplexCategory)
    (z : markedTerm (M.diagram i.1) i.2) :
    (M.fibreIso.hom.app i).hom z = markedTermEquiv (M.diagram i.1) (M.adams i.1) i.2 z := rfl

/-- The inverse components are the inverse identifications. -/
theorem fibreIso_inv_apply (i : DiagonalChart f × SimplexCategory)
    (z : completedPD p N i.1 i.2.len) :
    (M.fibreIso.inv.app i).hom z =
      (markedTermEquiv (M.diagram i.1) (M.adams i.1) i.2).symm z := rfl

end MarkedFamily

end Masullo.ADIV.PrimeComparison.CrystallineTower.Marked
