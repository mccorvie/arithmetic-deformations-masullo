module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedRecoveryResult

/-! Complete II.3.8.4.1, p. 211. Restriction of markings and lifts of affine maps. -/

public section
noncomputable section

namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural

open CategoryTheory Category Limits Opposite TauCeti PrimeComparison FiniteFixed
open HomologicalComplex CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard
universe u


open Coherent Reflection FixedRecovery
open scoped Simplicial
variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R B : CommAlgCat.{u} (T ⧸ H)} {e : T} (f : R ⟶ B)
    (D : RelativeCech p R) (E : RelativeCech p B)

/-- Restrict the residue marking without changing the underlying prism. -/
@[expose] def forgetMark : Test p B ⥤ Test p R where
  obj X := ⟨X.ring, { X.point with
    mark := X.point.mark.comp f.hom.toRingHom
    over_base := fun t ↦ (congrArg X.point.mark (f.hom.commutes _)).trans (X.point.over_base t) }⟩
  map u := ⟨u.val, u.property.1, fun r ↦ u.property.2 (f.hom r)⟩

/-- The induced restriction between categories of perfect tests. -/
@[expose] def forgetPerfect :
    (tests p B).FullSubcategory ⥤ (tests p R).FullSubcategory where
  obj X := ⟨(forgetMark f).obj X.obj, X.property⟩
  map u := ObjectProperty.homMk ((forgetMark f).map u.hom)

section
variable (Y : CosimplicialObject (Test p R))
    (z : (vertices D).obj (Y.obj ⦋0⦌))

/-- A vertex over the target gives the entire map of presentations. -/
def extendVertex : chart D ⟶ Y where
  app a := (represent D a _).symm fun i ↦
    (vertices D).map (Y.map (SimplexCategory.const ⦋0⦌ a i)) z
  naturality a b θ := by
    rw [represent_pre, represent_post]
    congr 1
    funext i
    change _ = ((vertices D).map _ ≫ (vertices D).map (Y.map θ)) z
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
end

/-- A concrete lift exists for every algebra map, without smoothness. -/
def chartLift : chart D ⟶ chart E ⋙ forgetMark f :=
  extendVertex D _ (Classical.choice (nonempty_vertices D _))

variable {D E}

/-- Apply the universal property of reflection after restricting the marking. -/
@[expose] def perfectLift (he : H = Ideal.span {e})
    (a : chart D ⟶ chart E ⋙ forgetMark f) :
    chart D ⋙ reflect (p := p) R he ⟶ chart E ⋙ reflect (p := p) B he ⋙ forgetPerfect f :=
  let adj := adjunction (p := p) R he
  let q : chart D ⟶ (chart E ⋙ reflect (p := p) B he ⋙ forgetPerfect f) ⋙ (tests p R).ι :=
    a ≫ Functor.whiskerRight (Reflection.unit he E) (forgetMark f)
  { app := fun i ↦ (adj.homEquiv _ _).symm (q.app i)
    naturality := fun i j θ ↦ by
      erw [Functor.comp_map, ← adj.homEquiv_naturality_left_symm,
        ← adj.homEquiv_naturality_right_symm, q.naturality]
      rfl }

/-- A lift on the actual presheaf indices. -/
@[expose] def testLift (he : H = Ideal.span {e})
    (a : chart D ⟶ chart E ⋙ forgetMark f) :
    simplices he D ⟶ simplices he E ⋙ (forgetPerfect f).op.op :=
  Functor.whiskerRight (perfectLift f he a) (opOp _)

theorem perfectLift_square (he : H = Ideal.span {e})
    (a : chart D ⟶ chart E ⋙ forgetMark f) :
    Reflection.unit he D ≫ Functor.whiskerRight (perfectLift f he a) (tests p R).ι =
      a ≫ Functor.whiskerRight (Reflection.unit he E) (forgetMark f) := by
  apply NatTrans.ext
  funext i
  let adj := adjunction (p := p) R he
  exact (adj.homEquiv ((chart D).obj i)
    ((chart E ⋙ reflect (p := p) B he ⋙ forgetPerfect f).obj i)).apply_symm_apply
    ((a ≫ Functor.whiskerRight (Reflection.unit he E) (forgetMark f)).app i)

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.FixedNatural
