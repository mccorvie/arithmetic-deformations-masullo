module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFullComparison

/-!
# The two specified scalar transposes

Complete II.3.5.2.2, pp. 189–190. Transpose the commutative squares
for the actual rows in the universe of the perfect tower. This gives a
criterion using just the ordinary diagrams of forms on the lifts.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FullComparison

open CategoryTheory DerivedCategory AlgebraicGeometry
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open Masullo.PartII.Chapter2 (Chart)
open PerfectTower SpecialDiagonal SmoothLift AmbientDeRham

universe u
attribute [local instance] HasDerivedCategory.standard

section Scalars

variable {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S)
  {X Y : Plus (ModuleCat.{u} R)} {U V : Plus (ModuleCat.{u} S)}
  (i : X ≅ Y) (j : U ≅ V)
  (φ : X ⟶ (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus.obj U)
  (ψ : Y ⟶ (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus.obj V)

/-- Transpose a semilinear square of bounded below complexes in the unbounded category. -/
theorem transpose_square
    (h : i.hom ≫ ψ = φ ≫ (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus.map j.hom) :
    (totalDerivedExtensionScalars.{u, u, 0} σ).functor.map i.hom.hom ≫ scalarTranspose σ ψ.hom =
      scalarTranspose σ φ.hom ≫ j.hom.hom :=
  (scalarTranspose_precomp σ i.hom.hom ψ.hom).symm.trans
    ((congrArg (scalarTranspose σ) (congrArg Plus.ι.map h)).trans (scalarTranspose_postcomp σ φ.hom j.hom.hom))

/-- Invertibility of the transpose is equivalent on the two sides of a square. -/
theorem transpose_iff
    (h : i.hom ≫ ψ = φ ≫ (ModuleCat.restrictScalars.{u} σ).mapDerivedCategoryPlus.map j.hom) :
    IsIso (scalarTranspose σ φ.hom) ↔ IsIso (scalarTranspose σ ψ.hom) :=
  ⟨isIso_scalarTranspose_of_square σ ψ.hom φ.hom (Plus.ι.mapIso i).inv (Plus.ι.mapIso j).inv
    (congrArg Plus.ι.map (DiagramRoof.reverse _ _ _ h)),
   isIso_scalarTranspose_of_square σ φ.hom ψ.hom (Plus.ι.mapIso i).hom (Plus.ι.mapIso j).hom
    (congrArg Plus.ι.map h)⟩

end Scalars

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y) [Smooth g] [Smooth f]
  {C D : Chart g} {a b : SimplexCategory} {n r : ℕ+}

/-- The ordinary sections compute the underlying unbounded row. -/
@[expose] def rowIso (a : SimplexCategory) (s : ChartSection C a.len n) :
    (rowComplex f C a n).obj ≅ (forms f a s).obj :=
  Plus.ι.mapIso (rowFormsIso f a s)

/-- Paper: Complete II.3.5.2.2, p. 190. Scalar extension of the actual row transition
is identified with the transpose of restriction to the reduced lift. -/
theorem transition_transpose (a : SimplexCategory) (s : ChartSection C a.len n) (h : r ≤ n) :
    (totalDerivedExtensionScalars.{u, u, 0} (levelMap C a h).hom.toRingHom).functor.map
        (rowIso f a s).hom ≫ scalarTranspose (levelMap C a h).hom.toRingHom (down f a s h).hom =
      scalarTranspose (levelMap C a h).hom.toRingHom (rowTransition f C a h).hom ≫
        (rowIso f a (reduceSection a h s)).hom :=
  transpose_square _ (rowFormsIso f a s) (rowFormsIso f a (reduceSection a h s))
    (rowTransition f C a h) (down f a s h) (rowFormsIso_down f a s h)

/-- Paper: Complete II.3.5.2.2, p. 190. Scalar extension of the actual change
of base chart at order one is identified for any two choices of section. -/
theorem change_transpose (t : C ⟶ D) (θ : a ⟶ b)
    (s : ChartSection C a.len 1) (v : ChartSection D b.len 1) :
    (totalDerivedExtensionScalars.{u, u, 0} (levelChange t θ 1).hom.toRingHom).functor.map
        (rowIso f a s).hom ≫ scalarTranspose (levelChange t θ 1).hom.toRingHom
          (change f t θ s v (AmbientChange.one_square θ t s v)).hom =
      scalarTranspose (levelChange t θ 1).hom.toRingHom (rowBaseChange f t θ 1).hom ≫
        (rowIso f b v).hom :=
  transpose_square _ (rowFormsIso f a s) (rowFormsIso f b v)
    (rowBaseChange f t θ 1) (change f t θ s v (AmbientChange.one_square θ t s v))
    (rowFormsIso_change f t θ s v (AmbientChange.one_square θ t s v))

end Masullo.PartII.Chapter3.EtaleMixed.FullComparison
