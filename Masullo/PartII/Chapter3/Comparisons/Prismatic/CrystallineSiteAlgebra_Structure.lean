module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineChartThickenings_Affine

/-!
# The structure algebras of the crystalline thickenings

Paper: Complete II.3.8.2.1, pp. 208–209. Restrict the small crystalline
structure sheaf to the affine Čech–Alexander diagrams. Keep the precision
variable in the same diagram so that all the maps are sheaf restrictions.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.CrystallineSiteAlgebra

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open CrystallineTower CrystallineTower.ChartThickening

universe u

section Structure

variable {D : Type u} [CommRing D] (p : Nat.Primes)
local instance structurePrime : Fact p.val.Prime := ⟨p.property⟩
variable [Algebra (DividedPowers.IntegersAtPrime p.val) D]
  (δ : DividedPowers (Ideal.span {(p.val : D)}))
  {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of (D ⧸ Ideal.span {(p.val : D)})))

local notation "C" => site p δ g
local notation "O" => SmallSite.structurePresheaf C

section

private theorem algebra_ext {X Y : CommAlgCat.{u} D} {a b : X ⟶ Y}
    (h : ∀ x, a.hom x = b.hom x) : a = b :=
  CommAlgCat.hom_ext (AlgHom.ext h)

end

/-- The commutative structure sheaf, with its action by the PD base. -/
@[expose] def structureAlgebras : (CrystallineThickening C)ᵒᵖ ⥤ CommAlgCat.{u} D where
  obj W :=
    letI := (sectionScalars p δ g W).toAlgebra
    CommAlgCat.of D ((O).obj W)
  map {W Z} t :=
    letI := (sectionScalars p δ g W).toAlgebra
    letI := (sectionScalars p δ g Z).toAlgebra
    CommAlgCat.ofHom (X := (O).obj W) (Y := (O).obj Z)
      { ((O).map t).hom with commutes' := sectionScalars_map p δ g t }
  map_id W := by
    apply algebra_ext
    intro x
    exact ConcreteCategory.congr_hom ((O).map_id W) x
  map_comp t u := by
    apply algebra_ext
    intro x
    exact ConcreteCategory.congr_hom ((O).map_comp t u) x

/-- Restriction to the finite site gives its own commutative structure sheaf. -/
@[expose] def finiteStructure (n : ℕ) :
    (inclusion p δ g n).op ⋙ structureAlgebras p δ g ⋙ forget₂ _ CommRingCat.{u} ≅
      (commStructureSheaf (finiteSite p δ g n)).obj :=
  Iso.refl _

/-- Forgetting the product gives the modules used for crystalline evaluation. -/
@[expose] def structureModules :
    structureAlgebras p δ g ⋙ forget₂ _ (AlgCat D) ⋙ forget₂ _ (ModuleCat D) ≅
      sectionModules p δ g :=
  Iso.refl _

/-- Restricting and forgetting commute over the whole index category,
including every change of precision. -/
@[expose] def diagramModules {I : Type u} [SmallCategory I]
    (d : ℕᵒᵖ × I ⥤ (CrystallineThickening C)ᵒᵖ) :
    Functor.curry.obj (d ⋙ sectionModules p δ g) ≅
      Functor.curry.obj (d ⋙ structureAlgebras p δ g) ⋙
        (Functor.whiskeringRight I (CommAlgCat.{u} D) (ModuleCat.{u} D)).obj
          (forget₂ _ (AlgCat D) ⋙ forget₂ _ (ModuleCat D)) :=
  Functor.curry.mapIso (Functor.isoWhiskerLeft d (structureModules p δ g).symm)

section Affine

variable {I : Type u} [SmallCategory I]
  (E : AffineFamily p δ g (ℕᵒᵖ × I))

/-- Pullback of the structure algebras to a family of affine objects. -/
@[expose] def onFamily : ℕᵒᵖ ⥤ I ⥤ CommAlgCat.{u} D :=
  Functor.curry.obj (E.functor ⋙ structureAlgebras p δ g)

/-- The scalar action on each ring of functions is the given structural
map in affine coordinates. -/
@[expose] def affineCoordinates (n : ℕᵒᵖ) (i : I) :
    E.ring.obj (n, i) ≃+* ((onFamily p δ g E).obj n).obj i :=
  E.sectionEquiv (n, i)

theorem affineCoordinates_base (n : ℕᵒᵖ) (i : I) (s : D) :
    affineCoordinates p δ g E n i ((E.toRing (n, i)).toRingHom s) =
      algebraMap D (((onFamily p δ g E).obj n).obj i) s :=
  E.sectionEquiv_base (n, i) s

/-- Evaluate the restriction of the commutative structure sheaf on
any finite diagram that lifts this row. -/
@[expose] def onFamilyFinite (n : ℕ)
    (d : I ⥤ (CrystallineThickening (finiteSite p δ g n))ᵒᵖ)
    (e : d ⋙ (inclusion p δ g n).op ≅ (Functor.curry.obj E.functor).obj (op n)) :
    (onFamily p δ g E).obj (op n) ⋙ forget₂ (CommAlgCat.{u} D) CommRingCat.{u} ≅
      d ⋙ (commStructureSheaf (finiteSite p δ g n)).obj :=
  Functor.isoWhiskerRight e.symm (structureAlgebras p δ g ⋙ forget₂ _ CommRingCat.{u}) ≪≫
    Functor.isoWhiskerLeft d (finiteStructure p δ g n)

end Affine

end Structure

end Masullo.ADIV.PrimeComparison.CrystallineSiteAlgebra
