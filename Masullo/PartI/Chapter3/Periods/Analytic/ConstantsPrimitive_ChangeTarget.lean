module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_HomologyChange
public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_TransposeIso

/-!
# Passing the comparison square through extension of scalars

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Use the automorphism on homology over the larger ring before applying
the scalar adjunction and transporting both annihilator statements.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory.Plus ConstantsArrow TiltedCech

attribute [local instance] HasDerivedCategory.standard enoughModuleTowers
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

local notation "Δ(" C ")" => (Functor.const ℕᵒᵖ : C ⥤ ℕᵒᵖ ⥤ C)


variable {R S : Type 1} [CommRing R] [CommRing S] (f : R →+* S)
local notation "W" => (ModuleCat.restrictScalars f : (ModuleCat S : Type 2) ⥤ (ModuleCat R : Type 2))

local notation "H(" R "," n ")" => DerivedCategory.homologyFunctor (ModuleCat R : Type 2) n
local notation "U" => Functor.mapDerivedCategory W

theorem defect_of_change (i : ℤ) (x : S)
    {X X' : DerivedCategory (ModuleCat.{1} R)}
    {Y Y' : DerivedCategory (ModuleCat.{1} S)}
    (a : X ⟶ (U).obj Y) (b : X' ⟶ (U).obj Y') (u : X ≅ X') (v : Y ≅ Y')
    (z : (U).obj Y ≅ (U).obj Y)
    (hz : ∀ r : S, (U).map (r • 𝟙 Y) ≫ z.hom = z.hom ≫ (U).map (r • 𝟙 Y))
    (hw : a ≫ z.hom ≫ (U).map v.hom = u.hom ≫ b)
    (ha : killsDefect x (plainTranspose f i a)) : killsDefect x (plainTranspose f i b) := by
  obtain ⟨w,hw'⟩ := lift_on_homology f i z hz
  let s := (H(R,i)).mapIso u
  let t := w ≪≫ (H(S,i)).mapIso v
  refine ha.of_square ((ModuleCat.extendScalars.{1,1,1} f).mapIso s) t ?_
  symm
  change (ModuleCat.extendScalars.{1,1,1} f).map ((H(R,i)).map u.hom) ≫ _ =
    _ ≫ (w.hom ≫ (H(S,i)).map v.hom)
  unfold plainTranspose
  apply (ModuleCat.extendRestrictScalarsAdj.{1,1,1} f).homEquiv_naturality_right_square
  have hn := ((W).mapDerivedCategoryHomologyIso i).hom.naturality v.hom
  simp only [Functor.comp_map] at hn
  rw [← Functor.map_comp_assoc, ← hw, (H(R,i)).map_comp, (H(R,i)).map_comp,
    Category.assoc, Category.assoc, hn, ← Category.assoc _ _ ((W).map ((H(S,i)).map v.hom)),
    hw', Category.assoc, Category.assoc, (W).map_comp]

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly.Primitive
