module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralRestriction
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalValues
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesArcTopology

/-!
# Transport from the fixed unit to classes in the marked presentation
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits Opposite TauCeti
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}

local notation "A" => P.obj.carrier
local notation "J" => P.obj.prism.ideal

namespace Marked

open Simplicial AlgebraicTopology HomologicalComplex CochainComplex
open ComplexShape (embeddingUpNat)
open Masullo.ADIV.Interpolation.NearbyCycles Descent Generic
open NearbyLaurent NearbyCech NearbyRoof

attribute [local instance] HasDerivedCategory.standard

variable {X : PadicFormalTarget P} {R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
local notation "𝒫" => ObjectProperty.FullSubcategory (Reflection.tests p R)
variable (x : target P R ⟶ X) {U Y : (Reflection.tests p R).FullSubcategory} (f : U ⟶ Y)

local notation "W" => affineModel (pull x Y)
local notation "V" => affineModel x
local notation "N" => nerve x U.obj.point
local notation "M" => nerve (pull x Y) (residueMark Y)

open DerivedCategory
local notation "H" => DerivedCategory.homologyFunctor

section Transport

variable {U₀ V₀ : Type*} [Category* U₀] [Category* V₀] [Abelian U₀] [Abelian V₀]
    (F : U₀ ⥤ V₀) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

private theorem unit_evaluated {Y₀ : DerivedCategory U₀} {Z : CochainComplex U₀ ℤ}
    {T₀ : DerivedCategory V₀} {s : Y₀ ⟶ Q.obj Z}
    {i : Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj Z) ⟶ T₀}
    {x : F.mapDerivedCategory.obj Y₀ ⟶ T₀}
    (h : F.mapDerivedCategory.map s ≫ F.mapDerivedCategoryFactors.hom.app Z ≫ i = x) (n : ℤ) :
    F.map ((H _ n).map s) ≫ (valueCohomologyIso F Z n).inv ≫ (H _ n).map i =
      (F.mapDerivedCategoryHomologyIso n).inv.app Y₀ ≫ (H _ n).map x := by
  have a := (F.mapDerivedCategoryHomologyIso n).inv.naturality s
  simp only [Functor.comp_map] at a
  simp only [valueCohomologyIso, Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv,
    Iso.app_hom, Iso.app_inv, assoc]
  rw [reassoc_of% a, ← (H V₀ n).map_comp_assoc, ← (H V₀ n).map_comp, assoc, h]

private theorem paste {C : Type*} [Category* C] {D : Type*} [Category* D]
    (L : C ⥤ D) {a b : D} {c d e t : C} {s : a ⟶ b} {u : c ⟶ d} {v : e ⟶ t}
    {k : a ⟶ L.obj c} {l : b ⟶ L.obj d} {z : c ⟶ e} {w : d ⟶ t}
    (h : s ≫ l = k ≫ L.map u) (h₁ : u ≫ w = z ≫ v) :
    s ≫ l ≫ L.map w = (k ≫ L.map z) ≫ L.map v := by
  rw [reassoc_of% h, assoc, ← L.map_comp, ← L.map_comp, h₁]

private theorem unit_pack {C D : Type*} [Category* C] [Category* D]
    (L : C ⥤ D) {a b c d : C} {e : D}
    (i : e ⟶ L.obj a) (j : a ⟶ b) (k : b ⟶ c) (f : c ⟶ d) :
    i ≫ L.map (j ≫ k ≫ f) = (i ≫ L.map (j ≫ k)) ≫ L.map f := by
  rw [assoc, ← L.map_comp, assoc]

end Transport

local notation:max "K" r:arg => Functor.obj Q (fixedPresheaf P X r)
local notation:max "C₀" r:arg => ArcTopology.modelCoefficients X ((Subtype.val p) ^ (PNat.val r))

variable (o : P.obj.prism.Orientation)

section Iso

variable {B : CommAlgCat.{u} P.obj.carrier} (Z : RelativeMark p R B)

/-- Identification of the target cohomology on this residue presentation. -/
@[expose] def targetIso (hp : DeltaRing.IsPerfect p.val A)
    (hz : letI := Z.delta; DeltaRing.IsPerfect p.val B)
    (hm : Function.Bijective Z.mark) (r : ℕ+) (n : ℤ) :
    ((H _ n).obj (K r)).obj (op V) ≅ (ClosedFibre.cohom n).obj (value Z o r) :=
  (valueCohomologyIso (evalAt P X V) (fixedPresheaf P X r) n).symm ≪≫
    (H _ n).mapIso (comparison x Z o hp hz hm r)

/-- Evaluation of the source of the unit, with the scalar cone resolution. -/
@[expose] def sourceIso (r : ℕ+) [NeZero (p.val ^ r.val)] (n : ℤ) :
    ((H _ n).obj (C₀ r)).obj (op V) ≅
      (ClosedFibre.cohom n).obj ((ClosedFibre.red (p.val ^ r.val)).obj
        (AddCommGrpCat.of (ULift.{u+1} ℤ))) :=
  ((evalAt P X V).mapDerivedCategoryHomologyIso n).symm.app (C₀ r) ≪≫
    (H _ n).mapIso ((((evalAt P X V).mapDerivedCategorySingleFunctor 0).app
      ((modelConstant P X).obj (AddCommGrpCat.of (ZMod (p.val ^ r.val))))) ≪≫
      (constantConeIso (modelConstant P X ⋙ evalAt P X V) (p.val ^ r.val)).symm)

theorem unit_square (hp : DeltaRing.IsPerfect p.val A)
    (hz : letI := Z.delta; DeltaRing.IsPerfect p.val B)
    (hm : Function.Bijective Z.mark) (r : ℕ+) [NeZero (p.val ^ r.val)] (n : ℤ) :
    ((H _ n).map (fixedUnit P X r)).app (op V) ≫ (targetIso x o Z hp hz hm r n).hom =
      (sourceIso x r n).hom ≫ (ClosedFibre.cohom n).map (valueUnit Z o r) := by
  have h := unit_evaluated (evalAt P X V) (comparison_unit x Z o hp hz hm r) n
  refine h.trans ?_
  exact unit_pack (H _ n) _ _ _ _

end Iso

theorem targetIso_natural (hp : DeltaRing.IsPerfect p.val A)
    (hm : Function.Bijective U.obj.point.mark) (r : ℕ+) (n : ℤ) :
    ((H _ n).obj (K r)).map (arrow x Y).op ≫
        (targetIso (pull x Y) o (residueMark Y) hp Y.property Function.bijective_id r n).hom =
      (targetIso x o U.obj.point hp U.property hm r n).hom ≫
        (ClosedFibre.cohom n).map (changeValue f o r) :=
  paste (H _ n) ((presheafValuesCohomology P X r n).inv.naturality (arrow x Y).op)
    (comparison_change x f o hp hm r)

end Marked

end Masullo.Foundations.PrismaticSite.NearbyAssembly
