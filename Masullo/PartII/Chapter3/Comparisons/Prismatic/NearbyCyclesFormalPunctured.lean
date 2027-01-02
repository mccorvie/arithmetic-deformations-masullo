module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesFormalFinite
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesArcTopology

/-!
# Cohomology of punctured completions as a presheaf on rings

Complete II.3.8.4.1, pp. 211–212. Use one integral resolution on the
big étale site over all rings. The resulting restrictions use exactly
the finite comparisons defining the maps on Laurent charts.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits Opposite TauCeti
open NearbyLaurent NearbyCoverage NearbyRoof NearbyIntegral
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints
open Masullo.ADIV.Interpolation Masullo.ADIV.Interpolation.NearbyCycles
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open FiniteFixed CochainComplex DerivedCategory
attribute [local instance] HasDerivedCategory.standard

universe u

open ArcTopology AlgebraicGeometry EtaleCoefficients
attribute [local instance] sheafify_large resolutions_large Big.enough

open HomologicalComplex

local notation "N" => ComplexShape.up ℕ
local notation "E" => ComplexShape.embeddingUpNat

section Rings

variable (p : ℕ)

private def assemble (W : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ) :
    CochainComplex (CommRingCat.{u}ᵒᵖᵒᵖ ⥤ AddCommGrpCat.{u+1}) ℕ where
  X i := unopUnop _ ⋙ W ⋙ eval _ (.up ℕ) i
  d i j :=
    { app := fun U ↦ (W.obj U.unop.unop).d i j
      naturality := fun _ _ f ↦ (W.map f.unop.unop).comm i j }
  shape i j h := NatTrans.ext (funext fun U ↦ (W.obj U.unop.unop).shape i j h)
  d_comp_d' i j k _ _ := NatTrans.ext (funext fun U ↦ (W.obj U.unop.unop).d_comp_d i j k)

private theorem presheaves_eq : ArcResolution.presheaves.{u} p =
    ((puncturedSections p).mapHomologicalComplex N).obj Generic.integers.{u}.cocomplex :=
  (congrArg (fun W ↦ assemble (Big.punctured p ⋙ opOp _ ⋙ Scheme.Spec.op ⋙ W))
    (Big.evaluate_asFunctor Generic.integers.{u}.cocomplex) :)

/-- A single model over all rings, with the quotient map out of
the scalar cone furnished by the resolution of the big-site integers. -/
@[expose] def puncturedModel (m : ℕ) [NeZero m] :
    puncturedConstant.{u} p m ≅
      Q.obj ((FiniteFixed.reduction m).obj ((ArcResolution.presheaves.{u} p).extend E)) := by
  let c := constantSheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}
  have : PreservesFiniteLimits c := by
    change PreservesFiniteLimits (Functor.const _ ⋙ presheafToSheaf _ _)
    infer_instance
  have : PreservesFiniteColimits c := by
    change PreservesFiniteColimits (Functor.const _ ⋙ presheafToSheaf _ _)
    infer_instance
  have : c.Additive := c.additive_of_preserves_binary_products
  let B := AddCommGrpCat.uliftFunctor.{u+1, 0} ⋙ c
  let e : (derivedValue (puncturedSections p)).obj (ArcTopology.constantCoefficients.{u} 0) ≅
      Q.obj ((ArcResolution.presheaves.{u} p).extend E) :=
    (resolutionIso (puncturedSections p) Generic.integers.{u}).symm ≪≫
      eqToIso (by rw [presheaves_eq])
  exact (coefficientReductionIso B (puncturedSections p) Generic.integers.{u} m).symm ≪≫
    (derivedReduction m).mapIso e ≪≫ (derivedReductionIso m).app _

end Rings

private theorem transport {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {A B X Y : C} (a : A ≅ X) (b : B ≅ Y) (f : A ⟶ B) :
    (F.mapIso a).hom ≫ F.map (a.inv ≫ f ≫ b.hom) = F.map f ≫ (F.mapIso b).hom := by
  rw [Functor.mapIso_hom, Functor.mapIso_hom, ← F.map_comp, Iso.hom_inv_id_assoc, F.map_comp]

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}
    {R S : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
    (r : ℕ) (n : ℤ)

local notation "H" => DerivedCategory.homologyFunctor
local notation:max "A" T:arg => CommRingCat.of T
local notation:max "coh" m:arg => Functor.obj (H _ n) (puncturedConstant (Subtype.val p) m)

variable (R) in
/-- Compare the punctured cohomology presheaf on rings with the
small étale value on one ring. -/
@[expose] def puncturedCohomology :
    (coh (p.val ^ r)).obj (op (op (A R))) ≅
      (H AddCommGrpCat.{u+1} n).obj
        (value (GenericNatural.fibre p.val (A R)) (p.val ^ r)) := by
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  let F := (evaluation CommRingCat.{u}ᵒᵖᵒᵖ AddCommGrpCat.{u+1}).obj (op (op (A R)))
  exact F.mapIso ((H _ n).mapIso (puncturedModel p.val (p.val ^ r))) ≪≫
    finiteCohomology F (ArcResolution.presheaves p.val) (p.val ^ r) n ≪≫
    (H _ n).mapIso (Generic.finiteIso p.val (p.val ^ r) (A R))

/-- Naturality for algebra maps before extension to arbitrary formal arrows. -/
theorem puncturedCohomology_change (f : R ⟶ S) :
    (coh (p.val ^ r)).map (CommRingCat.ofHom f.hom.toRingHom).op.op ≫
        (puncturedCohomology S r n).hom =
      (puncturedCohomology R r n).hom ≫
        (H _ n).map (GenericNatural.etaleMap P.obj.prism f r) := by
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  let τ := (evaluation CommRingCat.{u}ᵒᵖᵒᵖ AddCommGrpCat.{u+1}).map
    (CommRingCat.ofHom f.hom.toRingHom).op.op
  have a := τ.naturality ((H _ n).map (puncturedModel p.val (p.val ^ r)).hom)
  have b := finiteCohomology_change (ArcResolution.presheaves p.val) (p.val ^ r) n τ
  simp only [puncturedCohomology, Iso.trans_hom, Functor.mapIso_hom, assoc]
  erw [← reassoc_of% a, reassoc_of% b, GenericNatural.etaleMap,
    transport _ (Generic.finiteIso p.val (p.val ^ r) (A R)) _ _]
  rfl

end Masullo.Foundations.PrismaticSite.NearbyAssembly
