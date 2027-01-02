module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralCochains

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
attribute [local instance] HasDerivedCategory.standard

open Masullo.ADIV.Interpolation.NearbyCycles Descent Descent.Choices
open NearbyLaurent NearbyCech NearbyRoof

variable {X : PadicFormalTarget P} {R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
  {B : CommAlgCat.{u} P.obj.carrier} (x : target P R ⟶ X)
  (Z : RelativeMark p R B) (o : P.obj.prism.Orientation)

local notation "L" => Localization (Completed.orbit p o.gen B)
local notation "λ₀" => Realization.loc (canonical Z o.gen)
local notation "φ₀" => Realization.frob (canonical Z o.gen)

local notation "V" => affineModel x
local notation "N" => nerve x Z
local notation "S" => CochainComplex.singleFunctor AddCommGrpCat 0

private theorem one_fraction :
    toPre x Z o 1 = LocalizedModule.mk (structureEquiv x Z 1) 1 := by
  refine toPre_eq x Z o (1 : orbit o.gen) (z := 1) ?_
  rw [mul_one, Submonoid.coe_one, map_one, map_one]

private theorem one_scalar :
    (toSheafify (flatTopology P X) (deltaPre P X)).app (test x Z) (structureEquiv x Z 1) =
      (scalarO P X).app (test x Z) (1 : ULift.{u+1} A) := by
  refine congrArg ((toSheafify (flatTopology P X) (deltaPre P X)).app (test x Z)) ?_
  exact (one_smul (ULift.{u+1} A) (structureEquiv x Z 1)).symm

variable (B) in
/-- The additive map sending one to one in the orbit localization. -/
@[expose] def unit : AddCommGrpCat.of (ULift.{u+1} ℤ) ⟶ group o B :=
  sendOne (G := group o B) (ULift.up (1 : L))

theorem unit_toSheaf : unit B o ≫ toSheaf x Z o =
    sendOne (testOne P X V ((N).obj ⦋0⦌)) := by
  refine (sendOne_comp _ _).trans (congrArg sendOne ?_)
  refine (congrArg (sheafUnit x Z) (one_fraction x Z o)).trans ?_
  refine (additiveLocalization_mk (denominators P) _ _ _).trans ?_
  exact congrArg (fun t => LocalizedModule.mk t (1 : denominators P)) (one_scalar x Z)

theorem unit_frob : unit B o ≫ frob Z o = unit B o := by
  refine (sendOne_comp _ _).trans (congrArg (sendOne (G := group o B)) ?_)
  exact congrArg ULift.up (map_one (φ₀))

theorem unit_fixed : (S).map (unit B o) ≫ (𝟙 _ - (S).map (frob Z o)) = 0 := by
  rw [Preadditive.comp_sub, Category.comp_id, ← Functor.map_comp, unit_frob, sub_self]

private theorem one_sheaf_cocycle :
    sendOne (testOne P X V ((N).obj ⦋0⦌)) ≫
      ((alternatingCofaceMapComplex _).obj (((N ⋙ modelTests P X V) ⋙ (deltaO P X).obj) ⋙
        additiveLocalization (denominators P))).d 0 1 = 0 :=
  zero_d x Z (sendOne (testOne P X V ((N).obj ⦋0⦌)))

theorem cochains_unit :
    (S).map (unit B o) ≫ cochains x Z o = chartOne P X V N := by
  have h := one_sheaf_cocycle x Z
  refine Eq.trans ?_ (chartOne_eq P X V N h).symm
  let K := (alternatingCofaceMapComplex _).obj (((N ⋙ modelTests P X V) ⋙ (deltaO P X).obj) ⋙
    additiveLocalization (denominators P))
  have e := zeroSection_precomp (K := K) (unit B o) (toSheaf x Z o)
    (zero_d x Z (toSheaf x Z o)) (sendOne (testOne P X V ((N).obj ⦋0⦌))) (unit_toSheaf x Z o) h
  exact e

/-- The two-term fixed fibre, with derived scalar reduction. -/
@[expose] def value (r : ℕ+) : CochainComplex AddCommGrpCat.{u+1} ℤ :=
  finiteFibre (p.val ^ r.val) (𝟙 _ - (S).map (frob Z o))

/-- The unit of the fixed fibre at one marked prism. -/
@[expose] def valueUnit (r : ℕ+) :
    mappingCone ((p.val ^ r.val) • 𝟙 ((S).obj (AddCommGrpCat.of (ULift.{u+1} ℤ)))) ⟶ value Z o r :=
  finiteSection (p.val ^ r.val) ((S).map (unit B o)) _ (unit_fixed Z o)

/-- The canonical cochain map from the one-test formula to the Čech fibre. -/
@[expose] def toCech (r : ℕ+) : value Z o r ⟶ cechFibre P X V N r :=
  fibreSquare (p.val ^ r.val) _ _ (one_sub_square (cochains x Z o) (cochains_frob x Z o))

theorem toCech_quasi (r : ℕ+) : QuasiIso (toCech x Z o r) :=
  quasiIso_fibreSquare_of_reduce _ _ _ _ (cochains_quasi x Z o r.val) (cochains_quasi x Z o r.val)

theorem toCech_unit (r : ℕ+) : valueUnit Z o r ≫ toCech x Z o r = cechOne P X V N r :=
  finiteSection_square _ _ _ _ _ _ _ _ (cochains_unit x Z o)

section Perfect

/-- The value at a perfect residue presentation computed on one test. -/
@[expose] def comparison (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (hz : letI := Z.delta; DeltaRing.IsPerfect p.val B)
    (hm : Function.Bijective Z.mark) (r : ℕ+) :
    DerivedCategory.Q.obj (presheafValue P X (affineModel x) r) ≅
      DerivedCategory.Q.obj (value Z o r) :=
  have h := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (toCech_quasi x Z o r)
  chartComparison P X hp (affineModel x) (isNerve x Z o hp hz hm) r ≪≫
    (@asIso _ _ _ _ (DerivedCategory.Q.map (toCech x Z o r)) h).symm

/-- The comparison is determined by the legs of its roofs. -/
theorem comparison_roof (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (hz : letI := Z.delta; DeltaRing.IsPerfect p.val B)
    (hm : Function.Bijective Z.mark) (r : ℕ+) :
    (comparison x Z o hp hz hm r).hom ≫ DerivedCategory.Q.map (toCech x Z o r) =
      (chartComparison P X hp (affineModel x) (isNerve x Z o hp hz hm) r).hom := by
  have h := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (toCech_quasi x Z o r)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (@IsIso.inv_hom_id _ _ _ _ (DerivedCategory.Q.map (toCech x Z o r)) h)).trans (Category.comp_id _))

/-- Paper: Complete Theorem II.3.8.4.1, p. 211. On a perfect residue affine, the comparison with the one-test
formula sends the value of `fixedUnit` to the map from the constants modulo `pʳ` given by the element
`1` of the Laurent ring. -/
theorem comparison_unit (hp : DeltaRing.IsPerfect p.val P.obj.carrier)
    (hz : letI := Z.delta; DeltaRing.IsPerfect p.val B)
    (hm : Function.Bijective Z.mark) (r : ℕ+)
    [NeZero (p.val ^ r.val)] :
    (evalAt P X (affineModel x)).mapDerivedCategory.map (fixedUnit P X r) ≫
        (evalAt P X (affineModel x)).mapDerivedCategoryFactors.hom.app _ ≫
          (comparison x Z o hp hz hm r).hom =
      ((evalAt P X (affineModel x)).mapDerivedCategorySingleFunctor 0).hom.app _ ≫
        (constantConeIso (modelConstant P X ⋙ evalAt P X (affineModel x)) (p.val ^ r.val)).inv ≫
          DerivedCategory.Q.map (valueUnit Z o r) := by
  have hi := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (toCech_quasi x Z o r)
  refine (cancel_mono (DerivedCategory.Q.map (toCech x Z o r))).mp ?_
  have h₁ := comparison_roof x Z o hp hz hm r
  have h₂ := chartComparison_unit P X (affineModel x) hp (isNerve x Z o hp hz hm) r
  have h₃ := (DerivedCategory.Q.map_comp (valueUnit Z o r) (toCech x Z o r)).symm.trans
    (congrArg DerivedCategory.Q.map (toCech_unit x Z o r))
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) h₁))).trans (h₂.trans ?_))
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) h₃)))).symm

end Perfect

end Marked

end Masullo.Foundations.PrismaticSite.NearbyAssembly
