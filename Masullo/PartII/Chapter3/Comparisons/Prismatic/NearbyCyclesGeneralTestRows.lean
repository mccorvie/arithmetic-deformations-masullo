module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralTestLaurent
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralChartMove
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralPower

/-!
# Comparison of Laurent cochains on a cosimplicial diagram of marked tests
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


namespace PerfectChart

open Simplicial AlgebraicTopology HomologicalComplex CochainComplex
open ComplexShape (embeddingUpNat)
open Masullo.ADIV.Interpolation Masullo.ADIV.Interpolation.NearbyCycles Descent Coherent
open NearbyLaurent NearbyCech NearbyRoof

attribute [local instance] HasDerivedCategory.standard

variable {X : PadicFormalTarget P} {R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
variable (x : target P R ⟶ X) (o : P.obj.prism.Orientation)
    (S : SimplexCategory ⥤ Test p R)

local notation "V" => affineModel x
local notation "j" => modelTests P X V
local notation "ℒ" => additiveLocalization (denominators P)
local notation "Φ" => operation p R o.gen
local notation "D" => coefficients p R o.gen
local notation "N" => S ⋙ Marked.pointed P R
local notation "F" => S ⋙ (D)
local notation "θ" => Functor.whiskerLeft S (Φ)
local notation "t" => Functor.whiskerLeft S (Marked.onTests x o)
local notation "W" => (N) ⋙ (j)
local notation "C" => ArtinSchreier.cochains

/-- Apply the orbit fraction comparison to any cosimplicial diagram. -/
@[expose] def compare :
    (AddCommGrpCat.uliftFunctor.{u+1,u}.mapHomologicalComplex (.up ℤ)).obj
      ((C).obj (F)) ⟶ laurentCechComplex P X V (N) :=
  (mappedCochains AddCommGrpCat.uliftFunctor.{u+1,u} _).hom ≫
    extendMap ((alternatingCofaceMapComplex _).map (t)) embeddingUpNat

/-- The semilinear action on the Laurent diagram itself. -/
@[expose] def endomorphism :
    ((W) ⋙ (deltaO P X).obj ⋙ (ℒ)) ⟶ ((W) ⋙ (deltaO P X).obj ⋙ (ℒ)) :=
  Functor.whiskerRight (Functor.whiskerLeft (W) (deltaOFrob P X).hom) (ℒ) ≫
    Functor.whiskerLeft ((W) ⋙ (deltaO P X).obj) (laurentUntwist P)

theorem compare_frob :
    (AddCommGrpCat.uliftFunctor.{u+1,u}.mapHomologicalComplex (.up ℤ)).map
      ((C).map (θ)) ≫ compare x o S =
    compare x o S ≫ laurentCechFrobenius P X V (N) := by
  let G := forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}
  let L := AddCommGrpCat.uliftFunctor.{u+1,u}
  let E := alternatingCofaceMapComplex AddCommGrpCat.{u+1} ⋙ embeddingUpNat.extendFunctor _
  let z := Functor.whiskerRight (Functor.whiskerRight (θ) G) L
  have h₁ := mappedCochains_naturality L (Functor.whiskerRight (θ) G)
  have h : z ≫ (t) = (t) ≫ endomorphism x S :=
    NatTrans.ext (funext fun a => Marked.toSheaf_frob x (S.obj a).point o)
  have h₂ : E.map z ≫ E.map (t) = E.map (t) ≫ E.map (endomorphism x S) :=
    (E.map_comp _ _).symm.trans ((congrArg E.map h).trans (E.map_comp _ _))
  have h₃ : E.map (endomorphism x S) = laurentCechFrobenius P X V (N) := E.map_comp _ _
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans ?_)
  rw [h₃]
  exact (Category.assoc _ _ _).symm

theorem compare_reduce (r : ℕ) : QuasiIso (reduceMap (p.val ^ r) (compare x o S)) := by
  let z := (alternatingCofaceMapComplex _).map (t)
  have h : QuasiIso (reduceMap (p.val ^ r) (extendMap z embeddingUpNat)) :=
    quasiIso_mod_extend (p.val ^ r) z fun i => Marked.toSheaf_exact x (S.obj ⦋i⦌).point o r
  let i := mappedCochains AddCommGrpCat.uliftFunctor.{u+1,u}
    ((F) ⋙ forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u})
  have hi := quasiIso_reduceMap (p.val ^ r) i.hom inferInstance
  have e := reduceMap_comp (p.val ^ r) i.hom (extendMap z embeddingUpNat)
  exact (congrArg (fun f => QuasiIso f) e).mpr (quasiIso_comp (hφ := hi) (hφ' := h))

variable {S} {T : SimplexCategory ⥤ Test p R} (a : S ⟶ T)

theorem compare_change :
    (AddCommGrpCat.uliftFunctor.{u+1,u}.mapHomologicalComplex (.up ℤ)).map
      ((C).map (Functor.whiskerRight a (D))) ≫ compare x o T =
    compare x o S ≫ (move V (Functor.whiskerRight a (Marked.pointed P R))).app (deltaO P X) := by
  let G := forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}
  let L := AddCommGrpCat.uliftFunctor.{u+1,u}
  let E := alternatingCofaceMapComplex AddCommGrpCat.{u+1} ⋙ embeddingUpNat.extendFunctor _
  let z := Functor.whiskerRight (Functor.whiskerRight (Functor.whiskerRight a (D)) G) L
  let b := Functor.whiskerRight (Functor.whiskerRight a (Marked.pointed P R))
    ((j) ⋙ (deltaO P X).obj ⋙ (ℒ))
  have h₁ := mappedCochains_naturality L (Functor.whiskerRight (Functor.whiskerRight a (D)) G)
  have h : z ≫ Functor.whiskerLeft T (Marked.onTests x o) = (t) ≫ b :=
    NatTrans.ext (funext fun i => (Marked.onTests x o).naturality (a.app i))
  have h₂ : E.map z ≫ E.map (Functor.whiskerLeft T (Marked.onTests x o)) = E.map (t) ≫ E.map b :=
    (E.map_comp _ _).symm.trans ((congrArg E.map h).trans (E.map_comp _ _))
  refine Eq.trans ?_ (congrArg (compare x o S ≫ ·)
    (move_app V (Functor.whiskerRight a (Marked.pointed P R)) (deltaO P X)).symm)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans ?_)
  exact (Category.assoc _ _ _).symm

end PerfectChart


end Masullo.Foundations.PrismaticSite.NearbyAssembly
