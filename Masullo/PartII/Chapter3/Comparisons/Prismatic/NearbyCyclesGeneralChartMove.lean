module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralPass
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Comparison

/-!
# Change of the diagram of pointed tests over a fixed model
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits Opposite TauCeti
open Masullo.ADIV.PrimeComparison

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}

local notation "A" => P.obj.carrier
local notation "J" => P.obj.prism.ideal


namespace PerfectChart

open NearbyCech NearbyRoof HomologicalComplex AlgebraicTopology Simplicial
open ComplexShape (embeddingUpNat)

variable {X : PadicFormalTarget P} (V : AsSmall.{u+1} (Over X))
    {N M : SimplexCategory ⥤ (Site P (ULift.down V).left)ᵒᵖ} (a : N ⟶ M)
local notation "ℒ" => additiveLocalization (denominators P)
local notation "𝒢" => laurentFamilies X _ (denominators P)
local notation "𝓊" => untwistFamilies X _ (denominators P) (liftedFrobenius P) (frob_denominators P)
local notation "𝒯" => frobTwist P X
local notation "𝒥" => flatTopology P X
local notation "j" => modelTests P X V
local notation "𝒪" => deltaO P X

/-- The alternating restriction map for two diagrams above the same model. -/
@[expose] def move : chartModel P X V N ⟶ chartModel P X V M :=
  cochainsRestriction (𝒥) (j) (j) (ℒ) (𝟭 _) (N := N) (N' := M) a rfl

variable (H : Sheaf (flatTopology P X) (ModuleCat.{u+1} (ULift.{u+1} P.obj.carrier)))

theorem move_app : (move V a).app H =
    extendMap ((alternatingCofaceMapComplex _).map
      (Functor.whiskerRight a ((j) ⋙ H.obj ⋙ (ℒ)))) embeddingUpNat := by
  have ht : NearbyRoof.testMap (j) (j) (𝟭 _) (N := N) (N' := M) a rfl = Functor.whiskerRight a (j) :=
    NatTrans.ext (funext fun i => Category.comp_id _)
  unfold move
  rw [cochainsRestriction_app, ht]
  rfl

private theorem restriction_id {B C : Type (u+1)} [SmallCategory B] [SmallCategory C]
    (K : GrothendieckTopology B) (i : C ⥤ Bᵒᵖ)
    {R : Type (u+1)} [CommRing R] (L : ModuleCat.{u+1} R ⥤ AddCommGrpCat.{u+1}) [L.Additive]
    (M : Sheaf K (ModuleCat.{u+1} R)) :
    (familiesRestriction K i i L (𝟭 C) rfl).app M = 𝟙 _ :=
  (congrArg L.map (familyMap_id M.obj (𝟭 C) (a := i) rfl rfl)).trans (L.map_id _)

theorem move_unit :
    (chartUnit P X V N).app H ≫ (move V a).app H = (chartUnit P X V M).app H := by
  have h := restriction_id (𝒥) (j) (ℒ) H
  refine (nerveAugmentation_restriction (𝒥) (j) (j) (ℒ) (𝟭 _)
    (N := N) (N' := M) a rfl H).trans ?_
  rw [h, CategoryTheory.Functor.map_id, id_comp]
  rfl

theorem move_action :
    (chartAction P X V N).app H ≫ (move V a).app H =
      (move V a).app ((𝒯).obj H) ≫ (chartAction P X V M).app H :=
  cochainsRestriction_untwist (𝒥) (j) (j) (𝟭 _) (N := N) (N' := M) a rfl
    (liftedFrobenius P) (laurentUntwist P) H

theorem move_square :
    (𝟙 _ - laurentCechFrobenius P X V N) ≫ (move V a).app (𝒪) =
      (move V a).app (𝒪) ≫ (𝟙 _ - laurentCechFrobenius P X V M) :=
  semilinearEnd_change (move V a) (chartAction P X V N) (chartAction P X V M)
    (deltaOFrob P X) (move_action V a)

/-- Change of diagram at finite precision on the specified fibre. -/
@[expose] def moveFibre (r : ℕ+) : cechFibre P X V N r ⟶ cechFibre P X V M r :=
  fibreSquare (p.val ^ r.val) _ _ (move_square V a)

local notation "I₀" => InjectiveResolution.of (𝒪)
local notation "I₁" => InjectiveResolution.of (Functor.obj (𝒯) (𝒪))

theorem chartLeft_iff (hp : DeltaRing.IsPerfect p.val A) (r : ℕ+)
    (ha : QuasiIso (moveFibre V a r)) :
    QuasiIso (chartLeft P X V N r) ↔ QuasiIso (chartLeft P X V M r) := by
  have h := Total.change_right_iff (evalUntwist (evalAt P X V) (𝓊))
    (deltaOFrob P X) I₀ I₁ (chartUnit P X V N) (chartUnit P X V M)
    (chartAction P X V N) (chartAction P X V M) (move V a)
    (chartUnit_action P X V N) (chartUnit_action P X V M) (move_action V a)
    (move_unit V a) (p.val ^ r.val) (quasiIso_chartRight P X V (N := N) hp r)
    (quasiIso_chartRight P X V (N := M) hp r) ha
  have hv := quasiIso_fixedValue (evalAt P X V) (𝓊) (deltaOFrob P X) I₀ I₁ (p.val ^ r.val)
  exact (quasiIso_iff_comp_left (hφ := hv) _ _).trans
    (h.trans (quasiIso_iff_comp_left (hφ := hv) _ _).symm)

end PerfectChart


end Masullo.Foundations.PrismaticSite.NearbyAssembly
