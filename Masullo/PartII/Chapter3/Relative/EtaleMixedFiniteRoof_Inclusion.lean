module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFiniteRoof_Rows

/-!
# The augmentation into the total product resolution
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof

open CategoryTheory Limits DerivedCategory
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram

variable {J : Type u} [PartialOrder J] {R S : Type u} [CommRing R] [CommRing S]

open HomologicalComplex HomologicalComplex₂

local notation "upN" => ComplexShape.up ℕ
local notation "cx" => CochainComplex
local notation "st(" n ")" => stage J R n
local notation "inc" => includeAll J R
local notation "quo" => quotient J R

variable (K : CochainComplex (J ⥤ ModuleCat.{u} R) ℕ)

attribute [local instance] AffineCris.cochainSigns

local notation "Tot" => HomologicalComplex₂.total (double K) upN

section

open Preadditive HorizontalTotal
variable {C : Type*} [Category* C] [Abelian C] [HasCountableCoproducts C]
  (G : CochainComplex C ℕ)

local notation "oneColumn" => Functor.obj (CochainComplex.single₀ (CochainComplex C ℕ)) G

/-- Inclusion into the total complex of the single column, with the
cochain signs of the horizontal projection. -/
@[expose] def enter : G ⟶ total oneColumn upN :=
  CochainComplex.ofHom (fun q ↦ ιTotal oneColumn upN 0 q q (Nat.zero_add q)) (fun q ↦ by
    symm
    rw [HomologicalComplex₂.total_d, comp_add, ι_D₁, ι_D₂,
      d₁_eq _ upN (show (upN).Rel 0 1 from rfl) q (q+1) (show 1 + q = q + 1 from Nat.add_comm _ _),
      d₂_eq _ upN 0 (show (upN).Rel q (q+1) from rfl) (q+1) (Nat.zero_add _)]
    have hd : (oneColumn).d 0 1 = 0 := single_obj_d upN 0 G 0 1
    rw [hd, zero_f, zero_comp, smul_zero, zero_add,
      show ComplexShape.ε₂ upN upN upN (0, q) = 1 from rfl, one_smul]
    rfl)

theorem enter_quasi : QuasiIso (enter G) := by
  let t := edge oneColumn (𝟙 G)
  have : QuasiIso t := edge_quasiIso (B := oneColumn) (𝟙 ((oneColumn).X 0))
    (fun k ↦ by
      intro n
      apply ExactAt.of_isZero
      apply (HomologicalComplex.eval _ upN n).map_isZero
      exact isZero_single_obj_X _ _ _ _ (by omega))
  have ht : enter G ≫ t = 𝟙 _ :=
    HomologicalComplex.hom_ext _ _ fun n ↦ edge_zero (B := oneColumn) (𝟙 G) n
  exact (quasiIso_iff_comp_right (enter G) t).mp (by rw [ht]; infer_instance)

end

/-- Replacement of the given diagram by its product resolution. -/
@[expose] def resolve : K ⟶ Tot :=
  enter K ≫ total.map (augmented K) upN

theorem resolve_quasi : QuasiIso (resolve K) := by
  have := enter_quasi K
  have := augmented_quasi K
  exact inferInstanceAs (QuasiIso (enter K ≫ total.map (augmented K) upN))

end Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof
