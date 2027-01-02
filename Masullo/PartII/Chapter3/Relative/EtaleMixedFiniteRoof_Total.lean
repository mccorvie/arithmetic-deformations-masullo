module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFiniteRoof_Rows
public import Masullo.PartII.Chapter3.Relative.EtaleMixedFiniteRoof_Flat

/-!
# Terms of the bounded product resolution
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

local notation "index(" n ")" => (ComplexShape.π upN upN upN) ⁻¹' ({n} : Set ℕ)

/-- Each total degree has finitely many bidegrees. -/
theorem finite_degree (n : ℕ) : Finite (index(n)) := by
  let e (k : index(n)) : Fin (n + 1) :=
    ⟨k.val.1, by have h : k.val.1 + k.val.2 = n := k.property; omega⟩
  refine Finite.of_injective e ?_
  rintro ⟨⟨i,j⟩, h⟩ ⟨⟨a,b⟩, g⟩ he
  change i + j = n at h
  change a + b = n at g
  have hi : i = a := congrArg Fin.val he
  exact Subtype.ext (Prod.ext hi (show j = b by omega))

attribute [local instance] finite_degree

/-- The factors before coinducing in one total degree. -/
@[expose] def factors (n : ℕ) (k : index(n)) : J ⥤ ModuleCat.{u} R :=
  (stage J R k.val.1).obj (K.X k.val.2)

/-- A term of the total complex is coinduced from a finite direct sum. -/
@[expose] def totalIso (n : ℕ) :
    (Tot).X n ≅ (cofree J R).obj (∐ factors K n) :=
  (PreservesCoproduct.iso (cofree J R) (factors K n)).symm

variable [Finite J]

theorem factors_flat (h : ∀ n i, Module.Flat R ((K.X n).obj i)) (n : ℕ) (i : J) :
    Module.Flat R ((∐ factors K n : J ⥤ ModuleCat.{u} R).obj i) :=
  flat_iso (PreservesCoproduct.iso ((evaluation J (ModuleCat.{u} R)).obj i) (factors K n))
    (flat_sum _ fun k ↦ stage_flat _ (h k.val.2) k.val.1 i)

/-- The product resolution has flat values at every vertex. -/
theorem total_flat (h : ∀ n i, Module.Flat R ((K.X n).obj i)) (n : ℕ) (i : J) :
    Module.Flat R (((Tot).X n).obj i) :=
  flat_iso ((totalIso K n).app i) (gather_flat _ (factors_flat K h n) i)

/-- Its terms have flat ordinary limits. -/
theorem total_limit_flat (h : ∀ n i, Module.Flat R ((K.X n).obj i)) (n : ℕ) :
    Module.Flat R (limit ((Tot).X n) : ModuleCat.{u} R) :=
  flat_iso (lim.mapIso (totalIso K n)) (limit_flat _ (factors_flat K h n))

/-- The resolution contributes at most one degree per vertex. -/
theorem total_bound (d : ℕ) (h : ∀ n, d < n → IsZero (K.X n)) (n : ℕ)
    (hn : d + (Set.univ : Set J).ncard < n) : IsZero ((Tot).X n) := by
  rw [IsZero.iff_id_eq_zero]
  apply total.hom_ext
  intro p q e
  suffices IsZero (((double K).X p).X q) from this.eq_of_src _ _
  by_cases hq : d < q
  · exact (st(p) ⋙ cofree J R).map_isZero (h q hq)
  · change p + q = n at e
    exact (cofree J R).map_isZero (stage_zero (K.X q) p (by omega))

end Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof
