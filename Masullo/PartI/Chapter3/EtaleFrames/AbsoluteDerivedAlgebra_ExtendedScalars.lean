module

public import Masullo.PartI.Chapter3.QDeRham.TaylorComparisonSite
public import Masullo.PartI.Chapter3.EtaleFrames.AbsoluteDerivedAlgebra_QuotientIdentification

/-!
# The independent Taylor action on the Habiro quotients

Paper: Complete I.3.5.1.1, p. 98. The action of Ŝ on an algebra
annihilated by a power of h is determined by that of ℋ. We construct
it using only the maps between the coefficient rings, before using
any comparison of the diagonal algebras.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.AbsoluteTaylor

open CategoryTheory Limits Opposite
open Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab
open scoped Simplicial

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Sm" => smoothRings.FullSubcategory
local notation "H₀" => algebraMap S Habiro h
local notation "hs" => algebraMap S Sh h
local notation "HA" => (CommAlgCat Habiro : Type 1)
local notation "SA" => (CommAlgCat Sh : Type 1)

open PrincipalTower Masullo.ADII.Scholze.RelativeTotal
open Masullo.Complete.CrystallineSite.TaylorSite

local notation "Q₀" n:max X:max => quotient H₀ n X
local notation "π₀" n:max X:max => project H₀ n X


theorem residue_exists (n : ℕ) (X : HA) (hx : algebraMap Habiro X (H₀ ^ n) = 0) :
    ∃ q : Sh →+* X, q.comp taylor = algebraMap Habiro X := by
  obtain ⟨q, hq⟩ := taylor_residue (Nat.succ_pos n)
  have he : Ideal.span {algebraMap S Habiro (h ^ (n+1))} ≤ RingHom.ker (algebraMap Habiro X) := by
    apply Ideal.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    apply RingHom.mem_ker.mpr
    rw [map_pow, pow_succ, map_mul, hx, zero_mul]
  refine ⟨(Ideal.Quotient.lift _ (algebraMap Habiro X) he).comp q, ?_⟩
  rw [RingHom.comp_assoc, hq]
  exact RingHom.ext fun _ => rfl

theorem residue_unique (n : ℕ) (X : Type) [CommRing X] (f g : Sh →+* X)
    (he : f.comp taylor = g.comp taylor) (hx : g (taylor (H₀ ^ n)) = 0) : f = g := by
  apply RingHom.ext
  intro x
  obtain ⟨a, z, rfl⟩ := taylor_representative n x
  have eq (b : Habiro) : f (taylor b) = g (taylor b) :=
    DFunLike.congr_fun he b
  rw [map_pow (algebraMap S Habiro), map_add, map_mul, map_add, map_mul, eq, eq, hx,
    zero_mul, zero_mul]

theorem quotient_scalar_zero (n : ℕ) (X : HA) :
    algebraMap Habiro (Q₀ n X) (H₀ ^ n) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

/-- The scalar homomorphism on the original quotient algebras. -/
def coefficients (n : ℕ) (X : HA) : Sh →+* (Q₀ n X) :=
  (residue_exists n _ (quotient_scalar_zero n X)).choose

theorem coefficients_comp (n : ℕ) (X : HA) :
    (coefficients n X).comp taylor = algebraMap Habiro (Q₀ n X) :=
  (residue_exists n _ (quotient_scalar_zero n X)).choose_spec

theorem coefficients_taylor (n : ℕ) (X : HA) (a : Habiro) :
    coefficients n X (taylor a) = algebraMap Habiro (Q₀ n X) a :=
  DFunLike.congr_fun (coefficients_comp n X) a

theorem coefficients_map {n m : ℕ} {X Y : HA} (u : Q₀ n X ⟶ Q₀ m Y) (z : Sh) :
    u.hom (coefficients n X z) = coefficients m Y z := by
  have he : u.hom.toRingHom.comp (coefficients n X) = coefficients m Y := by
    apply residue_unique m
    · rw [RingHom.comp_assoc, coefficients_comp, coefficients_comp]
      exact RingHom.ext fun a => u.hom.commutes a
    · rw [coefficients_taylor, quotient_scalar_zero]
  exact DFunLike.congr_fun he z

/-- The quotient of the original algebra now considered over Ŝ. -/
@[expose] def extended (n : ℕ) (X : HA) : SA :=
  over (Q₀ n X) (coefficients n X)

/-- Any map between two of the original power quotients respects these
canonical actions. -/
@[expose] def extendedMap {n m : ℕ} {X Y : HA} (u : Q₀ n X ⟶ Q₀ m Y) :
    extended n X ⟶ extended m Y :=
  overMap _ _ u (coefficients_map u)

end Masullo.Complete.EInfinity.AbsoluteTaylor
