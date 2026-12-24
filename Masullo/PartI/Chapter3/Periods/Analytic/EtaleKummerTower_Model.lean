module

public import Masullo.PartI.Chapter3.Periods.Analytic.EtaleKummerTower_Functor
public import Masullo.PartI.Chapter3.Periods.Analytic.PrincipalLocalization
import Masullo.PartI.Chapter3.Periods.Analytic.EtaleKummerTower_Model_Imports

/-!
# Identification of level zero

The group algebra of the zero-stage lattice represents Laurent coordinates.
This identifies the completed tensor product with (I.3.5.3.1) on functions
and on coefficients.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.EtaleKummerTower

open Ideal KummerTorus TauCeti TauCeti.Perfectoid TauCeti.Huber
open scoped TensorProduct nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section LaurentCoordinates

open MvPolynomial AddMonoidAlgebra Multiplicative

variable (p d : ℕ) [Fact p.Prime] (V : Type) [CommRing V]
  {T : Type} [CommRing T]

local notation "H" => stage p d 0
local notation "M" => AddMonoidAlgebra V H
local notation "C₀" => Torus(p, V, H)
local notation "e" => numerators p d 0
local notation "X₀" i:max => algebraMap (MvPolynomial (Fin d) ℤ) Laurent(d) (X i)

private theorem Laurent_ext {u v : Laurent(d) →+* T} (h : ∀ i : Fin d, u (X₀ i) = v (X₀ i)) :
    u = v := by
  apply IsLocalization.ringHom_ext (.powers (VerySmallFrame.variableProduct ℤ d))
  apply MvPolynomial.ringHom_ext
  · intro r
    exact DFunLike.congr_fun (Subsingleton.elim
      ((u.comp (algebraMap _ _)).comp MvPolynomial.C)
      ((v.comp (algebraMap _ _)).comp MvPolynomial.C)) r
  · exact h

private theorem coordUnit (i : Fin d) : IsUnit (X₀ i) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := Laurent(d))
    (VerySmallFrame.variableProduct ℤ d)
  rw [VerySmallFrame.variableProduct, map_prod, IsUnit.prod_univ_iff] at h
  exact h i

private def character (v : Laurent(d) →+* T) : Multiplicative H →* T :=
  (Units.coeHom T).comp (MonoidHom.mk'
    (fun z : Multiplicative H => ∏ i, ((coordUnit d i).map v).unit ^ ((e).symm z.toAdd i))
    (fun x y => by simp only [toAdd_mul, map_add, Pi.add_apply, zpow_add,
      Finset.prod_mul_distrib]))

private theorem character_X (v : Laurent(d) →+* T) (i : Fin d) :
    character p d v (ofAdd (e (Pi.single i 1))) = v (X₀ i) := by
  change (↑(∏ j, ((coordUnit d j).map v).unit ^ ((e).symm (e (Pi.single i 1)) j)) : T) = _
  rw [AddEquiv.symm_apply_apply,
    Finset.prod_eq_single i (fun j _ h => by simp [Pi.single_eq_of_ne h]) (by simp),
    Pi.single_eq_same, zpow_one]
  rfl

private theorem torus_lift [IsAdicComplete (span {(p : T)}) T] (u : V →+* T)
    (v : Laurent(d) →+* T) :
    ∃ w : C₀ →+* T, (∀ a, w (algebraMap V C₀ a) = u a) ∧
      ∀ x, w (fromLaurent p d V x) = v x := by
  let := u.toAlgebra
  let a := AddMonoidAlgebra.lift V T H (character p d v)
  let w := extendTo p a.toRingHom
  refine ⟨w, fun r => ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_apply V M C₀]
    exact (extendTo_apply p a.toRingHom _).trans (a.commutes r)
  · suffices w.comp (fromLaurent p d V) = v from DFunLike.congr_fun this
    apply Laurent_ext d
    intro i
    rw [RingHom.comp_apply, fromLaurent_X, coord_eq]
    refine (extendTo_apply p a.toRingHom _).trans ?_
    change a (single _ _) = _
    dsimp only [a]
    rw [AddMonoidAlgebra.lift_single, one_smul, character_X]

private theorem torus_ext [IsAdicComplete (span {(p : T)}) T] {u v : C₀ →+* T}
    (hc : ∀ a, u (algebraMap V C₀ a) = v (algebraMap V C₀ a))
    (hx : ∀ x, u (fromLaurent p d V x) = v (fromLaurent p d V x)) : u = v := by
  let m : (Fin d → ℤ) → C₀ := fun z => algebraMap M C₀ (single (e z) 1)
  have hm (z w) : m (z + w) = m z * m w := by
    simp only [m, map_add, ← map_mul, single_mul_single, one_mul]
  have h0 : m 0 = 1 := by
    simp only [m, map_zero, ← AddMonoidAlgebra.one_def, map_one]
  let K : AddSubgroup (Fin d → ℤ) := {
    carrier := {z | u (m z) = v (m z)}
    zero_mem' := by simp only [Set.mem_ofPred_eq, h0, map_one]
    add_mem' := by
      intro x y a b
      simp only [Set.mem_ofPred_eq] at a b ⊢
      rw [hm, map_mul, map_mul, a, b]
    neg_mem' := by
      intro x a
      simp only [Set.mem_ofPred_eq] at a ⊢
      have hx' : m (-x) * m x = 1 := by rw [← hm, neg_add_cancel, h0]
      apply ((isUnit_of_mul_isUnit_right (hx'.symm ▸ isUnit_one : IsUnit (m (-x) * m x))).map v).mul_left_inj.mp
      rw [← map_mul, ← a, ← map_mul, hx', map_one, map_one] }
  have ha (z) : z ∈ K := by
    rw [pi_eq_sum_univ' z]
    refine K.sum_mem fun i _ => K.zsmul_mem ?_ _
    have h := hx (X₀ i)
    rw [fromLaurent_X, coord_eq] at h
    exact h
  apply completion_ext p
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add _ _ h k => rw [map_add, map_add, map_add, h, k]
  | single z r =>
    obtain ⟨z,rfl⟩ := (e).surjective z
    have eq : algebraMap M C₀ (single (e z) r) = algebraMap V C₀ r * m z := by
      rw [IsScalarTower.algebraMap_apply V M C₀]
      change _ = algebraMap M C₀ (single 0 r) * algebraMap M C₀ (single _ 1)
      rw [← map_mul, single_mul_single, zero_add, mul_one]
    rw [eq, map_mul, map_mul, hc, show u (m z) = v (m z) from ha z]

end LaurentCoordinates

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) (d : ℕ)
  {R : Type} [CommRing R] (g : Laurent(d) →+* R)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "A" n:max => Torus(q, O, stage q d n)
local notation "B" => Torus(q, O, lattice q d)
local notation "S" n:max => Stage(q, c, d, g, n)
local notation "U" => Limit(q, c, d, g)

local notation "const₀" => RingHom.comp (toric q (stageMap c d 0) g) (algebraMap O (A 0))
local notation "fun₀" => functions q (stageMap c d 0) g

/-- The two maps from the coefficient ring and the chart give exactly
the completed scalar extension over ℤ. -/
theorem zeroSquare : Square q (algebraMap ℤ O) (algebraMap ℤ R) const₀ fun₀ where
  comm x := DFunLike.congr_fun (Subsingleton.elim ((const₀).comp (algebraMap ℤ O))
    ((fun₀).comp (algebraMap ℤ R))) x
  lift := by
    intro T _ _ u v _
    obtain ⟨w, hw, hw'⟩ := torus_lift q d O u (v.comp g)
    have e (x) : w (stageMap c d 0 x) = v (g x) := by rw [stageMap_zero, hw', RingHom.comp_apply]
    obtain ⟨z, hz, hz'⟩ := (chart q _ _).lift w v e
    exact ⟨z, fun a => (hz _).trans (hw a), hz'⟩
  ext := by
    intro T _ _ u v hu hv
    apply (chart q _ _).ext _ hv
    have e : u.comp (toric q (stageMap c d 0) g) = v.comp (toric q (stageMap c d 0) g) := by
      apply torus_ext q d O hu
      intro x
      rw [← stageMap_zero c, RingHom.comp_apply, RingHom.comp_apply,
        (chart q _ _).comm, hv]
    exact DFunLike.congr_fun e

/-- At finite precision, level zero extends scalars from ℤ/pᵏ to O/pᵏ. -/
def groundReduction (k : ℕ) :
    letI := (modMap q k (algebraMap ℤ O)).toAlgebra
    letI := (modMap q k (algebraMap ℤ R)).toAlgebra
    ModK(q, k, S 0) ≃+* ModK(q, k, O) ⊗[ModK(q, k, ℤ)] ModK(q, k, R) :=
  ((zeroSquare c d g).modulo k).asTensor

/-- Level zero is canonically the completed scalar extension of the framed algebra. -/
def groundEquiv : S 0 ≃+* PComp(q, O ⊗[ℤ] R) :=
  letI := complete q (O ⊗[ℤ] R)
  (zeroSquare c d g).equiv (Square.tensor q ℤ O R).completed

theorem groundEquiv_coeff (a : O) :
    groundEquiv c d g (toric q _ _ (algebraMap O (A 0) a)) =
      algebraMap (O ⊗[ℤ] R) _ (a ⊗ₜ[ℤ] (1 : R)) := by
  have := complete q (O ⊗[ℤ] R)
  exact (zeroSquare c d g).equiv_left (Square.tensor q ℤ O R).completed a

theorem groundEquiv_function (x : R) :
    groundEquiv c d g (functions q _ _ x) =
      algebraMap (O ⊗[ℤ] R) _ ((1 : O) ⊗ₜ[ℤ] x) := by
  have := complete q (O ⊗[ℤ] R)
  exact (zeroSquare c d g).equiv_right (Square.tensor q ℤ O R).completed x

open CategoryTheory affineGeneric

variable [PeriodPair c] {E E' : smoothZ.FullSubcategory}
local notation "Model" X:max => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) X)

/-- Paper: Complete I.3.5.3.1, p. 102. Level zero in the actual period comparison. -/
def modelEquiv (E : smoothZ.FullSubcategory) (w : Laurent(d) →+* E.obj) :
    Stage(q, c, d, w, 0) ≃+* Model E := groundEquiv c d w

theorem modelEquiv_map (u : E ⟶ E') (w : Laurent(d) →+* E.obj) (w' : Laurent(d) →+* E'.obj)
    (h : u.hom.hom.comp w = w') (x : Stage(q, c, d, w, 0)) :
    modelEquiv c d E' w' (mapChart q (stageMap c d 0) u.hom.hom h x) =
      modelMap c u (modelEquiv c d E w x) := by
  have := affineModel_complete c E'
  have e : (modelEquiv c d E' w').toRingHom.comp (mapChart q (stageMap c d 0) u.hom.hom h) =
      (modelMap c u).comp (modelEquiv c d E w).toRingHom := by
    apply (zeroSquare c d w).ext
    · intro a
      change groundEquiv c d w' (mapChart q (stageMap c d 0) u.hom.hom h
        (toric q _ _ (algebraMap O (A 0) a))) =
        modelMap c u (groundEquiv c d w (toric q _ _ (algebraMap O (A 0) a)))
      rw [mapChart_toric, groundEquiv_coeff, groundEquiv_coeff]
      have ht := (modelMap_tmul c u a 1).symm
      rw [map_one] at ht
      exact ht
    · intro a
      change groundEquiv c d w' (mapChart q (stageMap c d 0) u.hom.hom h
        (functions q _ _ a)) = modelMap c u (groundEquiv c d w (functions q _ _ a))
      rw [mapChart_functions, groundEquiv_function, groundEquiv_function]
      exact (modelMap_function c u a).symm
  exact DFunLike.congr_fun e x

section Principal

variable (E : smoothZ.FullSubcategory) (F : VerySmallFrame E.obj) (z : E.obj)
local notation "Ez" => smoothAway E z
local notation "Fz" => VerySmallFrame.restrict F z (Localization.Away z)
local notation "w" => VerySmallFrame.torus F
local notation "wz" => VerySmallFrame.torus Fz
local notation "H" => Eq.symm (VerySmallFrame.restrict_torus F («B» := Localization.Away z) z)
local notation "s" => modelFunction c E z

/-- Restricting the frame gives the formal localization map at level zero. -/
theorem principal_formal (x : Stage(q, c, F.d, w, 0)) :
    modelEquiv c F.d Ez wz (mapChart q (stageMap c F.d 0) (algebraMap E.obj (Localization.Away z))
      H x) = formalModelEquiv c E z (formalRestriction c E z (modelEquiv c F.d E w x)) := by
  rw [formalModelEquiv_apply]
  exact modelEquiv_map c F.d (toAway E z) w wz H x

/-- The integral and Tate comparisons have the same value on every
restricted element of the Kummer base. -/
theorem principal_generic (x : Stage(q, c, F.d, w, 0)) :
    let y := modelEquiv c F.d Ez wz (mapChart q (stageMap c F.d 0)
      (algebraMap E.obj (Localization.Away z)) H x)
    (principalModelEquiv c E z y).val =
      (principalMap c E s).toRingHom (coefficient c E (modelEquiv c F.d E w x)) ∧
    principalTateEquiv c E z (coefficient c Ez y) =
      (principalMap c E s).toRingHom (coefficient c E (modelEquiv c F.d E w x)) := by
  dsimp only
  rw [principal_formal, ← principalFormalMap_eq, principalTateEquiv_formal]
  exact ⟨principalFormalMap_apply c E s _, principalFormalMap_apply c E s _⟩

end Principal

end Masullo.Foundations.PrismaticSite.EtaleKummerTower
