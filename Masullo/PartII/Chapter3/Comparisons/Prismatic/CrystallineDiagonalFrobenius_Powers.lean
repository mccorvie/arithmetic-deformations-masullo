module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineDiagonalFrobenius_Finite
import TauCeti.RingTheory.DividedPowers.RegularFactorial
import TauCeti.RingTheory.DividedPowers.DPMorphism
import TauCeti.Algebra.Regular.NatCast

/-!
# Divided powers on the completed diagonal and Frobenius

Complete II.3.8.2.1, p. 208. On the completion the full ideal is generated
by the ordinary divided power ideal and p. We construct divided powers on
these generators using regularity of factorials, and descend the resulting
identities to the actual finite thickenings.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Marked

open CategoryTheory AlgebraicGeometry Crystalline TauCeti
open Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
open scoped Simplicial

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes)
  (N : Normalization G) {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

attribute [local instance] crystallineBaseFactPrime

local notation "A₀" => A ⧸ G.I
local notation "B" => CompletedBase G p
local notation "IB" => Ideal.map (toCompletedBase G p) G.I
local notation "S" => B ⧸ IB
local notation "ρ" => Ideal.quotientMap IB (toCompletedBase G p) Ideal.le_comap_map
local notation:max "pI" T:arg => Ideal.span {(p.val : T)}
local notation "Index" => DiagonalChart f × SimplexCategory

open ChartThickening

section Construction

private theorem generator {D T : Type u} [CommRing D] [CommRing T] {K : Ideal D}
    (δ : DividedPowers K) (i : D →+* T) {L : Ideal T} (h : K.map i ≤ L)
    (x : D) (hx : x ∈ K) (k : ℕ) (hk : k ≠ 0) :
    ∃ y ∈ L, (k.factorial : T) * y = i x ^ k := by
  refine ⟨i (δ.dpow k x), h (Ideal.mem_map_of_mem _ (δ.dpow_mem hk hx)), ?_⟩
  rw [← map_natCast i, ← map_mul, δ.factorial_mul_dpow_eq_pow hx, map_pow]

private theorem powersExist {T : Type u} [CommRing T] {L : Ideal T}
    (hr : ∀ k : ℕ, IsSMulRegular T (k.factorial : T))
    {W : Set T} (hw : L = Ideal.span W)
    (h : ∀ x ∈ W, ∀ k : ℕ, k ≠ 0 → ∃ y ∈ L, (k.factorial : T) * y = x ^ k) :
    Nonempty (DividedPowers L) := by
  subst L
  refine ⟨DividedPowers.ofIsSMulRegularFactorial hr fun x hx k hk => ?_⟩
  obtain ⟨y, hy, he⟩ := TauCeti.exists_factorial_mul_eq_pow_of_mem_span h hx k
  exact ⟨y, hy hk, he⟩

private theorem mapFull {D T V : Type u} [CommRing D] [CommRing T] [CommRing V]
    (K : Ideal D) (i : D →+* T) (g : T →+* V) :
    (K.map i ⊔ pI T).map g = K.map (g.comp i) ⊔ pI V := by
  rw [Ideal.map_sup, Ideal.map_map, Ideal.map_span, Set.image_singleton, map_natCast]

private theorem reduceFull {D T : Type u} [CommRing D] [CommRing T]
    (K : Ideal D) (i : D →+* T) (m : ℕ) (g : T →+* D ⧸ pI D ^ m)
    (e : g.comp i = Ideal.Quotient.mk (pI D ^ m)) :
    fullIdeal K p.val m = (K.map i ⊔ pI T).map g := by
  rw [mapFull p, e, fullIdeal, Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast]

end Construction

variable [Smooth f] (C : DiagonalChart f) (a : ℕ)
local notation "D" => DividedPowerEnvelope.object (DiagonalChart.pdEnvelope C a)
local notation "T" => completedPD p N C a
local notation "ι" => toCompletedPD p N C a
local notation "σ" => algebraMap S T

/-- The ordinary diagonal ideal extended to the completion, together with p. -/
@[expose] def completedIdeal : Ideal T := (D).ideal.map (ι) ⊔ pI T

private theorem generators : completedIdeal p N C a =
    Ideal.span ((ι) '' ((D).ideal : Set D) ∪ {(p.val : T)}) := by
  rw [Ideal.span_union]
  rfl

private theorem regularFactorials (k : ℕ) : IsSMulRegular T (k.factorial : T) := by
  have : IsAdicComplete (pI T) T := completedPD_complete p C a
  have hr : IsLeftRegular (p.val : T) := completedPD_regular p N C a
  exact IsSMulRegular.natCast_of_coprime_isUnit hr.isSMulRegular primeToUnit (Nat.factorial_ne_zero _)

private theorem scalarIdeal : (pI S).map (σ) ≤ completedIdeal p N C a := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]
  exact le_sup_right

/-- Divided powers on the completed ideal, including the canonical ones on p. -/
def completedPowers : DividedPowers (completedIdeal p N C a) := by
  refine Classical.choice (powersExist (regularFactorials p N C a) (generators p N C a) ?_)
  rintro _ (⟨x, hx, rfl⟩ | rfl) k hk
  · exact generator (D).dividedPowers (ι) le_sup_left x hx k hk
  · exact (map_natCast (σ) p.val) ▸
      generator (crystallineBasePowers p N) (σ) (scalarIdeal p N C a) p.val
        (Ideal.mem_span_singleton_self _) k hk

theorem toCompletedPD_dp :
    (D).dividedPowers.IsDPMorphism (completedPowers p N C a) (ι) :=
  DividedPowers.isDPMorphism_of_isSMulRegular_factorial _ _ le_sup_left (regularFactorials p N C a)

theorem completedScalar_dp :
    (crystallineBasePowers p N).IsDPMorphism (completedPowers p N C a) (σ) :=
  DividedPowers.isDPMorphism_of_isSMulRegular_factorial _ _ (scalarIdeal p N C a)
    (regularFactorials p N C a)

/-- Frobenius takes the full ideal into p, hence preserves its divided powers. -/
theorem diagonalPhi_dp :
    (completedPowers p N C a).IsDPMorphism (completedPowers p N C a) (diagonalPhi p N C a) := by
  refine DividedPowers.isDPMorphism_of_isSMulRegular_factorial _ _ ?_ (regularFactorials p N C a)
  refine le_trans (mapFull p (D).ideal (ι) (diagonalPhi p N C a)).le ?_
  exact (sup_le (diagonalPhi_ideal p N C a) le_rfl).trans le_sup_right

variable (n : ℕ)
local notation "π" => projectPD p N C a (n+1)

theorem projectPD_ideal : levelIdeal p N C a n = (completedIdeal p N C a).map (π) := by
  have e : (π).comp (ι) = levelClass p N C a n :=
    RingHom.ext (projectPD_apply p N C a (n+1))
  exact reduceFull p (D).ideal (ι) (n+1) (π) e

/-- The completed divided powers reduce to those used on the crystalline chart thickenings. -/
theorem projectPD_dp :
    (completedPowers p N C a).IsDPMorphism (levelPowers p N C a n) (π) := by
  refine DividedPowers.IsDPMorphism.on_span _ _ (generators p N C a)
    (fun x hx => ?_) ?_
  · rw [projectPD_ideal]
    exact Ideal.mem_map_of_mem _ (show x ∈ completedIdeal p N C a by
      rw [generators]; exact Ideal.subset_span hx)
  rintro k _ (⟨x, hx, rfl⟩ | rfl)
  · have e (y : D) : π (ι y) = levelClass p N C a n y := projectPD_apply p N C a (n+1) y
    exact (congrArg (π) ((toCompletedPD_dp p N C a).dpow_comp x hx)).trans
      ((e _).trans ((congrArg ((levelPowers p N C a n).dpow k) (e x)).trans
        (levelPowers_class p N C a n k hx)).symm)
  · have e (s : S) : π (σ s) = baseMap p N C a n s := projectPD_scalar p N C a (n+1) s
    have hp : (completedPowers p N C a).dpow k (p.val : T) =
        σ ((crystallineBasePowers p N).dpow k (p.val : S)) :=
      (congrArg ((completedPowers p N C a).dpow k) (map_natCast (σ) p.val).symm).trans
        ((completedScalar_dp p N C a).dpow_comp _ (Ideal.mem_span_singleton_self _))
    exact (congrArg (π) hp).trans ((e _).trans
      ((congrArg ((levelPowers p N C a n).dpow k) (map_natCast (π) p.val)).trans
        (levelPowers_prime p N C a n k)).symm)

/-- Paper: Complete II.3.8.2.1, p. 208. Frobenius preserves divided powers
on the full kernel at each positive precision, including p = 2. -/
theorem finitePhi_dp :
    (levelPowers p N C a n).IsDPMorphism (levelPowers p N C a n) (finitePhi p N C a (n+1)) := by
  refine DividedPowers.IsDPMorphism.of_comp _ _ _ (π) _ (projectPD_ideal p N C a n)
    (projectPD_dp p N C a n) ?_
  rw [show (finitePhi p N C a (n+1)).comp (π) = (π).comp (diagonalPhi p N C a) from
    RingHom.ext (finitePhi_project p N C a (n+1))]
  exact DividedPowers.IsDPMorphism.comp _ (projectPD_dp p N C a n) (diagonalPhi_dp p N C a)

/-- The completed substitutions carry the full ideal into the corresponding
ideal and respect its divided powers, even before reduction. -/
theorem completedPDMap_dp {i j : Index} (g : i ⟶ j) :
    (completedPowers p N i.1 i.2.len).IsDPMorphism (completedPowers p N j.1 j.2.len)
      (completedPDMap p N g).toRingHom := by
  refine DividedPowers.isDPMorphism_of_isSMulRegular_factorial _ _ ?_
    (regularFactorials p N j.1 j.2.len)
  rw [generators, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, (⟨x, hx, rfl⟩ | rfl), rfl⟩
  · have h := (ordinaryPDMap_dp (leOfHom g.1) g.2).ideal_comp (Ideal.mem_map_of_mem _ hx)
    exact (completedPDMap_apply p N g x).symm ▸
      (show toCompletedPD p N j.1 j.2.len (ordinaryPDMap (leOfHom g.1) g.2 x) ∈
        completedIdeal p N j.1 j.2.len from Ideal.mem_sup_left (Ideal.mem_map_of_mem _ h))
  · rw [map_natCast]
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)

/-- The actual marked Frobenius commutes with all substitutions of a family
already on the prisms, before passing to any quotient. -/
theorem MarkedFamily.prismPhi_natural {p : Nat.Primes} {N : Normalization G}
    (M : MarkedFamily p N f) {i j : Index} (g : i ⟶ j) (x : (M.diagram i.1).algebras.obj i.2) :
    (M.algebras.map g).hom ((M.diagram i.1).cosimplicialFrobenius.app i.2 x) =
      (M.diagram j.1).cosimplicialFrobenius.app j.2 ((M.algebras.map g).hom x) := by
  let := ((M.diagram i.1).point i.2).delta
  let := ((M.diagram j.1).point i.2).delta
  let := ((M.diagram j.1).point j.2).delta
  obtain ⟨_, _, h⟩ := M.refine_restricts g.1
  let k := ((M.diagram j.1).algebras.map g.2).hom
  exact (congrArg k (DeltaRing.map_frobenius ((M.refine g.1).app i.2).hom (h i.2).1 x)).trans
    (DeltaRing.map_frobenius k ((M.diagram j.1).compatible g.2).1 _)

end Masullo.ADIV.PrimeComparison.CrystallineTower.Marked
