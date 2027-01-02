module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TatePrismaticLog
public import Masullo.PartII.Chapter3.PrimewiseComparison
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.Inverse
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.DiagonalFlat
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct

/-!
# Rank-one units on the Adams diagonal

Complete II.3.8.1.2, p. 207. For a unit among the chart generators, use the
marked p-th powers from II.3.7.1.2, p. 202. Only the Adams diagonal supplies
the Frobenius equation. The free Čech–Alexander resolution is not used here.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.TateDiagonalUnits

open CategoryTheory TauCeti DeltaRing TatePrismaticLog
open scoped Simplicial

universe u

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
  {N : Normalization G} {V : Chart G R} {p : Nat.Primes} [Fact p.val.Prime]
  (D : MarkedDiagram N V p)

local notation "B" => CompletedBase G p
local notation "J" => Ideal.map (algebraMap A B) (G.J p)
local notation "E" a:arg => D.algebras.obj a
local notation "extJ" a:arg => Ideal.map (algebraMap B (E a)) J
local notation "P" a:arg => Marking.prism (D.point a)

section Regular

private theorem regular_cast {S T : Type u} [CommRing S] [CommRing T]
    [Algebra S T] [Module.Flat S T] (n : ℕ) (h : IsLeftRegular (n : S)) :
    IsLeftRegular (n : T) := by
  simpa only [map_natCast] using
    (show IsLeftRegular (algebraMap S T (n : S)) from h.isSMulRegular.of_flat (S := T))

/-- Cancellation of p applies in every degree, even without transversality. -/
theorem regular (hD : D.IsAdamsDiagonal) (a : SimplexCategory) :
    IsLeftRegular (p.val : E a) := by
  have := N.noetherian
  have := N.torsionFree
  have := N.complete
  have : Module.Flat A G.I := by
    rcases N.principal with h | ⟨x, hx, he⟩
    · rw [h]
      infer_instance
    · let f := LinearMap.toSpanSingleton A A x
      have hf : Function.Injective f := fun _ _ h => (isLeftRegular_iff_isRegular.mp hx).right h
      exact Module.Flat.of_linearEquiv (LinearEquiv.ofInjective f hf ≪≫ₗ
        LinearEquiv.ofEq _ _ ((LinearMap.range_toSpanSingleton x).trans he.symm)).symm
  have h : IsLeftRegular (p.val : A) := by
    apply (IsDerivedComplete.of_isAdicComplete (I := G.I) (M := A)).isLeftRegular_of_quotient
      G.locallyPrincipal.fg
    rw [map_natCast, isLeftRegular_iff_right_eq_zero_of_mul]
    intro x hx
    exact (nsmul_eq_zero_iff_right p.property.ne_zero).mp (by rwa [nsmul_eq_mul])
  have : Module.Flat A B := Module.Flat.of_linearEquiv (completedBaseEquiv G p).toLinearEquiv
  have := adamsDiagonal_flat D hD a
  exact regular_cast (T := E a) p.val (regular_cast (T := B) p.val h)

theorem delta_zero (hD : D.IsAdamsDiagonal) (a : SimplexCategory) (x : E a)
    (hx : letI := (D.point a).delta
          frobenius p.val (E a) x = x ^ p.val) : (D.point a).delta.delta x = 0 := by
  let := (D.point a).delta
  apply regular D hD a
  change (p.val : E a) * delta p.val x = p.val * 0
  rw [← frobenius_sub_pow, hx, sub_self, mul_zero]

end Regular

/-- Paper: Complete II.3.7.1.2, p. 202. The labelled lift is the p-th power
of the unraised coordinate. -/
theorem lift_pow (hD : D.IsAdamsDiagonal) (a : SimplexCategory) (i) :
    D.lift a i = D.polynomialMap hD a (MvPolynomial.X i) ^ p.val :=
  (hD.choose_spec.2.2.2.1 a i).trans (map_pow (D.polynomialMap hD a) _ _)

/-- Flatness also gives δ = 0 for the unraised variable. -/
theorem polynomial_delta (hD : D.IsAdamsDiagonal) (a : SimplexCategory) (i) :
    (D.point a).delta.delta (D.polynomialMap hD a (MvPolynomial.X i)) = 0 :=
  delta_zero D hD a _ (CrystallineTarget.polynomial_frobenius D hD a i)

theorem lift_frobenius (hD : D.IsAdamsDiagonal) (a : SimplexCategory) (i) :
    let := (D.point a).delta
    frobenius p.val (E a) (D.lift a i) = D.lift a i ^ p.val := by
  let := (D.point a).delta
  dsimp only
  rw [lift_pow D hD, map_pow, CrystallineTarget.polynomial_frobenius D hD]

theorem lift_delta (hD : D.IsAdamsDiagonal) (a : SimplexCategory) (i) :
    (D.point a).delta.delta (D.lift a i) = 0 :=
  delta_zero D hD a _ (lift_frobenius D hD a i)

variable (T : V.generators)

/-- A unit label has invertible lifts already by the marking and the Jacobson property. -/
theorem lift_isUnit (hT : IsUnit T.val) (a : SimplexCategory) (i : Fin (a.len + 1)) :
    IsUnit (D.lift a (i, T)) := by
  let := (D.point a).delta
  have h : extJ a ≤ Ring.jacobson (E a) := (D.point a).ideal_eq ▸ (P a).ideal_le_jacobson
  let := isLocalHom_of_le_jacobson h
  apply isUnit_of_map_unit (Ideal.Quotient.mk (extJ a))
  rw [D.residue]
  exact (hT.map (pullbackCoordinate G R p)).map (D.point a).mark

/-- The unit at a labelled vertex. -/
def vertex (hT : IsUnit T.val) (a : SimplexCategory) (i : Fin (a.len + 1)) :
    (E a)ˣ := (lift_isUnit D T hT a i).unit

theorem vertex_def (hT : IsUnit T.val) (a : SimplexCategory) (i : Fin (a.len + 1)) :
    (vertex D T hT a i : E a) = D.lift a (i, T) := by rfl

theorem vertex_residue (hT : IsUnit T.val) (a : SimplexCategory) (i : Fin (a.len + 1)) :
    Ideal.Quotient.mk (extJ a) (vertex D T hT a i) =
      (D.point a).mark (pullbackCoordinate G R p T.val) :=
  D.residue a (i, T)

theorem vertex_map (hT : IsUnit T.val) {a b : SimplexCategory} (θ : a ⟶ b)
    (i : Fin (a.len + 1)) :
    Units.map (D.algebras.map θ).hom.toMonoidHom (vertex D T hT a i) =
      vertex D T hT b (θ.toOrderHom i) :=
  Units.ext (D.substitution θ (i, T))

local instance instTermDelta (a : SimplexCategory) : DeltaRing p.val (E a) :=
  (D.point a).delta

section Maps

variable {S : Type u} [CommRing S] [Algebra (A ⧸ G.I) S] {W : Chart G S}
  (F : MarkedDiagram N W p)

/-- A δ-compatible algebra map of terms is a prism map, since both ideals
are extended from the same base. -/
@[expose] def termMap {a b : SimplexCategory} (f : E a ⟶ F.algebras.obj b)
    (hf : ∀ s, f.hom ((D.point a).delta.delta s) = (F.point b).delta.delta (f.hom s)) :
    Prism.Hom (P a) (F.point b).prism where
  toRingHom := f.hom.toRingHom
  isDeltaMap := ⟨hf⟩
  map_ideal_le := by
    rw [(D.point a).ideal_eq, (F.point b).ideal_eq, Ideal.map_map]
    exact le_of_eq (congrArg (fun g : B →+* F.algebras.obj b => Ideal.map g J)
      (show f.hom.toRingHom.comp (algebraMap B (E a)) = algebraMap B (F.algebras.obj b) from
        f.hom.comp_algebraMap))

/-- The prism map for every simplex operator, including degeneracies. -/
@[expose] def simplexMap {a b : SimplexCategory} (θ : a ⟶ b) : Prism.Hom (P a) (P b) :=
  termMap D D (D.algebras.map θ) (D.compatible θ).1

theorem termMap_val {a b : SimplexCategory} (f : E a ⟶ F.algebras.obj b)
    (hf : ∀ s, f.hom ((D.point a).delta.delta s) = (F.point b).delta.delta (f.hom s))
    (v : rankOneUnits (P a)) :
    (mapRankOneUnits (termMap D F f hf) v).val = Units.map f.hom.toMonoidHom v.val :=
  Units.ext (mapRankOneUnits_apply (termMap D F f hf) v)

end Maps

/-- Oriented ratio from i to j, as a rank-one principal unit. -/
def ratio (hD : D.IsAdamsDiagonal) (hT : IsUnit T.val)
    (a : SimplexCategory) (i j : Fin (a.len + 1)) : rankOneUnits (P a) := by
  refine ⟨vertex D T hT a j / vertex D T hT a i, (rankOneUnits_def _).mpr
    ⟨ratio_mem ?_, ratio_rank_one (lift_frobenius D hD a (j, T)) (lift_frobenius D hD a (i, T))⟩⟩
  rw [(D.point a).ideal_eq, ← Ideal.Quotient.eq, vertex_residue, vertex_residue]

theorem ratio_def (hD : D.IsAdamsDiagonal) (hT : IsUnit T.val)
    (a : SimplexCategory) (i j : Fin (a.len + 1)) :
    (ratio D T hD hT a i j).val = vertex D T hT a j / vertex D T hT a i := by rfl

theorem ratio_residue (hD : D.IsAdamsDiagonal) (hT : IsUnit T.val)
    (a : SimplexCategory) (i j : Fin (a.len + 1)) :
    Ideal.Quotient.mk (extJ a) (ratio D T hD hT a i j).val = 1 := by
  rw [← map_one (Ideal.Quotient.mk (extJ a)), Ideal.Quotient.eq, ← (D.point a).ideal_eq]
  exact ((rankOneUnits_def _).mp (ratio D T hD hT a i j).property).1

theorem ratio_inv (hD : D.IsAdamsDiagonal) (hT : IsUnit T.val)
    (a : SimplexCategory) (i j : Fin (a.len + 1)) :
    (ratio D T hD hT a i j)⁻¹ = ratio D T hD hT a j i :=
  Subtype.ext (inv_div (vertex D T hT a j) (vertex D T hT a i))

/-- Every other rank-one unit lifting the same label is obtained by a
principal rank-one multiplier. -/
theorem replacement (hD : D.IsAdamsDiagonal) (hT : IsUnit T.val)
    (a : SimplexCategory) (i : Fin (a.len + 1)) (y : (E a)ˣ)
    (hy : Ideal.Quotient.mk (extJ a) y = (D.point a).mark (pullbackCoordinate G R p T.val))
    (hφ : frobenius p.val (E a) y = (y : E a) ^ p.val) :
    ∃ v : rankOneUnits (P a), v.val * vertex D T hT a i = y := by
  have h : (y : E a) - vertex D T hT a i ∈ (P a).ideal := by
    rw [(D.point a).ideal_eq, ← Ideal.Quotient.eq, vertex_residue, hy]
  exact ⟨⟨y / vertex D T hT a i, (rankOneUnits_def _).mpr
    ⟨ratio_mem h, ratio_rank_one hφ (lift_frobenius D hD a (i, T))⟩⟩, div_mul_cancel _ _⟩

theorem ratio_delta (hD : D.IsAdamsDiagonal) (hT : IsUnit T.val)
    (a : SimplexCategory) (i j : Fin (a.len + 1)) :
    (D.point a).delta.delta (ratio D T hD hT a i j).val = 0 :=
  delta_zero D hD a _ ((rankOneUnits_def _).mp (ratio D T hD hT a i j).property).2

theorem ratio_self (hD : D.IsAdamsDiagonal) (hT : IsUnit T.val)
    (a : SimplexCategory) (i : Fin (a.len + 1)) : ratio D T hD hT a i i = 1 :=
  Subtype.ext (div_self' (vertex D T hT a i))

theorem ratio_mul (hD : D.IsAdamsDiagonal) (hT : IsUnit T.val)
    (a : SimplexCategory) (i j k : Fin (a.len + 1)) :
    ratio D T hD hT a j k * ratio D T hD hT a i j = ratio D T hD hT a i k :=
  Subtype.ext (div_mul_div_cancel _ _ _)

theorem ratio_map (hD : D.IsAdamsDiagonal) (hT : IsUnit T.val)
    {a b : SimplexCategory} (θ : a ⟶ b) (i j : Fin (a.len + 1)) :
    mapRankOneUnits (simplexMap D θ) (ratio D T hD hT a i j) =
      ratio D T hD hT b (θ.toOrderHom i) (θ.toOrderHom j) := by
  apply Subtype.ext
  rw [simplexMap, termMap_val, ratio_def, map_div, vertex_map, vertex_map, ratio_def]

section Restriction

variable {S : Type u} [CommRing S] [Algebra (A ⧸ G.I) S] {W : Chart G S}
  (F : MarkedDiagram N W p) (ρ : R →ₐ[A ⧸ G.I] S)
  {f : D.algebras ⟶ F.algebras}

theorem vertex_restrict (hρ : ∀ v ∈ V.generators, ρ v ∈ W.generators)
    {r : adamsPullback G R p →ₐ[B ⧸ J] adamsPullback G S p}
    (hf : Restricts ρ hρ r D F f) (hT : IsUnit T.val)
    (a : SimplexCategory) (i : Fin (a.len + 1)) :
    Units.map (f.app a).hom.toMonoidHom (vertex D T hT a i) =
      vertex F ⟨ρ T.val, hρ _ T.property⟩ (hT.map ρ) a i :=
  Units.ext ((hf a).2.2 (i, T))

/-- Restriction preserves the ratio on the specified label, including when
the target chart enlarges the set of generators. -/
theorem ratio_restrict (hρ : ∀ v ∈ V.generators, ρ v ∈ W.generators)
    {r : adamsPullback G R p →ₐ[B ⧸ J] adamsPullback G S p}
    (hf : Restricts ρ hρ r D F f) (hD : D.IsAdamsDiagonal)
    (hF : F.IsAdamsDiagonal) (hT : IsUnit T.val) (a : SimplexCategory)
    (i j : Fin (a.len + 1)) :
    mapRankOneUnits (termMap D F (f.app a) (hf a).1) (ratio D T hD hT a i j) =
      ratio F ⟨ρ T.val, hρ _ T.property⟩ hF (hT.map ρ) a i j := by
  apply Subtype.ext
  rw [termMap_val, ratio_def, map_div, vertex_restrict D T F ρ hρ hf,
    vertex_restrict D T F ρ hρ hf, ratio_def]

end Restriction

end Masullo.ADIV.PrimeComparison.TateDiagonalUnits
