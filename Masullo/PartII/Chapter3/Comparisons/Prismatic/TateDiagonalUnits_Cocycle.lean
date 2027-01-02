module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateDiagonalUnits
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TateTwistPowers_Conormal
public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateCup.Homology

/-!
# The signed logarithmic edge

Complete II.3.8.1.2, p. 207. Work with an explicit operation on principal
units of the marked terms. Its naturality is needed only along the relevant
maps. Pair with the inverse line before taking ordinary affine cohomology.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.TateDiagonalUnits

open CategoryTheory TauCeti TatePrismaticLog HodgeTateCup TateTwist
open Masullo.Foundations.PrismaticSite.ContinuousForms
open scoped Simplicial TensorProduct

universe u

section Pairing

variable {B : Type u} [CommRing B] (L : ModuleCat.{u} B) [Module.Invertible B L]
  (μ : linePower L (-1)) (S : Type u) [CommRing S] [Algebra B S]

/-- Pair the line factor with the inverse twist over the base. -/
def pair : S ⊗[B] L →ₗ[B] S :=
  (TensorProduct.rid B S).toLinearMap.comp (TensorProduct.map LinearMap.id
    ((negOneEval L).toLinearMap.comp (TensorProduct.mk B _ _ μ)))

theorem pair_apply (x : S) (l : L) :
    pair L μ S (x ⊗ₜ[B] l) = negOneEval L (μ ⊗ₜ[B] l) • x := by rfl

theorem pair_map {S U : Type u} [CommRing S] [CommRing U] [Algebra B S] [Algebra B U]
    (f : S →ₐ[B] U) (z : S ⊗[B] L) :
    f (pair L μ S z) = pair L μ U (TensorProduct.map f.toLinearMap LinearMap.id z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x l => rw [TensorProduct.map_tmul, pair_apply, pair_apply, map_smul]; rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

end Pairing

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R]
  {N : Normalization G} {V : Chart G R} {p : Nat.Primes} [Fact p.val.Prime]
  (D : MarkedDiagram N V p) (T : V.generators)

local notation "B" => CompletedBase G p
local notation "E" a:arg => D.algebras.obj a
local notation "K" => Functor.obj (affineCochains B) D.algebras
local notation "U" a:arg => rankOneUnits (Marking.prism (D.point a))

attribute [local instance] instTermDelta

variable (L : ModuleCat.{u} (CompletedBase G p)) [Module.Invertible (CompletedBase G p) L]
  (μ : linePower L (-1))

variable (ℓ : ∀ a : SimplexCategory, rankOneUnits (D.point a).prism →*
  Multiplicative (D.algebras.obj a ⊗[CompletedBase G p] L))

/-- Naturality on the simplex operators of this one diagonal. -/
@[expose] def Natural : Prop := ∀ {a b : SimplexCategory} (θ : a ⟶ b) (v : U a),
  TensorProduct.map (D.algebras.map θ).hom.toLinearMap LinearMap.id (ℓ a v).toAdd =
    (ℓ b (mapRankOneUnits (simplexMap D θ) v)).toAdd

/-- Value of the supplied operation on a principal unit after pairing. -/
def value (a : SimplexCategory) : U a →* Multiplicative (E a) :=
  (AddMonoidHom.toMultiplicative (pair L μ (E a)).toAddMonoidHom).comp (ℓ a)

theorem value_apply (a : SimplexCategory) (v : U a) :
    (value D L μ ℓ a v).toAdd = pair L μ (E a) (ℓ a v).toAdd := by rfl

theorem value_map (hn : Natural D L ℓ) {a b : SimplexCategory}
    (θ : a ⟶ b) (v : U a) :
    (D.algebras.map θ).hom (value D L μ ℓ a v).toAdd =
      (value D L μ ℓ b (mapRankOneUnits (simplexMap D θ) v)).toAdd := by
  rw [value_apply, value_apply, pair_map, hn θ v]

/-- The integral edge with the orientation y₁/y₀. -/
@[expose] def edge (hD : D.IsAdamsDiagonal) (hT : IsUnit T.val) : E ⦋1⦌ :=
  (value D L μ ℓ ⦋1⦌ (ratio D T hD hT ⦋1⦌ 0 1)).toAdd

theorem edge_map (hn : Natural D L ℓ) (hD : D.IsAdamsDiagonal) (hT : IsUnit T.val)
    {a : SimplexCategory} (θ : ⦋1⦌ ⟶ a) :
    (D.algebras.map θ).hom (edge D T L μ ℓ hD hT) =
      (value D L μ ℓ a (ratio D T hD hT a (θ.toOrderHom 0) (θ.toOrderHom 1))).toAdd := by
  rw [edge, value_map D L μ ℓ hn, ratio_map]

theorem edge_degenerate (hn : Natural D L ℓ) (hD : D.IsAdamsDiagonal)
    (hT : IsUnit T.val) :
    (D.algebras.map (SimplexCategory.σ (0 : Fin 1))).hom (edge D T L μ ℓ hD hT) = 0 := by
  rw [edge_map D T L μ ℓ hn]
  change (value D L μ ℓ ⦋0⦌ (ratio D T hD hT ⦋0⦌ 0 0)).toAdd = 0
  rw [ratio_self, map_one, toAdd_one]

/-- The alternating differential is z₁₂ − z₀₂ + z₀₁. -/
theorem edge_closed (hn : Natural D L ℓ) (hD : D.IsAdamsDiagonal)
    (hT : IsUnit T.val) :
    diagonalDifferential D.algebras 1 (edge D T L μ ℓ hD hT) = 0 := by
  rw [differential_one]
  simp only [edge_map D T L μ ℓ hn]
  let z := value D L μ ℓ ⦋2⦌
  let u := ratio D T hD hT ⦋2⦌
  change (z (u 1 2)).toAdd - (z (u 0 2)).toAdd + (z (u 0 1)).toAdd = 0
  have hu : u 1 2 * u 0 1 = u 0 2 := ratio_mul D T hD hT _ _ _ _
  rw [← hu, map_mul, toAdd_mul, sub_add_eq_sub_sub, sub_self, zero_sub,
    neg_add_cancel]

theorem differential_zero (x : E ⦋0⦌) :
    diagonalDifferential D.algebras 0 x =
      (D.algebras.map (SimplexCategory.δ 0)).hom x -
        (D.algebras.map (SimplexCategory.δ 1)).hom x := by
  rw [diagonalDifferential_apply, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul, sub_eq_add_neg]

/-- Ratio for the changed vertex lift v y. Coface zero selects vertex one. -/
def changed (hD : D.IsAdamsDiagonal) (hT : IsUnit T.val) (v : U ⦋0⦌) : U ⦋1⦌ :=
  ratio D T hD hT ⦋1⦌ 0 1 *
    (mapRankOneUnits (simplexMap D (SimplexCategory.δ 0)) v /
      mapRankOneUnits (simplexMap D (SimplexCategory.δ 1)) v)

theorem changed_def (hD : D.IsAdamsDiagonal) (hT : IsUnit T.val) (v : U ⦋0⦌) :
    (changed D T hD hT v).val =
      Units.map (D.algebras.map (SimplexCategory.δ 0)).hom.toMonoidHom
        (v.val * vertex D T hT ⦋0⦌ 0) /
      Units.map (D.algebras.map (SimplexCategory.δ 1)).hom.toMonoidHom
        (v.val * vertex D T hT ⦋0⦌ 0) := by
  rw [changed, Subgroup.coe_mul, Subgroup.coe_div, ratio_def, simplexMap, simplexMap,
    termMap_val, termMap_val, map_mul, map_mul, vertex_map, vertex_map, mul_div_mul_comm, mul_comm]
  rfl

/-- The change is exactly the coboundary of the value at v. -/
theorem edge_change (hn : Natural D L ℓ) (hD : D.IsAdamsDiagonal)
    (hT : IsUnit T.val) (v : U ⦋0⦌) :
    (value D L μ ℓ ⦋1⦌ (changed D T hD hT v)).toAdd =
      edge D T L μ ℓ hD hT +
        diagonalDifferential D.algebras 0 (value D L μ ℓ ⦋0⦌ v).toAdd := by
  rw [changed, map_mul, map_div, toAdd_mul, toAdd_div,
    differential_zero, value_map D L μ ℓ hn, value_map D L μ ℓ hn, edge]

/-- One integral cohomology class represents all changes of lift by rank-one
principal units. The operation is an explicit input only on this diagram. -/
theorem edge_class (hn : Natural D L ℓ) (hD : D.IsAdamsDiagonal)
    (hT : IsUnit T.val) :
    ∃ c : (K).homology 1,
      (K).homologyι 1 c = project D.algebras 1 (edge D T L μ ℓ hD hT) ∧
      ∀ v : U ⦋0⦌, (K).homologyι 1 c =
        project D.algebras 1 (value D L μ ℓ ⦋1⦌ (changed D T hD hT v)).toAdd := by
  obtain ⟨c, hc⟩ := (homology_iff D.algebras 1 _).mpr (edge_closed D T L μ ℓ hn hD hT)
  refine ⟨c, hc, fun v => ?_⟩
  rw [edge_change D T L μ ℓ hn, map_add, (boundary_iff D.algebras 0 _).mpr ⟨_, rfl⟩, add_zero]
  exact hc

section Restriction

variable {S : Type u} [CommRing S] [Algebra (A ⧸ G.I) S] {W : Chart G S}
  (F : MarkedDiagram N W p) (ρ : R →ₐ[A ⧸ G.I] S)

/-- A natural operation carries the integral logarithmic edge to the edge
on the restricted label. Only naturality in degree one is used. -/
theorem edge_restrict (hρ : ∀ v ∈ V.generators, ρ v ∈ W.generators)
    {r : adamsPullback G R p →ₐ[B ⧸ Ideal.map (algebraMap A B) (G.J p)] adamsPullback G S p}
    {f : D.algebras ⟶ F.algebras} (hf : Restricts ρ hρ r D F f)
    (m : ∀ a : SimplexCategory, rankOneUnits (F.point a).prism →*
      Multiplicative (F.algebras.obj a ⊗[B] L))
    (hm : ∀ v : U ⦋1⦌,
      TensorProduct.map (f.app ⦋1⦌).hom.toLinearMap LinearMap.id (ℓ ⦋1⦌ v).toAdd =
        (m ⦋1⦌ (mapRankOneUnits (termMap D F (f.app ⦋1⦌) (hf ⦋1⦌).1) v)).toAdd)
    (hD : D.IsAdamsDiagonal) (hF : F.IsAdamsDiagonal) (hT : IsUnit T.val) :
    (f.app ⦋1⦌).hom (edge D T L μ ℓ hD hT) =
      edge F ⟨ρ T.val, hρ _ T.property⟩ L μ m hF (hT.map ρ) := by
  rw [edge, edge, value_apply, value_apply, pair_map, hm, ratio_restrict D T F ρ hρ hf hD hF]

end Restriction

end Masullo.ADIV.PrimeComparison.TateDiagonalUnits
