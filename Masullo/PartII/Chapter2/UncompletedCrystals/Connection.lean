module

public import Masullo.PartII.Chapter2.UncompletedCrystals.TransportMonoidal
public import Masullo.PartII.Chapter2.UncompletedCrystals.IdealTensor

/-! # Connections on the successive quotients

Complete, Part II, Definition II.2.2.2.1, p. 161. For `c = (U, V, r)` and `H = ker (s : B^1 → B^0)`,
a connection on a system `N_c` is a compatible family of maps `∇ : N → H ⊗_{B^0,p₀} N` with
`∇(bv) = db ⊗ v + p₁(b) ∇v` and the integrability condition (II.2.2.2.3) in `p₀^*N` over `B^2`.
The whole ideal `H` is kept. Adding the term of order zero gives the equivalence of these systems
with the systems with transport (p. 162). -/

public section
noncomputable section

namespace Masullo.PartII.Chapter2

open CategoryTheory MonoidalCategory Opposite ModuleCat Masullo.ADIV
open scoped TensorProduct

universe u v w

variable {K : Type v} [Category.{w} K] (O : ((K × SimplexCategory)ᵒᵖ)ᵒᵖ ⥤ CommRingCat.{u})

/-- Paper: Complete §II.2.2.2, p. 161. The ideal `H = ker (s : B^1 → B^0)` of the diagonal. -/
@[reducible, expose] def diagIdeal (c : K) : Ideal (degRing O c 1) := RingHom.ker (degenMap O c)

/-- Paper: Complete Equation (II.2.2.2.1), p. 161. The difference `db = p₁(b) - p₀(b)` in `H`. -/
@[expose] def diff (c : K) (b : degRing O c 0) : diagIdeal O c :=
  ⟨posMap O c 1 1 b - posMap O c 1 0 b, by
    rw [diagIdeal, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact (RingHom.congr_fun (degenMap_posMap O c 1) b).trans
      (RingHom.congr_fun (degenMap_posMap O c 0) b).symm⟩

/-- Characterizing lemma for `diff`. -/
theorem diff_coe (c : K) (b : degRing O c 0) :
    (diff O c b : degRing O c 1) = posMap O c 1 1 b - posMap O c 1 0 b := by rfl

/-- Paper: Complete §II.2.2.2, p. 161. "The two `B^0`-module structures on `H` enter differently
into the Leibniz rule": `d(bb') = p₁(b) db' + p₀(b') db`. -/
theorem diff_mul (c : K) (b b' : degRing O c 0) :
    diff O c (b * b') = posMap O c 1 1 b • diff O c b' + posMap O c 1 0 b' • diff O c b := by
  refine Subtype.ext ?_
  change posMap O c 1 1 (b * b') - posMap O c 1 0 (b * b') =
    posMap O c 1 1 b * (posMap O c 1 1 b' - posMap O c 1 0 b') +
      posMap O c 1 0 b' * (posMap O c 1 1 b - posMap O c 1 0 b)
  rw [map_mul, map_mul]
  ring

variable {c c' : K}

/-- The maps of the diagram preserve the ideals `H`. -/
theorem diagIdeal_le (g : c ⟶ c') :
    diagIdeal O c ≤ (diagIdeal O c').comap (degMap O g (𝟙 (SimplexCategory.mk 1))) := by
  intro x hx
  rw [Ideal.mem_comap, diagIdeal, RingHom.mem_ker]
  have e : (degenMap O c').comp (degMap O g (𝟙 (SimplexCategory.mk 1))) =
      (degMap O g (𝟙 (SimplexCategory.mk 0))).comp (degenMap O c) := by
    rw [degenMap, degenMap, degMap_comp, degMap_comp, Category.id_comp, Category.comp_id,
      Category.id_comp, Category.comp_id]
  refine (RingHom.congr_fun e x).trans ?_
  rw [RingHom.comp_apply, RingHom.mem_ker.1 hx, map_zero]

variable (c) in
/-- Paper: Complete Definition II.2.2.2.1, p. 161. The target `H ⊗_{B^0,p₀} N` of a connection. -/
@[reducible, expose] def DiagTensor (N : ModuleCat.{u} (degRing O c 0)) : Type u :=
  IdealPull (posMap O c 1 0) (diagIdeal O c) N

/-- Paper: Complete Definition II.2.2.2.1, p. 161. The map
`H_c ⊗ N_c → H_{c'} ⊗ N_{c'}` induced by a change of `(U, V, r)`. -/
@[expose] def diagTensorMap (M : DegreeZeroSystem O) (g : c ⟶ c') :
    DiagTensor O c (M.value c) →+ DiagTensor O c' (M.value c') :=
  idealSquare (degMap O g (𝟙 (SimplexCategory.mk 1)))
    (degMap_posMap O g (𝟙 (SimplexCategory.mk 1)) 0) (diagIdeal_le O g) (M.trans g)

/-- Characterizing lemma for `diagTensorMap`. -/
theorem diagTensorMap_tmul (M : DegreeZeroSystem O) (g : c ⟶ c') (u : diagIdeal O c)
    (v : M.value c) : diagTensorMap O M g (idealTmul (posMap O c 1 0) _ u v) =
      idealTmul (posMap O c' 1 0) _ (⟨degMap O g (𝟙 (SimplexCategory.mk 1)) u,
        diagIdeal_le O g u.property⟩ : diagIdeal O c') (M.trans g v) := by rfl

variable (c) in
/-- Paper: Complete Equation (II.2.2.2.3), p. 161. The expression
`∑ (p₀₁(u) + p₁₂(u) - p₀₂(u)) ⊗ v + ∑ p₁₂(u) p₀₁^*(∇v)` in `p₀^*N` over `B^2`, for
`∑ u_l ⊗ v_l` in `H ⊗ N`. Here `p₀₁`, `p₀₂`, `p₁₂` are `edgeMap O c 2`, `edgeMap O c 1`,
`edgeMap O c 0`. -/
@[expose] def flatness {N : ModuleCat.{u} (degRing O c 0)} (nabla : N →+ DiagTensor O c N) {n : ℕ}
    (u : Fin n → diagIdeal O c) (v : Fin n → N) : Pull (posMap O c 2 0) N :=
  ∑ l, (edgeMap O c 2 (u l) + edgeMap O c 0 (u l) - edgeMap O c 1 (u l)) •
      pullGen (posMap O c 2 0) N (v l) +
    ∑ l, edgeMap O c 0 (u l) • pullBase (edgeMap O c 2) (edgeMap_posMap O c 2 0 (l := 0) rfl) N
      (idealIncl (posMap O c 1 0) _ N (nabla (v l)))

/-- Paper: Complete Definition II.2.2.2.1, p. 161. A system of modules `N_c` with a compatible
family of maps `∇ : N_c → H_c ⊗_{B^0,p₀} N_c` satisfying the Leibniz rule (II.2.2.2.2) and the
integrability condition (II.2.2.2.3), for every way of writing `∇v` as a sum of simple tensors. The
finiteness and base change conditions on `N_c` are imposed in `IsConnectionSystem`.

The maps `∇` are additive; their `A`-linearity follows from the Leibniz rule, see
`DiagonalConnection.nabla_smul_of_diff_eq_zero`. -/
structure DiagonalConnection where
  /-- The system `N_c`. -/
  system : DegreeZeroSystem O
  /-- The map `∇ : N_c → H_c ⊗_{B^0,p₀} N_c`. -/
  nabla (c : K) : system.value c →+ DiagTensor O c (system.value c)
  /-- `∇(bv) = db ⊗ v + p₁(b) ∇v`. -/
  leibniz (c : K) (b : degRing O c 0) (v : system.value c) : nabla c (b • v) =
    idealTmul (posMap O c 1 0) _ (diff O c b) v + posMap O c 1 1 b • nabla c v
  /-- `∇` is compatible with the changes of `(U, V, r)`. -/
  natural {c c' : K} (g : c ⟶ c') (v : system.value c) :
    diagTensorMap O system g (nabla c v) = nabla c' (system.trans g v)
  /-- If `∇v = ∑ u_l ⊗ v_l`, then the expression (II.2.2.2.3) vanishes. -/
  integrable (c : K) (v : system.value c) (n : ℕ) (u : Fin n → diagIdeal O c)
    (w : Fin n → system.value c)
    (h : nabla c v = ∑ l, idealTmul (posMap O c 1 0) _ (u l) (w l)) :
    flatness O c (nabla c) u w = 0

variable {O}

namespace DiagonalConnection

open DegreeZeroSystem

/-- Paper: Complete Definition II.2.2.2.1, p. 161. `∇` is linear over the constants, i.e. over the
`a` with `da = 0`, such as the elements of `A`. -/
theorem nabla_smul_of_diff_eq_zero (X : DiagonalConnection O) (c : K) (a : degRing O c 0)
    (ha : diff O c a = 0) (v : X.system.value c) :
    X.nabla c (a • v) = posMap O c 1 0 a • X.nabla c v := by
  have h : posMap O c 1 1 a = posMap O c 1 0 a := sub_eq_zero.1 (congrArg Subtype.val ha)
  rw [X.leibniz, ha, h]
  refine (congrArg (· + _) ?_).trans (zero_add _)
  exact (congrArg (fun z => idealTmul (posMap O c 1 0) _ z v)
    (zero_smul (degRing O c 1) (0 : diagIdeal O c)).symm).trans
      ((smul_idealTmul (posMap O c 1 0) _ 0 0 v).symm.trans (zero_smul _ _))

/-- Paper: Complete Definition II.2.2.2.1, p. 161. "The morphisms are the compatible `B^0`-linear
homomorphisms commuting with the operators." -/
@[ext] structure Hom (X Y : DiagonalConnection O) where
  hom : X.system ⟶ Y.system
  comm (c : K) (v : X.system.value c) :
    idealMap (posMap O c 1 0) _ (component hom c) (X.nabla c v) = Y.nabla c (component hom c v)

end DiagonalConnection

end Masullo.PartII.Chapter2
