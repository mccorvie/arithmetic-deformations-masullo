module

public import Masullo.PartIV.Chapter2.IntegralShimuraPoints
import Masullo.PartIV.Chapter2.OrdinarySupersingular_Imports
import Masullo.Meta.StandardResult

/-! Complete IV.2.9.3, pp. 439–440. Two points of the same Hodge type. -/

public section
noncomputable section
namespace Masullo.PartIV.Shtukas

open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII Opposite
open scoped Matrix TensorProduct
open Matrix (GeneralLinearGroup)
open Matrix.GeneralLinearGroup (map)

variable {p n d : ℕ} [Fact p.Prime]
local notation "𝕜[" r "]" => AlgebraicClosure (ZMod r)
local notation "W₀[" r "]" => WittVector r 𝕜[r]
local notation "Q₀[" r "]" => FractionRing W₀[r]
local notation "ℤ₀" => 𝓞 ℚ
local notation "S₀" => GlobalDisc ℚ ℚ ℤ₀
variable {M : MultiplicativeBase} {ℓ : FirstDivision M p}
local notation "disc[" l "]" => DivisionDisc (MultiplicativeBase.G M) (FirstDivision.v l)
  (FirstDivision.v l) ℤ₀ 1
local notation "t[" l "]" => divisionFactorDisc (MultiplicativeBase.G M) (FirstDivision.v l)
  (FirstDivision.v l) ℤ₀ 1
local notation "q[" l "]" => toDivisionDisc (MultiplicativeBase.G M) (FirstDivision.v l)
  (FirstDivision.v l) ℤ₀ 1 (1 + CyclotomicPoints.h (FirstDivision.cyclo l))
local notation "punct[" l "]" => PuncturedDivisionDisc (MultiplicativeBase.G M)
  (FirstDivision.v l) (FirstDivision.v l) ℤ₀ 1
local notation "x₁[" l "]" => PunctureIndex.mk (FirstDivision.v l) (FirstDivision.v l)
  (FirstDivision.hw l) 0

/-- Paper: Complete (IV.2.9.3.1), p. 439. A comparison at the first
divisor only. The minus sign is in the upper right entry. -/
def firstPlaneMatrix (ℓ : FirstDivision M p) (a : disc[ℓ]) :
    Matrix (Fin 2) (Fin 2) disc[ℓ] := !![1, -a; 0, t[ℓ]]

/-- Paper: Complete (IV.2.9.3.1), p. 439. The two rows of C(a). -/
theorem firstPlaneMatrix_def (ℓ : FirstDivision M p) (a : disc[ℓ]) :
    firstPlaneMatrix ℓ a = !![1, -a; 0, t[ℓ]] := by rfl

/-- Paper: Complete (IV.2.9.3.2), p. 439. Before reduction the
determinant is a uniformizer. After reduction the kernel is the line
through (ā,1), including when a vanishes. -/
theorem firstPlane_kernel (ℓ : FirstDivision M p) (a : disc[ℓ]) :
    (firstPlaneMatrix ℓ a).det = t[ℓ] ∧ Irreducible t[ℓ] ∧
      LinearMap.ker (Matrix.toLin' ((firstPlaneMatrix ℓ a).map ℓ.k.red)) =
        shimuraLine (ℓ.k.red a) := by
  refine ⟨?_, divisionFactorDisc_irreducible M.G ℓ.hw 1, ?_⟩
  · rw [firstPlaneMatrix_def, Matrix.det_fin_two]
    change (1 : disc[ℓ]) * t[ℓ] - (-a) * 0 = t[ℓ]
    rw [one_mul, mul_zero, sub_zero]
  have ht : ℓ.k.red t[ℓ] = 0 := by
    have hm : t[ℓ] ∈ RingHom.ker ℓ.k.red := by
      rw [ℓ.k.kernel]
      exact Ideal.subset_span (Set.mem_singleton _)
    exact hm
  ext x
  rw [LinearMap.mem_ker, Matrix.toLin'_apply', Matrix.mulVecLin_apply, shimuraLine_def,
    Submodule.mem_span_singleton]
  have hzero (y : Fin 2 → ℓ.k.E) :
      (((firstPlaneMatrix ℓ a).map ℓ.k.red).mulVec y) 0 = y 0 - ℓ.k.red a * y 1 := by
    rw [firstPlaneMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change ℓ.k.red 1 * y 0 + ℓ.k.red (-a) * y 1 = _
    rw [map_one, map_neg, one_mul, neg_mul, sub_eq_add_neg]
  have hone (y : Fin 2 → ℓ.k.E) :
      (((firstPlaneMatrix ℓ a).map ℓ.k.red).mulVec y) 1 = 0 := by
    rw [firstPlaneMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change ℓ.k.red 0 * y 0 + ℓ.k.red t[ℓ] * y 1 = 0
    rw [map_zero, ht, zero_mul, zero_mul, add_zero]
  constructor
  · intro h
    have h0 : x 0 = ℓ.k.red a * x 1 := by
      have hv := congrFun h 0
      rw [hzero, Pi.zero_apply] at hv
      exact sub_eq_zero.mp hv
    refine ⟨x 1, funext fun i => ?_⟩
    fin_cases i
    · exact (mul_comm _ _).trans h0.symm
    · exact mul_one _
  · rintro ⟨c, rfl⟩
    have h : (c • ![ℓ.k.red a, 1]) (0 : Fin 2) -
        ℓ.k.red a * (c • ![ℓ.k.red a, 1]) 1 = 0 := by
      change c * ℓ.k.red a - ℓ.k.red a * (c * 1) = 0
      rw [mul_one, mul_comm c, sub_self]
    funext i
    fin_cases i
    · exact (hzero _).trans h
    · exact hone _

/-- Paper: Complete (IV.2.9.3.1), p. 439. C(a) in the fixed basis. -/
@[expose] def PlaneEdge (ℓ : FirstDivision M p) (a : disc[ℓ])
    {X : Shtuka.{0,0,0,0} M.G ℤ₀ 2} (e : Module.Basis (Fin 2) S₀ X.carrier) : Prop :=
  EdgeMatrix (X := X) e x₁[ℓ] ((firstPlaneMatrix ℓ a).map (algebraMap disc[ℓ] punct[ℓ]))

section FreeComparisons

private theorem freeMatrixColumn {A : Type} [CommRing A]
    {I : Type} {Kx : I → Type} [∀ x, CommRing (Kx x)]
    (D : ModuliDiagram A I Kx) (A₀ : D.GLProd 2) (x : I) (j : Fin 2) :
    D.matrixCompEquiv 2 A₀ x
      (PullbackModule.tmul (D.sMap x) 1 (Pi.basisFun A (Fin 2) j)) =
    ∑ l, PullbackModule.tmul (D.iMap x) ((A₀ x).val l j) (Pi.basisFun A (Fin 2) l) := by
  let K := Kx x
  let s := D.sMap x
  simp only [ModuliDiagram.matrixCompEquiv, LinearEquiv.trans_apply, Pi.basisFun_apply]
  have hs (f : A →+* K) (l : Fin 2) (x : K) :
      PullbackModule.piEquiv f 2 (PullbackModule.tmul f x (Pi.single l 1)) =
        Pi.single l x := by
    rw [← PullbackModule.piEquiv_symm_single, LinearEquiv.apply_symm_apply]
  apply (PullbackModule.piEquiv (D.iMap x) 2).injective
  rw [LinearEquiv.apply_symm_apply, hs, map_sum]
  change (A₀ x).val.mulVec (Pi.single j 1) = _
  simp only [hs, Matrix.mulVec_single_one]
  ext l
  rw [Matrix.col_apply, Finset.sum_apply, Finset.sum_eq_single l]
  · rw [Pi.single_eq_same]
  · exact fun l' _ hne => Pi.single_eq_of_ne (Ne.symm hne) _
  · exact fun h => False.elim (h (Finset.mem_univ _))

private theorem freePlaneEdges (M : MultiplicativeBase)
    (A : (shtukaDiagram M.G ℤ₀).GLProd 2) :
    ∃ (X : Shtuka.{0,0,0,0} M.G ℤ₀ 2) (e : Module.Basis (Fin 2) S₀ X.carrier),
      ∀ x, EdgeMatrix (X := X) e x (A x).val := by
  let D := shtukaDiagram M.G ℤ₀
  let X := (moduliToShtukaFunctor M.G ℤ₀ 2).obj ((D.actionToModuli 2).obj ⟨A⟩)
  refine ⟨X, Pi.basisFun S₀ (Fin 2), ?_⟩
  rintro ⟨v, w, hw, k⟩ j
  let x : PunctureIndex ℚ ℚ := ⟨v, w, hw, k⟩
  change (D.matrixCompEquiv 2 A x)
      (PullbackModule.compEquiv _ _ _ (PullbackModule.tmul _ 1
        (PullbackModule.tmul _ 1 (Pi.basisFun S₀ (Fin 2) j)))) =
    ∑ l, PullbackModule.tmul (D.iMap x) ((A x).val l j) (Pi.basisFun S₀ (Fin 2) l)
  rw [PullbackModule.compEquiv_tmul, map_one, mul_one]
  change D.matrixCompEquiv 2 A x
      (PullbackModule.tmul (D.sMap x) 1 (Pi.basisFun S₀ (Fin 2) j)) = _
  exact freeMatrixColumn D A x j

private def firstPlaneUnit (ℓ : FirstDivision M p) (a : disc[ℓ]) : GL (Fin 2) punct[ℓ] :=
  GeneralLinearGroup.mk'' ((firstPlaneMatrix ℓ a).map (algebraMap disc[ℓ] punct[ℓ])) (by
    let i := algebraMap disc[ℓ] punct[ℓ]
    change IsUnit (i.mapMatrix (firstPlaneMatrix ℓ a)).det
    rw [← i.map_det, (firstPlane_kernel ℓ a).1]
    exact IsLocalization.Away.algebraMap_isUnit (S := punct[ℓ]) t[ℓ])

private theorem firstPlaneUnit_val (ℓ : FirstDivision M p) (a : disc[ℓ]) :
    (firstPlaneUnit ℓ a).val = (firstPlaneMatrix ℓ a).map (algebraMap disc[ℓ] punct[ℓ]) := rfl

end FreeComparisons

/-- Paper: Complete (IV.2.9.3.1), p. 439. Identity at the higher
divisors of p as well as every other prime. -/
theorem firstPlane_exists (ℓ : FirstDivision M p) (a : disc[ℓ]) :
    ∃ (X : Shtuka.{0,0,0,0} M.G ℤ₀ 2) (e : Module.Basis (Fin 2) S₀ X.carrier),
      PlaneEdge ℓ a (X := X) e ∧ ∀ x, x ≠ x₁[ℓ] → EdgeMatrix (X := X) e x 1 := by
  classical
  let A : (shtukaDiagram M.G ℤ₀).GLProd 2 :=
    fun x => if h : x = x₁[ℓ] then h.symm ▸ firstPlaneUnit ℓ a else 1
  obtain ⟨X, e, he⟩ := freePlaneEdges M A
  refine ⟨X, e, ?_, ?_⟩
  · rw [PlaneEdge]
    simpa only [A, dite_eq_left rfl, firstPlaneUnit_val] using he x₁[ℓ]
  · intro x hx
    simpa only [A, dite_eq_right hx, Units.val_one] using he x

local notation "z₁[" l "]" => IsUnit.unit (IsLocalization.Away.algebraMap_isUnit (S := punct[l]) t[l])

section PlaneFiltration

private theorem planeCoordinates {A B N : Type} [CommRing A] [CommRing B]
    [AddCommGroup N] [Module A N] (f : A →+* B) (e : Module.Basis (Fin 2) A N) :
    ∃ u : PullbackModule f N ≃ₗ[B] (Fin 2 → B),
      ∀ i, u (PullbackModule.tmul f 1 (e i)) = Pi.single i 1 := by
  refine ⟨(PullbackModule.mapEquiv f e.equivFun).trans (PullbackModule.piEquiv f 2), fun i => ?_⟩
  rw [LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul, PullbackModule.piEquiv_tmul]
  funext j
  simp only [Module.Basis.equivFun_self, Pi.single_apply, eq_comm (a := j),
    apply_ite f, map_one, map_zero, one_mul]

private theorem planeOrigin (ℓ : FirstDivision M p) (X : Shtuka.{0,0,0,0} M.G ℤ₀ 2)
    (e : Module.Basis (Fin 2) S₀ X.carrier) :
    let T := PullbackModule ℓ.k.specialize X.carrier
    let f := ℓ.k.step.toRingHom.comp ℓ.k.incl
    ∃ (u : T ≃ₗ[ℤ_[p]] (Fin 2 → ℤ_[p]))
      (v : PullbackModule f T ≃ₗ[ℓ.k.E] (Fin 2 → ℓ.k.E)),
      (∀ i, u (PullbackModule.tmul _ 1 (e i)) = Pi.single i 1) ∧
      (∀ t, v (PullbackModule.tmul _ 1 t) =
        algebraMap ℚ_[p] ℓ.k.E ∘ algebraMap ℤ_[p] ℚ_[p] ∘ u t) ∧
      ∀ i, v (PullbackModule.tmul _ 1 (PullbackModule.tmul _ 1 (e i))) = Pi.single i 1 := by
  dsimp only
  let T := PullbackModule ℓ.k.specialize X.carrier
  let f := ℓ.k.step.toRingHom.comp ℓ.k.incl
  have : IsScalarTower ℤ_[p] ℓ.k.O T :=
    ⟨fun a b x => by rw [Algebra.smul_def, mul_smul]; rfl⟩
  obtain ⟨c, hc⟩ := planeCoordinates ℓ.k.specialize e
  let r := AlgEquiv.ofBijective (Algebra.ofId ℤ_[p] ℓ.k.O) ℓ.origin
  let u := (c.restrictScalars ℤ_[p]).trans
    (LinearEquiv.piCongrRight fun _ : Fin 2 => r.symm.toLinearEquiv)
  let v := (PullbackModule.mapEquiv f c).trans (PullbackModule.piEquiv f 2)
  refine ⟨u, v, fun i => ?_, fun t => ?_, fun i => ?_⟩
  · funext j
    change r.symm (c _ j) = _
    rw [hc]
    simp only [Pi.single_apply, apply_ite r.symm, map_one, map_zero]
  · rw [LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul, PullbackModule.piEquiv_tmul]
    funext j
    have hr : algebraMap ℤ_[p] ℓ.k.O (u t j) = c t j := r.apply_symm_apply _
    rw [one_mul, RingHom.comp_apply, ← hr, ℓ.k.zp_eq, AlgHom.toRingHom_eq_coe]
    exact ℓ.k.step.commutes _
  · rw [LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul, hc,
      ← PullbackModule.piEquiv_symm_single, LinearEquiv.apply_symm_apply]

-- Lift the two residue coordinates by Nakayama, already in the order
-- (a e₀ + e₁, e₀) that diagonalizes the comparison.
private theorem planeSourceBasis {A E L W : Type} [CommRing A] [IsLocalRing A] [Field E]
    [AddCommGroup L] [Module A L] [AddCommGroup W] [Module E W]
    (old : Module.Basis (Fin 2) A L) {π : A →+* E} [RingHomSurjective π]
    (ρ : L →ₛₗ[π] W) (v : W ≃ₗ[E] (Fin 2 → E)) (t a : A) (ht : ¬ IsUnit t)
    (hk : ∀ x, ρ x = 0 → ∃ y, t • y = x)
    (y : Fin 2 → L) (hy : ∀ i, v (ρ (y i)) = Pi.single i 1) :
    ∃ b : Module.Basis (Fin 2) A L, b 0 = a • y 0 + y 1 ∧ b 1 = y 0 := by
  let z : Fin 2 → L := ![a • y 0 + y 1, y 0]
  let N := Submodule.span A (Set.range z)
  have h0 : y 0 ∈ N := Submodule.subset_span (Set.mem_range_self (f := z) 1)
  have h1 : y 1 ∈ N := by
    have h : a • y 0 + y 1 ∈ N := Submodule.subset_span (Set.mem_range_self (f := z) 0)
    exact (N.add_mem_iff_right (N.smul_mem a h0)).mp h
  have : Module.Finite A L := Module.Finite.of_basis old
  have hs : ⊤ ≤ N := by
    apply Submodule.le_of_le_smul_of_le_jacobson (I := IsLocalRing.maximalIdeal A)
      (Module.finite_def.mp this) (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge
    intro x _
    obtain ⟨c, hc⟩ := π.surjective (v (ρ x) 0)
    obtain ⟨d, hd⟩ := π.surjective (v (ρ x) 1)
    let u := c • y 0 + d • y 1
    have hu : ρ (x - u) = 0 := by
      rw [map_sub, sub_eq_zero]
      apply v.injective
      rw [show u = c • y 0 + d • y 1 from rfl, map_add, map_smulₛₗ, map_smulₛₗ,
        map_add, map_smul, map_smul, hy, hy, hc, hd]
      funext i
      fin_cases i <;> simp
    obtain ⟨w, hw⟩ := hk _ hu
    exact Submodule.mem_sup.mpr ⟨u, N.add_mem (N.smul_mem c h0) (N.smul_mem d h1),
      t • w, Submodule.smul_mem_smul ((IsLocalRing.mem_maximalIdeal t).mpr ht)
        Submodule.mem_top, by rw [hw, add_sub_cancel]⟩
  refine ⟨basisOfTopLeSpanOfCardEqFinrank z hs (Module.finrank_eq_card_basis old).symm, ?_⟩
  rw [coe_basisOfTopLeSpanOfCardEqFinrank]
  exact ⟨rfl, rfl⟩

local notation "ι₁[" l "]" => globalToPuncturedDisc (MultiplicativeBase.G M)
  (FirstDivision.v l) (FirstDivision.v l) ℤ₀ 1

private theorem planeDiagonal (a : disc[ℓ]) (X : Shtuka.{0,0,0,0} M.G ℤ₀ 2)
    (e : Module.Basis (Fin 2) S₀ X.carrier) (he : PlaneEdge ℓ a (X := X) e)
    (y : Fin 2 → frobAmbientLattice X ℓ.hw 0)
    (hy : ∀ i, (y i).val = PullbackModule.tmul _ 1 (PullbackModule.tmul _ 1 (e i))) :
    let F := X.edge ℓ.v ℓ.v ℓ.hw 0
    ∃ d : Module.Basis (Fin 2) disc[ℓ] (ambientLattice X ℓ.v ℓ.v 1),
      F (a • y 0 + y 1).val = (z₁[ℓ]).val • (d 0).val ∧ F (y 0).val = (d 1).val := by
  dsimp only
  obtain ⟨c, hc⟩ := planeCoordinates (globalToDivisionDisc M.G ℓ.v ℓ.v ℤ₀ 1) e
  obtain ⟨d, hd⟩ := ambientLattice_equiv X ℓ.hw 1
  let D := (Module.Basis.ofEquivFun c).map d
  have hD (i : Fin 2) : (D i).val = PullbackModule.tmul ι₁[ℓ] 1 (e i) := by
    simp only [D, Module.Basis.map_apply, Module.Basis.coe_ofEquivFun]
    rw [← hc i,
      LinearEquiv.symm_apply_apply, hd, map_one, one_smul]
  let F := X.edge ℓ.v ℓ.v ℓ.hw 0
  let i := algebraMap disc[ℓ] punct[ℓ]
  have hcol (j : Fin 2) : F (y j).val =
      i (firstPlaneMatrix ℓ a 0 j) • (D 0).val + i (firstPlaneMatrix ℓ a 1 j) • (D 1).val := by
    rw [hy, hD, hD, PullbackModule.smul_tmul, PullbackModule.smul_tmul, mul_one, mul_one]
    exact (he j).trans (Fin.sum_univ_two _)
  have h0 : F (y 0).val = (D 0).val := by
    rw [hcol, firstPlaneMatrix_def]
    change i 1 • _ + i 0 • _ = _
    rw [map_one i, map_zero i, one_smul, zero_smul, add_zero]
  have h1 : F (y 1).val = -(i a • (D 0).val) + (z₁[ℓ]).val • (D 1).val := by
    rw [hcol, firstPlaneMatrix_def, IsUnit.unit_spec]
    change i (-a) • _ + i t[ℓ] • _ = _
    rw [map_neg, neg_smul]
  refine ⟨D.reindex Fin.revPerm, ?_, ?_⟩
  · rw [Module.Basis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply,
      show (0 : Fin 2).rev = 1 by decide, Submodule.coe_add, Submodule.coe_smul,
      ← algebraMap_smul punct[ℓ] a, map_add, map_smul, h0, h1, add_neg_cancel_left]
  · rw [Module.Basis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply,
      show (1 : Fin 2).rev = 0 by decide]
    exact h0

private theorem planeFiltrationLine {E W : Type} [Field E] [AddCommGroup W] [Module E W]
    (v : W ≃ₗ[E] (Fin 2 → E)) (a : E) (x : W) (hx : x ≠ 0)
    (hm : (![a, 1] : Fin 2 → E) ∈ (Submodule.span E {x}).map v.toLinearMap) :
    (Submodule.span E {x}).map v.toLinearMap = shimuraLine a := by
  rw [shimuraLine_def]
  apply Eq.symm
  refine Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hm) ?_
  rw [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_toLinearMap,
    finrank_span_singleton (fun h => one_ne_zero (congrFun h 1)),
    finrank_span_singleton ((map_ne_zero_iff v v.injective).mpr hx)]

end PlaneFiltration

/-- Paper: Complete (IV.2.9.3.2), p. 439. Compute the filtration of
the actual first comparison with the induced basis at the origin. -/
theorem firstPlane_filtration (a : disc[ℓ]) (X : Shtuka.{0,0,0,0} M.G ℤ₀ 2)
    (e : Module.Basis (Fin 2) S₀ X.carrier) (he : PlaneEdge ℓ a (X := X) e)
    (b : HodgeReduction ℓ.k X) :
    let T := PullbackModule ℓ.k.specialize X.carrier
    let f := ℓ.k.step.toRingHom.comp ℓ.k.incl
    hodgeType X ℓ.hw 0 = ![1, 0] ∧
    ∃ (u : T ≃ₗ[ℤ_[p]] (Fin 2 → ℤ_[p]))
      (v : PullbackModule f T ≃ₗ[ℓ.k.E] (Fin 2 → ℓ.k.E)),
      (∀ i, u (PullbackModule.tmul _ 1 (e i)) = Pi.single i 1) ∧
      (∀ t, v (PullbackModule.tmul _ 1 t) =
        algebraMap ℚ_[p] ℓ.k.E ∘ algebraMap ℤ_[p] ℚ_[p] ∘ u t) ∧
      (b.fil 1).map v.toLinearMap = shimuraLine (ℓ.k.red a) := by
  dsimp only
  have : IsDomain disc[ℓ] := divisionDisc_isDomain M.G ℓ.hw 1
  have : IsDiscreteValuationRing disc[ℓ] := divisionDisc_isDiscreteValuationRing M.G ℓ.hw 1
  obtain ⟨u, v, hu, hv, hstd⟩ := planeOrigin ℓ X e
  choose y hy hρ using fun i => b.generators (e i)
  have hred (i) : v (b.ρ (y i)) = Pi.single i 1 := (congrArg v (hρ i)).trans (hstd i)
  obtain ⟨_, old, _⟩ := hodgeType_spec X ℓ.hw 0
  obtain ⟨c, hc₀, hc₁⟩ := planeSourceBasis old b.ρ v t[ℓ] a
    (firstPlane_kernel ℓ a).2.1.not_isUnit (fun x hx => by
      obtain ⟨w, hw, heq⟩ := (b.kernel x).mp hx
      rw [IsUnit.unit_spec, algebraMap_smul] at heq
      exact ⟨⟨w, hw⟩, Subtype.ext heq⟩) y hred
  obtain ⟨d, hd₀, hd₁⟩ := planeDiagonal a X e he y hy
  have htype : hodgeType X ℓ.hw 0 = ![1, 0] := by
    refine (existsUnique_hodgeType X ℓ.hw 0).unique (hodgeType_spec X ℓ.hw 0)
      ⟨?_, c, d, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | decide | contradiction
    · refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · rw [Matrix.cons_val_zero, hc₀, zpow_one]
        exact hd₀
      · rw [Matrix.cons_val_one, Matrix.cons_val_zero, hc₁, zpow_zero, one_smul]
        exact hd₁
  refine ⟨htype, u, v, hu, hv, ?_⟩
  let w := a • y 0 + y 1
  have hw : b.ρ w ∈ b.fil 1 := by
    rw [HodgeReduction.fil, mem_latticeFiltration]
    refine ⟨w, ⟨(z₁[ℓ])⁻¹.val • w.val, ?_, ?_⟩, rfl⟩
    · change X.edge ℓ.v ℓ.v ℓ.hw 0 ((z₁[ℓ])⁻¹.val • (a • y 0 + y 1).val) ∈
        ambientLattice X ℓ.v ℓ.v 1
      rw [map_smul, hd₀, smul_smul, Units.inv_mul, one_smul]
      exact (d 0).property
    · rw [zpow_one, smul_smul, Units.mul_inv, one_smul]
  obtain ⟨B, hB⟩ := hodge_jumps b
  have hs : {i : Fin 2 | (1 : ℤ) ≤ (![1, 0] : Fin 2 → ℤ) i} = {0} := by
    ext i
    fin_cases i <;> simp
  have hfil := hB 1
  rw [htype, hs, Set.image_singleton] at hfil
  rw [hfil] at hw ⊢
  refine planeFiltrationLine v _ _ (B.ne_zero 0) ⟨_, hw, ?_⟩
  rw [LinearEquiv.coe_toLinearMap, show w = a • y 0 + y 1 from rfl, map_add, map_smulₛₗ,
    map_add, map_smul, hred, hred]
  funext i
  fin_cases i <;> simp

/-- Paper: Complete IV.2.9.3, p. 440. Homomorphisms of the torsion
functors commute with extension to every test algebra. -/
structure BTHom {A : Type} [CommRing A] {m : ℕ} (X : BTGroup p A n) (Y : BTGroup p A m) where
  app {B : Type} [CommRing B] (f : A →+* B) : X.pts f →+ Y.pts f
  natural {B C : Type} [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) (x) :
    app (g.comp f) (X.push f g x) = Y.push f g (app f x)

/-- Paper: Complete IV.2.9.3, p. 440. Scholze–Weinstein [SW, Theorem B],
[SW2, Theorem 12.1.5, Proposition 12.4.6 and Remark 12.4.7].
Coordinates give the objects, the compatible maps on all Tate levels
give full faithfulness, and every group occurs up to isomorphism. -/
structure SWClassification (U : ShimuraUntilt ℓ) where
  κ : Type
  [field : Field κ]
  [closed : IsAlgClosed κ]
  s : U.Z.O →+* κ
  onto : Function.Surjective s
  reduction (x) : s x = 0 ↔ ¬ IsUnit x
  group {n : ℕ} : Submodule U.C (Fin n → U.C) → BTGroup p U.Z.O n
  tate {n : ℕ} (V : Submodule U.C (Fin n → U.C)) : TateCoordinates (group V) U.integral
  dimension {n : ℕ} (V : Submodule U.C (Fin n → U.C)) :
    (group V).HasDimension s (Module.finrank U.C V)
  hom {n m : ℕ} (V : Submodule U.C (Fin n → U.C)) (W : Submodule U.C (Fin m → U.C)) :
    {A : Matrix (Fin m) (Fin n) ℤ_[p] //
      ∀ x ∈ V, (A.map (U.red.comp U.Z.zp)).mulVec x ∈ W} ≃ BTHom (group V) (group W)
  action {n m : ℕ} (V : Submodule U.C (Fin n → U.C)) (W : Submodule U.C (Fin m → U.C))
      (A) (r x) : (hom V W A).app U.integral ((tate V).atLevel r x) =
      (tate W).atLevel r (A.val.mulVec x)
  essential {n : ℕ} (X : BTGroup p U.Z.O n) :
    ∃ V, Nonempty (BTIdentification (RingHom.id U.Z.O) X (group V))

attribute [instance] SWClassification.field SWClassification.closed

/-- Paper: Complete IV.2.9.3, p. 440. The classification at the
specified untilt with the integral Tate module, not its isogeny class.
Standard result: Scholze–Weinstein [SW, Theorem B] and [BerLect, Theorem 12.1.5,
Proposition 12.4.6, Remark 12.4.7]. -/
public standard_result scholze_weinstein (U : ShimuraUntilt ℓ) : Nonempty (SWClassification U)

section TateTwist

private theorem integral_coordinates_mulVec {O K : Type} [CommRing O] [CommRing K]
    (i : O →+* K) (A : Matrix (Fin n) (Fin n) O) {x : Fin n → K}
    (hx : ∃ u : Fin n → O, x = i ∘ u) :
    ∃ u : Fin n → O, (A.map i).mulVec x = i ∘ u := by
  obtain ⟨u, rfl⟩ := hx
  exact ⟨A.mulVec u, funext fun j => (i.map_mulVec A u j).symm⟩

private theorem inverseLegLattice_mul_parameter (y : ShimuraPoint ℓ n)
    {x : Fin n → y.U.Z.K} (hx : x ∈ inverseLegLattice y.chart) :
    ∃ u : Fin n → y.U.Z.R,
      y.U.Z.uniformizer.val • x = algebraMap y.U.Z.R y.U.Z.K ∘ u := by
  classical
  let Z := y.U.Z
  let i := algebraMap Z.R Z.K
  let z := Z.uniformizer
  let B := map (y.Y.expand Z) y.chart.β
  let f : LegMap Z Z := 𝟙 Z
  have hf : f.punct = RingHom.id Z.K := rfl
  obtain ⟨a, U, V, ha, hB⟩ := y.chart.bound Z y.U.geom f
  have hmin : LegMinuscule y.D.μ := by
    refine ⟨ha.2.1, 0, fun j => ?_⟩
    rw [y.bound, shimuraMu_def, zero_add]
    split <;> simp only [true_or, or_true]
  have haμ : a = y.D.μ := ha.eq_minuscule hmin
  have ha01 (j : Fin n) : a j = 0 ∨ a j = 1 := by
    rw [haμ, y.bound, shimuraMu_def]
    split <;> simp only [true_or, or_true]
  have he : B = map i U * legDiagonal z a * map i V := by
    rw [hf, GeneralLinearGroup.map_id, MonoidHom.id_apply] at hB
    exact hB
  let J := (legDiagonal z a).val
  let P : Matrix (Fin n) (Fin n) Z.R :=
    Matrix.diagonal fun j => if a j = 0 then Z.inc Z.ξ else 1
  have hz : i (Z.inc Z.ξ) = z.val := (IsUnit.unit_spec _).symm
  have hPJ : P.map i * J = Matrix.diagonal (fun _ => z.val) := by
    change (Matrix.diagonal _).map i * Matrix.diagonal _ = _
    rw [Matrix.diagonal_map (map_zero i), Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    obtain h | h := ha01 j
    · simp only [h, ite_true, zpow_zero, Units.val_one, mul_one, hz]
    · simp only [h, one_ne_zero, ite_false, zpow_one, map_one, one_mul]
  have hxB : ∃ u : Fin n → Z.R, B.val.mulVec x = i ∘ u := by
    have h (j : Fin n) : (B.val.mulVec x) j ∈ Set.range i := hx j
    choose u hu using h
    exact ⟨u, funext fun j => (hu j).symm⟩
  have hminv (T : GL (Fin n) Z.R) : (T⁻¹.val.map i) * (T.val.map i) = 1 :=
    (map i T).inv_mul
  have hJ : ∃ u : Fin n → Z.R, J.mulVec ((V.val.map i).mulVec x) = i ∘ u := by
    have h := integral_coordinates_mulVec i U⁻¹.val hxB
    have hact : B.val.mulVec x =
        (U.val.map i).mulVec (J.mulVec ((V.val.map i).mulVec x)) := by
      rw [he, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      rfl
    rw [hact, Matrix.mulVec_mulVec, hminv, Matrix.one_mulVec] at h
    exact h
  have hV : ∃ u : Fin n → Z.R, z.val • (V.val.map i).mulVec x = i ∘ u := by
    have h := integral_coordinates_mulVec i P hJ
    rw [Matrix.mulVec_mulVec, hPJ, ← Matrix.smul_one_eq_diagonal, Matrix.smul_mulVec,
      Matrix.one_mulVec] at h
    exact h
  have h := integral_coordinates_mulVec i V⁻¹.val hV
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hminv, Matrix.one_mulVec] at h
  exact h

private theorem pole_residue_ker {O K C : Type} [CommRing O] [CommRing K] [Field C]
    (i : O →+* K) (hi : Function.Injective i) (red : O →+* C)
    (z : Kˣ) (t : O) (hz : i t = z.val) (hk : RingHom.ker red = Ideal.span {t})
    (u : O) : red u = 0 ↔ z⁻¹.val * i u ∈ Set.range i := by
  rw [← RingHom.mem_ker, hk, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨v, ?_⟩
    rw [map_mul, hz, ← mul_assoc, Units.inv_mul, one_mul]
  · rintro ⟨v, hv⟩
    refine ⟨v, hi ?_⟩
    rw [map_mul, hz, hv, ← mul_assoc, Units.mul_inv, one_mul]

private theorem inverseLegLattice_submodule (y : ShimuraPoint ℓ n) :
    ∃ Ξ : Submodule y.U.Z.R (Fin n → y.U.Z.K),
      (Ξ : Set (Fin n → y.U.Z.K)) = inverseLegLattice y.chart := by
  let Z := y.U.Z
  let O := Z.R
  let K := Z.K
  let i := algebraMap O K
  let B := map (y.Y.expand Z) y.chart.β
  let Iv : (Fin n → O) →ₗ[O] (Fin n → K) := LinearMap.pi fun j =>
    (Algebra.linearMap O K).comp (LinearMap.proj j)
  let Ξ := (LinearMap.range Iv).comap
    (B.toLin.toLinearEquiv.toLinearMap.restrictScalars O)
  refine ⟨Ξ, ?_⟩
  ext x
  change (∃ u : Fin n → O, i ∘ u = B.toLin.toLinearEquiv x) ↔
    ∀ j, B.toLin.toLinearEquiv x j ∈ Set.range i
  constructor
  · rintro ⟨u, hu⟩ j
    exact ⟨u j, congrFun hu j⟩
  · intro hx
    choose u hu using hx
    exact ⟨u, funext hu⟩

private theorem tateTwist_preimage (y : ShimuraPoint ℓ n)
    (Ξ : Submodule y.U.Z.R (Fin n → y.U.Z.K))
    (hΞ : (Ξ : Set (Fin n → y.U.Z.K)) = inverseLegLattice y.chart)
    (Jv : (Fin n → y.U.Z.R) →ₗ[y.U.Z.R] (Fin n → y.U.Z.K))
    (Q : (Fin n → y.U.Z.R) →ₛₗ[y.U.red] (Fin n → y.U.C))
    [RingHomSurjective y.U.red]
    (hJv : ∀ (u : Fin n → y.U.Z.R) (j : Fin n),
      Jv u j = y.U.Z.uniformizer⁻¹.val * algebraMap y.U.Z.R y.U.Z.K (u j))
    (hQ : ∀ u : Fin n → y.U.Z.R, Q u = y.U.red ∘ u)
    (hzJv : ∀ (x : Fin n → y.U.Z.K) (u : Fin n → y.U.Z.R),
      y.U.Z.uniformizer.val • x = algebraMap y.U.Z.R y.U.Z.K ∘ u ↔ x = Jv u) :
    (Ξ.comap Jv).map Jv = Ξ ∧ (Ξ.comap Jv).map Q = y.flag := by
  let Z := y.U.Z
  let O := Z.R
  let K := Z.K
  let C := y.U.C
  let z := Z.uniformizer
  let i := algebraMap O K
  let red := y.U.red
  have hJ (u : Fin n → O) : Jv u = z⁻¹.val • (i ∘ u) := funext (hJv u)
  let P := Ξ.comap Jv
  refine ⟨?_, ?_⟩
  · change P.map Jv = Ξ
    refine le_antisymm (Submodule.map_comap_le _ _) ?_
    intro x hx
    have hx' : x ∈ inverseLegLattice y.chart := by
      rw [← hΞ]
      exact hx
    obtain ⟨u, hu⟩ := inverseLegLattice_mul_parameter y hx'
    have he := (hzJv x u).mp hu
    exact ⟨u, show Jv u ∈ Ξ from he ▸ hx, he.symm⟩
  · change P.map Q = y.flag
    have hset : (P.map Q : Set (Fin n → C)) =
        {v | ∃ u : Fin n → O, red ∘ u = v ∧ z⁻¹.val • (i ∘ u) ∈ inverseLegLattice y.chart} := by
      ext v
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨u, (hQ u).symm, ?_⟩
        rw [← hJ, ← hΞ]
        exact hu
      · rintro ⟨u, hu, hp⟩
        refine ⟨u, ?_, (hQ u).trans hu⟩
        change Jv u ∈ (Ξ : Set (Fin n → K))
        rwa [hΞ, hJ]
    rw [show y.flag = Submodule.span C _ from rfl, ← hset, Submodule.span_eq]

end TateTwist

/-- Paper: Complete IV.2.9.3, p. 440. The Tate twist. Both quotients
are presented by surjections with specified kernels. The same class of
ξ⁻¹ is used for every vector, so changing ξ scales both sides together. -/
theorem shimura_tate_twist (y : ShimuraPoint ℓ n) :
    let Z := y.U.Z
    let i := algebraMap Z.R Z.K
    let ξ := Z.uniformizer
    ∃ (L : Submodule Z.R Z.K) (Ξ : Submodule Z.R (Fin n → Z.K))
      (D : Type) (_ : AddCommGroup D) (_ : Module y.U.C D)
      (π : L →+ D) (q : Ξ →+ (y.flag ⊗[y.U.C] D)),
      Module.finrank y.U.C D = 1 ∧
      (∀ x, x ∈ L ↔ ξ.val * x ∈ Set.range i) ∧
      (Ξ : Set (Fin n → Z.K)) = inverseLegLattice y.chart ∧
      Function.Surjective π ∧ (∀ x : L, π x = 0 ↔ x.val ∈ Set.range i) ∧
      (∀ (a : Z.R) (x : L), π (a • x) = y.U.red a • π x) ∧
      Function.Surjective q ∧ (∀ x : Ξ, q x = 0 ↔ ∀ j, x.val j ∈ Set.range i) ∧
      ∀ (x : Ξ) (u : Fin n → Z.R) (v : y.flag) (t : L),
        ξ.val • x.val = i ∘ u → y.U.red ∘ u = v.val → t.val = ξ⁻¹.val →
          q x = v ⊗ₜ[y.U.C] π t := by
  classical
  dsimp only
  let Z := y.U.Z
  let O := Z.R
  let K := Z.K
  let C := y.U.C
  let i := algebraMap O K
  let z := Z.uniformizer
  let red := y.U.red
  let D := y.flag
  have : IsDomain O := y.U.domain
  have : IsFractionRing O K := y.U.fraction
  have hi : Function.Injective i := IsFractionRing.injective O K
  have hz : i (Z.inc Z.ξ) = z.val := (IsUnit.unit_spec _).symm
  let J : O →ₗ[O] K := z⁻¹.val • Algebra.linearMap O K
  let Jv : (Fin n → O) →ₗ[O] (Fin n → K) := LinearMap.pi fun j =>
    J.comp (LinearMap.proj j)
  let Q : (Fin n → O) →ₛₗ[red] (Fin n → C) :=
    { toFun := fun u => red ∘ u
      map_add' := fun u v => funext fun j => map_add red (u j) (v j)
      map_smul' := fun a u => funext fun j => map_mul red a (u j) }
  have : RingHomSurjective red := ⟨y.U.onto⟩
  have hJ (u : O) : J u = z⁻¹.val * i u := rfl
  have hJv (u : Fin n → O) (j : Fin n) : Jv u j = z⁻¹.val * i (u j) := rfl
  have hJi : Function.Injective J := fun u v h =>
    hi (z⁻¹.isUnit.mul_right_inj.mp h)
  have hJvi : Function.Injective Jv := fun u v h =>
    funext fun j => hJi (congrFun h j)
  let L := LinearMap.range J
  obtain ⟨Ξ, hΞ⟩ := inverseLegLattice_submodule y
  have hzJv (x : Fin n → K) (u : Fin n → O) :
      z.val • x = i ∘ u ↔ x = Jv u := by
    constructor
    · intro h
      funext j
      have hj : z.val * x j = i (u j) := congrFun h j
      rw [hJv, ← hj, ← mul_assoc, Units.inv_mul, one_mul]
    · rintro rfl
      funext j
      change z.val * Jv u j = i (u j)
      rw [hJv, ← mul_assoc, Units.mul_inv, one_mul]
  let P := Ξ.comap Jv
  have hQ (u : Fin n → O) : Q u = red ∘ u := rfl
  obtain ⟨hP, hD'⟩ := tateTwist_preimage y Ξ hΞ Jv Q hJv hQ hzJv
  have hD : P.map Q = D := hD'
  let e := LinearEquiv.ofInjective J hJi
  let ev := (Submodule.equivMapOfInjective Jv hJvi P).trans (LinearEquiv.ofEq _ _ hP)
  let π : L →+ C := red.toAddMonoidHom.comp e.symm.toLinearMap.toAddMonoidHom
  let rid := TensorProduct.rid C D
  let qv : P →+ D :=
    { toFun := fun u => ⟨Q u, hD ▸ Submodule.mem_map_of_mem u.property⟩
      map_zero' := Subtype.ext Q.map_zero
      map_add' := fun u v => Subtype.ext (Q.map_add u v) }
  let q : Ξ →+ (D ⊗[C] C) := rid.symm.toLinearMap.toAddMonoidHom.comp
      (qv.comp ev.symm.toLinearMap.toAddMonoidHom)
  have hπ (u : O) : π (e u) = red u := by
    change red (e.symm (e u)) = _
    rw [e.symm_apply_apply]
  have hq (u : P) : rid (q (ev u)) = ⟨Q u, hD ▸ Submodule.mem_map_of_mem u.property⟩ := by
    change rid (rid.symm (qv (ev.symm (ev u)))) = _
    rw [rid.apply_symm_apply, ev.symm_apply_apply]
    rfl
  have hrid : rid (0 : D ⊗[C] C) = 0 := rid.map_zero
  have hker := pole_residue_ker i hi red z (Z.inc Z.ξ) hz y.U.kernel
  refine ⟨L, Ξ, C, inferInstance, inferInstance, π, q, Module.finrank_self C, ?_, hΞ,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u, by rw [hJ, ← mul_assoc, Units.mul_inv, one_mul]⟩
    · rintro ⟨u, hu⟩
      refine ⟨u, ?_⟩
      rw [hJ, hu, ← mul_assoc, Units.inv_mul, one_mul]
  · intro c
    obtain ⟨u, hu⟩ := y.U.onto c
    exact ⟨e u, (hπ u).trans hu⟩
  · intro x
    obtain ⟨u, rfl⟩ := e.surjective x
    rw [hπ]
    exact hker u
  · intro a x
    obtain ⟨u, rfl⟩ := e.surjective x
    rw [← e.map_smul, hπ, hπ]
    exact map_mul red a u
  · intro v
    obtain ⟨u, hu, hqv⟩ := (show (rid v).val ∈ P.map Q from hD.symm ▸ (rid v).property)
    exact ⟨ev ⟨u, hu⟩, rid.injective (by rw [hq]; exact Subtype.ext hqv)⟩
  · intro x
    obtain ⟨u, rfl⟩ := ev.surjective x
    constructor
    · intro h j
      have hj := congrFun (congrArg Subtype.val ((hq u).symm.trans
        ((congrArg rid h).trans hrid))) j
      exact (hker (u.val j)).mp hj
    · intro h
      apply rid.injective
      rw [hq, hrid]
      apply Subtype.ext
      funext j
      exact (hker (u.val j)).mpr (h j)
  · intro x u v t hx hv ht
    have hu : u ∈ P := show Jv u ∈ Ξ from ((hzJv x.val u).mp hx) ▸ x.property
    have hex : ev ⟨u, hu⟩ = x := Subtype.ext ((hzJv x.val u).mp hx).symm
    have het : e 1 = t := Subtype.ext (by rw [ht]; change J 1 = _; rw [hJ, map_one, mul_one])
    apply rid.injective
    rw [← hex, hq, TensorProduct.rid_tmul, ← het, hπ, map_one, one_smul]
    exact Subtype.ext hv

variable {U : ShimuraUntilt ℓ}

/-- Paper: Complete Proposition IV.2.9.3.1, p. 440. Height two,
dimension one and p-rank one in the geometric special fibre. -/
@[expose] def SWClassification.Ordinary (S : SWClassification U)
    (V : Submodule U.C (Fin 2 → U.C)) : Prop :=
  (S.group V).HasDimension S.s 1 ∧
    Nonempty ({x : (S.group V).pts S.s // p • x = 0} ≃ Fin p)

/-- Paper: Complete Proposition IV.2.9.3.1, p. 440. Height two,
dimension one and connected reduction, hence supersingular. -/
@[expose] def SWClassification.Supersingular (S : SWClassification U)
    (V : Submodule U.C (Fin 2 → U.C)) : Prop :=
  (S.group V).HasDimension S.s 1 ∧ ∀ x : (S.group V).pts S.s, p • x = 0 → x = 0

section GeometricOrbits

variable {Y : LegCurve p} {D : ShtukaDatum p n} {K : TateLevel p n}

private theorem restrict_orbit {W Z : LegTest p} (f : LegMap W Z) (z : LocalShtukaChart Y D Z) :
    ∃ w : LocalShtukaChart Y D W,
      (orbitChartPresheaf Y D K).map f.arrow.op (orbitChartClass K z) = orbitChartClass K w ∧
      w.β = map (Y.pull f) z.β := by
  have comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
      (i : A →+* B) (j : B →+* C) (a : GL (Fin n) A) : map j (map i a) = map (j.comp i) a := rfl
  refine ⟨⟨map (Y.pull f) z.β, ?_, ?_⟩, orbitChartClass_natural K f _ z rfl, rfl⟩
  · have h := congrArg (map (Y.pull f)) z.descent
    rw [map_mul, comp, Y.pull_coeff, comp, Y.pull_φ] at h
    exact h
  · intro V h l
    rw [comp (Y.pull f) (Y.expand W), Y.pull_expand]
    exact z.bound V h (l.arrow ≫ f.arrow)

-- Orbit equivalence is tested on geometric pullbacks, so injectivity
-- of the sheafification map there implies injectivity everywhere.
private theorem separated_orbits
    (h : ∀ W : LegTest p, W.Geometric → Function.Injective ((orbitChartUnit Y D K).app (op W)))
    (Z : LegTest p) : Function.Injective ((orbitChartUnit Y D K).app (op Z)) := by
  intro a b hab
  obtain ⟨x, rfl⟩ := orbitChartClass_surjective K a
  obtain ⟨y, rfl⟩ := orbitChartClass_surjective K b
  apply (orbitChartClass_eq_iff _ _ _).mpr
  intro W hW f
  obtain ⟨u, hu, eu⟩ := restrict_orbit (K := K) f x
  obtain ⟨v, hv, ev⟩ := restrict_orbit (K := K) f y
  have e : orbitChartClass K u = orbitChartClass K v := by
    apply h W hW
    rw [← hu, ← hv, NatTrans.naturality_apply, NatTrans.naturality_apply, hab]
  obtain ⟨k, hk⟩ := (orbitChartClass_eq_iff K _ _).mp e W hW (𝟙 W)
  rw [Y.pull_id, RingHom.comp_id, eu, ev] at hk
  exact ⟨k, hk⟩

end GeometricOrbits

section CyclotomicPeriods

/-- Paper: Complete IV.2.8.1 and IV.2.9.2–3, pp. 435, 439–440.
Reconstruction: realize the complete regular ring and its Gauss valuations
at the specified untilt on a relative curve. On geometric tests the chart
quotient for the supersingular datum at integral level must already give
the sections of its v-sheafification on this same curve. -/
private theorem annulus_gauss_realization (ℓ : FirstDivision M p)
    (K : TateLevel p 2) (_ : K.K = ⊤) :
    ∃ Y : LegCurve p, Nonempty (Annulus.GaussModel ℓ.C Y) ∧
      ∀ W : LegTest p, W.Geometric →
        Function.Bijective ((orbitChartUnit Y (Annulus.datum p) K).app (op W)) := by sorry

/-- Paper: Complete IV.2.9.2–3, pp. 439–440.
Reconstruction: scalar input for a direct proof using the supersingular
matrix of Example IV.2.9.3.2. On a curve supporting the hyperspecial
space for this datum, sum the Frobenius orbit of one Witt vector [t]v
with v a unit, compute its leading indices and identify regular
anti-invariant sections as constants. No line is prescribed here. -/
private theorem scalar_annulus_sections (ℓ : FirstDivision M p) :
    ∃ (Y : LegCurve p) (K : TateLevel p 2), K.K = ⊤ ∧
      Nonempty (LocalShtukaSpace Y (Annulus.datum p) K) ∧
      Nonempty (Annulus.ScalarPeriods ℓ.C Y) := by
  obtain ⟨K, hK⟩ := integralLevel_exists p 2
  obtain ⟨Y, ⟨H⟩, h⟩ := annulus_gauss_realization ℓ K hK
  refine ⟨Y, K, hK, ?_, Annulus.scalarPeriods_of_gauss H⟩
  exact ⟨localShtukaSpaceOfOrbitSheaf Y (Annulus.datum p) K
    (separated_orbits (fun W hW => (h W hW).1)) (fun W hW => (h W hW).2)⟩

/-- Paper: Complete IV.2.9.2–3, pp. 439–440. The remaining framing problem at
the original period point, restricted to the annulus between |p| and 1.
Find a Frobenius comparison with a simple determinant whose reduction
annihilates (ι(x),1). This is the matrix form of choosing an isomorphism
of the modified bundle with some E_b. -/
private theorem cyclotomic_annulus_periods (ℓ : FirstDivision M p) (x : ℓ.k.E)
    (h₀ : ‖(p : ℂ_[p])‖ < ‖ℓ.k.ι x‖) (h₁ : ‖ℓ.k.ι x‖ < 1) :
    PlaneFraming.HasPeriods ℓ.C (ℓ.k.ι x) := by
  obtain ⟨Y, K, hK, ⟨S⟩, ⟨H⟩⟩ := scalar_annulus_sections ℓ
  exact Annulus.hasPeriods_of_scalar H K hK S _ h₀ h₁

end CyclotomicPeriods

/-- Paper: Complete Proposition IV.2.9.3.1, p. 440. Hodge specialization
of the actual integral comparison and a choice of framing. -/
theorem firstPlane_specializes (U : ShimuraUntilt ℓ) (a : disc[ℓ])
    (X : Shtuka.{0,0,0,0} M.G ℤ₀ 2) (e : Module.Basis (Fin 2) S₀ X.carrier)
    (h : PlaneEdge ℓ a (X := X) e) :
    ∃ y : ShimuraPoint ℓ 2, y.U = U ∧ y.d = 1 ∧ y.FromIntegral X ∧
      y.flag = shimuraLine (y.U.cyclotomic (ℓ.k.red a)) := by
  rw [PlaneEdge, firstPlaneMatrix_def] at h
  obtain ⟨Y, _, hY⟩ := minuscule_local_shimura p
  refine PlaneFraming.from_annulus U a X e h Y ?_ (cyclotomic_annulus_periods ℓ)
  intro D hD K
  obtain ⟨S, _⟩ := hY 2 D 1 hD
  exact ⟨S K⟩

section ReductionDichotomy

private theorem algHom_eval_surjective {k B : Type} [Field k] [CommRing B] [Algebra k B]
    [Finite (B →ₐ[k] k)] :
    Function.Surjective (fun x : B => fun f : B →ₐ[k] k => f x) := by
  let I (f : B →ₐ[k] k) := RingHom.ker f.toRingHom
  have hs (f : B →ₐ[k] k) : Function.Surjective f := fun a => ⟨algebraMap k B a, f.commutes a⟩
  have hmax (f : B →ₐ[k] k) : (I f).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ (hs f)
  have hi : Function.Injective I := by
    intro f g h
    ext x
    have hm : x - algebraMap k B (f x) ∈ I f := by
      change f (x - algebraMap k B (f x)) = 0
      rw [map_sub, f.commutes, Algebra.algebraMap_self_apply, sub_self]
    rw [h] at hm
    change g (x - algebraMap k B (f x)) = 0 at hm
    rw [map_sub, g.commutes, Algebra.algebraMap_self_apply, sub_eq_zero] at hm
    exact hm.symm
  have hI : Pairwise (Function.onFun IsCoprime I) := fun f g hne => Ideal.isCoprime_of_isMaximal (hi.ne hne)
  let E (f : B →ₐ[k] k) := RingHom.quotientKerEquivOfSurjective (hs f)
  intro y
  obtain ⟨z, hz⟩ := (Ideal.quotientInfRingEquivPiQuotient I hI).surjective
    (fun f => (E f).symm (y f))
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨x, funext fun f => ?_⟩
  have h := congrArg (E f) (congrFun hz f)
  rw [Ideal.quotientInfRingEquivPiQuotient_mk_apply, (E f).apply_symm_apply] at h
  exact h

private theorem dualNumber_lift_unique {k B : Type} [Field k] [CommRing B] [Algebra k B]
    [Module.Finite k B] (hc : Nat.card (B →ₐ[k] k) = Module.finrank k B)
    (t : B →ₐ[k] DualNumber k) :
    ∀ x, (t x).snd = 0 := by
  classical
  let I := B →ₐ[k] k
  let Ev : B →ₐ[k] (I → k) := AlgHom.pi fun f => f
  have hs : Function.Surjective Ev := algHom_eval_surjective
  have hdim : Module.finrank k (I → k) = Module.finrank k B := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_eq_nat_card, hc]
  have hi : Function.Injective Ev :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim.symm
      (f := Ev.toLinearMap)).mpr hs
  let e : B ≃ₐ[k] (I → k) := AlgEquiv.ofBijective Ev ⟨hi, hs⟩
  let : Algebra.FormallyUnramified k B :=
    .of_surjective e.symm.toAlgHom e.symm.surjective
  let f : DualNumber k →ₐ[k] k := TrivSqZeroExt.fstHom k k k
  have hnil : IsNilpotent (RingHom.ker f.toRingHom) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff]
    apply Ideal.mul_le.mpr
    intro x hx y hy
    have hx' : x.fst = 0 := hx
    have hy' : y.fst = 0 := hy
    rw [Ideal.mem_bot]
    ext <;> simp only [TrivSqZeroExt.fst_mul, DualNumber.snd_mul,
      hx', hy', zero_mul, mul_zero, add_zero, TrivSqZeroExt.fst_zero, TrivSqZeroExt.snd_zero]
  have ht : t = (Algebra.ofId k (DualNumber k)).comp (f.comp t) :=
    Algebra.FormallyUnramified.ext' f.toRingHom hnil t _ fun x => by
      change f (t x) = f (algebraMap k (DualNumber k) (f (t x)))
      rw [f.commutes, Algebra.algebraMap_self_apply]
  intro x
  rw [ht]
  rfl

private theorem BTGroup.pTorsion_card_dichotomy {A k : Type} [CommRing A] [Field k]
    (X : BTGroup p A 2) (s : A →+* k)
    (h : X.HasDimension s 1) :
    (∀ x : X.pts s, p • x = 0 → x = 0) ∨ Nonempty ({x : X.pts s // p • x = 0} ≃ Fin p) := by
  classical
  let L := X.level 1
  let : Algebra A k := s.toAlgebra
  let B := k ⊗[A] L.R
  let T := AddSubgroup.torsionBy (X.pts s) p
  let : Module (ZMod p) T := AddSubgroup.torsionBy.zmodModule
  let pt : T ≃ {x : X.pts s // p • x = 0} :=
    Equiv.subtypeEquivRight fun _ => AddSubgroup.torsionBy.nsmul_iff
  let pt₁ : {x : X.pts s // p • x = 0} ≃ {x : X.pts s // p ^ 1 • x = 0} :=
    Equiv.subtypeEquivRight fun _ => by rw [pow_one]
  let cv : {f : L.R →+* k // f.comp (algebraMap A L.R) = s} ≃ (L.R →ₐ[A] k) :=
    { toFun := fun f => { f.val with commutes' := RingHom.congr_fun f.property }
      invFun := fun f => ⟨f.toRingHom, RingHom.ext f.commutes⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let E : T ≃ (B →ₐ[k] k) :=
    pt.trans (pt₁.trans ((L.points s).symm.trans (cv.trans (AlgHom.liftEquiv A k L.R k))))
  have : Module.Finite k B := Module.Finite.of_basis (L.basis.baseChange k)
  let : Finite T := Finite.of_injective _ E.injective
  have hcard : Nat.card T = p ^ Module.finrank (ZMod p) T :=
    (by rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod])
  have hdim : Module.finrank k B = p ^ 2 := by
    rw [Module.finrank_eq_card_basis (L.basis.baseChange k), Fintype.card_fin, one_mul]
  have hle : Nat.card T ≤ p ^ 2 := by
    rw [Nat.card_congr E, ← hdim]
    exact card_algHom_le_finrank k B k
  have hneq : Nat.card T ≠ p ^ 2 := by
    intro hp2
    have hc : Nat.card (B →ₐ[k] k) = Module.finrank k B := (Nat.card_congr E).symm.trans
      (hp2.trans hdim.symm)
    obtain ⟨_, b, hb, hS⟩ := (X.hasDimension_iff s (d := 1)).mp h
    have hbmem : b 0 ∈ (Submodule.span k (Set.range b) : Set (L.R → k)) :=
      Submodule.subset_span (Set.mem_range_self 0)
    rw [← hS] at hbmem
    obtain ⟨t, ht, _, _, _, htv⟩ := hbmem
    let : IsScalarTower A k (DualNumber k) := ⟨fun a b v => by
      ext <;> exact mul_assoc (s a) b _⟩
    let tA : L.R →ₐ[A] DualNumber k := { t with commutes' := RingHom.congr_fun ht }
    let tB : B →ₐ[k] DualNumber k := AlgHom.liftEquiv A k L.R (DualNumber k) tA
    have hzero (x : L.R) : (t x).snd = 0 := by
      have hv := dualNumber_lift_unique hc tB (1 ⊗ₜ[A] x)
      rwa [show tB (1 ⊗ₜ[A] x) = t x by
        rw [AlgHom.liftEquiv_tmul, one_smul]; rfl] at hv
    exact hb.ne_zero 0 (funext fun x => (htv x).2.symm.trans (hzero x))
  let r := Module.finrank (ZMod p) T
  have hlt : p ^ r < p ^ 2 := by rw [← hcard]; exact lt_of_le_of_ne hle hneq
  have hr : r < 2 := (Nat.pow_lt_pow_iff_right (Fact.out : p.Prime).one_lt).mp hlt
  have hr01 : r = 0 ∨ r = 1 := by omega
  obtain hr0 | hr1 := hr01
  · left
    have hc : Nat.card T = 1 := by rw [hcard, show Module.finrank (ZMod p) T = 0 from hr0, pow_zero]
    have ht : Subsingleton T := (Nat.card_eq_one_iff_unique.mp hc).1
    intro x hx
    exact congrArg Subtype.val (Subsingleton.elim (pt.symm ⟨x, hx⟩) 0)
  · right
    have hc : Nat.card T = p := by rw [hcard, show Module.finrank (ZMod p) T = 1 from hr1, pow_one]
    exact ⟨pt.symm.trans (Finite.equivFinOfCardEq hc)⟩

end ReductionDichotomy

section OrdinaryDimension

private theorem dimension_unique {A k : Type} [CommRing A] [Field k] {n d e : ℕ}
    (X : BTGroup p A n) (s : A →+* k) (hd : X.HasDimension s d)
    (he : X.HasDimension s e) : d = e := by
  obtain ⟨_, b, hb, hsb⟩ := (X.hasDimension_iff s).mp hd
  obtain ⟨_, c, hc, hsc⟩ := (X.hasDimension_iff s).mp he
  have h : Submodule.span k (Set.range b) = Submodule.span k (Set.range c) :=
    SetLike.coe_injective (hsb.symm.trans hsc)
  have hf : Module.finrank k (Submodule.span k (Set.range b)) =
      Module.finrank k (Submodule.span k (Set.range c)) := by rw [h]
  rw [finrank_span_eq_card hb, finrank_span_eq_card hc, Fintype.card_fin, Fintype.card_fin] at hf
  exact hf

end OrdinaryDimension

/-- Paper: Complete proof of IV.2.9.3.1, p. 440. A rational line
is a summand in an integral basis. In the ordinary case the height-one
étale quotient has zero flag and cuts out that line on Tate modules,
as in Hong, Chapter II, Proposition 2.1.11. -/
theorem ordinary_tate_quotient (S : SWClassification U) (V : Submodule U.C (Fin 2 → U.C))
    (h : S.Ordinary V) :
    ∃ (g : GL (Fin 2) ℤ_[p]) (f : BTHom (S.group V) (S.group (n := 1) ⊥)),
      V = Submodule.span U.C {fun i => U.red (U.Z.zp (g.val i 0))} ∧
      (∀ r x, f.app U.integral ((S.tate V).atLevel r x) =
        (S.tate (n := 1) ⊥).atLevel r (fun _ => (g⁻¹.val.mulVec x) 1)) ∧
      V = LinearMap.ker (Matrix.toLin' (Matrix.of fun (_ : Fin 1) (j : Fin 2) =>
        U.red (U.Z.zp (g⁻¹.val 1 j)))) := by
  let W : Submodule U.C (Fin 1 → U.C) := ⊥
  obtain ⟨e⟩ := h.2
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have : Nontrivial (Fin p) := Fin.nontrivial_iff_two_le.mpr hp
  let x₀ : {x : (S.group V).pts S.s // p • x = 0} := ⟨0, smul_zero _⟩
  obtain ⟨i, hi⟩ := exists_ne (e x₀)
  let x := e.symm i
  have hne : x.val ≠ 0 := fun he =>
    hi ((e.apply_symm_apply i).symm.trans (congrArg e (show x = x₀ from Subtype.ext he)))
  obtain ⟨hdom, hval, _⟩ := U.geom
  obtain ⟨app, nat, z, hz, hn⟩ := TorsionReduction.exists_torsion_map U.integral
    U.faithful U.plus S.s S.reduction (S.group V) (S.group W) (S.tate V) (S.tate W)
    x.val x.property hne
  let f : BTHom (S.group V) (S.group W) := ⟨app, nat⟩
  obtain ⟨A, hA⟩ := (S.hom V W).surjective f
  obtain ⟨t, rfl⟩ := ((S.tate V).image 1 z).mpr (by rw [pow_one]; exact hz)
  have ht : (S.tate W).atLevel 1 (A.val.mulVec t) ≠ 0 := by
    rw [← S.action V W A, hA]
    exact hn
  have hv := dimension_unique _ S.s (S.dimension V) h.1
  obtain ⟨g, he, hspan, hk⟩ := TorsionReduction.primitive_kernel (S.tate W)
    (U.red.comp U.Z.zp) V hv A.val A.property t ht
  refine ⟨g, S.hom V W A, hspan, fun r u => ?_, hk⟩
  rw [S.action, he]
  rfl

section OrdinaryProof

-- A finite local algebra of length greater than one has a nonzero
-- cotangent space at its unique geometric point.
private theorem planeCotangent {k B : Type} [Field k] [IsAlgClosed k]
    [CommRing B] [Algebra k B] [Module.Finite k B] (e : B →ₐ[k] k)
    (he : ∀ f : B →ₐ[k] k, f = e) (hd : 1 < Module.finrank k B) :
    let I := RingHom.ker e.toRingHom
    ¬ I ≤ I * I := by
  let I := RingHom.ker e.toRingHom
  have hJ : I ≤ Ring.jacobson B := by
    rw [← Ideal.jacobson_bot]
    intro x hx
    refine Ideal.mem_sInf.mpr fun J hJ => ?_
    have : J.IsMaximal := hJ.2
    let := Ideal.Quotient.field J
    let g : (B ⧸ J) →ₐ[k] k := IsAlgClosed.lift
    have h := AlgHom.congr_fun (he (g.comp (Ideal.Quotient.mkₐ k J))) x
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply g.injective
    rw [map_zero]
    exact h.trans (RingHom.mem_ker.mp hx)
  dsimp only
  intro h
  have : IsNoetherian B B := isNoetherian_of_tower k inferInstance
  have hbot : I ≤ ⊥ := Submodule.le_of_le_smul_of_le_jacobson
    (IsNoetherian.noetherian I) hJ (by rw [bot_sup_eq, Ideal.smul_eq_mul]; exact h)
  have hinj : Function.Injective e.toLinearMap := LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr hbot)
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_self] at hle
  exact hd.not_ge hle

private theorem planeDualLift {k B : Type} [Field k] [IsAlgClosed k]
    [CommRing B] [Algebra k B] [Module.Finite k B] (e : B →ₐ[k] k)
    (he : ∀ f : B →ₐ[k] k, f = e) (hd : 1 < Module.finrank k B) :
    ∃ t : B →ₐ[k] DualNumber k, ∃ x, (t x).snd ≠ 0 := by
  let I := RingHom.ker e.toRingHom
  have hne := planeCotangent e he hd
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp (show ¬ (I : Set B) ⊆ (↑(I * I) : Set B) from hne)
  let J := (I * I : Ideal B).restrictScalars k
  obtain ⟨f, hf, hfJ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (show x ∉ J from hx') inferInstance
  let i := algebraMap k B
  let δ (b : B) := b - i (e b)
  have hm (a : B) : δ a ∈ I := by
    change e (a - algebraMap k B (e a)) = 0
    rw [map_sub, e.commutes, Algebra.algebraMap_self_apply, sub_self]
  have hdδ (a b : B) : f (δ (a * b)) = e a * f (δ b) + f (δ a) * e b := by
    have hz : f (δ a * δ b) = 0 := by
      exact (Submodule.mem_bot k).mp (hfJ ▸
        (show f (δ a * δ b) ∈ J.map f from ⟨_, Ideal.mul_mem_mul (hm a) (hm b), rfl⟩))
    have heq : δ (a * b) = δ a * δ b + e a • δ b + e b • δ a := by
      simp only [δ, i, Algebra.smul_def, map_mul]
      ring
    rw [heq, map_add, map_add, hz, zero_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      mul_comm (e b)]
  let t : B →ₐ[k] DualNumber k :=
    { toFun := fun a => (e a, f (δ a))
      map_zero' := by simp [δ]; rfl
      map_one' := by simp [δ]; rfl
      map_add' := fun a b => by
        apply TrivSqZeroExt.ext
        · exact map_add e a b
        · have h : δ (a+b) = δ a + δ b := by simp only [δ, map_add]; abel
          exact (congrArg f h).trans (map_add f _ _)
      map_mul' := fun a b => TrivSqZeroExt.ext (map_mul e a b) (hdδ a b)
      commutes' := fun a => by
        apply TrivSqZeroExt.ext
        · exact e.commutes a
        · change f (δ (algebraMap k B a)) = 0
          rw [show δ (algebraMap k B a) = 0 by
            simp only [δ, i, e.commutes, Algebra.algebraMap_self_apply, sub_self], map_zero] }
  refine ⟨t, x, ?_⟩
  change f (δ x) ≠ 0
  dsimp only [δ]
  rw [show e x = 0 from hx, map_zero, sub_zero]
  exact hf

private theorem planeEtalePoint {A k : Type} [CommRing A] [Field k] [IsAlgClosed k]
    (hp : 1 < p) (X : BTGroup p A 1) (s : A →+* k) (h : X.HasDimension s 0) :
    ∃ x : X.pts s, p • x = 0 ∧ x ≠ 0 := by
  by_contra! hn
  let L := X.level 1
  let : Algebra A k := s.toAlgebra
  let B := k ⊗[A] L.R
  let cv : {f : L.R →+* k // f.comp (algebraMap A L.R) = s} ≃ (L.R →ₐ[A] k) :=
    { toFun := fun f => { f.val with commutes' := RingHom.congr_fun f.property }
      invFun := fun f => ⟨f.toRingHom, RingHom.ext f.commutes⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let E := (AlgHom.liftEquiv A k L.R k).symm.trans (cv.symm.trans (L.points s))
  have hzero (f : B →ₐ[k] k) : E f = ⟨0, nsmul_zero _⟩ :=
    Subtype.ext (hn _ (by simpa only [pow_one] using (E f).property))
  have : Module.Finite k B := Module.Finite.of_basis (L.basis.baseChange k)
  have hdim : 1 < Module.finrank k B := by
    rw [Module.finrank_eq_card_basis (L.basis.baseChange k), Fintype.card_fin, one_mul, pow_one]
    exact hp
  let e := E.symm ⟨0, nsmul_zero _⟩
  obtain ⟨t, x, hx⟩ := planeDualLift e (fun f => E.injective ((hzero f).trans (hzero e).symm)) hdim
  let : IsScalarTower A k (DualNumber k) := ⟨fun a b v => by ext <;> exact mul_assoc (s a) b _⟩
  let g := (AlgHom.liftEquiv A k L.R (DualNumber k)).symm t
  let f := (TrivSqZeroExt.fstHom k k k).comp t
  let u := (AlgHom.liftEquiv A k L.R k).symm f
  obtain ⟨_, b, _, hS⟩ := (X.hasDimension_iff s (d := 0)).mp h
  have hmem : (fun y => (g y).snd) ∈ (Submodule.span k (Set.range b) : Set (L.R → k)) := by
    rw [← hS]
    exact ⟨g.toRingHom, RingHom.ext g.commutes, u.toRingHom, RingHom.ext u.commutes,
      congrArg Subtype.val (hzero f), fun _ => ⟨rfl, rfl⟩⟩
  rw [Set.range_eq_empty, Submodule.span_empty, SetLike.mem_coe, Submodule.mem_bot] at hmem
  have ht : t = (Algebra.ofId k (DualNumber k)).comp f := by
    apply (AlgHom.liftEquiv A k L.R (DualNumber k)).symm.injective
    exact AlgHom.ext fun y => TrivSqZeroExt.ext rfl (congrFun hmem y)
  apply hx
  rw [ht]
  rfl

-- Equality on all integral Tate levels determines the matrix by p-adic separation.
private theorem planeHomExt (S : SWClassification U) (V : Submodule U.C (Fin 1 → U.C))
    (f g : BTHom (S.group V) (S.group V))
    (h : ∀ r x, f.app U.integral ((S.tate V).atLevel r x) =
      g.app U.integral ((S.tate V).atLevel r x)) : f = g := by
  obtain ⟨A, rfl⟩ := (S.hom V V).surjective f
  obtain ⟨B, rfl⟩ := (S.hom V V).surjective g
  apply congrArg (S.hom V V)
  apply Subtype.ext
  refine Matrix.ext fun i j => ?_
  have : IsHausdorff (Ideal.span {(p : ℤ_[p])}) ℤ_[p] := by
    rw [← PadicInt.maximalIdeal_eq_span_p]
    infer_instance
  apply sub_eq_zero.mp
  apply IsHausdorff.eq_zero_of_forall_pow_dvd (p : ℤ_[p])
  intro r
  have he := h r (Pi.single j 1)
  rw [S.action, S.action, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at he
  exact ((S.tate V).kernel r (A.val.col j - B.val.col j)).mp (by rw [map_sub, he, sub_self]) i

-- A split map to the zero flag carries a nonzero special point back to V.
private theorem planeOrdinaryOfSplit (hp : 1 < p) (S : SWClassification U)
    (V : Submodule U.C (Fin 2 → U.C))
    (hd : (S.group V).HasDimension S.s 1) (A : Matrix (Fin 1) (Fin 2) ℤ_[p])
    (B : Matrix (Fin 2) (Fin 1) ℤ_[p])
    (ha : ∀ x ∈ V, (A.map (U.red.comp U.Z.zp)).mulVec x = 0) (hab : A * B = 1) :
    S.Ordinary V := by
  let W : Submodule U.C (Fin 1 → U.C) := ⊥
  let a := S.hom V W ⟨A, fun x hx => (Submodule.mem_bot _).mpr (ha x hx)⟩
  let b := S.hom W V ⟨B, fun x hx => by
    rw [(Submodule.mem_bot _).mp hx, Matrix.mulVec_zero]
    exact V.zero_mem⟩
  let f : BTHom (S.group W) (S.group W) :=
    { app := fun j => (a.app j).comp (b.app j)
      natural := fun j k x => by simp only [AddMonoidHom.comp_apply, b.natural, a.natural] }
  let g : BTHom (S.group W) (S.group W) :=
    { app := fun j => AddMonoidHom.id _
      natural := fun _ _ _ => rfl }
  have hfg : f = g := by
    apply planeHomExt S W
    intro r x
    simp only [f, g, a, b, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, S.action,
      Matrix.mulVec_mulVec, hab, Matrix.one_mulVec]
  have hw : (S.group W).HasDimension S.s 0 := by
    simpa only [W, finrank_bot] using S.dimension W
  obtain ⟨x, hx, hne⟩ := planeEtalePoint hp _ _ hw
  obtain h | h := (S.group V).pTorsion_card_dichotomy S.s hd
  · have hz := h (b.app S.s x) (by rw [← map_nsmul, hx, map_zero])
    have heq : a.app S.s (b.app S.s x) = x := congrArg (fun m => m.app S.s x) hfg
    rw [hz, map_zero] at heq
    exact (hne heq.symm).elim
  · exact ⟨hd, h⟩

private theorem planeZp (U : ShimuraUntilt ℓ) (a : ℤ_[p]) :
    U.red (U.Z.zp a) = U.rational (algebraMap ℤ_[p] ℚ_[p] a) := by
  classical
  have h : Set.range (U.red.comp U.Z.zp) ⊆ Set.range U.integral := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨w, hw, _⟩ := U.Z.integral x
    refine ⟨WittVector.fontaineTheta U.Z.O p w, ?_⟩
    rw [RingHom.comp_apply, ← hw]
    exact (RingHom.congr_fun U.theta w).symm
  let e := RingEquiv.ofLeftInverse (Function.leftInverse_invFun U.faithful)
  let j := e.symm.toRingHom.comp ((U.red.comp U.Z.zp).codRestrict U.integral.range
    (fun x => h ⟨x, rfl⟩))
  have hj : U.integral (j a) = U.red (U.Z.zp a) :=
    congrArg Subtype.val (e.apply_symm_apply ⟨_, h ⟨a, rfl⟩⟩)
  let κ := ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom).codRestrict
    (𝓞_ℂ_[p]).toSubring fun x => by
      rw [RingHom.comp_apply, ValuationSubring.mem_toSubring, PadicComplexInt,
        Valuation.mem_valuationSubring_iff, ← Valuation.restrict_le_one_iff,
        ← (Valuation.RankLeOne.strictMono' (v := (PadicComplex.valued p).v)).le_iff_le,
        map_one, ← NNReal.coe_le_one, ← Valuation.norm_def, ← PadicComplex.norm_eq_norm]
      exact (PadicComplex.norm_extends' p (x : ℚ_[p])).trans_le x.norm_le_one
  let i := (U.b.plus.comp ℓ.C.integers.toRingHom).comp κ
  have he : j a = i a := by
    apply sub_eq_zero.mp
    apply IsHausdorff.eq_zero_of_forall_pow_dvd (p : U.Z.O)
    intro n
    obtain ⟨w, _, _, ha⟩ := U.Z.integral a
    obtain ⟨m, ⟨c, hc⟩, _⟩ := ha n
    have he : a = m + (p : ℤ_[p]) ^ n * c := eq_add_of_sub_eq' hc
    rw [he, map_add, map_add, map_natCast, map_natCast, map_mul, map_mul, map_pow, map_pow,
      map_natCast, map_natCast, add_sub_add_left_eq_sub, ← mul_sub]
    exact dvd_mul_right _ _
  rw [← hj, he]
  exact U.base (κ a)

private theorem planeSpanDefined {E C : Type} [Field E] [Field C] (f : E →+* C)
    (x : Fin 2 → E) : FlagDefinedOver f (Submodule.span C {f ∘ x}) := by
  rw [flagDefinedOver_iff]
  refine ⟨Submodule.span E {x}, le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact Submodule.mem_span_singleton.mpr ⟨f a, funext fun i => (map_mul f a (x i)).symm⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span ⟨x, Submodule.mem_span_singleton_self _, rfl⟩

private theorem planeLineDescends (U : ShimuraUntilt ℓ) (x : ℓ.k.E) :
    FlagDefinedOver U.rational (shimuraLine (U.cyclotomic x)) ↔
      x ∈ Set.range (algebraMap ℚ_[p] ℓ.k.E) := by
  have hc := (cyclotomic_residue U).2.1
  constructor
  · intro h
    obtain ⟨V, hv⟩ := (flagDefinedOver_iff _ _).mp h
    have hne : V ≠ ⊥ := by
      intro hbot
      have hz : U.rational ∘ (0 : Fin 2 → ℚ_[p]) = 0 := funext fun _ => map_zero _
      rw [hbot, extendFlag, Submodule.bot_coe, Set.image_singleton, hz,
        Submodule.span_zero_singleton, shimuraLine_def] at hv
      have ht : (![U.cyclotomic x, 1] : Fin 2 → U.C) ∈ (⊥ : Submodule U.C (Fin 2 → U.C)) := by
        rw [hv]
        exact Submodule.mem_span_singleton_self _
      exact one_ne_zero (congrFun ((Submodule.mem_bot _).mp ht) 1)
    obtain ⟨y, hy, hy'⟩ := V.ne_bot_iff.mp hne
    have hm : U.rational ∘ y ∈ shimuraLine (U.cyclotomic x) := by
      rw [← hv, extendFlag]
      exact Submodule.subset_span ⟨y, hy, rfl⟩
    rw [shimuraLine_def, Submodule.mem_span_singleton] at hm
    obtain ⟨c, hcy⟩ := hm
    have h0 : U.rational (y 0) = c * U.cyclotomic x := (congrFun hcy 0).symm
    have h1 : U.rational (y 1) = c := (congrFun hcy 1).symm.trans (mul_one _)
    have hn : c ≠ 0 := by
      intro hz
      rw [hz, zero_smul] at hcy
      exact hy' (funext fun i => U.rational.injective ((congrFun hcy i).symm.trans (map_zero _).symm))
    refine ⟨y 0 / y 1, U.cyclotomic.injective ?_⟩
    rw [← RingHom.comp_apply, hc, map_div₀, h0, h1, mul_comm, mul_div_cancel_right₀ _ hn]
  · rintro ⟨y, rfl⟩
    have h : U.rational ∘ (![y, 1] : Fin 2 → ℚ_[p]) =
        ![U.cyclotomic (algebraMap ℚ_[p] ℓ.k.E y), 1] :=
      funext (Fin.forall_fin_two.mpr ⟨(RingHom.congr_fun hc y).symm, map_one _⟩)
    rw [shimuraLine_def, ← h]
    exact planeSpanDefined _ _

-- Normalize a defining equation of the rational line to have one unit entry.
private theorem planeSplitRow (U : ShimuraUntilt ℓ) (z : ℚ_[p]) :
    ∃ (r : Fin 2 → ℤ_[p]) (j : Fin 2), r j = 1 ∧
      U.red (U.Z.zp (r 0)) * U.rational z + U.red (U.Z.zp (r 1)) = 0 := by
  by_cases h : ‖z‖ ≤ 1
  · let a : ℤ_[p] := ⟨z, h⟩
    refine ⟨![1, -a], 0, rfl, ?_⟩
    change U.red (U.Z.zp 1) * U.rational z + U.red (U.Z.zp (-a)) = 0
    rw [map_one, map_one, one_mul, planeZp, map_neg, map_neg]
    exact add_neg_cancel _
  · have h1 := lt_of_not_ge h
    have hn : z ≠ 0 := fun hz => h (by rw [hz, norm_zero]; exact zero_le_one)
    let a : ℤ_[p] := ⟨z⁻¹, by
      change ‖z⁻¹‖ ≤ 1
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ h1.le⟩
    refine ⟨![-a, 1], 1, rfl, ?_⟩
    change U.red (U.Z.zp (-a)) * U.rational z + U.red (U.Z.zp 1) = 0
    rw [map_one, map_one, planeZp, map_neg, map_neg, neg_mul, ← map_mul,
      show algebraMap ℤ_[p] ℚ_[p] a = z⁻¹ from rfl, inv_mul_cancel₀ hn, map_one, neg_add_cancel]

private theorem planeOrdinaryRational (hp : 1 < p) (S : SWClassification U) (z : ℚ_[p])
    (hd : (S.group (shimuraLine (U.rational z))).HasDimension S.s 1) :
    S.Ordinary (shimuraLine (U.rational z)) := by
  obtain ⟨r, j, hj, hr⟩ := planeSplitRow U z
  let A := Matrix.of fun (_ : Fin 1) (i : Fin 2) => r i
  let B := Matrix.of fun (i : Fin 2) (_ : Fin 1) => if i = j then (1 : ℤ_[p]) else 0
  apply planeOrdinaryOfSplit hp S _ hd A B
  · intro x hx
    rw [shimuraLine_def, Submodule.mem_span_singleton] at hx
    obtain ⟨c, rfl⟩ := hx
    rw [Matrix.mulVec_smul]
    have h : (A.map (U.red.comp U.Z.zp)).mulVec ![U.rational z, 1] = 0 := by
      funext i
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      change U.red (U.Z.zp (r 0)) * U.rational z + U.red (U.Z.zp (r 1)) * 1 = 0
      rw [mul_one, hr]
    rw [h, smul_zero]
  · ext i k
    rw [Subsingleton.elim k i, Matrix.one_apply_eq, Matrix.mul_apply]
    simp only [A, B, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, hj]

end OrdinaryProof

/-- Paper: Complete Proposition IV.2.9.3.1 (sht:ordinary), p. 440.
Rationality of the line is equivalent to rationality of its affine
coordinate and to ordinary reduction. -/
theorem ordinary_iff_rational (hp : 2 < p) (S : SWClassification U) (a : disc[ℓ]) :
    let V := shimuraLine (U.cyclotomic (ℓ.k.red a))
    (S.group V).HasDimension S.s 1 ∧
      (S.Ordinary V ↔ FlagDefinedOver U.rational V) ∧
      (FlagDefinedOver U.rational V ↔ ℓ.k.red a ∈ Set.range (algebraMap ℚ_[p] ℓ.k.E)) := by
  dsimp only
  have hd : (S.group (shimuraLine (U.cyclotomic (ℓ.k.red a)))).HasDimension S.s 1 := by
    have h := S.dimension (shimuraLine (U.cyclotomic (ℓ.k.red a)))
    have hdim : Module.finrank U.C (shimuraLine (U.cyclotomic (ℓ.k.red a))) = 1 := by
      rw [shimuraLine_def]
      exact finrank_span_singleton (fun hz => one_ne_zero (congrFun hz 1))
    rwa [hdim] at h
  have hrat := planeLineDescends U (ℓ.k.red a)
  refine ⟨hd, ⟨fun h => ?_, fun h => ?_⟩, hrat⟩
  · obtain ⟨g, _, hg, _⟩ := ordinary_tate_quotient S _ h
    rw [hg]
    simp only [planeZp]
    exact planeSpanDefined U.rational (fun i => algebraMap ℤ_[p] ℚ_[p] (g.val i 0))
  · obtain ⟨z, hz⟩ := hrat.mp h
    have hq : U.cyclotomic (ℓ.k.red a) = U.rational z :=
      (congrArg U.cyclotomic hz.symm).trans (RingHom.congr_fun (cyclotomic_residue U).2.1 z)
    rw [hq] at hd ⊢
    exact planeOrdinaryRational (lt_trans (by decide : 1 < 2) hp) S z hd

/-- Paper: Complete Proposition IV.2.9.3.1, p. 440. The complementary
case has no geometric étale part. -/
theorem supersingular_iff_nonrational (hp : 2 < p) (S : SWClassification U) (a : disc[ℓ]) :
    S.Supersingular (shimuraLine (U.cyclotomic (ℓ.k.red a))) ↔
      ℓ.k.red a ∉ Set.range (algebraMap ℚ_[p] ℓ.k.E) := by
  let V := shimuraLine (U.cyclotomic (ℓ.k.red a))
  obtain ⟨hdim, hOrd, hRat⟩ := ordinary_iff_rational hp S a
  have h := hOrd.trans hRat
  constructor
  · intro hs hr
    obtain ⟨e⟩ := (h.mpr hr).2
    let i : Fin p := ⟨0, by omega⟩
    let j : Fin p := ⟨1, by omega⟩
    have hzero (x : {x : (S.group V).pts S.s // p • x = 0}) :
        x = ⟨0, nsmul_zero _⟩ := Subtype.ext (hs.2 x.val x.property)
    have he := congrArg e ((hzero (e.symm i)).trans (hzero (e.symm j)).symm)
    rw [e.apply_symm_apply, e.apply_symm_apply] at he
    exact Nat.zero_ne_one (congrArg Fin.val he)
  · intro hn
    obtain hs | ho := (S.group V).pTorsion_card_dichotomy S.s hdim
    · exact ⟨hdim, hs⟩
    · exact (hn (h.mp ⟨hdim, ho⟩)).elim

section FieldsOfDefinition

private theorem line_relation {C : Type} [Field C] {a : C} {x : Fin 2 → C}
    (hx : x ∈ shimuraLine a) : x 0 = a * x 1 := by
  rw [shimuraLine_def, Submodule.mem_span_singleton] at hx
  obtain ⟨c, rfl⟩ := hx
  change c * a = a * (c * 1)
  rw [mul_one, mul_comm]

private theorem map_lineGenerator {E C : Type} [Field E] [Field C]
    (f : E →+* C) (a : E) : f ∘ (![a, 1] : Fin 2 → E) = ![f a, 1] := by
  funext j
  fin_cases j
  · rfl
  · exact f.map_one

private theorem shimuraLine_defined_iff {E C : Type} [Field E] [Field C] (f : E →+* C) (a : C) :
    FlagDefinedOver f (shimuraLine a) ↔ a ∈ Set.range f := by
  rw [flagDefinedOver_iff]
  constructor
  · rintro ⟨V, hV⟩
    by_contra hn
    have hz (x : Fin 2 → E) (hx : x ∈ V) : f ∘ x = 0 := by
      have hm : f ∘ x ∈ shimuraLine a := by
        rw [← hV, extendFlag]
        exact Submodule.subset_span ⟨x, hx, rfl⟩
      have he : f (x 0) = a * f (x 1) := line_relation hm
      by_cases h1 : x 1 = 0
      · have h₀ : f (x 0) = 0 := by rw [he, h1, map_zero, mul_zero]
        funext j
        fin_cases j
        · exact h₀
        · exact (congrArg f h1).trans f.map_zero
      · apply False.elim
        refine hn ⟨x 0 / x 1, ?_⟩
        rw [map_div₀, he, mul_div_cancel_right₀ _ ((map_ne_zero f).2 h1)]
    have hbot : extendFlag f V ≤ ⊥ := by
      rw [extendFlag]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, hx, rfl⟩
      exact (Submodule.mem_bot C).mpr (hz x hx)
    rw [hV, shimuraLine_def, Submodule.span_singleton_le_iff_mem, Submodule.mem_bot] at hbot
    exact one_ne_zero (congrFun hbot 1)
  · rintro ⟨b, rfl⟩
    refine ⟨shimuraLine b, ?_⟩
    rw [extendFlag, shimuraLine_def, shimuraLine_def]
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      refine Submodule.mem_span_singleton.mpr ⟨f c, ?_⟩
      funext i
      have h := congrFun (map_lineGenerator f b) i
      change f c * (![f b, 1] : Fin 2 → C) i = f (c * (![b, 1] : Fin 2 → E) i)
      rw [map_mul, ← h]
      rfl
    · rw [Submodule.span_singleton_le_iff_mem, ← map_lineGenerator f b]
      exact Submodule.subset_span ⟨_, Submodule.mem_span_singleton_self _, rfl⟩

private theorem firstDivision_line_rational_iff (U : ShimuraUntilt ℓ) (a : disc[ℓ]) :
    FlagDefinedOver U.rational (shimuraLine (U.cyclotomic (ℓ.k.red a))) ↔
      ℓ.k.red a ∈ Set.range (algebraMap ℚ_[p] ℓ.k.E) := by
  rw [shimuraLine_defined_iff]
  have hcomm (x : ℚ_[p]) :
      U.rational x = U.cyclotomic (algebraMap ℚ_[p] ℓ.k.E x) :=
    congrArg U.embed (ℓ.k.ι.commutes x).symm
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, U.cyclotomic.injective ((hcomm x).symm.trans hx)⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, (hcomm x).trans (congrArg U.cyclotomic hx)⟩

private theorem firstDivision_q_primitive (U : ShimuraUntilt ℓ) :
    IsPrimitiveRoot (U.cyclotomic (ℓ.k.red q[ℓ])) p := by
  let y := (1 + ℓ.cyclo.h)
  have hv : ℓ.k.ι (ℓ.k.red q[ℓ]) = (ℓ.leg.tower.ι 1 y : ℂ_[p]) := by
    rw [ℓ.k.embedding]
    have hd := RingHom.congr_fun (ℓ.leg.d.induced 1) y
    change ℓ.leg.d.ε 1 q[ℓ] = ℓ.leg.d.toPlus (ℓ.leg.J.i 1 y) at hd
    rw [hd, ℓ.leg.d.reduces, ← RingHom.comp_apply, ℓ.leg.J.theta_i]
  have h := ℓ.cyclo.primitive 1
  rw [pow_one] at h
  have h' := h.map_of_injective
    (f := (𝓞_ℂ_[p]).subtype) (Subtype.val_injective : Function.Injective (𝓞_ℂ_[p]).subtype)
  change IsPrimitiveRoot (U.embed (ℓ.k.ι (ℓ.k.red q[ℓ]))) p
  rw [hv]
  exact h'.map_of_injective U.embed.injective

private theorem firstDivision_q_nonrational (U : ShimuraUntilt ℓ) (hp : 2 < p) :
    U.cyclotomic (ℓ.k.red q[ℓ]) ∉ Set.range U.rational := by
  rintro ⟨x, hx⟩
  have hζ := firstDivision_q_primitive U
  rw [← hx] at hζ
  have hxpr := (IsPrimitiveRoot.map_iff_of_injective U.rational.injective).mp hζ
  have hir := TauCeti.irreducible_cyclotomic_prime_pow_ratPadic p 1
  rw [pow_one] at hir
  have hdeg := congrArg Polynomial.natDegree (hxpr.minpoly_eq_cyclotomic_of_irreducible hir)
  rw [minpoly.eq_X_sub_C', Polynomial.natDegree_X_sub_C, Polynomial.natDegree_cyclotomic,
    Nat.totient_prime (Fact.out : Nat.Prime p)] at hdeg
  omega

end FieldsOfDefinition

/-- Paper: Complete Proposition IV.2.9.3.1, p. 440. The two explicit
points, both cyclotomic and only the first rational. Deviation: E-056,
q=1−h in the parameter of III.1.2.2.5. -/
theorem zero_and_q (hp : 2 < p) (S : SWClassification U) :
    let ζ := U.cyclotomic (ℓ.k.red q[ℓ])
    ζ ∉ Set.range U.rational ∧
    FlagDefinedOver U.cyclotomic (shimuraLine 0) ∧
    FlagDefinedOver U.cyclotomic (shimuraLine ζ) ∧
    FlagDefinedOver U.rational (shimuraLine 0) ∧
    ¬ FlagDefinedOver U.rational (shimuraLine ζ) ∧
    S.Ordinary (shimuraLine 0) ∧ S.Supersingular (shimuraLine ζ) := by
  dsimp only
  have hn := firstDivision_q_nonrational U hp
  have hq : ℓ.k.red q[ℓ] ∉ Set.range (algebraMap ℚ_[p] ℓ.k.E) := fun h =>
    hn ((shimuraLine_defined_iff U.rational _).mp ((firstDivision_line_rational_iff U q[ℓ]).mpr h))
  have hzero : FlagDefinedOver U.rational (shimuraLine 0) :=
    (shimuraLine_defined_iff U.rational 0).mpr ⟨0, map_zero _⟩
  refine ⟨hn, (shimuraLine_defined_iff U.cyclotomic 0).mpr ⟨0, map_zero _⟩,
    (shimuraLine_defined_iff U.cyclotomic _).mpr (Set.mem_range_self _), hzero,
    mt (shimuraLine_defined_iff U.rational _).mp hn, ?_, ?_⟩
  · have h := (ordinary_iff_rational hp S (0 : disc[ℓ])).2.1
    rw [map_zero, map_zero] at h
    exact h.mpr hzero
  · exact (supersingular_iff_nonrational hp S q[ℓ]).mpr hq


/-- Paper: Complete IV.2.9.3, p. 440. Choose independently at finitely
many distinct odd primes on one free module. The Hodge tuple stays
(1,0) even when the reduction changes. Deviation: E-056, q=1−h. -/
theorem simultaneous_reductions {I : Type} [Finite I] (r : I → ℕ)
    [∀ i, Fact (r i).Prime] (odd : ∀ i, 2 < r i) (distinct : Function.Injective r)
    (l : ∀ i, FirstDivision M (r i)) (U : ∀ i, ShimuraUntilt (l i))
    (S : ∀ i, SWClassification (U i)) (ss : I → Bool) :
    ∃ (X : Shtuka.{0,0,0,0} M.G ℤ₀ 2) (e : Module.Basis (Fin 2) S₀ X.carrier),
      (∀ x, (∀ i, x ≠ x₁[l i]) → EdgeMatrix (X := X) e x 1) ∧
      ∀ i, let a := if ss i then q[l i] else 0
           let V := shimuraLine ((U i).cyclotomic ((l i).k.red a))
           PlaneEdge (l i) a (X := X) e ∧ hodgeType X (l i).hw 0 = ![1,0] ∧
             (if ss i then (S i).Supersingular V else (S i).Ordinary V) := by
  classical
  let a (i : I) : disc[l i] := if ss i then q[l i] else 0
  let x₀ (i : I) : PunctureIndex ℚ ℚ := x₁[l i]
  let Mat (x : PunctureIndex ℚ ℚ) :=
    GL (Fin 2) (PuncturedDivisionDisc M.G x.v x.w ℤ₀ (x.level + 1))
  let A : (shtukaDiagram M.G ℤ₀).GLProd 2 := fun x =>
    if h : ∃ i, x₀ i = x then
      Eq.mp (congrArg Mat h.choose_spec) (firstPlaneUnit (l h.choose) (a h.choose))
    else 1
  have hidx : Function.Injective x₀ := by
    intro i j hij
    apply distinct
    exact (l i).norm.symm.trans ((congrArg (fun x : PunctureIndex ℚ ℚ => x.v.asIdeal.absNorm)
      hij).trans (l j).norm)
  have hA (i : I) : A (x₀ i) = firstPlaneUnit (l i) (a i) := by
    have hi : ∃ j, x₀ j = x₀ i := ⟨i, rfl⟩
    have ht (j : I) (hj : j = i) (e : x₀ j = x₀ i) :
        Eq.mp (congrArg Mat e) (firstPlaneUnit (l j) (a j)) =
          firstPlaneUnit (l i) (a i) := by
      subst j
      rfl
    simpa only [A, dite_eq_left hi] using ht _ (hidx hi.choose_spec) hi.choose_spec
  obtain ⟨X, e, he⟩ := freePlaneEdges M A
  refine ⟨X, e, ?_, ?_⟩
  · intro x hx
    have hnot : ¬ ∃ i, x₀ i = x := fun ⟨i, hi⟩ => hx i hi.symm
    simpa only [A, dite_eq_right hnot, Units.val_one] using he x
  · intro i
    have hplane : PlaneEdge (l i) (a i) (X := X) e := by
      rw [PlaneEdge, ← firstPlaneUnit_val, ← hA]
      exact he (x₀ i)
    obtain ⟨b⟩ := hodgeReduction_exists (l i).k X
    refine ⟨hplane, (firstPlane_filtration (a i) X e hplane b).1, ?_⟩
    cases hs : ss i
    · simpa only [a, hs, Bool.false_eq_true, ite_false, map_zero] using
        (zero_and_q (odd i) (S i)).2.2.2.2.2.1
    · simpa only [a, hs, ite_true] using (zero_and_q (odd i) (S i)).2.2.2.2.2.2

section PlaneWitness

-- Reduction modulo the completion ideal can be computed before completion.
private theorem planeCompletionApprox {A B : Type} [CommRing A] [CommRing B]
    (p : ℕ) (f : A →+* B) (t : A) (hc : IsPeriodCompletion p (Ideal.span {t}) f) (x : B) :
    ∃ (n : ℕ) (a : A), x * (p : B) ^ n - f a ∈ Ideal.span {f t} := by
  let L := Localization.Away (p : A)
  let i := algebraMap A L
  let I := (Ideal.span {t}).map i
  have hI : I = Ideal.span {i t} := by simp only [I, Ideal.map_span, Set.image_singleton]
  have fg : I.FG := hI.symm ▸ Submodule.fg_span_singleton _
  obtain ⟨e, he⟩ := hc
  let j := e.toRingHom.comp (algebraMap L (AdicCompletion I L))
  have hj (a : A) : j (i a) = f a := by
    simp only [j, RingHom.comp_apply, AdicCompletion.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply]
    exact he a
  obtain ⟨y, rfl⟩ := e.surjective x
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ I y)
  have hmem : y - algebraMap L (AdicCompletion I L) z ∈
      I.map (algebraMap L (AdicCompletion I L)) := by
    rw [← AdicCompletion.ker_evalOneₐ_eq_map I fg, RingHom.mem_ker]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, AdicCompletion.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, AdicCompletion.evalOneₐ_of, hz, sub_self]
  have hm : e y - j z ∈ Ideal.span {f t} := by
    have h := Ideal.mem_map_of_mem e.toRingHom hmem
    have hmap : I.map j = Ideal.span {f t} := by
      rw [hI, Ideal.map_span, Set.image_singleton, hj]
    rw [Ideal.map_map, map_sub] at h
    rw [← hmap]
    exact h
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (p : A) z
  have hjz := congrArg j ha
  rw [map_mul, map_pow, map_natCast, map_natCast, hj] at hjz
  refine ⟨n, a, ?_⟩
  rw [← hjz, ← sub_mul]
  exact Ideal.mul_mem_right _ _ hm

private theorem planeTestKernel (Z : LegTest p) {C : Type} [Field C]
    (r : Z.R →+* C) (i : Z.O →+* C) (hi : Function.Injective i)
    (h : r.comp Z.inc = i.comp (WittVector.fontaineTheta Z.O p)) :
    RingHom.ker r = Ideal.span {Z.inc Z.ξ} := by
  have hker (x) : r (Z.inc x) = 0 ↔ x ∈ Ideal.span {Z.ξ} := by
    rw [← RingHom.comp_apply, h, RingHom.comp_apply, map_eq_zero_iff _ hi,
      ← RingHom.mem_ker, Z.kernel]
  have hle : Ideal.span {Z.inc Z.ξ} ≤ RingHom.ker r :=
    (Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr
      ((hker _).mpr (Ideal.mem_span_singleton_self _)))
  refine le_antisymm (fun x hx => ?_) hle
  obtain ⟨n, a, ha⟩ := planeCompletionApprox p Z.inc Z.ξ Z.completion x
  have he := RingHom.mem_ker.mp (hle ha)
  rw [map_sub, map_mul, RingHom.mem_ker.mp hx, zero_mul, zero_sub, neg_eq_zero] at he
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ((hker a).mp he)
  have hp : IsUnit (p : Z.R) := by
    -- Use the characteristic-zero unramified coefficient field.
    have hunit := (isUnit_iff_ne_zero.mpr (WittVector.FractionRing.p_ne_zero p 𝕜[p])).map Z.unram
    rwa [map_natCast] at hunit
  rw [← Ideal.unit_mul_mem_iff_mem _ (hp.pow n), mul_comm]
  rw [map_mul] at ha
  exact (Submodule.sub_mem_iff_left _ (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))).mp ha

private theorem planeTestDVR {A K : Type} [CommRing A] [IsDomain A] [CommRing K]
    [Algebra A K] (t : A) (ht : t ≠ 0) [IsLocalization.Away t K]
    [IsAdicComplete (Ideal.span {t}) A] (hm : (Ideal.span {t}).IsMaximal) :
    IsDiscreteValuationRing A ∧ IsFractionRing A K := by
  have : IsLocalRing A := isLocalRing_of_isAdicComplete_maximal (Ideal.span {t})
  have hirr := IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal t ht
    (IsLocalRing.eq_maximalIdeal hm).symm
  have hd : IsDiscreteValuationRing A := by
    refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
      ⟨t, hirr, fun {x} hx => ?_⟩
    have hfin : FiniteMultiplicity t x := by
      apply FiniteMultiplicity.not_iff_forall.not_right.mpr
      intro h
      exact hx (IsHausdorff.haus (I := Ideal.span {t}) inferInstance x fun n => by
        simpa only [SModEq.zero, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
          Ideal.mem_span_singleton] using h n)
    obtain ⟨u, hu, hnu⟩ := hfin.exists_eq_pow_mul_and_not_dvd
    have hu' : IsUnit u := by
      rwa [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.eq_maximalIdeal hm,
        Ideal.mem_span_singleton]
    exact ⟨multiplicity t x, hu'.unit, by rw [IsUnit.unit_spec]; exact hu.symm⟩
  refine ⟨hd, ?_⟩
  exact (IsLocalization.iff_of_le_of_exists_dvd (Submonoid.powers t) (nonZeroDivisors A)
    (powers_le_nonZeroDivisors_of_noZeroDivisors ht) fun a ha => by
      obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
        (nonZeroDivisors.ne_zero ha) hirr
      exact ⟨t ^ n, ⟨n, rfl⟩, hu ▸
        (mul_dvd_right_iff_isUnit (pow_ne_zero n ht)).mpr u.isUnit⟩).mp inferInstance

private theorem planeIntegers (x : ℂ_[p]) : x ∈ 𝓞_ℂ_[p] ↔ ‖x‖ ≤ 1 := by
  rw [PadicComplex.norm_eq_norm, Valuation.norm_def, NNReal.coe_le_one, PadicComplexInt,
    Valuation.mem_valuationSubring_iff, ← Valuation.restrict_le_one_iff,
    ← map_one (Valuation.RankLeOne.hom' (PadicComplex.valued p).v)]
  exact (Valuation.RankLeOne.strictMono' (v := (PadicComplex.valued p).v)).le_iff_le.symm

private theorem planeTestSurj (Z : LegTest p) (r : Z.R →+* ℂ_[p]) (i : Z.O →+* ℂ_[p])
    (hi : ∀ x, x ∈ Set.range i ↔ ‖x‖ ≤ 1)
    (h : r.comp Z.inc = i.comp (WittVector.fontaineTheta Z.O p)) :
    Function.Surjective r := by
  intro x
  by_cases hx : x = 0
  · exact ⟨0, (map_zero r).trans hx.symm⟩
  have hp : ‖(p : ℂ_[p])‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p])]
    exact (PadicComplex.norm_extends' p (p : ℚ_[p])).trans_lt Padic.norm_p_lt_one
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr (norm_pos_iff.mpr hx)) hp
  have hsmall : ‖(p : ℂ_[p]) ^ n * x‖ ≤ 1 := by
    rw [norm_mul, norm_pow]
    exact ((lt_div_iff₀ (norm_pos_iff.mpr hx)).mp hn).le
  obtain ⟨a, ha⟩ := (hi _).mpr hsmall
  obtain ⟨w, hw⟩ := TauCeti.Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta
    (p := p) a
  have hunit : IsUnit (p : Z.R) := by
    have hu := (isUnit_iff_ne_zero.mpr (WittVector.FractionRing.p_ne_zero p 𝕜[p])).map Z.unram
    rwa [map_natCast] at hu
  let u := hunit.unit ^ n
  have hu : r u.val = (p : ℂ_[p]) ^ n := by
    rw [show u = hunit.unit ^ n from rfl, Units.val_pow_eq_pow_val, IsUnit.unit_spec, map_pow, map_natCast]
  refine ⟨u⁻¹.val * Z.inc w, ?_⟩
  apply (u.isUnit.map r).mul_left_cancel
  rw [← map_mul, ← mul_assoc, Units.mul_inv, one_mul, hu]
  exact (RingHom.congr_fun h w).trans ((congrArg i hw).trans ha)

private theorem planePeriodMaps {P : DeRhamPeriods p} (C : PeriodPoint P) :
    let r := P.res.toRingHom.comp C.plus.symm.toRingHom
    let i := (algebraMap 𝓞_ℂ_[p] ℂ_[p]).comp C.integers.symm.toRingHom
    r.comp C.test.inc = i.comp (WittVector.fontaineTheta C.test.O p) ∧
      Ideal.span {C.plus (P.inc P.ξ)} = Ideal.span {C.test.inc C.test.ξ} := by
  let : Fact (¬ IsUnit (p : 𝓞_ℂ_[p])) := ⟨period_prime_nonunit p⟩
  have := P.complete
  let e := P.witt.trans (WittVector.mapEquiv (PreTilt.mapEquiv p C.integers))
  have he (x) : e x = WittVector.map (PreTilt.map p C.integers.toRingHom) (P.witt x) := by
    have hm : (PreTilt.mapEquiv p C.integers).toRingHom = PreTilt.map p C.integers.toRingHom :=
      RingHom.ext (PreTilt.mapEquiv_apply C.integers)
    simp only [RingEquiv.toRingHom_eq_coe] at hm
    simp only [e, RingEquiv.trans_apply, WittVector.mapEquiv_apply, hm, RingEquiv.toRingHom_eq_coe]
  have hθ (x) : WittVector.fontaineTheta C.test.O p (e x) = C.integers (P.θ x) := by
    rw [he, WittVector.theta_natural, P.theta_spec]
    rfl
  have hinc (x) : C.test.inc (e x) = C.plus (P.inc x) := by rw [he, C.witt]
  constructor
  · apply RingHom.ext
    intro w
    obtain ⟨x, rfl⟩ := e.surjective w
    change P.res (C.plus.symm (C.test.inc (e x))) =
      (C.integers.symm (WittVector.fontaineTheta C.test.O p (e x)) : ℂ_[p])
    rw [hinc, hθ, C.plus.symm_apply_apply, C.integers.symm_apply_apply, P.reduce_inc]
  · have hk : (RingHom.ker (WittVector.fontaineTheta C.test.O p)).comap e.toRingHom =
        Ideal.span {P.ξ} := by
      rw [← P.ker_theta]
      ext x
      rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker]
      change WittVector.fontaineTheta C.test.O p (e x) = 0 ↔ _
      rw [hθ, map_eq_zero_iff _ C.integers.injective]
    have hh := Ideal.map_comap_of_surjective e.toRingHom e.surjective
      (RingHom.ker (WittVector.fontaineTheta C.test.O p))
    rw [hk, C.test.kernel, Ideal.map_span, Set.image_singleton] at hh
    rw [← hinc]
    simpa only [Ideal.map_span, Set.image_singleton, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe] using congrArg (Ideal.map C.test.inc) hh

private theorem planeUntilt (ℓ : FirstDivision M p) : Nonempty (ShimuraUntilt ℓ) := by
  let Z := ℓ.C.test
  let r := ℓ.P.res.toRingHom.comp ℓ.C.plus.symm.toRingHom
  let i := (algebraMap 𝓞_ℂ_[p] ℂ_[p]).comp ℓ.C.integers.symm.toRingHom
  have hi : Function.Injective i := (PadicComplexInt.integers p).hom_inj.comp
    ℓ.C.integers.symm.injective
  have hrange (x : ℂ_[p]) : x ∈ Set.range i ↔ ‖x‖ ≤ 1 := by
    rw [← planeIntegers]
    constructor
    · rintro ⟨y, rfl⟩
      exact (ℓ.C.integers.symm y).property
    · intro hx
      refine ⟨ℓ.C.integers ⟨x, hx⟩, ?_⟩
      exact congrArg (algebraMap 𝓞_ℂ_[p] ℂ_[p]) (ℓ.C.integers.symm_apply_apply _)
  obtain ⟨hθ, he⟩ := planePeriodMaps ℓ.C
  have hk := planeTestKernel Z r i hi hθ
  have hs := planeTestSurj Z r i hrange hθ
  have : IsDomain Z.K := Function.Injective.isDomain ℓ.C.field.symm ℓ.C.field.symm.injective
  have hinj : Function.Injective (algebraMap Z.R Z.K) := by
    apply IsLocalization.injectiveₛ (M := Submonoid.powers (Z.inc Z.ξ))
    rintro _ ⟨n, rfl⟩
    exact Z.parameter.pow n
  have : IsDomain Z.R := Function.Injective.isDomain _ hinj
  have := Z.separated
  obtain ⟨hd, hf⟩ := planeTestDVR (K := Z.K) (Z.inc Z.ξ) Z.parameter.ne_zero
    (hk ▸ RingHom.ker_isMaximal_of_surjective r hs)
  refine ⟨{
    Z := Z, geom := ℓ.C.geometric, b := 𝟙 Z, C := ℂ_[p], embed := RingHom.id _,
    isometry := fun _ => rfl, integral := i, faithful := hi, plus := hrange,
    base := fun x => ?_, red := r, onto := hs, kernel := hk, theta := hθ, square := ?_,
    parameter := Ideal.span_singleton_eq_span_singleton.mp he,
    domain := inferInstance, dvr := hd, fraction := hf }⟩
  · exact congrArg (algebraMap 𝓞_ℂ_[p] ℂ_[p]) (ℓ.C.integers.symm_apply_apply x)
  · exact RingHom.ext fun x => congrArg ℓ.P.res (ℓ.C.plus.symm_apply_apply x)

private theorem planeMatrixDistinct (U : ShimuraUntilt ℓ) :
    firstPlaneMatrix ℓ 0 ≠ firstPlaneMatrix ℓ q[ℓ] := by
  intro h
  have he : -(0 : disc[ℓ]) = -q[ℓ] := congrArg (fun A => A 0 1) h
  have hq : q[ℓ] = 0 := (neg_injective he).symm
  have hne := (firstDivision_q_primitive U).ne_zero (Fact.out : p.Prime).ne_zero
  rw [hq, map_zero, map_zero] at hne
  exact hne rfl

private theorem twoPlaneEdges {r : ℕ} [Fact r.Prime] (a : FirstDivision M p)
    (b : FirstDivision M r) (hv : a.v ≠ b.v) :
    ∃ (X : Shtuka.{0,0,0,0} M.G ℤ₀ 2) (e : Module.Basis (Fin 2) S₀ X.carrier),
      PlaneEdge a 0 (X := X) e ∧ PlaneEdge b q[b] (X := X) e ∧
      ∀ x, x ≠ x₁[a] → x ≠ x₁[b] → EdgeMatrix (X := X) e x 1 := by
  classical
  have hn : x₁[b] ≠ x₁[a] := fun h => hv (congrArg PunctureIndex.v h).symm
  let A : (shtukaDiagram M.G ℤ₀).GLProd 2 := fun x =>
    if ha : x = x₁[a] then ha.symm ▸ firstPlaneUnit a 0
    else if hb : x = x₁[b] then hb.symm ▸ firstPlaneUnit b q[b] else 1
  obtain ⟨X, e, he⟩ := freePlaneEdges M A
  have ha : PlaneEdge a 0 (X := X) e := by
    rw [PlaneEdge]
    simpa only [A, dite_eq_left rfl, firstPlaneUnit_val] using he x₁[a]
  have hb : PlaneEdge b q[b] (X := X) e := by
    rw [PlaneEdge]
    simpa only [A, dite_eq_right hn, dite_eq_left rfl, dite_true, firstPlaneUnit_val] using he x₁[b]
  refine ⟨X, e, ha, hb, ?_⟩
  intro x hx hy
  simpa only [A, dite_eq_right hx, dite_eq_right hy, Units.val_one] using he x

end PlaneWitness

/-- Paper: Complete IV.2.9.3, p. 440. Test both choices on the same
global basis at 3 and 5. Deviation: E-056 for the second comparison. -/
theorem plane_examples_witness :
    letI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    ∃ (M : MultiplicativeBase) (a : FirstDivision M 3) (b : FirstDivision M 5)
      (U : ShimuraUntilt a) (V : ShimuraUntilt b) (S : SWClassification U)
      (T : SWClassification V) (X : Shtuka.{0,0,0,0} M.G ℤ₀ 2)
      (e : Module.Basis (Fin 2) S₀ X.carrier),
      let q₅ := toDivisionDisc M.G b.v b.v ℤ₀ 1 (1 + b.cyclo.h)
      a.v ≠ b.v ∧ PlaneEdge a 0 (X := X) e ∧ PlaneEdge b q₅ (X := X) e ∧
      (∀ x, x ≠ x₁[a] → x ≠ x₁[b] → EdgeMatrix (X := X) e x 1) ∧
      hodgeType X a.hw 0 = ![1,0] ∧ hodgeType X b.hw 0 = ![1,0] ∧
      firstPlaneMatrix b 0 ≠ firstPlaneMatrix b q₅ ∧
      S.Ordinary (shimuraLine 0) ∧ T.Supersingular (shimuraLine (V.cyclotomic (b.k.red q₅))) ∧
      Nonempty (HodgeReduction a.k X) ∧ Nonempty (HodgeReduction b.k X) := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨M, hM⟩ := firstDivision_exists
  obtain ⟨a⟩ := hM 3
  obtain ⟨b⟩ := hM 5
  obtain ⟨U⟩ := planeUntilt a
  obtain ⟨V⟩ := planeUntilt b
  obtain ⟨S⟩ := scholze_weinstein U
  obtain ⟨T⟩ := scholze_weinstein V
  have hv : a.v ≠ b.v := fun h => (by decide : (3 : ℕ) ≠ 5)
    (a.norm.symm.trans ((congrArg (fun v : HeightOneSpectrum ℤ₀ => v.asIdeal.absNorm) h).trans b.norm))
  obtain ⟨X, e, ha, hb, hrest⟩ := twoPlaneEdges a b hv
  obtain ⟨c⟩ := hodgeReduction_exists a.k X
  obtain ⟨d⟩ := hodgeReduction_exists b.k X
  exact ⟨M, a, b, U, V, S, T, X, e, hv, ha, hb, hrest,
    (firstPlane_filtration _ X e ha c).1, (firstPlane_filtration _ X e hb d).1,
    planeMatrixDistinct V, (zero_and_q (by decide) S).2.2.2.2.2.1,
    (zero_and_q (by decide) T).2.2.2.2.2.2, ⟨c⟩, ⟨d⟩⟩

section Adic

variable (ℓ : FirstDivision M p)
local notation "Dₚ" => LocalDisc ℚ ℚ ℓ.v ℤ₀
local notation "Dₜ" => AdicLocalRing M.G ℓ.v ℓ.v ℤ₀
local notation "tₚ" => familyDivisionFactor M.G ℓ.v ℓ.v ℤ₀ 1
local notation "δ" => IsUnit.unit (IsLocalization.Away.algebraMap_isUnit (S := Dₜ) tₚ)
local notation "J₁" => ℓ.leg.J
local notation "i₁" => PeriodEvaluation.i J₁ 1
local notation "ι" => algebraMap ℓ.leg.J.W.P (Localization.Away (i₁ tₚ))

/-- Paper: Complete Example IV.2.9.3.2, p. 440. One Frobenius
pullback moves the leg to φ(ξ). The negative elementary divisor
is recorded by left and right integral basis changes. -/
@[expose] def SingleFrobeniusPole {D : ShtukaDatum p 2}
    {A : Matrix (Fin 2) (Fin 2) Dₜ} (X : AdicMatrixExample ℓ A D) : Prop :=
  let t := ℓ.leg.J.W.φ (i₁ tₚ)
  let j := algebraMap ℓ.leg.J.W.P (Localization.Away t)
  let z := IsUnit.unit (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away t) t)
  Associated t (ℓ.leg.J.W.base (ℓ.P.φp ℓ.P.ξ)) ∧
    ∃ (f : Localization.Away (i₁ tₚ) →+* Localization.Away t)
      (U V : GL (Fin 2) ℓ.leg.J.W.P),
      f.comp ι = j.comp ℓ.leg.J.W.φ.toRingHom ∧
      A.map (f.comp X.B.extend) =
        (map j U).val * !![z⁻¹.val, 0; 0, 1] * (map j V).val

section AdicMatrixProofs

open TauCeti
local notation "𝕜" => AlgebraicClosure (ZMod p)
local notation "W" => WittVector p 𝕜
local notation "K" => FractionRing W
local notation "Φ₀" => WittVector.FractionRing.frobenius p 𝕜

private theorem adicMatrix_exists (B : (adicShtukaDiagram M.G ℤ₀).GLProd 2) :
    ∃ (Y : AdicShtuka.{0,0,0,0} M.G ℤ₀ 2) (e : Module.Basis (Fin 2) S₀ Y.carrier),
      ∀ (x : PlaceIndex ℚ ℚ) j,
        Y.adicComp x.v x.w x.liesOver (PullbackModule.tmul _ 1 (e j)) =
          ∑ i, PullbackModule.tmul _ ((B x).val i j) (e i) := by
  let D := adicShtukaDiagram M.G ℤ₀
  let Y := (adicShtukaEquivModuli M.G ℤ₀ 2).inverse.obj ((D.actionToModuli 2).obj ⟨B⟩)
  refine ⟨Y, Pi.basisFun S₀ (Fin 2), ?_⟩
  intro x j
  change D.matrixCompEquiv 2 B x (PullbackModule.tmul (D.sMap x) 1 (Pi.basisFun S₀ (Fin 2) j)) =
    ∑ i, PullbackModule.tmul (D.iMap x) ((B x).val i j) (Pi.basisFun S₀ (Fin 2) i)
  exact freeMatrixColumn D B x j

private theorem tmul_one_column {A R : Type} [CommRing A] [CommRing R]
    {N : Type} [AddCommGroup N] [Module A N] (f : A →+* R) (e : Fin 2 → N) (j : Fin 2) :
    ∑ i, PullbackModule.tmul f ((1 : Matrix (Fin 2) (Fin 2) R) i j) (e i) =
      PullbackModule.tmul f 1 (e j) := by
  classical
  have hzero (x : N) : PullbackModule.tmul f 0 x = 0 := by
    rw [← zero_mul (1 : R), ← PullbackModule.smul_tmul, zero_smul]
  rw [Finset.sum_eq_single j, Matrix.one_apply_eq]
  · intro i _ hi
    rw [Matrix.one_apply_ne hi, hzero]
  · exact fun h => False.elim (h (Finset.mem_univ _))

private theorem adic_rank_two_realization (g : GL (Fin 2) Dₜ) :
    ∃ (D : ShtukaDatum p 2) (X : AdicMatrixExample ℓ g.val D),
      D.μ = ![1, 0] ∧ (X.reduce.comp X.B.extend) (δ⁻¹).val = (p : K)⁻¹ := by
  classical
  obtain ⟨D₁, X₁, _⟩ := tate_line_and_dual ℓ
  let x₀ : PlaceIndex ℚ ℚ := ⟨ℓ.v, ℓ.v, ℓ.leg.tower.hw⟩
  let Mat (x : PlaceIndex ℚ ℚ) := GL (Fin 2) (AdicLocalRing M.G x.v x.w ℤ₀)
  let B : (adicShtukaDiagram M.G ℤ₀).GLProd 2 := fun x =>
    if h : x₀ = x then Eq.mp (congrArg Mat h) g else 1
  obtain ⟨Y, e, he⟩ := adicMatrix_exists B
  let a : AdicExtensionAt Y.toShtuka ℓ.v ℓ.v ℓ.leg.tower.hw :=
    ⟨Y.adicComp ℓ.v ℓ.v ℓ.leg.tower.hw, fun _ => rfl⟩
  have hmat (j : Fin 2) :
      a.adicComp (PullbackModule.tmul _ 1 (e j)) = ∑ i, PullbackModule.tmul _ (g.val i j) (e i) := by
    have hB : B x₀ = g := by
      simp only [B, dite_eq_left rfl]
      rfl
    have h := he x₀ j
    rw [hB] at h
    exact h
  obtain ⟨F⟩ := specializeFrobenius J₁ a
  obtain ⟨L⟩ := cyclicFactors_exist J₁
  obtain ⟨Cyc⟩ := specializeOrdinary L F
  let ρ := X₁.reduce.comp F.extend
  let D : ShtukaDatum p 2 :=
    { b := map ρ g
      μ := ![1, 0]
      dominant := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> first | decide | contradiction }
  let X : AdicMatrixExample ℓ g.val D :=
    { X := Y.toShtuka
      e := e
      elsewhere := by
        rintro ⟨v, w, hw, k⟩ hv j
        let x : PlaceIndex ℚ ℚ := ⟨v, w, hw⟩
        let s := canonicalLocalGround M.ground hw
        have hn : x₀ ≠ x := fun h => hv (congrArg PlaceIndex.v h).symm
        have hcol := he x j
        rw [show (B x).val = 1 by simp only [B, dite_eq_right hn, Units.val_one],
          tmul_one_column] at hcol
        change restrictAdicComparison _ _ s _ (Y.adicComp v w hw) k
            (PullbackModule.tmul _ 1 (PullbackModule.tmul _ 1 (e j))) = _
        rw [restrictAdicComparison_tmul, map_one, mul_one]
        change PullbackModule.congr _ _
          (PullbackModule.compEquiv _ _ _ (PullbackModule.tmul _ 1
            (Y.adicComp v w hw (PullbackModule.tmul _ 1 (e j))))) = _
        rw [hcol, PullbackModule.compEquiv_tmul, map_one, mul_one, PullbackModule.congr_tmul]
        exact (tmul_one_column _ e j).symm
      a := a
      matrix := hmat
      B := F
      bkf := by
        intro j
        refine (F.matrix (e j)).trans ((congrArg F.target (hmat j)).trans ?_)
        refine (map_sum F.target _ _).trans (Finset.sum_congr rfl ?_)
        intro i _
        let l := legMap M.G (canonicalLocalGround M.ground ℓ.leg.tower.hw) ℤ₀
          (algebraMap Dₚ Dₜ) 0
        have hs := PullbackModule.smul_tmul l (g.val i j) 1 (e i)
        rw [mul_one] at hs
        change F.target (PullbackModule.tmul l (g.val i j) (e i)) = _
        refine (congrArg F.target hs.symm).trans ((F.target.map_smulₛₗ _ _).trans ?_)
        refine (congrArg (fun x => F.extend (g.val i j) • x) (F.target_tmul (e i))).trans ?_
        rw [PullbackModule.smul_tmul, mul_one]
        rfl
      res := X₁.res
      residue_frob := X₁.residue_frob
      residue_ker := X₁.residue_ker
      zero := X₁.zero
      prime := X₁.prime
      reduce := X₁.reduce
      comm := X₁.comm
      residue := rfl
      factors := L
      cyclic := Cyc }
  refine ⟨D, X, rfl, ?_⟩
  have hδ : F.extend (δ).val = ι (i₁ tₚ) :=
    (congrArg F.extend (IsUnit.unit_spec _)).trans (RingHom.congr_fun F.extend_eq _)
  have hδp : ρ (δ).val = (p : K) := by
    change X₁.reduce (F.extend (δ).val) = _
    rw [hδ]
    exact (RingHom.congr_fun X₁.comm _).trans (by rw [RingHom.comp_apply, X₁.prime, map_natCast])
  have hmul : ρ (δ).val * ρ (δ⁻¹).val = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  rw [hδp] at hmul
  change ρ (δ⁻¹).val = _
  have hp : (p : K) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hmul
    exact zero_ne_one hmul
  exact mul_left_cancel₀ hp (hmul.trans (mul_inv_cancel₀ hp).symm)

private theorem adic_frob_localization {A : Matrix (Fin 2) (Fin 2) Dₜ} {D : ShtukaDatum p 2}
    (X : AdicMatrixExample ℓ A D) :
    let t := (J₁).W.φ (i₁ tₚ)
    let j := algebraMap (J₁).W.P (Localization.Away t)
    let z := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away t) t).unit
    ∃ f : Localization.Away (i₁ tₚ) →+* Localization.Away t,
      f.comp ι = j.comp (J₁).W.φ.toRingHom ∧
        (f.comp X.B.extend) (δ⁻¹).val = z⁻¹.val := by
  dsimp only
  let t := (J₁).W.φ (i₁ tₚ)
  let j := algebraMap (J₁).W.P (Localization.Away t)
  let z := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away t) t).unit
  let φ := (J₁).W.φ.toRingHom
  have : IsLocalization.Away (φ (i₁ tₚ)) (Localization.Away t) :=
    inferInstanceAs (IsLocalization.Away t (Localization.Away t))
  let f := IsLocalization.Away.map (Localization.Away (i₁ tₚ)) (Localization.Away t) φ (i₁ tₚ)
  have hf : f.comp ι = j.comp φ := by
    apply RingHom.ext
    intro x
    exact IsLocalization.Away.map_eq φ (i₁ tₚ) (Localization.Away (i₁ tₚ))
      (Localization.Away t) x
  have hδ : X.B.extend (δ).val = ι (i₁ tₚ) :=
    (congrArg X.B.extend (IsUnit.unit_spec _)).trans (RingHom.congr_fun X.B.extend_eq _)
  refine ⟨f, hf, ?_⟩
  have hm : (f.comp X.B.extend) (δ).val = z.val := by
    rw [RingHom.comp_apply, hδ]
    exact (RingHom.congr_fun hf _).trans (IsUnit.unit_spec _).symm
  have hu : (f.comp X.B.extend) (δ).val * (f.comp X.B.extend) (δ⁻¹).val = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  rw [hm] at hu
  exact z.isUnit.mul_left_cancel (hu.trans (Units.mul_inv z).symm)

private theorem first_parameter_frobenius_associated :
    Associated (ℓ.leg.J.W.φ (i₁ tₚ)) (ℓ.leg.J.W.base (ℓ.P.φp ℓ.P.ξ)) := by
  have := ℓ.P.complete
  let O := 𝓞_ℂ_[p]
  let : Fact (¬ IsUnit (p : O)) := ⟨period_prime_nonunit p⟩
  let a := (_root_.frobeniusEquiv _ p).symm ℓ.cyclo.roots
  let S := PreTilt O p
  let c : WittVector p S := ∑ j ∈ Finset.range p, WittVector.teichmuller p a ^ j
  let f : S →+* ModP O p := PreTilt.coeff 0
  have ha : a.untilt = ℓ.leg.tower.ι 1 (1 + ℓ.cyclo.h) := by
    simpa only [a, pow_one] using ℓ.cyclo.untilt 1
  have hprim : IsPrimitiveRoot a.untilt p := by
    rw [ha]
    simpa only [pow_one] using ℓ.cyclo.primitive 1
  have hfap : f a ^ p = 1 := by
    rw [show f a = Ideal.Quotient.mk (Ideal.span {(p : O)}) a.untilt from
      (PreTilt.mk_untilt_eq_coeff_zero a).symm, ← map_pow, hprim.pow_eq_one, map_one]
  have hc : (WittVector.map f c).IsDistinguished := by
    simp only [c, map_sum, map_pow, WittVector.map_teichmuller]
    exact WittVector.isDistinguished_sum_teichmuller_pow_of_pow_eq_one (f a) hfap
  have hcθ : ℓ.P.θ (ℓ.P.witt.symm c) = 0 := by
    rw [ℓ.P.theta_spec, ℓ.P.witt.apply_symm_apply]
    simp only [c, map_sum, map_pow, WittVector.fontaineTheta_teichmuller]
    exact hprim.geom_sum_eq_zero (Fact.out : p.Prime).one_lt
  have hξ : ℓ.P.θ ℓ.P.ξ = 0 := by
    rw [← RingHom.mem_ker, ℓ.P.ker_theta]
    exact Ideal.mem_span_singleton_self _
  have hξ₀ : f ((ℓ.P.witt ℓ.P.ξ).coeff 0) = 0 := by
    change PreTilt.coeff 0 ((ℓ.P.witt ℓ.P.ξ).coeff 0) = 0
    rw [← WittVector.mk_fontaineTheta, ← ℓ.P.theta_spec, hξ, map_zero]
  have hmem : ℓ.P.witt.symm c ∈ Ideal.span {ℓ.P.ξ} := by
    rw [← ℓ.P.ker_theta, RingHom.mem_ker]
    exact hcθ
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hmem
  have huw : WittVector.map f c =
      WittVector.map f (ℓ.P.witt ℓ.P.ξ) * WittVector.map f (ℓ.P.witt u) := by
    have h := congrArg (WittVector.map f ∘ ℓ.P.witt) hu
    simpa only [Function.comp_apply, ℓ.P.witt.apply_symm_apply, map_mul] using h
  have hc₁ : IsUnit ((WittVector.map f c).coeff 1) := WittVector.isDistinguished_iff.mp hc
  rw [huw, WittVector.mul_coeff_one_charP, WittVector.map_coeff, WittVector.map_coeff,
    WittVector.map_coeff, WittVector.map_coeff, hξ₀, zero_pow (Fact.out : p.Prime).ne_zero,
    zero_mul, zero_add] at hc₁
  have hu₀ : IsUnit ((ℓ.P.witt u).coeff 0) := by
    apply isUnit_of_map_unit f
    exact (isUnit_pow_iff (Fact.out : p.Prime).ne_zero).mp (isUnit_of_mul_isUnit_left hc₁)
  have hunit : IsUnit u := (isUnit_map_iff ℓ.P.witt u).mp
    (WittVector.isUnit_iff_isUnit_coeff_zero.mpr hu₀)
  have hA : Associated ℓ.P.ξ (ℓ.P.witt.symm c) :=
    ⟨hunit.unit, by rw [IsUnit.unit_spec, ← hu]⟩
  have hpar : i₁ tₚ = ℓ.leg.J.W.base (ℓ.P.witt.symm c) := by
    have h := cyclotomic_parameter J₁ ℓ.cyclo 0
    rw [ℓ.cyclo.factor] at h
    rw [h, show c = ∑ j ∈ Finset.range p, WittVector.teichmuller p a ^ j from rfl, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_pow, map_pow]
  have hd : ℓ.v.asIdeal.inertiaDeg ℤ = 1 := Nat.eq_one_of_mul_eq_one_left ℓ.degree
  have hφ := ℓ.leg.J.W.phi_base (ℓ.P.witt.symm c)
  change ℓ.leg.J.W.φ (ℓ.leg.J.W.base (ℓ.P.witt.symm c)) =
    ℓ.leg.J.W.base ((ℓ.P.φp ^ ℓ.v.asIdeal.inertiaDeg ℤ) (ℓ.P.witt.symm c)) at hφ
  rw [hpar, hφ, hd, pow_one]
  exact (hA.symm.map ℓ.P.φp.toRingHom).map ℓ.leg.J.W.base

private theorem matrix_mulVec_two {R : Type} [CommRing R] (a b c d : R) (x : Fin 2 → R) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) R).mulVec x =
      ![a * x 0 + b * x 1, c * x 0 + d * x 1] := by
  have h₀ : ((!![a, b; c, d] : Matrix (Fin 2) (Fin 2) R).mulVec x) 0 =
      a * x 0 + b * x 1 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rfl
  have h₁ : ((!![a, b; c, d] : Matrix (Fin 2) (Fin 2) R).mulVec x) 1 =
      c * x 0 + d * x 1 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rfl
  funext i
  fin_cases i
  · exact h₀
  · exact h₁

private theorem two_antitone {R : Type} [Preorder R] {a b : R} (h : b ≤ a) :
    Antitone (![a, b] : Fin 2 → R) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact le_rfl
  · exact h
  · exact (by decide : ¬ (1 : Fin 2) ≤ 0) hij |>.elim
  · exact le_rfl

private theorem shimura_two_dominance (ν : Fin 2 → ℚ) (h₀ : ν 0 ≤ 0)
    (h : ν 0 + ν 1 = -1) :
    (∀ k : Fin 2, ∑ i ∈ Finset.Iic k, ν i ≤ ∑ i ∈ Finset.Iic k, -((![1, 0] : Fin 2 → ℤ) i.rev : ℚ)) ∧
      ∑ i, ν i = ∑ i : Fin 2, -((![1, 0] : Fin 2 → ℤ) i.rev : ℚ) := by
  have hzero : Finset.Iic (0 : Fin 2) = {0} := by
    ext i
    fin_cases i <;> decide
  have hone : Finset.Iic (1 : Fin 2) = Finset.univ := by
    ext i
    fin_cases i <;> decide
  have hsum : ∑ i, ν i = ∑ i : Fin 2, -((![1, 0] : Fin 2 → ℤ) i.rev : ℚ) := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, h]
    change (-1 : ℚ) = -(0 : ℚ) + -(1 : ℚ)
    simp only [neg_zero, zero_add]
  refine ⟨fun k => ?_, hsum⟩
  fin_cases k
  · change ∑ i ∈ Finset.Iic (0 : Fin 2), ν i ≤
      ∑ i ∈ Finset.Iic (0 : Fin 2), -((![1, 0] : Fin 2 → ℤ) i.rev : ℚ)
    rw [hzero, Finset.sum_singleton, Finset.sum_singleton]
    change ν 0 ≤ -(0 : ℚ)
    rw [neg_zero]
    exact h₀
  · change ∑ i ∈ Finset.Iic (1 : Fin 2), ν i ≤
      ∑ i ∈ Finset.Iic (1 : Fin 2), -((![1, 0] : Fin 2 → ℤ) i.rev : ℚ)
    rw [hone, hsum]

private theorem ordinary_matrix_isocrystal (D : ShtukaDatum p 2)
    (hμ : D.μ = ![1, 0]) (hb : D.b.val = !![(p : K)⁻¹, 0; 0, 1]) :
    D.Newton ![0, -1] ∧ D.ShimuraAdmissible := by
  let ν : Fin 2 → ℚ := ![0, -1]
  have hf (x : Fin 2 → K) :
      (GeneralLinearGroup.toLin D.b).toLinearEquiv (Φ₀ ∘ x) = ![(p : K)⁻¹ * Φ₀ (x 0), Φ₀ (x 1)] := by
    change D.b.val.mulVec (Φ₀ ∘ x) = _
    rw [hb, matrix_mulVec_two]
    simp only [Function.comp_apply, zero_mul, one_mul, add_zero, zero_add]
  have hN : D.Newton ν := by
    refine ⟨two_antitone (by decide : (-1 : ℚ) ≤ 0), 1, Nat.one_pos,
      ![0, -1], (Pi.basisFun K (Fin 2)).reindex Fin.revPerm, fun i => ?_⟩
    rw [Function.iterate_one, Module.Basis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply,
      Pi.basisFun_apply, hf]
    fin_cases i
    · constructor
      · funext j
        fin_cases j <;> simp [Fin.rev]
      · change (0 : ℚ) * 1 = 0
        rw [zero_mul]
    · constructor
      · funext j
        fin_cases j <;> simp [Fin.rev]
      · change (-1 : ℚ) * 1 = -1
        rw [mul_one]
  have hm : ∑ i, D.μ i = 1 := by
    rw [hμ, Fin.sum_univ_two]
    exact add_zero _
  have hd : D.HasDegree (∑ i, D.μ i) := by
    rw [hm]
    refine ⟨1, ?_⟩
    change D.b.val.det = (p : K) ^ (-(1 : ℤ)) * algebraMap W K 1
    rw [hb, Matrix.det_fin_two]
    change (p : K)⁻¹ * 1 - 0 * 0 = _
    rw [mul_one, zero_mul, sub_zero, map_one, mul_one, zpow_neg_one]
  refine ⟨hN, hd, ν, hN, ?_⟩
  rw [hμ]
  exact shimura_two_dominance ν le_rfl (zero_add _)

private theorem frobenius_fixes_standard_basis {R : Type} [CommRing R] (f : R →+* R)
    (i : Fin 2) : (f ∘ f ∘ (Pi.single i 1 : Fin 2 → R)) = Pi.single i 1 := by
  funext j
  simp only [Function.comp_apply]
  by_cases h : j = i
  · subst j
    simp only [Pi.single_eq_same, map_one]
  · simp only [Pi.single_eq_of_ne h, map_zero]

private theorem supersingular_matrix_isocrystal (D : ShtukaDatum p 2)
    (hμ : D.μ = ![1, 0]) (hb : D.b.val = !![0, (p : K)⁻¹; 1, 0]) :
    (∀ x : Fin 2 → K, D.b.val.mulVec (Φ₀ ∘ D.b.val.mulVec (Φ₀ ∘ x)) =
      (p : K)⁻¹ • (Φ₀ ∘ Φ₀ ∘ x)) ∧
    D.Newton (fun _ => -1/2) ∧ D.IsBasic ∧ D.ShimuraAdmissible := by
  let F (x : Fin 2 → K) := (GeneralLinearGroup.toLin D.b).toLinearEquiv (Φ₀ ∘ x)
  have hf (x : Fin 2 → K) : F x = ![(p : K)⁻¹ * Φ₀ (x 1), Φ₀ (x 0)] := by
    change D.b.val.mulVec (Φ₀ ∘ x) = _
    rw [hb, matrix_mulVec_two]
    simp only [Function.comp_apply, zero_mul, one_mul, add_zero, zero_add]
  have hΦ₀ : Φ₀ (p : K)⁻¹ = (p : K)⁻¹ := by
    rw [map_inv₀, map_natCast]
  have hsquare (x : Fin 2 → K) : F (F x) = (p : K)⁻¹ • (Φ₀ ∘ Φ₀ ∘ x) := by
    rw [hf (F x), hf x]
    funext j
    fin_cases j
    · rfl
    · change Φ₀ ((p : K)⁻¹ * Φ₀ (x 1)) = (p : K)⁻¹ * Φ₀ (Φ₀ (x 1))
      rw [map_mul, hΦ₀]
  have hpow (i : Fin 2) :
      F^[2] (Pi.basisFun K (Fin 2) i) = (p : K) ^ (-1 : ℤ) • Pi.basisFun K (Fin 2) i := by
    have hfixed : (Φ₀ ∘ Φ₀ ∘ (Pi.single i 1 : Fin 2 → K)) = Pi.single i 1 :=
      frobenius_fixes_standard_basis (Φ₀).toRingHom i
    rw [Function.iterate_succ_apply', Function.iterate_one, hsquare, Pi.basisFun_apply,
      hfixed, zpow_neg_one]
  have hN : D.Newton (fun _ => -1/2) :=
    ⟨fun _ _ _ => le_rfl, 2, Nat.succ_pos _, fun _ => -1, Pi.basisFun K (Fin 2),
      fun i => ⟨hpow i, by norm_num⟩⟩
  have hm : ∑ i, D.μ i = 1 := by
    rw [hμ, Fin.sum_univ_two]
    exact add_zero _
  have hd : D.HasDegree (∑ i, D.μ i) := by
    rw [hm]
    refine ⟨-1, ?_⟩
    change D.b.val.det = (p : K) ^ (-(1 : ℤ)) * algebraMap W K (-1)
    rw [hb, Matrix.det_fin_two]
    change 0 * 0 - (p : K)⁻¹ * 1 = _
    rw [zero_mul, mul_one, zero_sub, map_neg, map_one, mul_neg, mul_one, zpow_neg_one]
  refine ⟨hsquare, hN, ⟨2, Nat.succ_pos _, -1, Pi.basisFun K (Fin 2), hpow⟩,
    hd, _, hN, ?_⟩
  rw [hμ]
  exact shimura_two_dominance (fun _ => -1/2) (by norm_num) (by norm_num)

private theorem map_matrix_two {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (a b c d : R) :
    (!![a,b;c,d] : Matrix (Fin 2) (Fin 2) R).map f = !![f a, f b; f c, f d] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private def matrixSwap (R : Type) [CommRing R] : GL (Fin 2) R :=
  GeneralLinearGroup.mk'' !![0,1;1,0] (by
    rw [Matrix.det_fin_two]
    change IsUnit ((0 : R) * 0 - 1 * 1)
    rw [zero_mul, one_mul, zero_sub]
    exact isUnit_one.neg)

private theorem matrixSwap_val (R : Type) [CommRing R] :
    (matrixSwap R).val = !![0,1;1,0] := rfl

end AdicMatrixProofs

/-- Paper: Complete Example IV.2.9.3.2 (sht:matrices2), p. 440.
The first adic matrix gives slopes (−1,0), listed in dominant order
in Newton. No identification with the comparison C(0) is asserted. -/
theorem ordinary_frobenius (hp : 2 < p) :
    let A : Matrix (Fin 2) (Fin 2) Dₜ := !![δ⁻¹.val, 0; 0, 1]
    ∃ (D : ShtukaDatum p 2) (X : AdicMatrixExample ℓ A D),
      D.μ = ![1,0] ∧ D.b.val = !![(p : Q₀[p])⁻¹, 0; 0, 1] ∧
      D.Newton ![0,-1] ∧ D.ShimuraAdmissible ∧ SingleFrobeniusPole ℓ X := by
  dsimp only
  let g : GL (Fin 2) Dₜ := GeneralLinearGroup.mk'' !![δ⁻¹.val, 0; 0, 1] (by
    rw [Matrix.det_fin_two]
    change IsUnit ((δ⁻¹).val * 1 - 0 * 0)
    rw [mul_one, zero_mul, sub_zero]
    exact (δ⁻¹).isUnit)
  have hg : g.val = !![δ⁻¹.val, 0; 0, 1] := rfl
  obtain ⟨D, X, hμ, hδ⟩ := adic_rank_two_realization ℓ g
  have hb : D.b.val = !![(p : Q₀[p])⁻¹, 0; 0, 1] := by
    let r := X.reduce.comp X.B.extend
    have hr : r (δ⁻¹).val = (p : Q₀[p])⁻¹ := hδ
    refine X.residue.trans ?_
    change g.val.map r = _
    rw [hg, map_matrix_two, hr, map_zero, map_one]
  have hN := ordinary_matrix_isocrystal D hμ hb
  refine ⟨D, X, hμ, hb, hN.1, hN.2, ?_⟩
  obtain ⟨f, hf, hδf⟩ := adic_frob_localization ℓ X
  refine ⟨first_parameter_frobenius_associated ℓ, f, 1, 1, hf, ?_⟩
  rw [map_matrix_two, hδf, map_zero, map_one, map_one, Units.val_one, Matrix.one_mul,
    Matrix.mul_one]

/-- Paper: Complete Example IV.2.9.3.2 (sht:matrices2), p. 440.
The second adic matrix squares semilinearly to p⁻¹φ², so both
slopes are −1/2 with the sign of Remark IV.2.8.1.1. -/
theorem supersingular_frobenius (hp : 2 < p) :
    let A : Matrix (Fin 2) (Fin 2) Dₜ := !![0, δ⁻¹.val; 1, 0]
    let σ := WittVector.FractionRing.frobenius p 𝕜[p]
    ∃ (D : ShtukaDatum p 2) (X : AdicMatrixExample ℓ A D),
      D.μ = ![1,0] ∧ D.b.val = !![0, (p : Q₀[p])⁻¹; 1, 0] ∧
      (∀ x : Fin 2 → Q₀[p], D.b.val.mulVec (σ ∘ D.b.val.mulVec (σ ∘ x)) =
        (p : Q₀[p])⁻¹ • (σ ∘ σ ∘ x)) ∧
      D.Newton (fun _ => -1/2) ∧ D.IsBasic ∧ D.ShimuraAdmissible ∧
      SingleFrobeniusPole ℓ X := by
  dsimp only
  let g : GL (Fin 2) Dₜ := GeneralLinearGroup.mk'' !![0, δ⁻¹.val; 1, 0] (by
    rw [Matrix.det_fin_two]
    change IsUnit ((0 : Dₜ) * 0 - (δ⁻¹).val * 1)
    rw [zero_mul, mul_one, zero_sub]
    exact (δ⁻¹).isUnit.neg)
  have hg : g.val = !![0, δ⁻¹.val; 1, 0] := rfl
  obtain ⟨D, X, hμ, hδ⟩ := adic_rank_two_realization ℓ g
  have hb : D.b.val = !![0, (p : Q₀[p])⁻¹; 1, 0] := by
    let r := X.reduce.comp X.B.extend
    have hr : r (δ⁻¹).val = (p : Q₀[p])⁻¹ := hδ
    refine X.residue.trans ?_
    change g.val.map r = _
    rw [hg, map_matrix_two, hr, map_zero, map_one]
  obtain ⟨hsq, hN, hbsc, hadm⟩ := supersingular_matrix_isocrystal D hμ hb
  refine ⟨D, X, hμ, hb, hsq, hN, hbsc, hadm, ?_⟩
  obtain ⟨f, hf, hδf⟩ := adic_frob_localization ℓ X
  refine ⟨first_parameter_frobenius_associated ℓ, f, 1, matrixSwap _, hf, ?_⟩
  rw [map_matrix_two, hδf, map_zero, map_one, map_one, Units.val_one, Matrix.one_mul]
  change _ = _ * (matrixSwap _).val.map _
  rw [matrixSwap_val, map_matrix_two, map_zero, map_one, Matrix.mul_fin_two]
  simp only [zero_mul, mul_zero, mul_one, one_mul, zero_add, add_zero]

end Adic

end Masullo.PartIV.Shtukas
