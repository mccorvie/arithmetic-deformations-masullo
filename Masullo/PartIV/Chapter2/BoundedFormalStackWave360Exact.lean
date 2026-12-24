module

public import Masullo.PartIV.Chapter2.BoundedFormalStackExact
import Masullo.PartIV.Chapter2.BoundedFormalStackWave360Exact_Imports

/-! Fixed-bound reduction and effectivity at all factors over a finite place,
for Complete Theorem IV.2.4.4.1, pp. 420–421. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open NumberField IsDedekindDomain Masullo.ADIII

section ReductionAlgebra

universe u

variable {A B : Type u} [CommRing A] [CommRing B]

private def boundedIdEquiv (M : Type u) [AddCommGroup M] [Module A M] :
    PullbackModule (RingHom.id A) M ≃ₗ[A] M :=
  TensorProduct.lid A M

private theorem boundedIdEquiv_tmul {M : Type u} [AddCommGroup M] [Module A M]
    (s : A) (x : M) :
    boundedIdEquiv M (PullbackModule.tmul (RingHom.id A) s x) = s • x :=
  TensorProduct.lid_tmul x s

private theorem boundedIdEquiv_symm_apply {M : Type u} [AddCommGroup M] [Module A M]
    (x : M) :
    (boundedIdEquiv M).symm x = PullbackModule.tmul (RingHom.id A) 1 x := by
  apply (boundedIdEquiv M).injective
  rw [LinearEquiv.apply_symm_apply, boundedIdEquiv_tmul, one_smul]

variable {φ : A →+* A} {ψ : B →+* B} {p : A →+* B}

private theorem boundedFrob_tmul {M P : Type u} [AddCommGroup M] [Module A M]
    [AddCommGroup P] [Module B P] (h : p.comp φ = ψ.comp p)
    (e : PullbackModule p M ≃ₗ[B] P) (a : B) (s : A) (x : M) :
    boundedFrobeniusBaseChangeEquiv h e
        (PullbackModule.tmul p a (PullbackModule.tmul φ s x)) =
      PullbackModule.tmul ψ (a * p s) (e (PullbackModule.tmul p 1 x)) := by
  rw [boundedFrobeniusBaseChangeEquiv_def]
  simp only [LinearEquiv.trans_apply, PullbackModule.compEquiv_tmul,
    PullbackModule.congr_tmul, PullbackModule.compEquiv_symm_tmul,
    PullbackModule.mapEquiv_tmul]

private theorem boundedDouble_ext {M Q : Type u} [AddCommGroup M] [Module A M]
    [AddCommGroup Q] [Module B Q]
    {f g : PullbackModule p (PullbackModule φ M) →ₗ[B] Q}
    (h : ∀ x, f (PullbackModule.tmul p 1 (PullbackModule.tmul φ 1 x)) =
      g (PullbackModule.tmul p 1 (PullbackModule.tmul φ 1 x))) : f = g := by
  apply PullbackModule.semilinear_ext
  intro z
  induction z using PullbackModule.inductionOn with
  | tmul s x =>
    have hs : PullbackModule.tmul φ s x = s • PullbackModule.tmul φ 1 x := by
      rw [PullbackModule.smul_tmul, mul_one]
    rw [hs, PullbackModule.tmul_smul, one_mul, ← mul_one (p s),
      ← PullbackModule.smul_tmul, map_smul, map_smul, h]
  | add x y hx hy =>
    rw [PullbackModule.tmul_add, map_add, map_add, hx, hy]

private theorem boundedFrob_postcomp {M P Q : Type u} [AddCommGroup M] [Module A M]
    [AddCommGroup P] [Module B P] [AddCommGroup Q] [Module B Q]
    (h : p.comp φ = ψ.comp p) (e : PullbackModule p M ≃ₗ[B] P) (l : P ≃ₗ[B] Q) :
    boundedFrobeniusBaseChangeEquiv h (e.trans l) =
      (boundedFrobeniusBaseChangeEquiv h e).trans (PullbackModule.mapEquiv ψ l) := by
  apply LinearEquiv.toLinearMap_injective
  apply boundedDouble_ext
  intro x
  simp only [LinearEquiv.coe_toLinearMap, boundedFrob_tmul, LinearEquiv.trans_apply,
    PullbackModule.mapEquiv_tmul]

private theorem boundedFrob_precomp {M P Q : Type u} [AddCommGroup M] [Module A M]
    [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module B Q]
    (h : p.comp φ = ψ.comp p) (l : M ≃ₗ[A] P) (e : PullbackModule p P ≃ₗ[B] Q) :
    boundedFrobeniusBaseChangeEquiv h ((PullbackModule.mapEquiv p l).trans e) =
      (PullbackModule.mapEquiv p (PullbackModule.mapEquiv φ l)).trans
        (boundedFrobeniusBaseChangeEquiv h e) := by
  apply LinearEquiv.toLinearMap_injective
  apply boundedDouble_ext
  intro x
  simp only [LinearEquiv.coe_toLinearMap, boundedFrob_tmul, LinearEquiv.trans_apply,
    PullbackModule.mapEquiv_tmul]

private theorem boundedFrob_id {M P : Type u} [AddCommGroup M] [Module A M]
    [AddCommGroup P] [Module A P] (l : M ≃ₗ[A] P) :
    boundedFrobeniusBaseChangeEquiv (φ := φ) (ψ := φ)
      (f := RingHom.id A) rfl ((boundedIdEquiv M).trans l) =
    (boundedIdEquiv (PullbackModule φ M)).trans (PullbackModule.mapEquiv φ l) := by
  apply LinearEquiv.toLinearMap_injective
  apply boundedDouble_ext
  intro x
  simp only [LinearEquiv.coe_toLinearMap, boundedFrob_tmul, LinearEquiv.trans_apply,
    RingHom.id_apply, one_mul, boundedIdEquiv_tmul, one_smul, PullbackModule.mapEquiv_tmul]

variable {t : A} {t' : B} {r N : ℕ}
variable {X Y : BoundedLocalComparison φ t r N}
variable {X' Y' : BoundedLocalComparison ψ t' r N}

private def boundedUnderlying
    (a : BoundedLocalReductionIso (φ := φ) (ψ := φ) (RingHom.id A) rfl X Y) :
    X.lattice.carrier ≃ₗ[A] Y.lattice.carrier :=
  (boundedIdEquiv X.lattice.carrier).symm.trans a.toLinearEquiv

private theorem boundedUnderlying_apply
    (a : BoundedLocalReductionIso (φ := φ) (ψ := φ) (RingHom.id A) rfl X Y)
    (x : X.lattice.carrier) :
    boundedUnderlying a x = a.toLinearEquiv (PullbackModule.tmul (RingHom.id A) 1 x) := by
  rw [boundedUnderlying, LinearEquiv.trans_apply, boundedIdEquiv_symm_apply]

private theorem boundedIso_ext {h : p.comp φ = ψ.comp p}
    {a b : BoundedLocalReductionIso p h X Y'}
    (hab : ∀ x, a.toLinearEquiv (PullbackModule.tmul p 1 x) =
      b.toLinearEquiv (PullbackModule.tmul p 1 x)) : a = b := by
  have he : a.toLinearEquiv = b.toLinearEquiv := by
    apply LinearEquiv.toLinearMap_injective
    apply PullbackModule.semilinear_ext
    exact hab
  cases a
  cases b
  cases he
  rfl

private theorem boundedUnderlying_trans
    (a : BoundedLocalReductionIso (φ := φ) (ψ := φ) (RingHom.id A) rfl X Y) :
    (boundedIdEquiv X.lattice.carrier).trans (boundedUnderlying a) = a.toLinearEquiv := by
  apply LinearEquiv.ext
  intro x
  simp only [boundedUnderlying, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

private theorem boundedUnderlying_forward
    (a : BoundedLocalReductionIso (φ := φ) (ψ := φ) (RingHom.id A) rfl X Y) :
    (boundedUnderlying a).toLinearMap.comp X.forward =
      Y.forward.comp (PullbackModule.mapEquiv φ (boundedUnderlying a)).toLinearMap := by
  have hc := a.forward_comm
  rw [← boundedUnderlying_trans a, boundedFrob_id] at hc
  apply LinearMap.ext
  intro x
  have hx := DFunLike.congr_fun hc (PullbackModule.tmul (RingHom.id A) 1 x)
  simpa only [LinearMap.comp_apply, PullbackModule.map_tmul,
    LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, boundedIdEquiv_tmul, one_smul] using hx

private theorem boundedUnderlying_backward
    (a : BoundedLocalReductionIso (φ := φ) (ψ := φ) (RingHom.id A) rfl X Y) :
    (PullbackModule.mapEquiv φ (boundedUnderlying a)).toLinearMap.comp X.backward =
      Y.backward.comp (boundedUnderlying a).toLinearMap := by
  have hc := a.backward_comm
  rw [← boundedUnderlying_trans a, boundedFrob_id] at hc
  apply LinearMap.ext
  intro x
  have hx := DFunLike.congr_fun hc (PullbackModule.tmul (RingHom.id A) 1 x)
  simpa only [LinearMap.comp_apply, PullbackModule.map_tmul,
    LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, boundedIdEquiv_tmul, one_smul] using hx

private def boundedIsoOfEquiv (l : X.lattice.carrier ≃ₗ[A] Y.lattice.carrier)
    (hf : l.toLinearMap.comp X.forward = Y.forward.comp (PullbackModule.mapEquiv φ l).toLinearMap)
    (hb : (PullbackModule.mapEquiv φ l).toLinearMap.comp X.backward =
      Y.backward.comp l.toLinearMap) :
    BoundedLocalReductionIso (φ := φ) (ψ := φ) (RingHom.id A) rfl X Y where
  toLinearEquiv := (boundedIdEquiv X.lattice.carrier).trans l
  divisionFactor_eq := rfl
  forward_comm := by
    rw [boundedFrob_id]
    apply PullbackModule.semilinear_ext
    intro x
    simpa only [LinearMap.comp_apply, PullbackModule.map_tmul,
      LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, boundedIdEquiv_tmul, one_smul]
      using DFunLike.congr_fun hf x
  backward_comm := by
    rw [boundedFrob_id]
    apply PullbackModule.semilinear_ext
    intro x
    simpa only [LinearMap.comp_apply, PullbackModule.map_tmul,
      LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, boundedIdEquiv_tmul, one_smul]
      using DFunLike.congr_fun hb x

private theorem boundedIsoOfEquiv_apply (l : X.lattice.carrier ≃ₗ[A] Y.lattice.carrier)
    (hf : l.toLinearMap.comp X.forward = Y.forward.comp (PullbackModule.mapEquiv φ l).toLinearMap)
    (hb : (PullbackModule.mapEquiv φ l).toLinearMap.comp X.backward =
      Y.backward.comp l.toLinearMap) (x : X.lattice.carrier) :
    (boundedIsoOfEquiv l hf hb).toLinearEquiv (PullbackModule.tmul (RingHom.id A) 1 x) = l x := by
  simp only [boundedIsoOfEquiv, LinearEquiv.trans_apply, boundedIdEquiv_tmul, one_smul]

private theorem boundedFrob_compare {h : p.comp φ = ψ.comp p}
    (a : BoundedLocalReductionIso p h X X') (b : BoundedLocalReductionIso p h X Y') :
    (boundedFrobeniusBaseChangeEquiv h a.toLinearEquiv).trans
      (PullbackModule.mapEquiv ψ (a.toLinearEquiv.symm.trans b.toLinearEquiv)) =
      boundedFrobeniusBaseChangeEquiv h b.toLinearEquiv := by
  rw [← boundedFrob_postcomp]
  congr 1
  apply LinearEquiv.ext
  intro x
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

/-- Compare two identifications of scalar extension of the same object. -/
private def boundedCompare {h : p.comp φ = ψ.comp p}
    (a : BoundedLocalReductionIso p h X X') (b : BoundedLocalReductionIso p h X Y') :
    BoundedLocalReductionIso (φ := ψ) (ψ := ψ) (RingHom.id B) rfl X' Y' :=
  boundedIsoOfEquiv (a.toLinearEquiv.symm.trans b.toLinearEquiv)
    (by
      apply LinearMap.ext
      intro x
      obtain ⟨y, rfl⟩ := (boundedFrobeniusBaseChangeEquiv h a.toLinearEquiv).surjective x
      have ha := DFunLike.congr_fun a.forward_comm y
      have hb := DFunLike.congr_fun b.forward_comm y
      have hc := DFunLike.congr_fun (boundedFrob_compare a b) y
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.trans_apply] at ha hb hc ⊢
      rw [← ha, LinearEquiv.symm_apply_apply, hc, hb])
    (by
      apply LinearMap.ext
      intro x
      obtain ⟨y, rfl⟩ := a.toLinearEquiv.surjective x
      have ha := DFunLike.congr_fun a.backward_comm y
      have hb := DFunLike.congr_fun b.backward_comm y
      have hc := DFunLike.congr_fun (boundedFrob_compare a b) (PullbackModule.map p X.backward y)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.trans_apply] at ha hb hc ⊢
      rw [← ha, hc, hb, LinearEquiv.symm_apply_apply])

private theorem boundedCompare_apply {h : p.comp φ = ψ.comp p}
    (a : BoundedLocalReductionIso p h X X') (b : BoundedLocalReductionIso p h X Y')
    (x : PullbackModule p X.lattice.carrier) :
    (boundedCompare a b).toLinearEquiv (PullbackModule.tmul (RingHom.id B) 1 (a.toLinearEquiv x)) =
      b.toLinearEquiv x := by
  rw [boundedCompare, boundedIsoOfEquiv_apply, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]

/-- Postcompose a scalar extension identification with a comparison isomorphism. -/
private def boundedPostcomp {h : p.comp φ = ψ.comp p}
    (a : BoundedLocalReductionIso p h X X')
    (b : BoundedLocalReductionIso (φ := ψ) (ψ := ψ) (RingHom.id B) rfl X' Y') :
    BoundedLocalReductionIso p h X Y' where
  toLinearEquiv := a.toLinearEquiv.trans (boundedUnderlying b)
  divisionFactor_eq := a.divisionFactor_eq
  forward_comm := by
    rw [boundedFrob_postcomp]
    apply LinearMap.ext
    intro x
    have ha := DFunLike.congr_fun a.forward_comm x
    have hb := DFunLike.congr_fun (boundedUnderlying_forward b)
      (boundedFrobeniusBaseChangeEquiv h a.toLinearEquiv x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply]
      at ha hb ⊢
    rw [ha, hb]
  backward_comm := by
    rw [boundedFrob_postcomp]
    apply LinearMap.ext
    intro x
    have ha := DFunLike.congr_fun a.backward_comm x
    have hb := DFunLike.congr_fun (boundedUnderlying_backward b) (a.toLinearEquiv x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply]
      at ha hb ⊢
    rw [ha, hb]

private theorem boundedPostcomp_apply {h : p.comp φ = ψ.comp p}
    (a : BoundedLocalReductionIso p h X X')
    (b : BoundedLocalReductionIso (φ := ψ) (ψ := ψ) (RingHom.id B) rfl X' Y')
    (x : PullbackModule p X.lattice.carrier) :
    (boundedPostcomp a b).toLinearEquiv x =
      b.toLinearEquiv (PullbackModule.tmul (RingHom.id B) 1 (a.toLinearEquiv x)) := by
  rw [boundedPostcomp, LinearEquiv.trans_apply, boundedUnderlying_apply]

/-- Precompose a scalar extension identification with the extension of an isomorphism. -/
private def boundedPrecomp {h : p.comp φ = ψ.comp p}
    (a : BoundedLocalReductionIso (φ := φ) (ψ := φ) (RingHom.id A) rfl X Y)
    (b : BoundedLocalReductionIso p h Y Y') :
    BoundedLocalReductionIso p h X Y' where
  toLinearEquiv := (PullbackModule.mapEquiv p (boundedUnderlying a)).trans b.toLinearEquiv
  divisionFactor_eq := b.divisionFactor_eq
  forward_comm := by
    rw [boundedFrob_precomp]
    simp only [LinearEquiv.coe_trans, LinearMap.comp_assoc,
      PullbackModule.mapEquiv_toLinearMap]
    rw [← PullbackModule.map_comp, boundedUnderlying_forward,
      PullbackModule.map_comp, PullbackModule.mapEquiv_toLinearMap,
      ← LinearMap.comp_assoc _ _ b.toLinearEquiv.toLinearMap,
      b.forward_comm, LinearMap.comp_assoc]
  backward_comm := by
    rw [boundedFrob_precomp]
    simp only [LinearEquiv.coe_trans, LinearMap.comp_assoc,
      PullbackModule.mapEquiv_toLinearMap]
    rw [← PullbackModule.map_comp, ← PullbackModule.mapEquiv_toLinearMap φ (boundedUnderlying a),
      boundedUnderlying_backward, PullbackModule.map_comp,
      ← LinearMap.comp_assoc _ _ (boundedFrobeniusBaseChangeEquiv h b.toLinearEquiv).toLinearMap,
      b.backward_comm, LinearMap.comp_assoc]

private theorem boundedPrecomp_apply {h : p.comp φ = ψ.comp p}
    (a : BoundedLocalReductionIso (φ := φ) (ψ := φ) (RingHom.id A) rfl X Y)
    (b : BoundedLocalReductionIso p h Y Y') (x : X.lattice.carrier) :
    (boundedPrecomp a b).toLinearEquiv (PullbackModule.tmul p 1 x) =
      b.toLinearEquiv (PullbackModule.tmul p 1
        (a.toLinearEquiv (PullbackModule.tmul (RingHom.id A) 1 x))) := by
  rw [boundedPrecomp, LinearEquiv.trans_apply, PullbackModule.mapEquiv_tmul, boundedUnderlying_apply]

private def boundedSemilinear {h : p.comp φ = ψ.comp p}
    (a : BoundedLocalReductionIso p h X Y') :
    X.lattice.carrier →ₛₗ[p] Y'.lattice.carrier :=
  a.toLinearEquiv.toLinearMap.comp (PullbackModule.toBase p X.lattice.carrier)

private theorem boundedSemilinear_apply {h : p.comp φ = ψ.comp p}
    (a : BoundedLocalReductionIso p h X Y') (x : X.lattice.carrier) :
    boundedSemilinear a x = a.toLinearEquiv (PullbackModule.tmul p 1 x) := by
  rw [boundedSemilinear, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    PullbackModule.toBase_apply]

/-- Semilinear maps out of a scalar extension agree if they agree on its generators. -/
private theorem boundedReduction_ext {C M P Q : Type u} [CommRing C]
    [AddCommGroup M] [Module A M] [AddCommGroup P] [Module B P]
    [AddCommGroup Q] [Module C Q] {k : B →+* C}
    (e : PullbackModule p M ≃ₗ[B] P) {f g : P →ₛₗ[k] Q}
    (h : ∀ x, f (e (PullbackModule.tmul p 1 x)) =
      g (e (PullbackModule.tmul p 1 x))) : f = g := by
  have he : f.comp e.toLinearMap = g.comp e.toLinearMap := by
    apply PullbackModule.semilinear_ext
    exact h
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := e.surjective x
  exact DFunLike.congr_fun he z

end ReductionAlgebra

universe u

section FixedPlace

variable {F H : Type u} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
variable {v : HeightOneSpectrum (𝓞 F)} (R : Type u) [CommRing R]
variable [Algebra (v.adicCompletionIntegers F) R]
variable [Algebra (𝓞 F) R] [IsScalarTower (𝓞 F) (v.adicCompletionIntegers F) R]

local notation "J" => boundedCoefficientIdeal (v := v) R
local notation "Rₘ" m:max => (R ⧸ J^(m+1))
local notation "q" m:max => (Ideal.Quotient.mkₐ (𝓞 F) (J^(m+1)))
local notation "δ" m:max => (boundedCoefficientStep (v := v) R m)

section Factor

variable {w : HeightOneSpectrum (𝓞 H)} {r N : ℕ}

local notation "D" S:max => (LocalDisc F H w S)
local notation "Frob" h:max S:max => (familyLocalFrobenius G (canonicalLocalGround g h) S)
local notation "t" S:max => (familyDivisionFactor G v w S 1)
local notation "discMap" f:max => (LocalDisc.baseChange F H w f)

/-- An isomorphism between compatible bounded towers. The level isomorphisms
intertwine both integral comparison maps and commute with every transition on
scalar-extension generators. -/
structure BoundedLocalTowerIso {hw : w.asIdeal.LiesOver v.asIdeal}
    (X Y : BoundedLocalTower G R hw r N) where
  level (m : ℕ) : BoundedLocalReductionIso (φ := Frob hw (Rₘ m)) (ψ := Frob hw (Rₘ m))
    (RingHom.id (D (Rₘ m))) rfl (X.level m) (Y.level m)
  compatible (m : ℕ) (x : (X.level (m+1)).lattice.carrier) :
    (level m).toLinearEquiv (PullbackModule.tmul (RingHom.id (D (Rₘ m))) 1
      ((X.transition m).toLinearEquiv (PullbackModule.tmul (discMap (δ m)) 1 x))) =
    (Y.transition m).toLinearEquiv (PullbackModule.tmul (discMap (δ m)) 1
      ((level (m+1)).toLinearEquiv (PullbackModule.tmul (RingHom.id (D (Rₘ (m+1)))) 1 x)))

/-- A choice of the reduction tower of a bounded object, together with the
specified identifications of its levels with the scalar extensions of that
object. Both integral comparison maps retain the bound `N`. -/
def BoundedLocalComparison.reductionTower {hw : w.asIdeal.LiesOver v.asIdeal}
    (Y : BoundedLocalComparison (Frob hw R) (t R) r N) :
    Σ X : BoundedLocalTower G R hw r N, BoundedLocalLift G R X Y :=
  ⟨Classical.choose (boundedLocalComparison_reductions G R Y),
    Classical.choice (Classical.choose_spec (boundedLocalComparison_reductions G R Y))⟩

/-- The chosen reductions and the associated identifications are those from
`boundedLocalComparison_reductions`. -/
theorem BoundedLocalComparison.reductionTower_def {hw : w.asIdeal.LiesOver v.asIdeal}
    (Y : BoundedLocalComparison (Frob hw R) (t R) r N) :
    BoundedLocalComparison.reductionTower G R Y =
      ⟨Classical.choose (boundedLocalComparison_reductions G R Y),
        Classical.choice (Classical.choose_spec (boundedLocalComparison_reductions G R Y))⟩ := by rfl

section TowerIsomorphisms

local notation "Objᵣ" h:max => (BoundedLocalComparison (Frob h R) (t R) r N)
local notation "Towerᵣ" h:max => (BoundedLocalTower G R h r N)
local notation "Isoᵣ" h:max X:max Y:max =>
  (BoundedLocalReductionIso (φ := Frob h R) (ψ := Frob h R) (RingHom.id (D R)) rfl X Y)
local notation "p" m:max => (discMap (q m))

private theorem boundedTowerIso_ext {hw : w.asIdeal.LiesOver v.asIdeal}
    {X Y : Towerᵣ hw} {a b : BoundedLocalTowerIso G R X Y}
    (h : ∀ m, a.level m = b.level m) : a = b := by
  have he : a.level = b.level := funext h
  cases a
  cases b
  cases he
  rfl

/-- Identifications of two towers with the reductions of one object induce a tower isomorphism. -/
private def boundedTowerIsoOfLifts {hw : w.asIdeal.LiesOver v.asIdeal}
    {X Y : Towerᵣ hw} {Z : Objᵣ hw}
    (a : BoundedLocalLift G R X Z) (b : BoundedLocalLift G R Y Z) :
    BoundedLocalTowerIso G R X Y where
  level m := boundedCompare (a.reduction m) (b.reduction m)
  compatible m x := by
    let levelIso (j : ℕ) : BoundedLocalReductionIso (φ := Frob hw (Rₘ j))
        (ψ := Frob hw (Rₘ j)) (RingHom.id (D (Rₘ j))) rfl (X.level j) (Y.level j) :=
      boundedCompare (a.reduction j) (b.reduction j)
    let a₀ := boundedSemilinear (levelIso m)
    let a₁ := boundedSemilinear (levelIso (m+1))
    let xStep := boundedSemilinear (X.transition m)
    let yStep := boundedSemilinear (Y.transition m)
    let lhs : (X.level (m+1)).lattice.carrier →ₛₗ[discMap (δ m)] (Y.level m).lattice.carrier :=
      a₀.comp xStep
    let rhs : (X.level (m+1)).lattice.carrier →ₛₗ[discMap (δ m)] (Y.level m).lattice.carrier :=
      yStep.comp a₁
    have he : lhs = rhs := by
      apply boundedReduction_ext (a.reduction (m+1)).toLinearEquiv
      intro z
      simp only [lhs, rhs, a₀, a₁, xStep, yStep, levelIso, LinearMap.comp_apply,
        boundedSemilinear_apply]
      rw [a.compatible m z, boundedCompare_apply, boundedCompare_apply, b.compatible m z]
    simpa only [lhs, rhs, a₀, a₁, xStep, yStep, levelIso, LinearMap.comp_apply,
      boundedSemilinear_apply] using DFunLike.congr_fun he x

private theorem boundedTowerIsoOfLifts_apply {hw : w.asIdeal.LiesOver v.asIdeal}
    {X Y : Towerᵣ hw} {Z : Objᵣ hw}
    (a : BoundedLocalLift G R X Z) (b : BoundedLocalLift G R Y Z)
    (m : ℕ) (z : Z.lattice.carrier) :
    ((boundedTowerIsoOfLifts G R a b).level m).toLinearEquiv
      (PullbackModule.tmul (RingHom.id (D (Rₘ m))) 1
        ((a.reduction m).toLinearEquiv (PullbackModule.tmul (p m) 1 z))) =
          (b.reduction m).toLinearEquiv (PullbackModule.tmul (p m) 1 z) :=
  boundedCompare_apply (a.reduction m) (b.reduction m) _

private theorem boundedTowerIso_gen_ext {hw : w.asIdeal.LiesOver v.asIdeal}
    {X Y : Towerᵣ hw} {Z : Objᵣ hw}
    (L : BoundedLocalLift G R X Z) {a b : BoundedLocalTowerIso G R X Y}
    (h : ∀ (m : ℕ) (z : Z.lattice.carrier),
      (a.level m).toLinearEquiv (PullbackModule.tmul (RingHom.id (D (Rₘ m))) 1
        ((L.reduction m).toLinearEquiv (PullbackModule.tmul (p m) 1 z))) =
      (b.level m).toLinearEquiv (PullbackModule.tmul (RingHom.id (D (Rₘ m))) 1
        ((L.reduction m).toLinearEquiv (PullbackModule.tmul (p m) 1 z)))) : a = b := by
  apply boundedTowerIso_ext G R
  intro m
  have he : boundedSemilinear (a.level m) = boundedSemilinear (b.level m) := by
    apply boundedReduction_ext (L.reduction m).toLinearEquiv
    intro z
    simpa only [boundedSemilinear_apply] using h m z
  apply boundedIso_ext
  intro x
  simpa only [boundedSemilinear_apply] using DFunLike.congr_fun he x

/-- Transport a lift along a tower isomorphism. -/
private def boundedLiftPostcomp {hw : w.asIdeal.LiesOver v.asIdeal}
    {X Y : Towerᵣ hw} {Z : Objᵣ hw}
    (L : BoundedLocalLift G R X Z) (a : BoundedLocalTowerIso G R X Y) :
    BoundedLocalLift G R Y Z where
  reduction m := boundedPostcomp (L.reduction m) (a.level m)
  compatible m z := by
    rw [boundedPostcomp_apply, boundedPostcomp_apply, ← a.compatible, L.compatible]

private theorem boundedLiftPostcomp_apply {hw : w.asIdeal.LiesOver v.asIdeal}
    {X Y : Towerᵣ hw} {Z : Objᵣ hw}
    (L : BoundedLocalLift G R X Z) (a : BoundedLocalTowerIso G R X Y)
    (m : ℕ) (z : Z.lattice.carrier) :
    ((boundedLiftPostcomp G R L a).reduction m).toLinearEquiv
      (PullbackModule.tmul (p m) 1 z) =
    (a.level m).toLinearEquiv
      (PullbackModule.tmul (RingHom.id (D (Rₘ m))) 1
        ((L.reduction m).toLinearEquiv (PullbackModule.tmul (p m) 1 z))) :=
  boundedPostcomp_apply (L.reduction m) (a.level m) _

/-- Transport a lift along an isomorphism of the bounded objects over the complete ring. -/
private def boundedLiftPrecomp {hw : w.asIdeal.LiesOver v.asIdeal}
    {X : Towerᵣ hw} {Y Z : Objᵣ hw}
    (f : Isoᵣ hw Y Z) (L : BoundedLocalLift G R X Z) : BoundedLocalLift G R X Y where
  reduction m := boundedPrecomp f (L.reduction m)
  compatible m y := by
    rw [boundedPrecomp_apply, boundedPrecomp_apply, L.compatible]

private theorem boundedLiftPrecomp_apply {hw : w.asIdeal.LiesOver v.asIdeal}
    {X : Towerᵣ hw} {Y Z : Objᵣ hw}
    (f : Isoᵣ hw Y Z) (L : BoundedLocalLift G R X Z) (m : ℕ) (y : Y.lattice.carrier) :
    ((boundedLiftPrecomp G R f L).reduction m).toLinearEquiv (PullbackModule.tmul (p m) 1 y) =
      (L.reduction m).toLinearEquiv (PullbackModule.tmul (p m) 1
        (f.toLinearEquiv (PullbackModule.tmul (RingHom.id (D R)) 1 y))) :=
  boundedPrecomp_apply f (L.reduction m) y

/-- Uniqueness in the effective-lift theorem implies uniqueness between any two lifts. -/
private theorem boundedLift_unique {hw : w.asIdeal.LiesOver v.asIdeal}
    [IsAdicComplete J R] {X : Towerᵣ hw} {Y Z : Objᵣ hw}
    (L : BoundedLocalLift G R X Y) (M : BoundedLocalLift G R X Z) :
    ∃! f : Isoᵣ hw Y Z, ∀ (m : ℕ) (y : Y.lattice.carrier),
      (M.reduction m).toLinearEquiv (PullbackModule.tmul (p m) 1
        (f.toLinearEquiv (PullbackModule.tmul (RingHom.id (D R)) 1 y))) =
      (L.reduction m).toLinearEquiv (PullbackModule.tmul (p m) 1 y) := by
  obtain ⟨P, K, hK⟩ := boundedLocalComparison_effective G R X
  obtain ⟨a, ha, _⟩ := hK Y L
  obtain ⟨b, hb, hbuniq⟩ := hK Z M
  refine ⟨boundedCompare a b, ?_, ?_⟩
  · intro m y
    obtain ⟨x, rfl⟩ := (boundedUnderlying a).surjective y
    rw [boundedUnderlying_apply, boundedCompare_apply, hb, ha]
  · intro f hf
    have hc : boundedPostcomp a f = b := by
      apply hbuniq
      intro m x
      rw [boundedPostcomp_apply, hf, ha]
    apply boundedIso_ext
    intro y
    obtain ⟨x, rfl⟩ := (boundedUnderlying a).surjective y
    rw [boundedUnderlying_apply, boundedCompare_apply, ← boundedPostcomp_apply, hc]

/-- The isomorphism sets over one factor are identified by reduction on generators. -/
private theorem boundedLocal_reduction_equivalence {hw : w.asIdeal.LiesOver v.asIdeal}
    [IsAdicComplete J R] (Y Z : Objᵣ hw) :
    ∃ e : Isoᵣ hw Y Z ≃
      BoundedLocalTowerIso G R (Y.reductionTower G R).1 (Z.reductionTower G R).1,
      ∀ (f : Isoᵣ hw Y Z) (m : ℕ) (y : Y.lattice.carrier),
        ((e f).level m).toLinearEquiv
          (PullbackModule.tmul (RingHom.id (D (Rₘ m))) 1
            (((Y.reductionTower G R).2.reduction m).toLinearEquiv (PullbackModule.tmul (p m) 1 y))) =
        ((Z.reductionTower G R).2.reduction m).toLinearEquiv
          (PullbackModule.tmul (p m) 1
            (f.toLinearEquiv (PullbackModule.tmul (RingHom.id (D R)) 1 y))) := by
  let K := Y.reductionTower G R
  let L := Z.reductionTower G R
  let reduce : Isoᵣ hw Y Z → BoundedLocalTowerIso G R K.1 L.1 :=
    fun f => boundedTowerIsoOfLifts G R K.2 (boundedLiftPrecomp G R f L.2)
  have hreduce (f : Isoᵣ hw Y Z) (m : ℕ) (y : Y.lattice.carrier) :
      ((reduce f).level m).toLinearEquiv
        (PullbackModule.tmul (RingHom.id (D (Rₘ m))) 1
          ((K.2.reduction m).toLinearEquiv (PullbackModule.tmul (p m) 1 y))) =
      (L.2.reduction m).toLinearEquiv (PullbackModule.tmul (p m) 1
        (f.toLinearEquiv (PullbackModule.tmul (RingHom.id (D R)) 1 y))) := by
    simp only [reduce, boundedTowerIsoOfLifts_apply, boundedLiftPrecomp_apply]
  have hbij : Function.Bijective reduce := by
    constructor
    · intro f g hfg
      obtain ⟨k, _, huniq⟩ :=
        boundedLift_unique G R (boundedLiftPostcomp G R K.2 (reduce f)) L.2
      have hf : f = k := huniq f (by
        intro m y
        rw [boundedLiftPostcomp_apply, hreduce])
      have hg : g = k := huniq g (by
        intro m y
        rw [boundedLiftPostcomp_apply, hfg, hreduce])
      exact hf.trans hg.symm
    · intro a
      obtain ⟨f, hf, _⟩ := boundedLift_unique G R (boundedLiftPostcomp G R K.2 a) L.2
      refine ⟨f, boundedTowerIso_gen_ext G R K.2 ?_⟩
      intro m y
      rw [hreduce, ← boundedLiftPostcomp_apply]
      exact hf m y
  exact ⟨Equiv.ofBijective reduce hbij, hreduce⟩

end TowerIsomorphisms

end Factor

local notation "W" => {w : HeightOneSpectrum (𝓞 H) // w.asIdeal.LiesOver v.asIdeal}
local notation "D" w:max S:max => (LocalDisc F H (Subtype.val w) S)
local notation "Frob" w:max => (familyLocalFrobenius G (canonicalLocalGround g (Subtype.property w)) R)
local notation "Obj" w:max r:max N:max =>
  (BoundedLocalComparison (Frob w) (familyDivisionFactor G v (Subtype.val w) R 1) r N)
local notation "Tower" w:max r:max N:max => (BoundedLocalTower G R (Subtype.property w) r N)
local notation "red" Y:max => (BoundedLocalComparison.reductionTower G R Y)

/-- Paper: Complete Theorem IV.2.4.4.1, p. 420. Clause c5. Over a complete
separated coefficient algebra, reduction at every place over `v` with one fixed
bound is essentially surjective and fully faithful. Every compatible system of
bounded objects is identified with the reductions of a bounded object with the
same `N`. For any pair of bounded objects the isomorphisms are in bijection with
compatible level isomorphisms. The equation on generators specifies the
bijection by the actual coefficient reduction maps. -/
theorem boundedPlace_reduction_equivalence [IsAdicComplete J R] (r N : ℕ) :
    (∀ X : ∀ w : W, Tower w r N,
      ∃ (Y : ∀ w : W, Obj w r N) (lift : ∀ w : W, BoundedLocalLift G R (X w) (Y w))
        (a : ∀ w : W, BoundedLocalTowerIso G R (red (Y w)).1 (X w)),
        ∀ (w : W) (m : ℕ) (y : (Y w).lattice.carrier),
          let p := LocalDisc.baseChange F H w.val (q m)
          ((a w).level m).toLinearEquiv
              (PullbackModule.tmul (RingHom.id (D w (Rₘ m))) 1
                (((red (Y w)).2.reduction m).toLinearEquiv (PullbackModule.tmul p 1 y))) =
            ((lift w).reduction m).toLinearEquiv (PullbackModule.tmul p 1 y)) ∧
    ∀ Y Z : ∀ w : W, Obj w r N,
      ∃ e : (∀ w : W, BoundedLocalReductionIso (φ := Frob w) (ψ := Frob w)
          (RingHom.id (D w R)) rfl (Y w) (Z w)) ≃
        (∀ w : W, BoundedLocalTowerIso G R (red (Y w)).1 (red (Z w)).1),
        ∀ (f : ∀ w : W, BoundedLocalReductionIso (φ := Frob w) (ψ := Frob w)
            (RingHom.id (D w R)) rfl (Y w) (Z w))
          (w : W) (m : ℕ) (y : (Y w).lattice.carrier),
          let p := LocalDisc.baseChange F H w.val (q m)
          ((e f w).level m).toLinearEquiv
              (PullbackModule.tmul (RingHom.id (D w (Rₘ m))) 1
                (((red (Y w)).2.reduction m).toLinearEquiv (PullbackModule.tmul p 1 y))) =
            ((red (Z w)).2.reduction m).toLinearEquiv
              (PullbackModule.tmul p 1 ((f w).toLinearEquiv
                (PullbackModule.tmul (RingHom.id (D w R)) 1 y))) := by
  classical
  constructor
  · intro X
    have hlift (w : W) : ∃ Y : Obj w r N, Nonempty (BoundedLocalLift G R (X w) Y) := by
      obtain ⟨Y, L, _⟩ := boundedLocalComparison_effective G R (X w)
      exact ⟨Y, ⟨L⟩⟩
    choose Y hY using hlift
    let lift (w : W) : BoundedLocalLift G R (X w) (Y w) := Classical.choice (hY w)
    refine ⟨Y, lift, fun w => boundedTowerIsoOfLifts G R (red (Y w)).2 (lift w), ?_⟩
    intro w m y
    exact boundedTowerIsoOfLifts_apply G R (red (Y w)).2 (lift w) m y
  · intro Y Z
    choose e he using fun w : W => boundedLocal_reduction_equivalence G R (Y w) (Z w)
    refine ⟨Equiv.piCongrRight e, ?_⟩
    intro f w m y
    exact he w (f w) m y

end FixedPlace

/-- Joint witness for the fixed-place reduction statement, extending the
rank-one example in `boundedLocalComparison_effective_witness`. Over the
completed integers at 2 the first division factor gives a comparison of
bound 1. Its integral maps are multiplication by `t^2` and by 1 in the
specified basis. Negation gives compatible automorphisms of the chosen
reduction tower which are nonidentity already modulo the square of the
uniformizer. -/
theorem boundedPlace_reduction_equivalence_witness :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (G : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ)) (_ : v.asIdeal.LiesOver v.asIdeal),
      let O := v.adicCompletionIntegers ℚ
      let I := boundedCoefficientIdeal (v := v) O
      let W := {w : HeightOneSpectrum (𝓞 ℚ) // w.asIdeal.LiesOver v.asIdeal}
      residueChar v = 2 ∧ IsAdicComplete I O ∧
        Ideal.Quotient.mk (I^2) (canonicalLocalUniformizer v) ≠ 0 ∧
        ∃ Y : ∀ w : W, BoundedLocalComparison
            (familyLocalFrobenius G (canonicalLocalGround g w.property) O)
            (familyDivisionFactor G v w.val O 1) 1 1,
          ∃ a : ∀ w : W, BoundedLocalTowerIso G O
              (BoundedLocalComparison.reductionTower G O (Y w)).1
              (BoundedLocalComparison.reductionTower G O (Y w)).1,
            ∀ w : W,
              let D₀ := LocalDisc ℚ ℚ w.val (O ⧸ I)
              let t₀ := familyDivisionFactor G v w.val (O ⧸ I) 1
              let D := LocalDisc ℚ ℚ w.val O
              let φ := familyLocalFrobenius G (canonicalLocalGround g w.property) O
              let t := familyDivisionFactor G v w.val O 1
              let X := (BoundedLocalComparison.reductionTower G O (Y w)).1
              IsRegular t₀ ∧ ¬ IsUnit t₀ ∧
                familyLocalFrobenius G (canonicalLocalGround g w.property) (O ⧸ I)
                  (PowerSeries.X : D₀) ≠ PowerSeries.X ∧
                (∃ e : (Y w).lattice.carrier ≃ₗ[D] D,
                  e ((Y w).forward (PullbackModule.tmul φ 1 (e.symm 1))) = t^2 ∧
                  PullbackModule.selfEquiv φ
                    (PullbackModule.mapEquiv φ e ((Y w).backward (e.symm 1))) = 1) ∧
                (∀ (m : ℕ) (x : (X.level m).lattice.carrier),
                  ((a w).level m).toLinearEquiv (PullbackModule.tmul
                    (RingHom.id (LocalDisc ℚ ℚ w.val (O ⧸ I^(m+1)))) 1 x) = -x) ∧
                ∃ x : (X.level 1).lattice.carrier,
                  ((a w).level 1).toLinearEquiv (PullbackModule.tmul
                    (RingHom.id (LocalDisc ℚ ℚ w.val (O ⧸ I^2))) 1 x) ≠ x := by
  sorry

end Masullo.PartIV.Shtukas
