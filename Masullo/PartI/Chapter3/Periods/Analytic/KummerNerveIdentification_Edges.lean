module

public import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Stages
public import TauCeti.RingTheory.PiTensorProduct.Map

/-!
# Tensor factors and successive edge coordinates

Paper: Complete I.3.5.3.1, p. 102, via BMS §9. In the finite Galois
map the vertices are relative to vertex zero. Passing to successive
edge coordinates turns maps of tensor factors into the bar faces.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory CategoryTheory.Limits Opposite ProEtale PiTensorProduct
open TauCeti
open Ideal KummerTorus EtaleKummerTower EnlargedKummer
open scoped NormedField Valued TensorProduct

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section

/-- Successive edges to vertices relative to the initial vertex. -/
def relativeVertices {G : Type} [Group G] (k : ℕ) : (Fin k → G) ≃ (Fin k → G) where
  toFun g i := Fin.partialProd g i.succ
  invFun g i := ((Fin.cons (1 : G) g : Fin (k+1) → G) i.castSucc)⁻¹ * g i
  left_inv g := by
    have e : Fin.cons 1 (fun i => Fin.partialProd g i.succ) = Fin.partialProd g := by
      funext i
      cases i using Fin.cases with
      | zero => exact (Fin.partialProd_zero g).symm
      | succ => rfl
    funext i
    dsimp only
    rw [e]
    exact Fin.partialProd_right_inv g i
  right_inv g := by
    funext i
    have e := congrFun (Fin.partialProd_left_inv (Fin.cons (1 : G) g)) i.succ
    simp only [Pi.smul_apply, smul_eq_mul, Fin.cons_zero, Fin.cons_succ, one_mul] at e
    exact e

theorem relativeVertices_apply {G : Type} [Group G] {k : ℕ} (g : Fin k → G) (i : Fin k) :
    relativeVertices k g i = Fin.partialProd g i.succ := by rfl

variable {R D E : Type} [CommRing R] [CommRing D] [CommRing E] [Algebra R D] {k : ℕ}

/-- Ring maps on a nonempty tensor power agree when they agree on each factor. -/
theorem tensorPoint_ext {f g : (⨂[R] _ : Fin (k+1), D) →+* E}
    (h : ∀ (i : Fin (k+1)) (x : D), f (singleAlgHom i x) = g (singleAlgHom i x)) : f = g := by
  let := (f.comp (algebraMap R _)).toAlgebra
  let F : (⨂[R] _ : Fin (k+1), D) →ₐ[R] E := { f with commutes' := fun _ => rfl }
  have hg (r : R) : g (algebraMap R _ r) = algebraMap R E r := by
    have e := (h 0 (algebraMap R D r)).symm
    rw [AlgHom.commutes] at e
    exact e
  let G : (⨂[R] _ : Fin (k+1), D) →ₐ[R] E := { g with commutes' := hg }
  have e : F = G := algHom_ext fun i => AlgHom.ext (h i)
  exact congrArg AlgHom.toRingHom e

private theorem splitSingle {G : Type} [Group G] [MulSemiringAction G D]
    (u : (⨂[R] _ : Fin (k+1), D) → (Fin k → G) → D)
    (hu : ∀ a g, u (tprod R a) g = a 0 * ∏ i, g i • a i.succ)
    (g : Fin k → G) (i : Fin (k+1)) (x : D) :
    u (singleAlgHom i x) (relativeVertices k g) = Fin.partialProd g i • x := by
  rw [singleAlgHom_apply, hu, MonoidHom.mulSingle_apply]
  cases i using Fin.cases with
  | zero =>
    simp [Pi.mulSingle_eq_of_ne, Fin.succ_ne_zero]
  | succ i =>
    rw [Finset.prod_eq_single i]
    · simp [Fin.succ_ne_zero, relativeVertices_apply]
    · intro j _ hj
      rw [Pi.mulSingle_eq_of_ne (Fin.succ_injective _ |>.ne hj), smul_one]
    · simp

end

section
variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
    {A : Type} [CommRing A] [IsAdicComplete (span {(p.val : A)}) A]
    (b : 𝒪[c.C] →+* A) {d : ℕ} (U : Fin d → Aˣ)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "G" => gamma q d O
local notation "B" => Completed c b U
local notation "P" => plus c b U
local notation "W" => WittVector q (PreTilt B q)
local notation "H" k:max => (Fin k → G)
local notation "N" k:max => PComp(q, LocallyConstant (H k) ↥P)

local notation "K" n:max => Kn(q, c, b, U, n)
local notation "μ" n:max => (Fin d → rootsOfUnity (q ^ n) O)
local notation "J" k:max n:max => (Fin k → μ n)
local notation "L" => GenericLimit c b U
local instance edgePower (n : ℕ) : NeZero (q ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
local instance edgeAlgebra (n : ℕ) : Algebra (GenericRing q A) (K n) :=
  awayAlgebra q (GenericRing q A) (K n) (base c b U n)
local instance edgeAction (n : ℕ) : MulSemiringAction (μ n) (K n) :=
  awayAction q (K n) (finiteTwist c b U n)

local notation "R" => GenericRing q A
local notation "Cₙ" k:max n:max => (⨂[R] _ : Fin (k+1), K n)

variable {k l m n : ℕ}

private theorem partialProj (g : H k) (i : Fin (k+1)) (n : ℕ) :
    (Fin.partialProd g i).val n = Fin.partialProd (finiteTuple c k n g) i := by
  induction i using Fin.induction with
  | zero => rw [Fin.partialProd_zero, Fin.partialProd_zero]; rfl
  | succ i e =>
    rw [Fin.partialProd_succ, Fin.partialProd_succ, ← e]
    rfl

/-- Evaluation on the finite tensor product using compatible edges. -/
def tensorPoint (n : ℕ) (g : H k) : Cₙ k n →+* L :=
  (intoK c b U n).comp ((Pi.evalRingHom _ (relativeVertices k (finiteTuple c k n g))).comp
    (finiteCech c b U n k).toRingEquiv.toRingHom)

theorem tensorPoint_single (n : ℕ) (g : H k) (i : Fin (k+1)) (x : K n) :
    tensorPoint c b U n g (singleAlgHom i x) =
      genericAction c b U (Fin.partialProd g i) (intoK c b U n x) := by
  change intoK c b U n (finiteCech c b U n k _ _) = _
  have e := genericAction_stage c b U (Fin.partialProd g i) n x
  rw [e, partialProj]
  exact congrArg (intoK c b U n)
    (splitSingle («R» := R) (finiteCech c b U n k) (finiteCech_apply c b U n) _ i x)

/-- Combined change of level and map on tensor factors. -/
def tensorChange (e : m ≤ n) (σ : Fin (k+1) → Fin (l+1)) : Cₙ k m →ₐ[R] Cₙ l n :=
  let a : K m →ₐ[R] K n :=
    { transitionK c b U m n e with commutes' := fun x => DFunLike.congr_fun (transitionK_base c b U e) x }
  productMapTC fun i => (singleAlgHom (σ i)).comp a

theorem tensorChange_single (e : m ≤ n) (σ : Fin (k+1) → Fin (l+1))
    (i : Fin (k+1)) (x : K m) :
    tensorChange c b U e σ (singleAlgHom i x) =
      singleAlgHom (σ i) (transitionK c b U m n e x) := by
  delta tensorChange
  rw [productMap_singleAlgHomTC]
  rfl

theorem tensorPoint_change (e : m ≤ n) (σ : Fin (k+1) → Fin (l+1))
    (g : H k) (h : H l) (a : G)
    (ha : ∀ i, Fin.partialProd h (σ i) = a * Fin.partialProd g i) (x : Cₙ k m) :
    tensorPoint c b U n h (tensorChange c b U e σ x) =
      genericAction c b U a (tensorPoint c b U m g x) := by
  let f := (tensorPoint c b U n h).comp (tensorChange c b U e σ).toRingHom
  let t := (genericAction c b U a).toAlgHom.toRingHom.comp (tensorPoint c b U m g)
  suffices f = t from DFunLike.congr_fun this x
  refine tensorPoint_ext fun i z => ?_
  change tensorPoint c b U n h (tensorChange c b U e σ (singleAlgHom i z)) =
    genericAction c b U a (tensorPoint c b U m g (singleAlgHom i z))
  rw [tensorChange_single, tensorPoint_single, tensorPoint_single, intoK_transition, ha, map_mul]
  rfl

/-- Edge coordinates on the normalized tensor algebra, embedded in the ring
of locally constant functions. -/
def edgeTensorStage (k n : ℕ) :
    ↥(integralTensor c b U k n) ≃+* (tableMap c b U k n).range :=
  (finiteCechIntegral c b U k n).trans
    ((RingEquiv.piCongrLeft' (fun _ => ↥(normalizedStage c b U n))
      (relativeVertices k).symm).trans
    (RingEquiv.ofBijective (tableMap c b U k n).rangeRestrict
      ⟨fun _ _ h => tableMap_injective c b U k n (congrArg Subtype.val h),
        RingHom.rangeRestrict_surjective _⟩))

theorem edgeTensorStage_apply (x : integralTensor c b U k n) (g : H k) :
    ((edgeTensorStage c b U k n x).val g).val = tensorPoint c b U n g x.val := by
  change (tableMap c b U k n (fun i => finiteCechIntegral c b U k n x (relativeVertices k i)) g).val = _
  rw [tableMap_apply]
  exact finiteCechIntegral_apply c b U k n x (relativeVertices k (finiteTuple c k n g))

theorem mem_integralTensor_iff (x : Cₙ k n) :
    x ∈ integralTensor c b U k n ↔ ∀ g : H k, tensorPoint c b U n g x ∈ P := by
  rw [mem_integralTensor]
  constructor
  · exact fun h g => h (relativeVertices k (finiteTuple c k n g))
  · intro h t
    obtain ⟨s,rfl⟩ := (relativeVertices k).surjective t
    obtain ⟨g,rfl⟩ := finiteTuple_surjective c k n s
    exact h g

/-- Simultaneous refinement of both the group parameters and coefficients
is precisely the map induced by the ring transition in every tensor factor. -/
theorem edgeTensor_transition (e : m ≤ n) (x : integralTensor c b U k m) (g : H k) :
    tensorPoint c b U n g (tensorChange c b U e id x.val) =
      ((edgeTensorStage c b U k m x).val g).val := by
  rw [tensorPoint_change c b U e id g g 1 (fun i => (one_mul _).symm), map_one,
    edgeTensorStage_apply]
  rfl

/-- Deleting vertex zero moves the origin by the first edge. -/
theorem edgeTensor_first (x : integralTensor c b U k n) (g : H (k+1)) :
    tensorPoint c b U n g (tensorChange c b U le_rfl Fin.succ x.val) =
      (plusAction c b U (g 0) ((edgeTensorStage c b U k n x).val (Fin.tail g))).val := by
  rw [tensorPoint_change c b U le_rfl Fin.succ (Fin.tail g) g (g 0) (Fin.partialProd_succ' g),
    plusAction_val, edgeTensorStage_apply]

/-- Deleting a later vertex contracts two edges or drops the last edge. -/
theorem edgeTensor_later (x : integralTensor c b U k n) (g : H (k+1)) (j : Fin (k+1)) :
    tensorPoint c b U n g (tensorChange c b U le_rfl j.succ.succAbove x.val) =
      ((edgeTensorStage c b U k n x).val (Fin.contractNth j (· * ·) g)).val := by
  have he (i : Fin (k+1)) : Fin.partialProd g (j.succ.succAbove i) =
      (1 : G) * Fin.partialProd (Fin.contractNth j (· * ·) g) i := by
    rw [Fin.partialProd_contractNth, one_mul]
    rfl
  rw [tensorPoint_change c b U le_rfl _ _ g 1 he, map_one, edgeTensorStage_apply]
  rfl

end

end Masullo.Foundations.PrismaticSite.AOmega
