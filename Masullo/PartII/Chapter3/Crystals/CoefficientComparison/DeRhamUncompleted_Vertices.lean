module

public import Masullo.PartII.Chapter3.Crystals.CompletedCrystalsUncompleted
public import Masullo.PartII.Chapter3.Completed.DeRhamComparison.Path
import Masullo.PartII.Chapter3.Completed.DeRhamComparison.Primitive
import Masullo.PartII.Chapter3.Completed.DeRhamComparison.Alternating

/-!
# Partial derivatives in the first vertex of an étale presentation

Use the PD coordinate lemmas of II.3.3.3.2 for substitutions on affine étale
charts. When two generators restrict to the same generator their derivatives
are added. The other vertices supply the constants of integration.
-/

noncomputable section
namespace Masullo.ADIV.UncompletedCoefficientComparison.First
open AlgebraicGeometry CategoryTheory Opposite Masullo.PartII.Chapter2 CompletionBridge
open SimplexCategory Crystalline DividedPowers
open scoped Classical Simplicial
attribute [local instance] dpMorphismRingHomClass
universe u
variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
local notation "R₀" => A ⧸ G.I
local notation "Env" C:arg n:arg => diagonalPD (etaleKernel f (C,SimplexCategory.mk n))
local notation "RingAt" C:arg n:arg => etalePDRing f (C,SimplexCategory.mk n)

@[expose] public def labels {C D : Chart f} (g : C ⟶ D) (v : C.V) : D.V :=
  ⟨g.base.left.unop v.val, g.labels _ v.property⟩

variable {C D : Chart f} {a b : SimplexCategory}

@[expose] public def subst (g : C ⟶ D) (θ : a ⟶ b) :
    etalePDRing f (C,a) →+* etalePDRing f (D,b) :=
  (etalePDMap_exists f (CategoryTheory.Prod.mkHom g θ)).choose

private theorem description (g : C ⟶ D) (θ : a ⟶ b) :
    let P := Env C a.len
    let Q := Env D b.len
    ∃ φ : DPMorphism P.object.dividedPowers Q.object.dividedPowers,
      φ.comp P.structureMap = Q.structureMap ∧
      (∀ i : Fin (a.len+1) × C.V,
        φ (P.algebraMap.toRingHom (MvPolynomial.X i)) =
          Q.algebraMap.toRingHom (MvPolynomial.X (θ.toOrderHom i.1, labels f g i.2))) ∧
      subst f g θ = pdMap φ.isDPMorphism := by
  intro P Q
  obtain ⟨k,hk,hc,hv,he⟩ := (etalePDMap_exists f (CategoryTheory.Prod.mkHom g θ)).choose_spec
  refine ⟨DPMorphism.mk' hk, ?_, hv, he⟩
  apply DPMorphism.ext
  funext x
  exact (congrArg k (RingHom.congr_fun P.algebraMap_comp x).symm).trans
    ((hc x).trans (RingHom.congr_fun Q.algebraMap_comp x))

@[expose] public def deriv (C : Chart f) (n : ℕ) (i : C.V) :
    RingAt C n →+ RingAt C n :=
  PDCoordinate.deriv (A := botDPRing R₀) (ι := Fin (n+1) × C.V) (Env C n) (0,i)

public theorem comm (C : Chart f) (n : ℕ) (i j : C.V) (x : RingAt C n) :
    deriv f C n i (deriv f C n j x) = deriv f C n j (deriv f C n i x) :=
  PDCoordinate.deriv_comm (A := botDPRing R₀) (ι := Fin (n+1) × C.V)
    (Env C n) (0,i) (0,j) x

public theorem mul (C : Chart f) (n : ℕ) (i : C.V) (x y : RingAt C n) :
    deriv f C n i (x * y) = x * deriv f C n i y + y * deriv f C n i x :=
  PDCoordinate.deriv_mul (A := botDPRing R₀) (ι := Fin (n+1) × C.V) (Env C n) (0,i) x y

public theorem natural (g : C ⟶ D) (θ : a ⟶ b)
    (hθ : ∀ i, θ.toOrderHom i = 0 ↔ i = 0) (j : D.V) (x : RingAt C a.len) :
    deriv f D b.len j (subst f g θ x) =
      ∑ i, @ite _ (labels f g i = j) (Classical.propDecidable _)
        (subst f g θ (deriv f C a.len i x)) 0 := by
  obtain ⟨φ,h,hv,he⟩ := description f g θ
  rw [he]
  exact PDCoordinate.deriv_first (R := botDPRing R₀) (σ := C.V) (τ := D.V)
    (n := a.len) (m := b.len) (Env C a.len) (Env D b.len)
    φ θ.toOrderHom (labels f g) h hv hθ j x

public theorem constant (n : ℕ) (C : Chart f) (j : C.V) (x : RingAt C n) :
    deriv f C (n+1) j (subst f (𝟙 C) (δ (0 : Fin (n+2))) x) = 0 := by
  let θ := δ (0 : Fin (n+2))
  obtain ⟨φ,h,hv,he⟩ := description f (𝟙 C) θ
  rw [he]
  exact PDCoordinate.deriv_skip (R := botDPRing R₀) (σ := C.V) (τ := C.V)
    (n := n) (m := n+1) (Env C n) (Env C (n+1))
    φ θ.toOrderHom (labels f (𝟙 C)) h hv (fun i => Fin.succAbove_ne (0 : Fin (n+2)) i) j x

local notation "coord" C:arg n:arg => envelopeCoord (A := botDPRing R₀)
  (ι := Fin (n+2) × Chart.V C) (Env C (n+1))

private theorem chart_diff_mem (C : Chart f) (n : ℕ) (k l : Fin (n+2)) (i : C.V) :
    (coord C n) (k,i) - (coord C n) (l,i) ∈ (Env C (n+1)).object.ideal := by
  let P := Env C (n+1)
  change P.algebraMap.toRingHom _ - P.algebraMap.toRingHom _ ∈ _
  erw [← map_sub]
  apply P.algebraMap.ideal_comp
  apply Ideal.mem_map_of_mem
  erw [RingHom.mem_ker, map_sub, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', sub_self]

public theorem primitive (C : Chart f) (n : ℕ) (i : C.V) :
    ∃ H : RingAt C (n+1) →+ RingAt C (n+1),
      (∀ r x, H (completedPDScalars f (C,⦋n+1⦌) r * x) = completedPDScalars f (C,⦋n+1⦌) r * H x) ∧
      (∀ x, deriv f C (n+1) i (H x) = x) ∧
      ∀ j, i ≠ j → ∀ x, deriv f C (n+1) j (H x) = H (deriv f C (n+1) j x) := by
  let s := (coord C n) (Fin.succ 0,i) - (coord C n) (0,i)
  have hd (j : C.V) : envelopeDelta (A := botDPRing R₀) (ι := Fin (n+2) × C.V)
      (Env C (n+1)) (0,j) s = -(if j = i then 1 else 0) := by
    have he := envelopeDelta_coord (A := botDPRing R₀) (ι := Fin (n+2) × C.V) (Env C (n+1))
    simp only [s, map_sub, he, Prod.mk.injEq,
      Ne.symm (Fin.succ_ne_zero _), false_and, ite_false, true_and, zero_sub]
  obtain ⟨H,hL,hH,hc⟩ := PDCoordinate.primitive (A := botDPRing R₀) (ι := Fin (n+2) × C.V)
    (Env C (n+1)) (0,i) s (chart_diff_mem f C n _ _ i) (by rw [hd, ite_eq_left rfl])
  exact ⟨H, hL, hH,
    fun j h => hc (0,j) (by rw [hd, ite_eq_right (Ne.symm h), neg_zero])⟩

public theorem fixed (C : Chart f) (n : ℕ) (x : RingAt C (n+1))
    (hx : ∀ i, deriv f C (n+1) i x = 0) :
    subst f (𝟙 C)
      (σ (0 : Fin (n+1)) ≫ δ (0 : Fin (n+2))) x = x := by
  let θ := σ (0 : Fin (n+1)) ≫ δ (0 : Fin (n+2))
  obtain ⟨q,h,hv,he⟩ := description f (𝟙 C) θ
  rw [he]
  let S := Finset.univ.image (fun i : C.V => ((0 : Fin (n+2)),i))
  have hm (k : Fin (n+2)) (i : C.V) : (k,i) ∈ S ↔ k = 0 := by
    simp [S, eq_comm]
  apply PDCoordinate.fixed (A := botDPRing R₀) (ι := Fin (n+2) × C.V)
    (Env C (n+1)) S q h
  · rintro ⟨k,i⟩ hk
    refine (hv (k,i)).trans ?_
    exact congrArg (fun l => (coord C n) (l,i)) (Fin.succ_predAbove_zero (mt (hm k i).mpr hk))
  · rintro ⟨k,i⟩ _
    exact ⟨(_,i), (mt (hm _ i).mp (Fin.succ_ne_zero _)), hv (k,i)⟩
  · rintro ⟨k,i⟩
    exact (congrArg (fun a => a - (coord C n) (k,i)) (hv (k,i))).symm ▸
      chart_diff_mem f C n (θ.toOrderHom k) k i
  · rintro ⟨k,i⟩ hk
    obtain rfl := (hm k i).mp hk
    exact hx i

/-- The derivations are linear over the residue ring. -/
public theorem scalar (C : Chart f) (n : ℕ) (i : C.V) (a : R₀) (x : RingAt C n) :
    deriv f C n i (completedPDScalars f (C,⦋n⦌) a * x) =
      completedPDScalars f (C,⦋n⦌) a * deriv f C n i x :=
  PDCoordinate.deriv_scalar (A := botDPRing R₀) (ι := Fin (n+1) × C.V) (Env C n) (0,i) a x

end Masullo.ADIV.UncompletedCoefficientComparison.First
