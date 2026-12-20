module

public import Masullo.PartII.Chapter2.Globalisation.Functoriality_PD
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallinePoincare.Evaluation
public import Masullo.PartII.Chapter3.Completed.DeRhamComparison.Alternating
import Masullo.PartII.Chapter3.Completed.DeRhamComparison.Path
import Masullo.PartII.Chapter3.Completed.DeRhamComparison.Residue
import Masullo.PartII.Chapter3.Completed.DeRhamComparison.Retraction
import Masullo.PartII.Chapter3.Completed.DeRhamComparison.Words

/-! # Differentiation in the last slot of the completed PD nerve

The calculation uses the continuous primitives and paths of the completed
comparison. In degree zero the path to a smooth section contracts the
kernel of evaluation on ordinary forms.
-/

noncomputable section
namespace Masullo.PartII.Chapter2.FactorialNerve

open CategoryTheory Crystalline DividedPowers HomologicalComplex exteriorPower
open ADIV ADIV.PrimeComparison.Poincare
open scoped Classical Pointwise TensorProduct Simplicial
attribute [local instance] dpMorphismRingHomClass ADIV.AllOrders.Presentation.pdLimitAlgebra

universe u
variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A}
local notation "B" => (A ⧸ G.I)
variable (V : Presentation (A ⧸ G.I))
local notation "E(" V "," n ")" => ADIV.AllOrders.Presentation.pdEnvelope (chart (G := G) V n)
local notation "T(" V "," n ")" => Masullo.System.limit
  (ADIV.AllOrders.Presentation.pdLevels (chart (G := G) V n))

/-- Continuous partial derivative in the last vertex. -/
@[expose] public def partialLast (n : ℕ) (i : V.V) : T(V,n) →ₗ[B] T(V,n) :=
  { PDCoordinate.deriv (A := botDPRing B) (ι := Fin (n+1) × V.V) E(V,n) (Fin.last n,i) with
    map_smul' := fun r x => PDCoordinate.deriv_scalar (A := botDPRing B)
      (ι := Fin (n+1) × V.V) E(V,n) (Fin.last n,i) r x }

/-- The continuous partial derivatives commute. -/
public theorem partial_comm (n : ℕ) (i j : V.V) (x : T(V,n)) :
    partialLast V n i (partialLast V n j x) = partialLast V n j (partialLast V n i x) :=
  PDCoordinate.deriv_comm (A := botDPRing B) (ι := Fin (n+1) × V.V)
    E(V,n) (Fin.last n,i) (Fin.last n,j) x

/-- Leibniz rule on the factorial completion. -/
public theorem partial_mul (n : ℕ) (i : V.V) (x y : T(V,n)) :
    partialLast V n i (x*y) = x * partialLast V n i y + y * partialLast V n i x :=
  PDCoordinate.deriv_mul (A := botDPRing B) (ι := Fin (n+1) × V.V)
    E(V,n) (Fin.last n,i) x y

local notation "Pol" => MvPolynomial (Fin (0+1) × V.V) B
local notation "d₀" => KaehlerDifferential.D B V.R.ring

/-- The residue of a function on the zeroth term is computed at level one. -/
@[expose] public def Represents (x : T(V,0)) (z : Pol) : Prop :=
  x.val 1 = Ideal.Quotient.mk _ ((E(V,0)).algebraMap.toRingHom z)

private theorem residue :
    ∃ ε : T(V,0) →ₐ[B] V.R.ring,
      (∀ x z, Represents V x z → ε x = MvPolynomial.aeval (fun i => i.2.val) z) ∧
      (∀ x, d₀ (ε x) = ∑ i : V.V, ε (partialLast V 0 i x) • d₀ i.val) ∧
      RingHom.ker ε = completedPDIdeal (E(V,0)).object.dividedPowers ∧
      ∃ s : V.R.ring →ₐ[B] T(V,0), ∀ b, ε (s b) = b := by
  let π : Pol →ₐ[B] V.R.ring := MvPolynomial.aeval fun i => i.2.val
  have hπ : Function.Surjective π := by
    intro b
    obtain ⟨z,hz⟩ := V.generates b
    exact ⟨MvPolynomial.rename (fun v : V.V => (0,v)) z,
      (MvPolynomial.eval₂Hom_rename _ _ _ _).trans hz⟩
  let d := d₀
  obtain ⟨ε,ha,he,hk,hd⟩ := PDCoordinate.residue π E(V,0) hπ Ω[V.R.ring⁄B]
    d.toLinearMap.toAddMonoidHom d.leibniz d.map_algebraMap
  let t : T(V,0) →ₐ[B] V.R.ring := { ε with commutes' := ha }
  refine ⟨t,he,?_,hk,?_⟩
  · intro x
    refine (hd x).trans ?_
    let : Unique (Fin (0+1)) := inferInstanceAs (Unique (Fin 1))
    rw [Fintype.sum_prod_type, Fintype.sum_unique]
    apply Finset.sum_congr rfl
    intro i _
    rw [show (default : Fin (0+1)) = Fin.last 0 from Subsingleton.elim _ _, MvPolynomial.aeval_X]
    rfl
  · have : Algebra.Smooth B V.R.ring := V.R.property
    obtain ⟨s,hs,hs'⟩ := PDCoordinate.smooth_section π E(V,0) hπ
    refine ⟨{ s with commutes' := hs }, fun b => ?_⟩
    obtain ⟨z,rfl⟩ := hπ b
    exact he _ z (hs' z)


section
variable {S M L ι : Type u} [CommRing S] [CommRing M] [CommRing L]
    [Algebra S M] [Algebra S L] [Fintype ι]
    (D : ι → M →ₗ[S] M)
    (ε : M →ₐ[S] L) (v : ι → L)

local notation "δ" => KaehlerDifferential.D S L
local notation "DR" => KaehlerDifferential.deRhamComplex S L
local notation "Ω" q:arg => (⋀[S]^(q) (ι →₀ S))
local notation "W" R:arg q:arg w:arg =>
  ιMulti R q (fun k => Finsupp.single (w k) (1 : R))

private theorem word_step (q : ℕ) (x : M) (w : Fin q → ι) :
    slotD D q (x ⊗ₜ[S] W S q w) =
      ∑ i, D i x ⊗ₜ[S] W S (q+1) (Fin.cons i w) := by
  rw [slotD_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [wedgeLeft_ιMulti]
  congr 2
  funext k
  cases k using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]

private theorem eval_quasi (c : ∀ i j x, D i (D j x) = D j (D i x))
    (hd : ∀ x, δ (ε x) = ∑ i, ε (D i x) • δ (v i))
    (hD : ∀ i x y, D i (x*y) = x * D i y + y * D i x)
    (Y : ι → M) (hY : ∀ i j, D i (Y j) = if i = j then 1 else 0)
    (he : ∀ j, ε (Y j) = v j)
    (b : L →ₐ[S] M) (hb : ∀ x, ε (b x) = x)
    (hp : let U := b.comp ε
      let z := fun (s : Finset ι) j => if j ∈ s then U (Y j) else Y j
      ∃ F : Finset ι → M → M, (∀ x, F ∅ x = x) ∧ (∀ x, F Finset.univ x = U x) ∧
      ∀ s i, i ∉ s → ∃ I : M →ₗ[S] M, (∀ x, I (D i x) = F (insert i s) x - F s x) ∧
        ∀ x k, D k (I x) = (∑ j, I (D j x) * D k (z s j)) +
          F (insert i s) x * D k (z (insert i s) i - z s i))
    {C : CochainComplex (ModuleCat.{u} S) ℕ}
    (e : ∀ q, (⋀[L]^q Ω[L⁄S]) ≃ₗ[S] C.X q)
    (a : column D c ⟶ C)
    (ha : ∀ q (x : M) (w : Fin q → ι), a.f q (x ⊗ₜ[S] W S q w) =
      e q (ε x • ιMulti L q (δ ∘ v ∘ w))) : QuasiIso a := by
  choose t ht using SlotKoszul.forms_equiv S M ι
  have hw (q : ℕ) (x : M) (w : Fin q → ι) :
      (t q).symm (x • W M q w) = x ⊗ₜ[S] W S q w := (t q).symm_apply_eq.mpr (ht q x w).symm
  have hs (q : ℕ) := SlotKoszul.graded_section D ε b (S := S)
    (fun x => ⟨x,rfl⟩) hD v hb hd q (e q).toLinearMap.toAddMonoidHom (e q).bijective
    (fun r w => (congrArg (e q) (IsScalarTower.algebraMap_smul L r w)).trans (map_smul _ _ _))
    ((a.f q).hom.comp (t q).symm.toLinearMap)
    (fun x w => (congrArg (a.f q) (hw q x w)).trans (ha q x w))
  choose l hl hl' using hs
  refine SlotKoszul.path_quasi a t l D hD (fun q x w => x ⊗ₜ[S] W S q w)
    ht ?_ Y (b.comp ε) hY hl ?_ hp
  · intro q x w
    exact (LinearMap.congr_fun (column_d D c q) _).trans (word_step D q x w)
  · intro q x w
    have H := hl' q x w
    change l q (a.f q ((t q).symm (x • W M q w))) = _ at H
    rw [hw] at H
    have hh : (b.comp ε) ∘ Y = b ∘ v := funext fun j => congrArg b (he j)
    rw [← Function.comp_assoc (b.comp ε) Y, hh]
    exact H

end

private def chartY (j : V.V) : T(V,0) :=
  (pdSystem (E(V,0)).object.dividedPowers).of (envelopeCoord (A := botDPRing B)
    (ι := Fin (0+1) × V.V) (E(V,0)) (0,j))

private theorem chartY_delta (i j : V.V) :
    partialLast V 0 i (chartY V j) = if i = j then 1 else 0 := by
  let E := E(V,0)
  let F := pdSystem E.object.dividedPowers
  let y := envelopeCoord (A := botDPRing B) (ι := Fin (0+1) × V.V) E (0,j)
  have h : partialLast V 0 i (chartY V j) =
      F.of (envelopeDelta (A := botDPRing B) (ι := Fin (0+1) × V.V) E (0,i) y) :=
    Subtype.ext (funext fun n => PDCoordinate.deriv_val (A := botDPRing B)
      (ι := Fin (0+1) × V.V) E (0,i) (F.of y) n y rfl)
  rw [h]
  have he := envelopeDelta_coord (A := botDPRing B) (ι := Fin (0+1) × V.V) E (0,i) (0,j)
  unfold y
  rw [he]
  by_cases h : i = j
  · rw [ite_eq_left (by rw [h]), ite_eq_left h, map_one]; rfl
  · rw [ite_eq_right (by simpa using h), ite_eq_right h, map_zero]; rfl

private theorem chart_paths
    (U : T(V,0) →ₐ[B] T(V,0))
    (hk : ∀ x ∈ completedPDIdeal (E(V,0)).object.dividedPowers, U x = 0)
    (hm : ∀ x, U x - x ∈ completedPDIdeal (E(V,0)).object.dividedPowers) :
    letI : DecidableEq V.V := fun _ _ => Classical.propDecidable _
    let D := partialLast V 0
    let Y := chartY V
    let z := fun (S : Finset V.V) j => if j ∈ S then U (Y j) else Y j
    ∃ T : Finset V.V → T(V,0) → T(V,0), (∀ x, T ∅ x = x) ∧
      (∀ x, T Finset.univ x = U x) ∧
      ∀ S i, i ∉ S → ∃ I : T(V,0) →ₗ[B] T(V,0),
        (∀ x, I (D i x) = T (insert i S) x - T S x) ∧
        ∀ x k, D k (I x) = (∑ j, I (D j x) * D k (z S j)) +
          T (insert i S) x * D k (z (insert i S) i - z S i) := by
  let : DecidableEq V.V := fun _ _ => Classical.propDecidable _
  let : DecidableEq (Fin (0+1) × V.V) := fun _ _ => Classical.propDecidable _
  let : Unique (Fin (0+1)) := inferInstanceAs (Unique (Fin 1))
  intro D Y z
  let j (i : V.V) : Fin (0+1) × V.V := (0,i)
  let m (S : Finset V.V) := S.image j
  have hmem (i : V.V) (S : Finset V.V) : j i ∈ m S ↔ i ∈ S := by
    simp [m,j]
  have hu : m Finset.univ = Finset.univ := by
    ext ⟨k,i⟩
    obtain rfl : k = 0 := Subsingleton.elim _ _
    exact (hmem i _).trans (iff_of_true (Finset.mem_univ _) (Finset.mem_univ _))
  obtain ⟨T,he,ha,hI⟩ := PDCoordinate.paths (A := botDPRing B) (ι := Fin (0+1) × V.V)
    (E(V,0)) U.toRingHom (fun a => U.commutes a) hk hm
  refine ⟨fun S => T (m S), fun x => ?_, fun x => ?_, fun S i hi => ?_⟩
  · dsimp only; rw [show m ∅ = ∅ from Finset.image_empty j]; exact he x
  · dsimp only; rw [hu]; exact ha x
  obtain ⟨I,hl,h',hg⟩ := hI (m S) (j i) (mt (hmem _ _).mp hi)
  have hin : m (insert i S) = insert (j i) (m S) := Finset.image_insert _ _ _
  refine ⟨{ I with map_smul' := hl }, fun x => ?_, fun x k => ?_⟩
  · dsimp only; rw [hin]; exact h' x
  have h := hg x (j k)
  rw [Fintype.sum_prod_type, Fintype.sum_unique, show (default : Fin (0+1)) = 0 from
    Subsingleton.elim _ _, ← hin] at h
  have hj (i : V.V) (S) : ((0 : Fin (0+1)),i) ∈ m S ↔ i ∈ S := hmem i S
  simp only [hj, hmem] at h
  exact h

private theorem residue_polynomial {R : DividedPowerRing.{u}} {R₁ : Type u} [CommRing R₁]
    {r : R →+* R₁} {J : Ideal R₁} {hJ : R.ideal.map r ≤ J} (P : DividedPowerEnvelope R r J hJ)
    (x : (pdSystem P.object.dividedPowers).limit) :
    ∃ z, x.val 1 = Ideal.Quotient.mk _ (P.algebraMap.toRingHom z) := by
  let F := pdSystem P.object.dividedPowers
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val 1)
  obtain ⟨-, π, hπ, -, -, hker, -⟩ := dividedPowerEnvelope_factorization _ _ _ _ P
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (π y)
  refine ⟨z, hy.symm.trans (Ideal.Quotient.eq.mpr ?_)⟩
  have h : F.level 1 = P.object.ideal := by
    change (Nat.factorial 1 : P.object) • P.object.dividedPowers.pdFiltration 1 = _
    rw [P.object.dividedPowers.pdFiltration_one, Nat.factorial_one, Nat.cast_one, one_smul]
  rw [h.trans hker.symm, RingHom.mem_ker, map_sub, sub_eq_zero]
  exact hz.symm.trans (RingHom.congr_fun hπ z).symm

/-- Every element has a polynomial representative modulo the PD ideal. -/
public theorem represents_exists (x : T(V,0)) :
    ∃ z, Represents V x z := residue_polynomial E(V,0) x

/-- Augmentation of the completed envelope. -/
public def aug : T(V,0) →ₐ[B] V.R.ring := (residue V).choose

/-- Augmentation on polynomial representatives. -/
public theorem aug_apply (x : T(V,0)) (z : Pol) (h : Represents V x z) :
    aug V x = MvPolynomial.aeval (fun i => i.2.val) z := (residue V).choose_spec.1 x z h

/-- Evaluating the single-vertex column on words induces the comparison with forms. -/
public theorem column_eval :
    ∃ a : column (partialLast V 0) (partial_comm V 0) ⟶
        KaehlerDifferential.deRhamComplex B V.R.ring,
      QuasiIso a ∧ ∀ q (x : T(V,0)) (w : Fin q → V.V),
        a.f q (x ⊗ₜ[B] ιMulti B q (fun k => Finsupp.single (w k) 1)) =
          aug V x • ιMulti V.R.ring q (fun k => d₀ (w k).val) := by
  let ε := aug V
  have h : ε = (residue V).choose := rfl
  obtain ⟨hd,hk,s,hs⟩ := (residue V).choose_spec.2
  rw [← h] at hd hk hs
  let v := fun j : V.V => j.val
  obtain ⟨a,ha,-⟩ := evaluation (partialLast V 0) ε v (partial_comm V 0) hd
  refine ⟨a,?_,ha⟩
  let U := s.comp ε
  have hy (j : V.V) : ε (chartY V j) = j.val :=
    (aug_apply V (chartY V j) (MvPolynomial.X (0,j)) rfl).trans (MvPolynomial.aeval_X _ _)
  have h0 (x) (hx : x ∈ completedPDIdeal (E(V,0)).object.dividedPowers) : U x = 0 := by
    rw [← hk] at hx
    change ε x = 0 at hx
    rw [show U x = s (ε x) from rfl, hx, map_zero]
  have h1 (x) : U x - x ∈ completedPDIdeal (E(V,0)).object.dividedPowers := by
    rw [← hk]
    change ε (s (ε x) - x) = 0
    rw [map_sub, hs, sub_self]
  exact eval_quasi (partialLast V 0) ε v (partial_comm V 0) hd (partial_mul V 0)
    (chartY V) (fun i j => by
      rw [chartY_delta]
      by_cases h : i = j <;> simp only [h, ite_true, ite_false]) hy s hs (chart_paths V U h0 h1)
    (fun q => LinearEquiv.refl B _) a ha

end Masullo.PartII.Chapter2.FactorialNerve
