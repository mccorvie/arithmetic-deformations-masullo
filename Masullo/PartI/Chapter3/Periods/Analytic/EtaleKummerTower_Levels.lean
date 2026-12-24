module

public import Masullo.PartI.Chapter3.Periods.Analytic.EtaleKummerTower_Basic
public import Masullo.PartI.Chapter3.Periods.Analytic.VerySmallCover
import Masullo.PartI.Chapter3.Periods.Analytic.EtaleKummerTower_Levels_Imports

/-!
# The Kummer tower of a framed algebra

Complete I.3.5.3.1, p. 102, via BS Theorem 17.2, pp. 117–118.
Use the maps below with g = F.torus and hg = F.torus_etale for a
very small frame F. Extra generating units are immaterial to this tower.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.EtaleKummerTower

open Ideal KummerTorus TauCeti TauCeti.Perfectoid TauCeti.Huber
open scoped TensorProduct nonZeroDivisors NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

scoped notation "Laurent(" d ")" => Localization.Away (VerySmallFrame.variableProduct ℤ d)

section

variable {D A R T : Type} [CommRing D] [CommRing A] [CommRing R] [CommRing T]
  [Algebra D A] [Algebra D R] {l : A →+* T} {r : R →+* T} {ι : Type}

private def transportedBasis (s : Square 0 (algebraMap D A) (algebraMap D R) l r)
    (b : Module.Basis ι D R) :
    letI := l.toAlgebra
    Module.Basis ι A T :=
  letI := l.toAlgebra
  letI := zero_complete T
  letI := zero_complete (A ⊗[D] R)
  let t := Square.tensor 0 D A R
  let e : A ⊗[D] R ≃ₐ[A] T := AlgEquiv.ofCommutes (t.equiv s) (t.equiv_left s)
  (b.baseChange A).map e.toLinearEquiv

private theorem transportedBasis_apply (s : Square 0 (algebraMap D A) (algebraMap D R) l r)
    (b : Module.Basis ι D R) (j : ι) :
    letI := l.toAlgebra
    transportedBasis s b j = r (b j) := by
  let := l.toAlgebra
  have := zero_complete T
  have := zero_complete (A ⊗[D] R)
  rw [transportedBasis, Module.Basis.map_apply, Module.Basis.baseChange_apply]
  exact (Square.tensor 0 D A R).equiv_right s (b j)

end

section Coordinates

open MvPolynomial

variable (p d : ℕ) [Fact p.Prime] (V : Type) [CommRing V]

local notation "C" => Torus(p, V, stage p d 0)

private theorem coord_unit (i : Fin d) : IsUnit (coord p d V i 0) := by
  rw [coord_eq]
  exact (Group.isUnit (Multiplicative.ofAdd (numerators p d 0 (Pi.single i 1)))).map
    (AddMonoidAlgebra.of V (stage p d 0)) |>.map (algebraMap _ C)

private theorem product_unit : IsUnit ((aeval (R := ℤ) (fun i => coord p d V i 0)).toRingHom
    (VerySmallFrame.variableProduct ℤ d)) := by
  rw [VerySmallFrame.variableProduct, map_prod, IsUnit.prod_univ_iff]
  intro i
  exact (aeval_X (R := ℤ) (fun j => coord p d V j 0) i).symm ▸ coord_unit p d V i

/-- The integral Laurent coordinates at level zero. -/
def fromLaurent : Laurent(d) →+* C :=
  IsLocalization.Away.lift _ (product_unit p d V)

theorem fromLaurent_X (i : Fin d) :
    fromLaurent p d V (algebraMap (MvPolynomial (Fin d) ℤ) _ (X i)) = coord p d V i 0 :=
  (IsLocalization.Away.lift_eq _ (product_unit p d V) _).trans (aeval_X _ _)

end Coordinates

section ChartMaps

variable {p : ℕ} {D A R A' R' : Type} [CommRing D] [CommRing A] [CommRing R]
  [CommRing A'] [CommRing R'] {f : D →+* A} {g : D →+* R} {f' : D →+* A'} {g' : D →+* R'}
  (u : A →+* A') (v : R →+* R')

/-- Change either or both factors by maps respecting the Laurent coordinates. -/
def change (p : ℕ) (hu : ∀ x, u (f x) = f' x) (hv : ∀ x, v (g x) = g' x) :
    ChartRing p f g →+* ChartRing p f' g' :=
  (chart p f g).desc ((toric p f' g').comp u) ((functions p f' g').comp v)
    (fun x => by rw [RingHom.comp_apply, RingHom.comp_apply, hu, hv, (chart p f' g').comm])

theorem change_toric (hu : ∀ x, u (f x) = f' x) (hv : ∀ x, v (g x) = g' x) (a : A) :
    change u v p hu hv (toric p f g a) = toric p f' g' (u a) :=
  (chart p f g).left _ _ _ _

theorem change_functions (hu : ∀ x, u (f x) = f' x) (hv : ∀ x, v (g x) = g' x) (a : R) :
    change u v p hu hv (functions p f g a) = functions p f' g' (v a) :=
  (chart p f g).right _ _ _ _

end ChartMaps

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) (d : ℕ)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "A" n:max => Torus(q, O, stage q d n)
local notation "B" => Torus(q, O, lattice q d)

@[expose] def stageMap (n : ℕ) : Laurent(d) →+* A n :=
  (transition q d O (Nat.zero_le n)).toRingHom.comp (fromLaurent q d O)

@[expose] def limitMap : Laurent(d) →+* B :=
  (toLimit q d O 0).toRingHom.comp (fromLaurent q d O)

theorem stageMap_zero : stageMap c d 0 = fromLaurent q d O :=
  RingHom.ext fun _ => transition_id q d O 0 _

scoped notation "Stage(" p ", " c ", " d ", " g ", " n ")" =>
  ChartRing p (stageMap c d n) g
scoped notation "Limit(" p ", " c ", " d ", " g ")" =>
  ChartRing p (limitMap c d) g

variable {R : Type} [CommRing R] (g : Laurent(d) →+* R)

local notation "S" n:max => Stage(q, c, d, g, n)
local notation "U" => Limit(q, c, d, g)

section Transitions

variable {m n k : ℕ}

/-- Transition between finite levels of the completed chart. -/
@[expose] def step (h : m ≤ n) : S m →+* S n :=
  change (transition q d O h).toRingHom (RingHom.id R) q
    (fun x => transition_comp q d O (Nat.zero_le m) h (fromLaurent q d O x)) (fun _ => rfl)

/-- The map of a finite level into the completed limit. -/
@[expose] def intoLimit (n : ℕ) : S n →+* U :=
  change (toLimit q d O n).toRingHom (RingHom.id R) q
    (fun x => toLimit_transition q d O (Nat.zero_le n) (fromLaurent q d O x)) (fun _ => rfl)

theorem step_toric (h : m ≤ n) (a : A m) :
    step c d g h (toric q _ _ a) = toric q _ _ (transition q d O h a) :=
  by erw [step, change_toric]; rfl

theorem step_functions (h : m ≤ n) (a : R) :
    step c d g h (functions q _ _ a) = functions q _ _ a :=
  by erw [step, change_functions]; rfl

theorem intoLimit_toric (n : ℕ) (a : A n) :
    intoLimit c d g n (toric q _ _ a) = toric q _ _ (toLimit q d O n a) :=
  by erw [intoLimit, change_toric]; rfl

theorem intoLimit_functions (n : ℕ) (a : R) :
    intoLimit c d g n (functions q _ _ a) = functions q _ _ a :=
  by erw [intoLimit, change_functions]; rfl

theorem step_id (n : ℕ) : step c d g (le_refl n) = RingHom.id (S n) := by
  apply (chart q _ _).ext
  · intro x
    rw [step_toric, transition_id, RingHom.id_apply]
  · exact step_functions c d g _

theorem step_comp (h : m ≤ n) (i : n ≤ k) :
    (step c d g i).comp (step c d g h) = step c d g (h.trans i) := by
  apply (chart q _ _).ext
  · intro x
    rw [RingHom.comp_apply, step_toric, step_toric, transition_comp, step_toric]
  · intro x
    rw [RingHom.comp_apply, step_functions, step_functions, step_functions]

theorem intoLimit_step (h : m ≤ n) :
    (intoLimit c d g n).comp (step c d g h) = intoLimit c d g m := by
  apply (chart q _ _).ext
  · intro x
    rw [RingHom.comp_apply, step_toric, intoLimit_toric, toLimit_transition, intoLimit_toric]
  · intro x
    rw [RingHom.comp_apply, step_functions, intoLimit_functions, intoLimit_functions]

end Transitions

/-- The structural square over level zero for an arbitrary toric change of base. -/
theorem baseSquare {T : Type} [CommRing T] (i : A 0 →+* T) (f : Laurent(d) →+* T)
    (j : S 0 →+* ChartRing q f g)
    (hf : f = i.comp (fromLaurent q d O))
    (hl : ∀ a, j (toric q _ _ a) = toric q _ _ (i a))
    (hr : ∀ b, j (functions q _ _ b) = functions q _ _ b) :
    Square q (toric q (stageMap c d 0) g) i j (toric q f g) := by
  have eq : f = i.comp (stageMap c d 0) := by rw [stageMap_zero, hf]
  exact ((chart q (stageMap c d 0) g).cancel (i := i)
    (a := toric q f g) (b := functions q f g)
    (by rw [← eq]; exact chart q f g) hl hr).flip

theorem stageSquare (n : ℕ) :
    Square q (toric q (stageMap c d 0) g) (transition q d O (Nat.zero_le n)).toRingHom
      (step c d g (Nat.zero_le n)) (toric q (stageMap c d n) g) :=
  baseSquare c d g _ _ _ rfl (step_toric c d g _) (step_functions c d g _)

theorem limitSquare :
    Square q (toric q (stageMap c d 0) g) (toLimit q d O 0).toRingHom
      (intoLimit c d g 0) (toric q (limitMap c d) g) :=
  baseSquare c d g _ _ _ rfl (intoLimit_toric c d g _) (intoLimit_functions c d g _)

section Precision

local notation "G" M:max k:max => AddMonoidAlgebra ModK(q, k, O) M

/-- The base algebra at finite precision is the period model modulo pᵏ.
The Laurent polynomial ring is written as the group algebra of stage zero. -/
def stageReduction (n k : ℕ) :
    letI := ((modMap q k (toric q (stageMap c d 0) g)).comp
      (reduction (stage q d 0) q O k).symm.toRingHom).toAlgebra
    letI := (((reduction (stage q d n) q O k).toRingHom.comp
      (modMap q k (transition q d O (Nat.zero_le n)).toRingHom)).comp
        (reduction (stage q d 0) q O k).symm.toRingHom).toAlgebra
    ModK(q, k, S n) ≃+* ModK(q, k, S 0) ⊗[G (stage q d 0) k] G (stage q d n) k :=
  (((stageSquare c d g n).modulo k).reindex (reduction _ _ _ _) (reduction _ _ _ _)).asTensor

/-- Reduction of the completed limit uses the ordinary group algebra on
the union of the finite lattices. -/
def limitReduction (k : ℕ) :
    letI := ((modMap q k (toric q (stageMap c d 0) g)).comp
      (reduction (stage q d 0) q O k).symm.toRingHom).toAlgebra
    letI := (((reduction (lattice q d) q O k).toRingHom.comp
      (modMap q k (toLimit q d O 0).toRingHom)).comp
        (reduction (stage q d 0) q O k).symm.toRingHom).toAlgebra
    ModK(q, k, U) ≃+* ModK(q, k, S 0) ⊗[G (stage q d 0) k] G (lattice q d) k :=
  ((limitSquare c d g).modulo k |>.reindex (reduction _ _ _ _) (reduction _ _ _ _)).asTensor

/-- Compute the finite-level reduction on products from the two factors. -/
theorem stageReduction_tmul (n k : ℕ) (x : S 0) (a : A n) :
    letI := ((modMap q k (toric q (stageMap c d 0) g)).comp
      (reduction (stage q d 0) q O k).symm.toRingHom).toAlgebra
    letI := (((reduction (stage q d n) q O k).toRingHom.comp
      (modMap q k (transition q d O (Nat.zero_le n)).toRingHom)).comp
        (reduction (stage q d 0) q O k).symm.toRingHom).toAlgebra
    stageReduction c d g n k (Ideal.Quotient.mk _
      (step c d g (Nat.zero_le n) x * toric q (stageMap c d n) g a)) =
        Ideal.Quotient.mk _ x ⊗ₜ[G (stage q d 0) k] reduction (stage q d n) q O k (Ideal.Quotient.mk _ a) :=
  (stageSquare c d g n).reduction_tmul k (reduction _ _ _ _) (reduction _ _ _ _) x a

/-- Compute the limit reduction on products from the two factors. -/
theorem limitReduction_tmul (k : ℕ) (x : S 0) (a : B) :
    letI := ((modMap q k (toric q (stageMap c d 0) g)).comp
      (reduction (stage q d 0) q O k).symm.toRingHom).toAlgebra
    letI := (((reduction (lattice q d) q O k).toRingHom.comp
      (modMap q k (toLimit q d O 0).toRingHom)).comp
        (reduction (stage q d 0) q O k).symm.toRingHom).toAlgebra
    limitReduction c d g k (Ideal.Quotient.mk _
      (intoLimit c d g 0 x * toric q (limitMap c d) g a)) =
        Ideal.Quotient.mk _ x ⊗ₜ[G (stage q d 0) k] reduction (lattice q d) q O k (Ideal.Quotient.mk _ a) :=
  (limitSquare c d g).reduction_tmul k (reduction _ _ _ _) (reduction _ _ _ _) x a

/-- Finite-precision presentation using the original ℤ-algebra R. Here the
common base is the reduction of the integral Laurent polynomial ring. -/
def stageReductionOverInt (n k : ℕ) :
    letI := (modMap q k g).toAlgebra
    letI := ((reduction (stage q d n) q O k).toRingHom.comp
      (modMap q k (stageMap c d n))).toAlgebra
    ModK(q, k, S n) ≃+* ModK(q, k, R) ⊗[ModK(q, k, Laurent(d))] G (stage q d n) k :=
  (((chart q (stageMap c d n) g).flip.modulo k).reindex
    (RingEquiv.refl _) (reduction _ _ _ _)).asTensor

/-- The same presentation over the integral Laurent ring at infinity. -/
def limitReductionOverInt (k : ℕ) :
    letI := (modMap q k g).toAlgebra
    letI := ((reduction (lattice q d) q O k).toRingHom.comp
      (modMap q k (limitMap c d))).toAlgebra
    ModK(q, k, U) ≃+* ModK(q, k, R) ⊗[ModK(q, k, Laurent(d))] G (lattice q d) k :=
  (((chart q (limitMap c d) g).flip.modulo k).reindex
    (RingEquiv.refl _) (reduction _ _ _ _)).asTensor

end Precision

section Rank

variable (n : ℕ)

/-- At finite levels even the ordinary tensor product over A₀ is complete. -/
theorem finiteSquare :
    Square 0 (toric q (stageMap c d 0) g) (transition q d O (Nat.zero_le n)).toRingHom
      (step c d g (Nat.zero_le n)) (toric q (stageMap c d n) g) := by
  let := (toric q (stageMap c d 0) g).toAlgebra
  let := baseAlgebra q d n O
  have hf := cycloFiniteFree c d n
  have := hf.1
  have := hf.2.1
  exact Square.finite q (A 0) (S 0) (A n) (stageSquare c d g n)

/-- The basis indexed by the exponent box exists even over the zero ring. -/
def stageBasis :
    letI := (step c d g (Nat.zero_le n)).toAlgebra
    Module.Basis (Fin d → ZMod (q ^ n)) (S 0) (S n) :=
  letI := (toric q (stageMap c d 0) g).toAlgebra
  letI := baseAlgebra q d n O
  transportedBasis (D := A 0) («A» := S 0) (R := A n)
    (finiteSquare c d g n) (KummerTorus.basis q d n O)

/-- Basis vectors are the images of the original torus monomials. -/
theorem stageBasis_apply (j : Fin d → ZMod (q ^ n)) :
    letI := (step c d g (Nat.zero_le n)).toAlgebra
    stageBasis c d g n j = toric q (stageMap c d n) g
      (algebraMap (AddMonoidAlgebra O (stage q d n)) (A n)
        (AddMonoidAlgebra.single (rep q d n j) 1)) := by
  let := (toric q (stageMap c d 0) g).toAlgebra
  let := baseAlgebra q d n O
  exact (transportedBasis_apply (D := A 0) («A» := S 0) (R := A n)
    (finiteSquare c d g n) (KummerTorus.basis q d n O) j).trans
      (congrArg (toric q (stageMap c d n) g) (basis_apply q d n O j))

theorem stageFiniteFree :
    letI := (step c d g (Nat.zero_le n)).toAlgebra
    Module.Finite (S 0) (S n) ∧ Module.Free (S 0) (S n) ∧
      (Nontrivial (S 0) → Module.finrank (S 0) (S n) = q ^ (n * d)) := by
  let := (step c d g (Nat.zero_le n)).toAlgebra
  have : NeZero (q ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let b := stageBasis c d g n
  exact ⟨Module.Finite.of_basis b, Module.Free.of_basis b,
    fun _ => (Module.finrank_eq_nat_card_basis b).trans (rank_card q d n)⟩

end Rank

theorem stageRegular (hg : g.Etale) (n : ℕ) : (q : S n) ∈ (S n)⁰ :=
  chart_regular q _ _ hg (regular _ (prime_norm c).1)

theorem limitRegular (hg : g.Etale) : (q : U) ∈ U⁰ :=
  chart_regular q _ _ hg (regular _ (prime_norm c).1)

private theorem root_exists : ∃ a : B, a ^ q = q := by
  have : IsAbsolutelyIntegrallyClosed O := .of_isIntegrallyClosed_of_isAlgClosed c.C
  obtain ⟨a,h⟩ := IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq (q : O) hp.out.pos
  exact ⟨algebraMap O B a, by rw [← map_pow, h, map_natCast]⟩

/-- Paper: BS Theorem 17.2, p. 118. The integral perfectoid limit of
the Kummer tower on an étale chart. -/
theorem integral (hg : g.Etale) : IsIntegralPerfectoid q U := by
  obtain ⟨a,h⟩ := root_exists c d
  have := cycloPerfectoid c d
  have := complete q (AddMonoidAlgebra O (lattice q d))
  exact chart_perfectoid q _ _ hg (regular _ (prime_norm c).1) a h

theorem tateLimit (hg : g.Etale) :
    letI := completeSpace_of_hasBasis (GenericRing.basis q U) (limitRegular c d g hg)
    letI := t2Space_of_hasBasis (GenericRing.basis q U) (limitRegular c d g hg)
    IsPerfectoidTateRing q (GenericRing q U) := by
  obtain ⟨a,h⟩ := root_exists c d
  have := integral c d g hg
  exact generic_perfectoid (limitRegular c d g hg) (toric q (limitMap c d) g a)
    (by rw [← map_pow, h, map_natCast])

end Masullo.Foundations.PrismaticSite.EtaleKummerTower
