module

public import Masullo.PartII.Chapter3.Crystals.CoefficientComparison.DeRhamUncompleted_Operators

noncomputable section
namespace Masullo.ADIV.UncompletedCoefficientComparison.First
open scoped Classical TensorProduct
universe u
/-- Substitutions fixing vertex one and moving vertex zero to the section,
one coordinate at a time. -/
public structure Substitutions {ι P Q : Type u} [Fintype ι] [CommRing P] [CommRing Q]
    (a b : P →+* Q) (diag : Q →+* P) (U : P →+* P) (Y : ι → P)
    (D : ι → P →+ P) (D₀ D₁ : ι → Q →+ Q) where
  t : Finset ι → (Q →+* P)
  empty : ∀ x, t ∅ x = diag x
  fixed : ∀ S x, t S (b x) = x
  full : ∀ x, t Finset.univ (a x) = U x
  same : ∀ S x, U (t S x) = U (diag x)
  chain : let z := fun (S : Finset ι) j => if j ∈ S then U (Y j) else Y j
          ∀ S x k, D k (t S x) = (∑ j, t S (D₀ j x) * D k (z S j)) + t S (D₁ k x)
  independent : ∀ S i x, D₀ i x = 0 → t (insert i S) x = t S x

namespace Motion
variable {R P Q M L B ι : Type u} [CommRing R] [CommRing P] [CommRing Q] [CommRing B]
  [AddCommGroup M] [Module P M] [AddCommGroup L] [Module Q L] [Fintype ι]

/-- A finite dual basis for sections pulled back along one vertex. -/
@[expose] public def Spans (a : P →+* Q) (c : M → L) : Prop :=
  ∃ (n : ℕ) (v : Fin n → M) (u : Fin n → L →ₗ[Q] Q),
    (∀ y, ∑ j, u j y • c (v j) = y) ∧
    ∀ j x, ∃ r, u j (c x) = a r

private theorem Spans.induct {a : P →+* Q} {c : M → L} (h : Spans a c)
    (p : L → Prop) (hg : ∀ s : Q, ∀ x, p (s • c x))
    (hz : p 0) (ha : ∀ y z, p y → p z → p (y+z)) (y : L) : p y := by
  obtain ⟨n,v,u,he,-⟩ := h
  rw [← he y]
  exact Finset.sum_induction _ _ ha hz (fun j _ => hg _ _)

private theorem Spans.differentiate {a : P →+* Q} {c : M → L} (h : Spans a c)
    (d : Q →+ Q) (h₀ : ∀ r, d (a r) = 0)
    (hm : ∀ x y, d (x*y) = x * d y + y * d x) :
    ∃ E : L →+ L, (∀ s : Q, ∀ x, E (s • c x) = d s • c x) ∧
      ∀ s : Q, ∀ y, E (s • y) = d s • y + s • E y := by
  obtain ⟨n,v,u,he,hb⟩ := h
  let E : L →+ L :=
    { toFun := fun y => ∑ j, d (u j y) • c (v j)
      map_zero' := by simp only [map_zero, zero_smul, Finset.sum_const_zero]
      map_add' := fun y z => by simp only [map_add, add_smul, Finset.sum_add_distrib] }
  have hs (s : Q) (y) : E (s • y) = d s • y + s • E y := by
    conv => rhs; lhs; rhs; rw [← he y]
    change ∑ j, d (u j (s • y)) • c (v j) = _ + s • ∑ j, d (u j y) • c (v j)
    simp only [map_smul, smul_eq_mul, hm, add_smul, Finset.sum_add_distrib, Finset.smul_sum,
      smul_smul, mul_comm (d s)]
    rw [add_comm]
  refine ⟨E, fun s x => ?_, hs⟩
  have hx : E (c x) = 0 := by
    change ∑ j, d (u j (c x)) • c (v j) = 0
    apply Finset.sum_eq_zero
    intro j _
    obtain ⟨r,hr⟩ := hb j x
    rw [hr, h₀, zero_smul]
  rw [hs, hx, smul_zero, add_zero]

private theorem Spans.specialize {b : P →+* Q} {l : M → L} (h : Spans b l)
    (π : L →+ M) (hπ : ∀ x, π (l x) = x)
    (d t : Q →+* P) (hd : ∀ s : Q, ∀ y, π (s • y) = d s • π y)
    (hdb : ∀ x, d (b x) = x) (htb : ∀ x, t (b x) = x) :
    ∃ e : L →+ M, (∀ s : Q, ∀ y, e (s • y) = t s • e y) ∧ ∀ x, e (l x) = x := by
  obtain ⟨n,v,u,he,hb⟩ := h
  let e : L →+ M :=
    { toFun := fun y => ∑ j, t (u j y) • v j
      map_zero' := by simp only [map_zero, zero_smul, Finset.sum_const_zero]
      map_add' := fun y z => by simp only [map_add, add_smul, Finset.sum_add_distrib] }
  refine ⟨e, fun s y => ?_, fun x => ?_⟩
  · change ∑ j, t (u j (s • y)) • v j = t s • ∑ j, t (u j y) • v j
    simp only [map_smul, smul_eq_mul, map_mul, Finset.smul_sum, mul_smul]
  · refine Eq.trans ?_ ((congrArg π (he (l x))).trans (hπ x))
    rw [map_sum]
    change ∑ j, t (u j (l x)) • v j = _
    apply Finset.sum_congr rfl
    intro j _
    obtain ⟨r,hr⟩ := hb j x
    rw [hd,hr,htb,hdb,hπ]

/-- Infinitesimal transport on the two vertices. The coordinate operators
on the first vertex use coefficients at the second as constants. -/
public structure PairData (P Q M L ι : Type u) [CommRing P] [CommRing Q]
    [AddCommGroup M] [Module P M] [AddCommGroup L] [Module Q L] where
  a : P →+* Q
  b : P →+* Q
  diag : Q →+* P
  c : M →+ L
  l : M →+ L
  π : L →+ M
  ca : ∀ r : P, ∀ x, c (r • x) = a r • c x
  pd : ∀ s : Q, ∀ y, π (s • y) = diag s • π y
  pc : ∀ x, π (c x) = x
  pl : ∀ x, π (l x) = x
  spansC : Spans a c
  spansL : Spans b l
  D : ι → P →+ P
  D₀ : ι → Q →+ Q
  D₁ : ι → Q →+ Q
  mul : ∀ k x y, D₁ k (x*y) = x * D₁ k y + y * D₁ k x
  hmul : ∀ i t r, D₀ i (t * b r) = D₀ i t * b r
  const : ∀ k x, D₁ k (a x) = 0
  comm : ∀ k i x, D₁ k (D₀ i x) = D₀ i (D₁ k x)
  E : ι → L →+ L
  conn : ι → M →+ M
  product : ∀ k (s : Q) y, E k (s • y) = D₀ k s • y + s • E k y
  commute : ∀ i j y, E i (E j y) = E j (E i y)
  constL : ∀ k x, E k (l x) = 0
  face : ∀ k x, E k (c x) = c (conn k x)
  fixed : ∀ y, (∀ i, E i y = 0) → l (π y) = y
  leibniz : ∀ k (r : P) x, conn k (r • x) = D k r • x + r • conn k x

variable (D : PairData P Q M L ι)

/-- The complementary coordinate derivative can be read in the first
trivialization. Commuting it with the first derivatives shows that it
acts on sections at the other vertex by their connection. -/
private theorem second {Y : ι → P} {U : P →+* P}
    (s : Substitutions D.a D.b D.diag U Y D.D D.D₀ D.D₁)
    (hY : ∀ k j, D.D k (Y j) = if k = j then 1 else 0)
    (k : ι) :
    ∃ J : L →+ L, (∀ x, J (D.c x) = 0) ∧
      (∀ s : Q, ∀ x, J (s • D.l x) = D.D₁ k s • D.l x + s • D.l (D.conn k x)) ∧
      ∀ i y, D.E i (J y) = J (D.E i y) := by
  obtain ⟨J,hj,hp⟩ := D.spansC.differentiate (D.D₁ k) (D.const k) (D.mul k)
  have hz (x) : J (D.c x) = 0 := by
    have h := hj (D.a 1) x
    rw [D.const, map_one, one_smul, zero_smul] at h
    exact h
  have hc (i y) : D.E i (J y) = J (D.E i y) := by
    induction y using D.spansC.induct with
    | hg t x => rw [hj, D.product, D.product, D.face, map_add, hj, hj, D.comm]
    | hz => simp only [map_zero]
    | ha _ _ h g => simp only [map_add,h,g]
  have hdiag (t) : D.D k (D.diag t) = D.diag (D.D₀ k t) + D.diag (D.D₁ k t) := by
    have h := s.chain ∅ t k
    simpa only [s.empty, Finset.notMem_empty, ite_false, hY, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] using h
  have hπ (y) : D.conn k (D.π y) = D.π (D.E k y) + D.π (J y) := by
    induction y using D.spansC.induct with
    | hg t x =>
      rw [D.pd, D.pc, D.leibniz, hdiag, add_smul, D.product, D.face, hj, map_add, D.pd,
        D.pd, D.pd, D.pc, D.pc]
      abel
    | hz => simp only [map_zero,add_zero]
    | ha _ _ h g => simp only [map_add,h,g]; abel
  refine ⟨J, hz, fun t x => ?_, hc⟩
  have e := hπ (D.l x)
  rw [D.pl, D.constL, map_zero, zero_add] at e
  have he := D.fixed (J (D.l x)) (fun i => by rw [hc,D.constL,map_zero])
  rw [hp, e, he]

variable (Y : ι → P) (U : P →+* P)
    (s : Substitutions D.a D.b D.diag U Y D.D D.D₀ D.D₁)

private theorem evaluation
    (hY : ∀ k j, D.D k (Y j) = if k = j then 1 else 0) :
    let z := fun (S : Finset ι) j => if j ∈ S then U (Y j) else Y j
    ∃ e : Finset ι → (L →+ M),
      (∀ S t y, e S (t • y) = s.t S t • e S y) ∧
      (∀ x, e ∅ (D.c x) = x) ∧ (∀ S x, e S (D.l x) = x) ∧
      (∀ S i y, D.E i y = 0 → e (insert i S) y = e S y) ∧
      ∀ k, ∃ J : L →+ L, (∀ x, J (D.c x) = 0) ∧
        (∀ i y, D.E i (J y) = J (D.E i y)) ∧
        ∀ S y, D.conn k (e S y) =
          (∑ j, D.D k (z S j) • e S (D.E j y)) + e S (J y) := by
  intro z
  have db (x) : D.diag (D.b x) = x := (s.empty _).symm.trans (s.fixed ∅ x)
  choose e he hl using fun S => D.spansL.specialize D.π D.pl D.diag (s.t S) D.pd db (s.fixed S)
  have hp (i t x) : D.E i (t • D.l x) = D.D₀ i t • D.l x := by
    rw [D.product, D.constL, smul_zero, add_zero]
  refine ⟨e, he, ?_, hl, ?_, ?_⟩
  · have h (y) : e ∅ y = D.π y := by
      induction y using D.spansL.induct with
      | hg t x => rw [he,hl,D.pd,D.pl,s.empty]
      | hz => rw [map_zero,map_zero]
      | ha _ _ h g => rw [map_add,map_add,h,g]
    intro x
    rw [h,D.pc]
  · intro S i y hy
    obtain ⟨n,v,u,hu,hb⟩ := D.spansL
    have h (j) : D.D₀ i (u j y) = 0 := by
      have ha (t : Q) (x) : D.D₀ i (u j (t • D.l x)) = u j (D.E i (t • D.l x)) := by
        obtain ⟨r,hr⟩ := hb j x
        rw [hp,map_smul (u j),map_smul (u j),hr]
        have h : D.D₀ i (t * D.b r) = D.D₀ i t * D.b r := by
          exact D.hmul i t r
        exact h
      have ht : D.D₀ i (u j y) = u j (D.E i y) := by
        rw [← hu y, map_sum, map_sum, map_sum, map_sum]
        exact Finset.sum_congr rfl (fun k _ => ha _ _)
      rw [ht,hy,map_zero]
    rw [← hu y,map_sum,map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [he,he,hl,hl,s.independent _ _ _ (h j)]
  · intro k
    obtain ⟨J,hj,hjp,hc⟩ := second D s hY k
    refine ⟨J,hj,hc,fun S y => ?_⟩
    induction y using D.spansL.induct with
    | hz => simp only [map_zero,smul_zero,Finset.sum_const_zero,add_zero]
    | ha _ _ h g => simp only [map_add,h,g,smul_add,Finset.sum_add_distrib]; abel
    | hg t x =>
      have h : D.D k (s.t S t) =
          (∑ j, s.t S (D.D₀ j t) * D.D k (z S j)) + s.t S (D.D₁ k t) := s.chain S t k
      simp only [he,hl,hp,hjp,D.leibniz,h,add_smul,Finset.sum_smul,map_add,smul_smul]
      simp only [mul_comm (D.D k _),add_assoc]

variable [Module R M] [Module R L] [Algebra R P] [IsScalarTower R P M]

/-- A finite family of changes of a single coordinate, with the fundamental
theorem of calculus and the moving endpoint term for each integral. -/
public structure Integrals (R : Type u) [CommRing R] {P M ι : Type u}
    [CommRing P] [AddCommGroup M] [Module P M] [Module R M] [Fintype ι]
    (D : ι → P →+ P) (conn : ι → M →+ M) (Y : ι → P) (U : P →+* P)
    (vanishes : M → Prop) where
  F : Finset ι → M → M
  start : ∀ x, F ∅ x = x
  finish : ∀ r : P, ∀ x, F Finset.univ (r • x) = U r • F Finset.univ x
  add : ∀ x y, F Finset.univ (x+y) = F Finset.univ x + F Finset.univ y
  move :
    let z := fun (S : Finset ι) j => if j ∈ S then U (Y j) else Y j
    ∀ S i, i ∉ S → ∃ I : M →ₗ[R] M, (∀ x, vanishes (I x)) ∧
      (∀ x, I (conn i x) = F (insert i S) x - F S x) ∧
      ∀ x k, conn k (I x) = (∑ j, D k (z S j) • I (conn j x)) +
        D k (z (insert i S) i - z S i) • F (insert i S) x

include s in
public theorem integrals {V : Type u} [AddCommGroup V] [Module B V]
    (hY : ∀ k j, D.D k (Y j) = if k = j then 1 else 0)
    (ε : P →+* B) (hε : ∀ x, ε (U x) = ε x)
    (r : M →+ V) (hr : ∀ t : P, ∀ x, r (t • x) = ε t • r x)
    (hL : ∀ (t : R) (y : L), t • y = D.b (algebraMap R P t) • y)
    (hc : ∀ (t : R) (x : M), D.c (t • x) = t • D.c x)
    (prim : ∀ i, ∃ H : L →ₗ[R] L, ∀ x, D.E i (H x) = x) :
    Nonempty (Integrals R D.D D.conn Y U (fun x => r x = 0)) := by
  obtain ⟨e, he, hstart, hl, hind, hchain⟩ := evaluation D Y U s hY
  have hsame (S : Finset ι) (y : L) : r (e S y) = r (D.π y) := by
    have hv (x) : ε (s.t S x) = ε (D.diag x) := by rw [← hε, s.same, hε]
    have h (y : L) : r (e S y) = r (D.π y) := by
      induction y using D.spansL.induct with
      | hg t x => rw [he,hl,D.pd,D.pl,hr,hr,hv]
      | hz => simp only [map_zero]
      | ha _ _ h g => rw [map_add,map_add,map_add,map_add,h,g]
    exact h _
  refine ⟨⟨fun S x => e S (D.c x), hstart, fun t x => ?_, fun x y => ?_, ?_⟩⟩
  · rw [D.ca,he,s.full]
  · rw [map_add,map_add]
  intro z S i _
  obtain ⟨H,hH⟩ := prim i
  let K := H.toAddMonoidHom.comp D.c
  have hk (x) : D.E i (K x) = D.c x := hH _
  let I : M →ₗ[R] M :=
    { (e (insert i S) - e S).comp K with
      map_smul' := fun t x => by
        have hx : K (t • x) = t • K x := by
          change H (D.c _) = t • H _
          rw [hc,map_smul]
        change e (insert i S) (K (t • x)) - e S (K (t • x)) = t • (e (insert i S) (K x) - e S (K x))
        rw [hx,hL,he,he,s.fixed,s.fixed,algebraMap_smul,algebraMap_smul,smul_sub] }
  have diff (x y) (h : D.E i y = D.c x) : e (insert i S) y - e S y = I x := by
    have hh := hind S i (y - K x) (by rw [map_sub,h,hk,sub_self])
    rw [map_sub,map_sub] at hh
    change _ = e (insert i S) (K x) - e S (K x)
    exact sub_eq_sub_iff_sub_eq_sub.mp hh
  refine ⟨I, fun x => ?_, fun x => (diff _ (D.c x) (D.face i x)).symm, fun x k => ?_⟩
  · change r (e _ (K x) - e _ (K x)) = 0
    rw [map_sub,hsame,hsame,sub_self]
  · obtain ⟨J,hj,hj',hg⟩ := hchain k
    have hJ := hind S i (J (K x)) (by rw [hj',hk,hj])
    have hE (j) := diff (D.conn j x) (D.E j (K x)) (by rw [D.commute,hk,D.face])
    change D.conn k (e (insert i S) (K x) - e S (K x)) = _
    rw [map_sub,hg,hg,hJ,add_sub_add_right_eq_sub,← Finset.sum_sub_distrib]
    let g := fun j => D.D k (z (insert i S) j) • e (insert i S) (D.E j (K x)) -
      D.D k (z S j) • e S (D.E j (K x))
    let w := fun j => D.D k (z S j) • I (D.conn j x)
    change ∑ j, g j = (∑ j, w j) + _
    rw [← sub_eq_iff_eq_add',← Finset.sum_sub_distrib,Finset.sum_eq_single i]
    · unfold g w
      rw [← hE,hk,map_sub,sub_smul,smul_sub]
      abel
    · intro j _ hji
      have h : z (insert i S) j = z S j := by simp only [z,Finset.mem_insert,hji,false_or]
      unfold g w
      rw [h,← hE,smul_sub,sub_self]
    · exact fun h => (h (Finset.mem_univ _)).elim

end Motion
end Masullo.ADIV.UncompletedCoefficientComparison.First
