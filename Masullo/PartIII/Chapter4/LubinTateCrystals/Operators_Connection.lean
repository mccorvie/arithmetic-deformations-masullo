module

public import Masullo.PartIII.Chapter4.LubinTateCrystals.Completions

/-! Complete, Theorem III.4.3.4.2, pp. 331–332. Finite-level calculations for the
passage between connections and normalized semilinear maps. -/

public section

noncomputable section

namespace Masullo.ADIII.LTCrystals.Taylor

open NumberField IsDedekindDomain CategoryTheory Opposite AlgebraicGeometry
open scoped Simplicial

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
variable {X : (smoothBSchemes H).FullSubcategory}

local notation "S" => PowerSeries (𝓞 H)

variable {N N' : VertexModules M X}

section Diagonal

/-- The splitting of the diagonal gives a retraction after tensoring. -/
theorem injective (N : VertexModules M X) (i : ConnIndex X) :
    Function.Injective (ConnTarget.toPullback N i) := by
  let p := (vertexMap M i 1 0).toRingHom
  let d : ringAt M i 1 → diagonalIdeal M i := fun a ↦
    ⟨a - vertexMap M i 1 0 (repeatVertex M i a), by
      rw [diagonalIdeal, RingHom.mem_ker, map_sub, repeatVertex_vertexMap, sub_self]⟩
  have hd (a b : ringAt M i 1) : d (a + b) = d a + d b := by
    apply Subtype.ext
    simp only [d, Submodule.coe_add, map_add, add_sub_add_comm]
  have hp (x : ringAt M i 0) (a : ringAt M i 1) : d (p x • a) = p x • d a := by
    apply Subtype.ext
    simp only [d, p, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Submodule.coe_smul_of_tower,
      smul_eq_mul, map_mul, repeatVertex_vertexMap, mul_sub]
  let L : ringAt M i 1 →+ Value N i →+ ConnTarget N i :=
    AddMonoidHom.mk' (fun a ↦ AddMonoidHom.mk' (ConnTarget.tmul (d a))
      (VertexTensor.tmul_add p (d a))) fun a b ↦ AddMonoidHom.ext fun x ↦
        (congrArg (fun z ↦ ConnTarget.tmul z x) (hd a b)).trans
          (VertexTensor.add_tmul p (d a) (d b) x)
  have hb (x a y) : L (p x • a) y = L a (x • y) :=
    (congrArg (fun z ↦ ConnTarget.tmul z y) (hp x a)).trans
      (VertexTensor.tmul_smul p x (d a) y).symm
  apply Function.LeftInverse.injective (g := VertexTensor.lift p L hb)
  intro z
  induction z using VertexTensor.inductionOn with
  | tmul a x =>
    have ha : d a.val = a := by
      have hz : repeatVertex M i a.val = 0 := RingHom.mem_ker.mp a.property
      exact Subtype.ext (by simp only [d, hz, map_zero, sub_zero])
    exact (congrArg (VertexTensor.lift p L hb) (ConnTarget.toPullback_tmul N i a x)).trans
      ((VertexTensor.lift_tmul p L hb a.val x).trans (congrArg (fun b ↦ ConnTarget.tmul b x) ha))
  | add x y hx hy =>
    let π := (VertexTensor.lift p L hb).comp (ConnTarget.toPullback N i)
    exact (map_add π x y).trans (congrArg₂ (· + ·) hx hy)

/-- Inclusion of the diagonal ideal tensor is natural in the system of modules. -/
theorem natural (φ : N ⟶ N') (i : ConnIndex X) (z : ConnTarget N i) :
    VertexPullback.map φ i 1 (ConnTarget.toPullback N i z) =
      ConnTarget.toPullback N' i (ConnTarget.map φ i z) := by
  induction z using VertexTensor.inductionOn with
  | tmul a x =>
    exact (congrArg _ (ConnTarget.toPullback_tmul N i a x)).trans
      ((VertexPullback.map_tmul φ i 1 _ _).trans
        ((congrArg _ (ConnTarget.map_tmul φ i a x)).trans
          (ConnTarget.toPullback_tmul N' i a _)).symm)
  | add x y hx hy =>
    let L := (VertexPullback.map φ i 1).comp (ConnTarget.toPullback N i)
    let R := (ConnTarget.toPullback N' i).comp (ConnTarget.map φ i)
    exact (map_add L x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add R x y).symm)

private theorem finiteExpression {N : VertexModules M X} (i : ConnIndex X) (z : ConnTarget N i) :
    ∃ (n : ℕ) (a : Fin n → diagonalIdeal M i) (x : Fin n → Value N i),
      z = ∑ l, ConnTarget.tmul (a l) (x l) := by
  induction z using VertexTensor.inductionOn with
  | tmul a x => exact ⟨1, fun _ ↦ a, fun _ ↦ x, (Fin.sum_univ_one (fun _ : Fin 1 ↦ ConnTarget.tmul a x)).symm⟩
  | add z w hz hw =>
    obtain ⟨n, a, x, ha⟩ := hz
    obtain ⟨m, b, y, hb⟩ := hw
    refine ⟨n + m, Fin.append a b, Fin.append x y, (congrArg₂ (· + ·) ha hb).trans ?_⟩
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]

end Diagonal

section Triple

private theorem liftTensor {A B C V T : Type} [CommRing A] [CommRing B] [CommRing C]
    [AddCommGroup V] [Module A V] [AddCommGroup T] [Module C T]
    (p : A →+* B) (e : B →+* C) (t : V →+ T)
    (h : ∀ (a : A) (x : V), t (a • x) = e (p a) • t x) :
    ∃ l : VertexTensor p B V →+ T, ∀ b x, l (VertexTensor.tmul p b x) = e b • t x := by
  let d : B →+ V →+ T :=
    AddMonoidHom.mk' (fun b ↦ AddMonoidHom.mk' (fun x ↦ e b • t x)
      fun x y ↦ by rw [map_add, smul_add])
      fun b c ↦ AddMonoidHom.ext fun x ↦ by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, map_add, add_smul]
  have hb (a : A) (b : B) (x : V) : d (p a • b) x = d b (a • x) := by
    simp only [d, AddMonoidHom.mk'_apply, smul_eq_mul, map_mul, mul_smul, h]
    exact smul_comm _ _ _
  exact ⟨VertexTensor.lift p d hb, fun b x ↦ VertexTensor.lift_tmul p d hb b x⟩

private theorem pull (N : VertexModules M X) (i : ConnIndex X) (k : Fin 3) :
    ∃ l : VertexPullback N i 1 0 →+ VertexPullback N i 2 0,
      (∀ b x, l (VertexPullback.tmul 0 b x) =
        VertexPullback.tmul 0 (edgeMap M i 2 0 k (Fin.zero_le _) b) x) ∧
      ∀ (b : ringAt M i 1) z, l (b • z) = edgeMap M i 2 0 k (Fin.zero_le _) b • l z := by
  let e := edgeMap M i 2 0 k (Fin.zero_le _)
  let p := (vertexMap M i 1 0).toRingHom
  let q := (vertexMap M i 2 0).toRingHom
  let j : ringAt M i 1 →ₛₗ[e.toRingHom] ringAt M i 2 :=
    { toFun := e
      map_add' := map_add e
      map_smul' := map_mul e }
  have he (b) : e.toRingHom (p b) = q ((RingHom.id _) b) :=
    (edgeMap_vertexMap M i 2 0 k (Fin.zero_le _) b).1
  refine ⟨VertexTensor.map p (q := q) (RingHom.id _) e.toRingHom he j LinearMap.id, ?_, ?_⟩
  · exact fun b x ↦ VertexTensor.map_tmul p (q := q) (RingHom.id _) e.toRingHom he j LinearMap.id b x
  · exact fun b z ↦ VertexTensor.map_smul p (q := q) (RingHom.id _) e.toRingHom he j LinearMap.id b z

private theorem iterate (i : ConnIndex X)
    (t : Value N i →+ VertexPullback N i 1 0)
    (ht : ∀ (b : ringAt M i 0) x, t (b • x) = vertexMap M i 1 1 b • t x)
    (l : VertexPullback N i 1 0 →+ VertexPullback N i 2 0)
    (hl : ∀ (b : ringAt M i 1) z, l (b • z) = edgeMap M i 2 0 1 (by decide) b • l z) :
    ∃ k : VertexPullback N i 1 0 →+ VertexPullback N i 2 0, ∀ b x,
      k (VertexPullback.tmul 0 b x) = edgeMap M i 2 1 2 (by decide) b • l (t x) := by
  refine liftTensor (vertexMap M i 1 0).toRingHom (edgeMap M i 2 1 2 (by decide)).toRingHom
    (l.comp t) (fun b x ↦ ?_)
  simp only [AddMonoidHom.comp_apply, ht, hl, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    (edgeMap_vertexMap M i 2 0 1 (by decide) b).2, (edgeMap_vertexMap M i 2 1 2 (by decide) b).1]

private theorem first (i : ConnIndex X)
    (l : VertexPullback N i 1 0 →+ VertexPullback N i 2 0)
    (hl : ∀ b x, l (VertexPullback.tmul 0 b x) =
      VertexPullback.tmul 0 (edgeMap M i 2 0 1 (by decide) b) x)
    (z : ConnTarget N i) :
    l (ConnTarget.toPullback N i z) = ConnTarget.pullFirstEdge N i z := by
  obtain ⟨n, a, x, e⟩ := finiteExpression i z
  simp only [e, map_sum, ConnTarget.toPullback_tmul, hl, ConnTarget.pullFirstEdge_tmul]

private theorem tensor_sub {A B V : Type} [CommRing A] [CommRing B] [AddCommGroup V] [Module A V]
    (p : A →+* B) (a b c : B) (x : V) :
    VertexTensor.tmul p (a + b - c) x =
      VertexTensor.tmul p a x + VertexTensor.tmul p b x - VertexTensor.tmul p c x := by
  let f : B →+ VertexTensor p B V := AddMonoidHom.mk' (fun y ↦ VertexTensor.tmul p y x)
    (fun y z ↦ VertexTensor.add_tmul p y z x)
  exact (map_sub f _ _).trans (congrArg (· - f c) (map_add f a b))

private theorem scalar_one {A B V : Type} [CommRing A] [CommRing B] [AddCommGroup V] [Module A V]
    (p : A →+* B) (a : B) (x : V) :
    a • VertexTensor.tmul p (1 : B) x = VertexTensor.tmul p a x := by
  rw [VertexTensor.smul_tmul, smul_eq_mul, mul_one]

private theorem rearrange {U : Type} [AddCommGroup U] (z a b c d : U) :
    z + c = z + a + (b + d) ↔ a + b - c + d = 0 := by
  rw [add_assoc z, add_left_cancel_iff, ← add_assoc a, sub_add_eq_add_sub, sub_eq_zero, eq_comm]

/-- Expanding both routes around the triangle gives (III.4.3.1.5) for any expression. -/
private theorem finite_iff (i : ConnIndex X) (c : Value N i →+ ConnTarget N i)
    (t : Value N i →+ VertexPullback N i 1 0)
    (ht : ∀ x, t x = VertexPullback.tmul 0 1 x + ConnTarget.toPullback N i (c x))
    (d l k : VertexPullback N i 1 0 →+ VertexPullback N i 2 0)
    (hd : ∀ b x, d (VertexPullback.tmul 0 b x) =
      VertexPullback.tmul 0 (edgeMap M i 2 0 2 (by decide) b) x)
    (hl : ∀ b x, l (VertexPullback.tmul 0 b x) =
      VertexPullback.tmul 0 (edgeMap M i 2 0 1 (by decide) b) x)
    (hk : ∀ b x, k (VertexPullback.tmul 0 b x) = edgeMap M i 2 1 2 (by decide) b • l (t x))
    (m : Value N i) {n : ℕ} (a : Fin n → diagonalIdeal M i) (x : Fin n → Value N i)
    (e : c m = ∑ j, ConnTarget.tmul (a j) (x j)) :
    d (t m) = k (t m) ↔
      ∑ j, VertexPullback.tmul (N := N) (0 : Fin 3)
          (edgeMap M i 2 0 1 (by decide) (a j).val + edgeMap M i 2 1 2 (by decide) (a j).val -
            edgeMap M i 2 0 2 (by decide) (a j).val) (x j) +
        ∑ j, edgeMap M i 2 1 2 (by decide) (a j).val • ConnTarget.pullFirstEdge N i (c (x j)) = 0 := by
  have hs (b : ringAt M i 2) (y : Value N i) :
      b • VertexPullback.tmul (0 : Fin 3) 1 y = VertexPullback.tmul 0 b y :=
    scalar_one (vertexMap M i 2 0).toRingHom b y
  have he : l (t m) = VertexPullback.tmul (0 : Fin 3) 1 m +
      ∑ j, VertexPullback.tmul 0 (edgeMap M i 2 0 1 (by decide) (a j).val) (x j) := by
    simp only [ht, e, map_add, map_sum, ConnTarget.toPullback_tmul, hl, map_one]
  have hsub (u v w : ringAt M i 2) (y : Value N i) :
      VertexPullback.tmul (0 : Fin 3) (u + v - w) y =
        VertexPullback.tmul 0 u y + VertexPullback.tmul 0 v y - VertexPullback.tmul 0 w y :=
    tensor_sub (vertexMap M i 2 0).toRingHom _ _ _ _
  rw [ht m, e]
  simp only [map_add, map_sum, ConnTarget.toPullback_tmul, hd, hk, map_one, one_smul, he]
  simp only [ht, map_add, hl, map_one, first i l hl, smul_add, hs, hsub, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  exact rearrange (U := VertexPullback N i 2 0) _ _ _ _ _

end Triple

section Transport

/-- Paper: Complete Definition III.4.3.1.2, p. 325. Equation (III.4.3.1.5) at one index. -/
@[expose] def FlatAt (i : ConnIndex X) (c : Value N i →+ ConnTarget N i) : Prop :=
  ∀ (m : Value N i) {n : ℕ} (a : Fin n → diagonalIdeal M i) (x : Fin n → Value N i),
    c m = ∑ j, ConnTarget.tmul (a j) (x j) →
      ∑ j, VertexPullback.tmul (N := N) (0 : Fin 3)
          (edgeMap M i 2 0 1 (by decide) (a j).val + edgeMap M i 2 1 2 (by decide) (a j).val -
            edgeMap M i 2 0 2 (by decide) (a j).val) (x j) +
        ∑ j, edgeMap M i 2 1 2 (by decide) (a j).val • ConnTarget.pullFirstEdge N i (c (x j)) = 0

/-- Pull back to edges 02 and 01, and apply transport to the coefficients on edge 12.
The cocycle for these three maps is equivalent to the finite connection equation. -/
theorem triangle (i : ConnIndex X) (c : Value N i →+ ConnTarget N i)
    (t : Value N i →+ VertexPullback N i 1 0)
    (ht : ∀ x, t x = VertexPullback.tmul 0 1 x + ConnTarget.toPullback N i (c x))
    (hs : ∀ (b : ringAt M i 0) x, t (b • x) = vertexMap M i 1 1 b • t x) :
    ∃ d l k : VertexPullback N i 1 0 →+ VertexPullback N i 2 0,
      (∀ b x, d (VertexPullback.tmul 0 b x) =
        VertexPullback.tmul 0 (edgeMap M i 2 0 2 (by decide) b) x) ∧
      (∀ b x, l (VertexPullback.tmul 0 b x) =
        VertexPullback.tmul 0 (edgeMap M i 2 0 1 (by decide) b) x) ∧
      (∀ b x, k (VertexPullback.tmul 0 b x) = edgeMap M i 2 1 2 (by decide) b • l (t x)) ∧
      (FlatAt i c ↔ ∀ x, d (t x) = k (t x)) := by
  obtain ⟨d, hd, _⟩ := pull N i 2
  obtain ⟨l, hl, hl'⟩ := pull N i 1
  obtain ⟨k, hk⟩ := iterate i t hs l hl'
  refine ⟨d, l, k, hd, hl, hk, ?_, ?_⟩
  · intro h m
    obtain ⟨n, a, x, e⟩ := finiteExpression i (c m)
    exact (finite_iff i c t ht d l k hd hl hk m a x e).mpr (h m a x e)
  · intro h m n a x e
    exact (finite_iff i c t ht d l k hd hl hk m a x e).mp (h m)

/-- The map induced by restriction to equal vertices. -/
theorem diagonal (N : VertexModules M X) (i : ConnIndex X) :
    ∃ s : VertexPullback N i 1 0 →+ Value N i,
      ∀ b x, s (VertexPullback.tmul 0 b x) = repeatVertex M i b • x :=
  liftTensor (vertexMap M i 1 0).toRingHom (repeatVertex M i).toRingHom (AddMonoidHom.id _)
    (fun b x ↦ congrArg (· • x) (repeatVertex_vertexMap M i 0 b).symm)

/-- Restricting a connection plus its constant part to the diagonal. -/
theorem constant (i : ConnIndex X) (s : VertexPullback N i 1 0 →+ Value N i)
    (hs : ∀ b x, s (VertexPullback.tmul 0 b x) = repeatVertex M i b • x)
    (x : Value N i) (z : ConnTarget N i) :
    s (VertexPullback.tmul 0 1 x + ConnTarget.toPullback N i z) = x := by
  obtain ⟨n, a, y, e⟩ := finiteExpression i z
  have ha (j) : repeatVertex M i (a j).val = 0 := RingHom.mem_ker.mp (a j).property
  simp only [map_add, hs, map_one, one_smul, e, map_sum, ConnTarget.toPullback_tmul,
    ha, zero_smul, Finset.sum_const_zero, add_zero]

private theorem split (i : ConnIndex X) (s : VertexPullback N i 1 0 →+ Value N i)
    (hs : ∀ b x, s (VertexPullback.tmul 0 b x) = repeatVertex M i b • x)
    (z : VertexPullback N i 1 0) :
    ∃ y : ConnTarget N i, z = VertexPullback.tmul 0 1 (s z) + ConnTarget.toPullback N i y := by
  let p := (vertexMap M i 1 0).toRingHom
  induction z using VertexTensor.inductionOn with
  | tmul a x =>
    let b := repeatVertex M i a
    let e : diagonalIdeal M i := ⟨a - vertexMap M i 1 0 b, by
      rw [diagonalIdeal, RingHom.mem_ker, map_sub, repeatVertex_vertexMap, sub_self]⟩
    refine ⟨ConnTarget.tmul e x, ?_⟩
    change VertexPullback.tmul 0 a x = VertexPullback.tmul 0 1 (s (VertexPullback.tmul 0 a x)) + _
    rw [hs, ConnTarget.toPullback_tmul]
    have he : p b • (1 : ringAt M i 1) + e.val = a := by
      simp only [smul_eq_mul, mul_one, e, p, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        add_sub_cancel]
    exact (congrArg (fun v ↦ VertexTensor.tmul p v x) he.symm).trans
      ((VertexTensor.add_tmul p _ _ x).trans
        (congrArg (· + VertexTensor.tmul p e.val x) (VertexTensor.tmul_smul p b 1 x).symm))
  | add v w hv hw =>
    obtain ⟨y, hy⟩ := hv
    obtain ⟨y', hy'⟩ := hw
    refine ⟨y + y', ?_⟩
    have h := (congrArg (VertexPullback.tmul (0 : Fin 2) 1) (map_add s v w)).trans
      (VertexTensor.tmul_add p (1 : ringAt M i 1) (s v) (s w))
    exact (congrArg₂ (· + ·) hy hy').trans ((add_add_add_comm _ _ _ _).trans
      (congrArg₂ (· + ·) h.symm (map_add (ConnTarget.toPullback N i) y y').symm))

/-- Subtracting the constant part of a normalized map lands in the diagonal ideal tensor. -/
theorem difference (i : ConnIndex X) (t : Value N i →+ VertexPullback N i 1 0)
    (s : VertexPullback N i 1 0 →+ Value N i)
    (hs : ∀ b x, s (VertexPullback.tmul 0 b x) = repeatVertex M i b • x)
    (h : ∀ x, s (t x) = x) :
    ∃ c : Value N i →+ ConnTarget N i,
      ∀ x, t x = VertexPullback.tmul 0 1 x + ConnTarget.toPullback N i (c x) := by
  choose c hc using fun x ↦ split i s hs (t x)
  simp only [h] at hc
  refine ⟨AddMonoidHom.mk' c ?_, hc⟩
  intro x y
  have e := (hc (x + y)).symm.trans ((map_add t x y).trans (congrArg₂ (· + ·) (hc x) (hc y)))
  have ha : VertexPullback.tmul (0 : Fin 2) 1 (x + y) =
      VertexPullback.tmul 0 1 x + VertexPullback.tmul 0 1 y :=
    VertexTensor.tmul_add (vertexMap M i 1 0).toRingHom _ x y
  rw [ha, add_add_add_comm (VertexPullback.tmul (0 : Fin 2) 1 x) (ConnTarget.toPullback N i (c x))] at e
  exact injective N i ((add_left_cancel e).trans (map_add _ _ _).symm)

end Transport

section Scalar

private theorem include_smul (i : ConnIndex X) (a : ringAt M i 1) (z : ConnTarget N i) :
    ConnTarget.toPullback N i (a • z) = a • ConnTarget.toPullback N i z := by
  obtain ⟨n, b, x, e⟩ := finiteExpression i z
  have hs (y : diagonalIdeal M i) (v : Value N i) : a • ConnTarget.tmul y v =
      ConnTarget.tmul (a • y) v := VertexTensor.smul_tmul (vertexMap M i 1 0).toRingHom a y v
  simp only [e, Finset.smul_sum, hs, map_sum, ConnTarget.toPullback_tmul]
  exact Finset.sum_congr rfl fun j _ ↦
    (VertexTensor.smul_tmul (vertexMap M i 1 0).toRingHom a (b j).val (x j)).symm

private theorem include_change {i' i : ConnIndex X} (f : i' ⟶ i) (z : ConnTarget N i) :
    VertexPullback.change N f 1 (ConnTarget.toPullback N i z) =
      ConnTarget.toPullback N i' (ConnTarget.change N f z) := by
  obtain ⟨n, b, x, e⟩ := finiteExpression i z
  simp only [e, map_sum, ConnTarget.toPullback_tmul, ConnTarget.change_tmul,
    VertexPullback.change_tmul, diagonalIdealMap_val]

private theorem tensor_diff (i : ConnIndex X) (b : ringAt M i 0) (x : Value N i) :
    vertexMap M i 1 1 b • VertexPullback.tmul (0 : Fin 2) 1 x =
      VertexPullback.tmul 0 1 (b • x) +
        ConnTarget.toPullback N i (ConnTarget.tmul (vertexDifference M i b) x) := by
  let p := (vertexMap M i 1 0).toRingHom
  have h : p b • (1 : ringAt M i 1) + (vertexDifference M i b).val = vertexMap M i 1 1 b := by
    simp only [p, smul_eq_mul, mul_one, vertexDifference, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, add_sub_cancel]
  rw [ConnTarget.toPullback_tmul]
  exact (scalar_one p _ x).trans ((congrArg (fun v ↦ VertexTensor.tmul p v x) h.symm).trans
    ((VertexTensor.add_tmul p _ _ x).trans
      (congrArg (· + VertexTensor.tmul p (vertexDifference M i b).val x)
        (VertexTensor.tmul_smul p b 1 x).symm)))

/-- With the constant part restored, the Leibniz rule becomes semilinearity at
vertex one. Compatibility of the two maps with changes of chart is equivalent. -/
theorem connection_iff (c : ∀ i, Value N i →+ ConnTarget N i)
    (t : ∀ i, Value N i →+ VertexPullback N i 1 0)
    (ht : ∀ i x, t i x = VertexPullback.tmul 0 1 x + ConnTarget.toPullback N i (c i x)) :
    IsConnection N c ↔
      (∀ i (b : ringAt M i 0) x, t i (b • x) = vertexMap M i 1 1 b • t i x) ∧
      (∀ {i' i} (f : i' ⟶ i) x, VertexPullback.change N f 1 (t i x) = t i' (Value.change N f x)) := by
  have hs (i) (b : ringAt M i 0) (x : Value N i) :
      t i (b • x) = vertexMap M i 1 1 b • t i x ↔
        c i (b • x) = ConnTarget.tmul (vertexDifference M i b) x + vertexMap M i 1 1 b • c i x := by
    rw [ht, ht, smul_add, tensor_diff, add_assoc, add_left_cancel_iff, ← include_smul, ← map_add]
    exact (injective N i).eq_iff
  have hf {i' i} (f : i' ⟶ i) (x : Value N i) :
      VertexPullback.change N f 1 (t i x) = t i' (Value.change N f x) ↔
      ConnTarget.change N f (c i x) = c i' (Value.change N f x) := by
    rw [ht, ht, map_add, VertexPullback.change_tmul, map_one, include_change, add_left_cancel_iff]
    exact (injective N i').eq_iff
  constructor
  · intro h
    exact ⟨fun i b x ↦ (hs i b x).mpr (h.leibniz i b x),
      fun f x ↦ (hf f x).mpr (h.compatible f x)⟩
  · rintro ⟨h, k⟩
    refine ⟨fun i a x ↦ ?_, fun i b x ↦ (hs i b x).mp (h i b x),
      fun f x ↦ (hf f x).mp (k f x)⟩
    apply injective N i
    apply add_left_cancel (a := VertexPullback.tmul (0 : Fin 2) 1
      (algebraMap S (ringAt M i 0) a • x))
    rw [← ht, h, AlgHom.commutes, ht, smul_add, include_smul]
    refine congrArg (· + _) ?_
    have he : (vertexMap M i 1 0).toRingHom (algebraMap S (ringAt M i 0) a) =
        algebraMap S (ringAt M i 1) a := (vertexMap M i 1 0).commutes a
    exact (VertexTensor.smul_tmul (vertexMap M i 1 0).toRingHom
      (algebraMap S (ringAt M i 1) a) (1 : ringAt M i 1) x).trans
        ((congrArg (fun v ↦ VertexTensor.tmul (vertexMap M i 1 0).toRingHom (v • (1 : ringAt M i 1)) x)
          he.symm).trans (VertexTensor.tmul_smul _ _ _ _).symm)

/-- Restoring the constant term to the connection gives finite semilinear maps. -/
theorem transport_maps (C : ConnSystem M X) :
    ∃ t : ∀ i, Value C.N i →+ VertexPullback C.N i 1 0,
      (∀ i x, t i x = VertexPullback.tmul 0 1 x + ConnTarget.toPullback C.N i (C.conn i x)) ∧
      (∀ i (b : ringAt M i 0) x, t i (b • x) = vertexMap M i 1 1 b • t i x) ∧
      (∀ {i' i} (f : i' ⟶ i) x, VertexPullback.change C.N f 1 (t i x) =
        t i' (Value.change C.N f x)) := by
  let u (i : ConnIndex X) : Value C.N i →+ VertexPullback C.N i 1 0 :=
    AddMonoidHom.mk' (VertexPullback.tmul 0 1)
      (VertexTensor.tmul_add (vertexMap M i 1 0).toRingHom _)
  let t (i) := u i + (ConnTarget.toPullback C.N i).comp (C.conn i)
  exact ⟨t, fun _ _ ↦ rfl,
    (connection_iff C.conn t (fun _ _ ↦ rfl)).mp C.isConn.toIsConnection⟩

end Scalar

section DifferenceComparison

open Masullo.ADIV (chartPullback chartPullback_one_tmul)

/-- Recover a pure tensor from the corresponding section over a chart. -/
private theorem base {K : Type 1} [Category.{0} K] (R : Kᵒᵖ ⥤ CommRingCat.{0})
    (L : PresheafOfModules.{0} (R ⋙ forget₂ _ RingCat)) {i j : Kᵒᵖ} (f : i ⟶ j)
    (h : IsIso (chartPullback R L f))
    {A B V : Type} [CommRing A] [CommRing B] [AddCommGroup V] [Module A V]
    (p : A →+* B) (u : A ≃+* R.obj i) (v : B ≃+* R.obj j) (e : V ≃+ L.obj i)
    (hu : ∀ a x, e (a • x) = u a • e x)
    (hv : ∀ a, v (p a) = (R.map f).hom (u a)) :
    ∃ d : L.obj j →+ VertexTensor p B V, ∀ (b : B) (x : V),
      d (v b • L.map f (e x) : L.obj j) = VertexTensor.tmul p b x := by
  let T := VertexTensor p B V
  let : Module (R.obj j) T := Module.compHom T v.symm.toRingHom
  let Y := ModuleCat.of (R.obj j) T
  let q := (R.map f).hom
  let k : L.obj i ⟶ (ModuleCat.restrictScalars q).obj Y := ModuleCat.ofHom
    (R := R.obj i) (X := L.obj i) (Y := (ModuleCat.restrictScalars q).obj Y)
    { toFun := fun y ↦ VertexTensor.tmul p (1 : B) (e.symm y)
      map_add' := fun y z ↦ (congrArg (VertexTensor.tmul p (1 : B)) (map_add e.symm y z)).trans
        (VertexTensor.tmul_add p _ _ _)
      map_smul' := fun a y ↦ by
        obtain ⟨b, rfl⟩ := u.surjective a
        obtain ⟨x, rfl⟩ := e.surjective y
        suffices VertexTensor.tmul p (1 : B) (e.symm (u b • e x)) =
            v.symm ((R.map f).hom (u b)) • VertexTensor.tmul p (1 : B) (e.symm (e x)) from this
        rw [← hu, ← hv, RingEquiv.symm_apply_apply, e.symm_apply_apply, e.symm_apply_apply,
          VertexTensor.tmul_smul, VertexTensor.smul_tmul] }
  let adj := (ModuleCat.extendRestrictScalarsAdj q).homEquiv (L.obj i) Y
  let iso := asIso (chartPullback R L f)
  let d := iso.inv ≫ adj.symm k
  have hd (x : V) : d (L.map f (e x)) = VertexTensor.tmul p (1 : B) x := by
    rw [← chartPullback_one_tmul R L f]
    refine (congrArg (fun w ↦ (adj.symm k) w) (ConcreteCategory.congr_hom iso.hom_inv_id _)).trans ?_
    exact (ConcreteCategory.congr_hom (adj.apply_symm_apply k) (e x)).trans
      (congrArg (VertexTensor.tmul p (1 : B)) (e.symm_apply_apply x))
  refine ⟨d.hom.toAddMonoidHom, fun b x ↦ (map_smul d.hom (v b) (L.map f (e x))).trans ?_⟩
  refine (congrArg (fun z : VertexTensor p B V ↦ v.symm (v b) • z) (hd x)).trans ?_
  rw [RingEquiv.symm_apply_apply, VertexTensor.smul_tmul, smul_eq_mul, mul_one]

private theorem decode (L : (IsLocallyFreeCrystal M X).FullSubcategory) (i : ConnIndex X) :
    ∃ d : L.obj.obj (op (wholeChart (i.chart ⦋1⦌))) →+
        VertexPullback ((evaluation M X).obj L.obj) i 1 0,
      ∀ (b : ringAt M i 1) (x : Value ((evaluation M X).obj L.obj) i),
        d (edgeFunction i b • vertexSection L.obj i 0 x) = VertexPullback.tmul 0 b x := by
  let g := ConnIndex.chartHom (𝟙 i) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
  let f := wholeChartHom (M := M) g
  let w (a : ℕ) : ringAt M i a ≃+* (siteRings M X).obj (op (wholeChart (i.chart ⦋a⦌))) :=
    RingEquiv.ofBijective ((chartRingsToSite M X).app (op (i.chart ⦋a⦌))).hom
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso
        (CommRingCat.of (ringAt M i a))).inv)
  have h := L.property.1.2 f
    (inferInstanceAs (IsAffine (Spec (CommRingCat.of (ringAt M i 0)))))
    (inferInstanceAs (IsAffine (Spec (CommRingCat.of (ringAt M i 1)))))
  have hw (a : ringAt M i 0) :
      w 1 (vertexMap M i 1 0 a) = ((siteRings M X).map f.op).hom (w 0 a) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom ((chartRingsToSite M X).naturality g.op)) a
  obtain ⟨d, hd⟩ := base (siteRings M X) L.obj f.op h (vertexMap M i 1 0).toRingHom
    (w 0) (w 1) (evaluationEquiv L.obj i) (evaluationEquiv_smul L.obj i) hw
  refine ⟨d, fun b x ↦ ?_⟩
  rw [vertexSection_apply]
  exact hd b x

private theorem difference_eval (L : (IsLocallyFreeCrystal M X).FullSubcategory) (i : ConnIndex X)
    (d : L.obj.obj (op (wholeChart (i.chart ⦋1⦌))) →+
      VertexPullback ((evaluation M X).obj L.obj) i 1 0)
    (hd : ∀ (b : ringAt M i 1) (x : Value ((evaluation M X).obj L.obj) i),
      d (edgeFunction i b • vertexSection L.obj i 0 x) = VertexPullback.tmul 0 b x)
    {C : ConnSystem M X} {u : C.N ⟶ (evaluation M X).obj L.obj}
    (hu : IsDifferenceConnection L.obj C u) (x : Value C.N i) :
    d (vertexSection L.obj i 1 (Value.map u i x)) =
      d (vertexSection L.obj i 0 (Value.map u i x)) +
        ConnTarget.toPullback _ i (ConnTarget.map u i (C.conn i x)) := by
  obtain ⟨n, a, y, hy⟩ := finiteExpression i (C.conn i x)
  rw [hu i x a y hy, map_add, hy]
  simp only [map_sum, hd, ConnTarget.map_tmul, ConnTarget.toPullback_tmul]

/-- Two realizations of the crystal difference give a horizontal comparison. -/
theorem horizontal_of_difference (L : (IsLocallyFreeCrystal M X).FullSubcategory)
    {B C : ConnSystem M X} {u : B.N ⟶ (evaluation M X).obj L.obj}
    (v : C.N ≅ (evaluation M X).obj L.obj) (hu : IsDifferenceConnection L.obj B u)
    (hv : IsDifferenceConnection L.obj C v.hom) (i : ConnIndex X) (x : Value B.N i) :
    C.conn i (Value.map (u ≫ v.inv) i x) = ConnTarget.map (u ≫ v.inv) i (B.conn i x) := by
  obtain ⟨d, hd⟩ := decode L i
  have h := difference_eval L i d hd hv (Value.map (u ≫ v.inv) i x)
  rw [← Value.map_comp_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
  have he := injective _ i (add_left_cancel (h.symm.trans (difference_eval L i d hd hu x)))
  have he' := congrArg (ConnTarget.map v.inv i) he
  rw [← connTarget_map_comp, Iso.hom_inv_id, connTarget_map_id, ← connTarget_map_comp] at he'
  exact he'

end DifferenceComparison

section Changes

private theorem change_comp {i'' i' i : ConnIndex X} (f : i'' ⟶ i') (g : i' ⟶ i)
    (z : VertexPullback N i 1 0) :
    VertexPullback.change N f 1 (VertexPullback.change N g 1 z) =
      VertexPullback.change N (f ≫ g) 1 z := by
  induction z using VertexTensor.inductionOn with
  | tmul b x =>
    change VertexPullback.change N f 1 (VertexPullback.change N g 1 (VertexPullback.tmul 0 b x)) =
      VertexPullback.change N (f ≫ g) 1 (VertexPullback.tmul 0 b x)
    rw [VertexPullback.change_tmul, VertexPullback.change_tmul, VertexPullback.change_tmul,
      Value.change_comp, ringMap_comp, Category.id_comp]
  | add z w hz hw =>
    exact (map_add ((VertexPullback.change N f 1).comp (VertexPullback.change N g 1)) z w).trans
      ((congrArg₂ (· + ·) hz hw).trans (map_add (VertexPullback.change N (f ≫ g) 1) z w).symm)

/-- Factor an arbitrary transition into a change of presentation and a reduction of order. -/
theorem compatible_of_levels (t : ∀ i, Value N i →+ VertexPullback N i 1 0)
    (ho : ∀ (P : Presentation X) {s r : ℕ+} (h : s ≤ r) (x : Value N (P.index r)),
      VertexPullback.change N (P.idHom.atLevel h) 1 (t _ x) =
        t _ (Value.change N (P.idHom.atLevel h) x))
    (hc : ∀ {P Q : Presentation X} (f : Presentation.Hom Q P) (r : ℕ+) (x : Value N (P.index r)),
      VertexPullback.change N (f.atLevel (le_refl r)) 1 (t _ x) =
        t _ (Value.change N (f.atLevel (le_refl r)) x))
    {i' i : ConnIndex X} (f : i' ⟶ i) (x : Value N i) :
    VertexPullback.change N f 1 (t i x) = t i' (Value.change N f x) := by
  let P : Presentation X := ⟨i.Y, i.U, i.gen⟩
  let Q : Presentation X := ⟨i'.Y, i'.U, i'.gen⟩
  let k : Presentation.Hom Q P := ⟨f.y, f.genMap⟩
  have e : f = Q.idHom.atLevel f.levelLE ≫ k.atLevel (le_refl i.r) :=
    ConnIndexHom.ext (Category.id_comp f.y).symm
  have h := ho Q f.levelLE (Value.change N (k.atLevel (le_refl i.r)) x)
  rw [e]
  exact (change_comp _ _ (t i x)).symm.trans ((congrArg (VertexPullback.change N _ 1)
    (hc k i.r x)).trans (h.trans (congrArg (t i') (Value.change_comp N _ _ x))))

/-- Moving a base scalar across the tensor product. -/
theorem scalar_tensor (i : ConnIndex X) (b : ringAt M i 1) (s : S) (x : Value N i) :
    VertexPullback.tmul (0 : Fin 2) b (s • x) = s • VertexPullback.tmul 0 b x := by
  rw [scalar_smul_pullback, scalar_smul_value]
  let p := (vertexMap M i 1 0).toRingHom
  have he : p (algebraMap S (ringAt M i 0) s) = algebraMap S (ringAt M i 1) s :=
    (vertexMap M i 1 0).commutes s
  refine (VertexTensor.tmul_smul p _ b x).trans ?_
  rw [he]
  exact (VertexTensor.smul_tmul p _ b x).symm

end Changes

end Masullo.ADIII.LTCrystals.Taylor
