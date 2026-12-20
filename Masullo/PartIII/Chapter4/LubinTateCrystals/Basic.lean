module

public import Masullo.PartIII.Chapter4.LubinTateCrystals.VertexModules
import Masullo.PartIII.Chapter4.LubinTateCrystals.Basic_Imports

/-! Complete, Part III, Chapter 4, §III.4.3.1 (PDF pp. 325–327; TeX lines 29300–29424).

Grothendieck connections on the divided diagonal and their equivalence with crystals on the
deformation site `𝒮_G(X)`.

* `IsGrothendieckConnection`, `ConnSystem`: Definition III.4.3.1.2.
* `crystals_equiv_connections`, `quasiCoherentCrystals_equiv_connections`:
  Theorem III.4.3.1.3. -/

public section

noncomputable section

namespace Masullo.ADIII.LTCrystals

open NumberField IsDedekindDomain CategoryTheory Limits Opposite AlgebraicGeometry
open MonoidalCategory
open Masullo.ADIV (chartPullback FiniteCartesian)
open scoped TensorProduct Simplicial

section Crystals

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable (X : (smoothBSchemes H).FullSubcategory)

local notation "S" => PowerSeries (𝓞 H)


/-! ### Definition III.4.3.1.2: Grothendieck connections -/

variable {M X}

/-- Paper: Complete Definition III.4.3.1.2, (III.4.3.1.4), p. 325. A Grothendieck connection for the
Lubin–Tate diagonal on a system `N_r`, not necessarily integrable: a compatible family of
`S`-linear maps `∇_r : N_r → I_r ⊗_{A_r^0, p_0} N_r` with `∇_r(bm) = db ⊗ m + p_1(b) ∇_r(m)`.

The page defines a connection by this Leibniz rule and the compatibility with the base changes, and
imposes integrability (III.4.3.1.5) separately; see `IsGrothendieckConnection`. -/
structure IsConnection (N : VertexModules M X)
    (conn : ∀ i, Value N i →+ ConnTarget N i) : Prop where
  linear (i) (s : S) (m : Value N i) :
    conn i (algebraMap S (ringAt M i 0) s • m) = algebraMap S (ringAt M i 1) s • conn i m
  leibniz (i) (b : ringAt M i 0) (m : Value N i) :
    conn i (b • m) = ConnTarget.tmul (vertexDifference M i b) m + vertexMap M i 1 1 b • conn i m
  compatible {i' i} (f : i' ⟶ i) (m : Value N i) :
    ConnTarget.change N f (conn i m) = conn i' (Value.change N f m)

/-- Paper: Complete Definition III.4.3.1.2, (III.4.3.1.4)–(III.4.3.1.5), p. 325. An integrable
Grothendieck connection for the Lubin–Tate diagonal on a system `N_r`: a connection
(`IsConnection`) satisfying the integrability condition (III.4.3.1.5).

The integrability condition is imposed for every expression `∇_r(m) = ∑ a_λ ⊗ m_λ`. Its left
hand side does not depend on the expression, as shown in the proof of Theorem III.4.3.1.3. -/
structure IsGrothendieckConnection (N : VertexModules M X)
    (conn : ∀ i, Value N i →+ ConnTarget N i) : Prop extends IsConnection N conn where
  integrable (i) (m : Value N i) {n : ℕ} (a : Fin n → diagonalIdeal M i) (x : Fin n → Value N i) :
    conn i m = ∑ l, ConnTarget.tmul (a l) (x l) →
      ∑ l, VertexPullback.tmul (N := N) (0 : Fin 3)
          (edgeMap M i 2 0 1 (by decide) (a l).val + edgeMap M i 2 1 2 (by decide) (a l).val -
            edgeMap M i 2 0 2 (by decide) (a l).val) (x l) +
        ∑ l, edgeMap M i 2 1 2 (by decide) (a l).val • ConnTarget.pullFirstEdge N i (conn i (x l)) = 0

/-- Paper: Complete Definition III.4.3.1.2, p. 325. A system of modules with the base changes
(III.4.3.1.2) and a connection, not necessarily integrable. A connection on a Cartesian system
need not be integrable already on a single chart. -/
@[expose] def IsConnectionSystem (N : VertexModules M X)
    (conn : ∀ i, Value N i →+ ConnTarget N i) : Prop :=
  IsCartesian M X N ∧ IsConnection N conn

variable (M X)

/-- Paper: Complete Definition III.4.3.1.2, p. 325. A system of modules with the base changes
(III.4.3.1.2) and an integrable Grothendieck connection. -/
structure ConnSystem where
  N : VertexModules M X
  cartesian : IsCartesian M X N
  conn : ∀ i, Value N i →+ ConnTarget N i
  isConn : IsGrothendieckConnection N conn

variable {M X}

theorem ConnSystem.isConnectionSystem (C : ConnSystem M X) : IsConnectionSystem C.N C.conn :=
  ⟨C.cartesian, C.isConn.toIsConnection⟩

/-- Paper: Complete Definition III.4.3.1.2, p. 325. A morphism is a compatible system of module
homomorphisms commuting with the connections. -/
@[ext] structure ConnSystem.Hom (C D : ConnSystem M X) where
  hom : C.N ⟶ D.N
  horizontal (i) (m : Value C.N i) : D.conn i (Value.map hom i m) = ConnTarget.map hom i (C.conn i m)

theorem connTarget_map_id (N : VertexModules M X) (i : ConnIndex X) (z : ConnTarget N i) :
    ConnTarget.map (𝟙 N) i z = z := by
  induction z using VertexTensor.inductionOn with
  | tmul a m =>
    exact (ConnTarget.map_tmul (𝟙 N) i a m).trans
      (congrArg (ConnTarget.tmul a) (Value.map_id_apply N i m))
  | add x y hx hy => exact (map_add _ x y).trans (congrArg₂ (· + ·) hx hy)

theorem connTarget_map_comp {N N' N'' : VertexModules M X} (φ : N ⟶ N') (ψ : N' ⟶ N'')
    (i : ConnIndex X) (z : ConnTarget N i) :
    ConnTarget.map (φ ≫ ψ) i z = ConnTarget.map ψ i (ConnTarget.map φ i z) := by
  induction z using VertexTensor.inductionOn with
  | tmul a m =>
    refine (ConnTarget.map_tmul (φ ≫ ψ) i a m).trans (Eq.symm ?_)
    refine (congrArg _ (ConnTarget.map_tmul φ i a m)).trans ((ConnTarget.map_tmul ψ i a _).trans ?_)
    exact congrArg (ConnTarget.tmul a) (Value.map_comp_apply φ ψ i m).symm
  | add x y hx hy =>
    exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans
      ((congrArg _ (map_add _ x y)).trans (map_add _ _ _)).symm)

instance instCategoryConnSystem : Category.{1} (ConnSystem M X) where
  Hom := ConnSystem.Hom
  id C := ⟨𝟙 C.N, fun i m ↦
    (congrArg (C.conn i) (Value.map_id_apply C.N i m)).trans
      (connTarget_map_id C.N i (C.conn i m)).symm⟩
  comp {C D E} φ ψ := ⟨φ.hom ≫ ψ.hom, fun i m ↦ by
    refine (congrArg (E.conn i) (Value.map_comp_apply φ.hom ψ.hom i m)).trans ?_
    refine (ψ.horizontal i (Value.map φ.hom i m)).trans ?_
    rw [φ.horizontal i m]
    exact (connTarget_map_comp φ.hom ψ.hom i _).symm⟩
  id_comp _ := ConnSystem.Hom.ext (Category.id_comp _)
  comp_id _ := ConnSystem.Hom.ext (Category.comp_id _)
  assoc _ _ _ := ConnSystem.Hom.ext (Category.assoc _ _ _)

variable (M X)

/-- The underlying system of modules. -/
@[expose] def ConnSystem.forget : ConnSystem M X ⥤ VertexModules M X where
  obj := ConnSystem.N
  map φ := ConnSystem.Hom.hom φ

/-- Paper: Complete Theorem III.4.3.1.3, p. 326. Connections on systems of finite projective
modules. -/
@[expose] def ConnSystem.IsProjective : ObjectProperty (ConnSystem M X) :=
  fun C ↦ IsProjectiveCartesian M X C.N

variable {M X}

/-! ### Transport in both directions on the double product

The two maps on generators use the same formula with the vertices ordered
as `(0, 1)` and `(1, 0)`. The latter uses a nonmonotone substitution on
chart rings. Substituting `(k, l, k)` in the triple-product identity shows
that the two transports are inverse. -/

section StratificationHelpers

open Pullback

variable (M) (i : ConnIndex X)

private theorem subVertices_vertex {a : ℕ} (t : Fin (a + 1) → Fin 2)
    (b : ringAt M i 0) :
    subVertices M i t (vertexMap M i a 0 b) = vertexMap M i 1 (t 0) b := by
  rw [vertexMap, subVertices_map]
  exact subVertices_mono M i (SimplexCategory.const ⦋0⦌ ⦋1⦌ (t 0)) b

private theorem subVertices_one (k l : Fin 2) (b : ringAt M i 0) :
    subVertices M i ![k, l] (vertexMap M i 1 1 b) = vertexMap M i 1 l b := by
  rw [vertexMap, subVertices_map]
  exact subVertices_mono M i (SimplexCategory.const ⦋0⦌ ⦋1⦌ l) b

private theorem subVertices_id (b : ringAt M i 1) : subVertices M i ![0, 1] b = b := by
  have h : ![(0 : Fin 2), 1] = (𝟙 ⦋1⦌ : ⦋1⦌ ⟶ ⦋1⦌).toOrderHom.toFun := by
    funext j
    fin_cases j <;> rfl
  rw [h]
  exact (subVertices_mono M i (𝟙 ⦋1⦌) b).trans
    (ringMap_id M i 1 b)

private theorem subVertices_edges (k l : Fin 2) (a : diagonalIdeal M i) :
    subVertices M i ![k, l, k] (edgeMap M i 2 0 1 (by decide) a.val) =
      subVertices M i ![k, l] a.val ∧
    subVertices M i ![k, l, k] (edgeMap M i 2 1 2 (by decide) a.val) =
      subVertices M i ![l, k] a.val ∧
    subVertices M i ![k, l, k] (edgeMap M i 2 0 2 (by decide) a.val) = 0 := by
  simp only [edgeMap, subVertices_map]
  refine ⟨?_, ?_, ?_⟩
  · congr 2
    funext j
    fin_cases j <;> rfl
  · congr 2
    funext j
    fin_cases j <;> rfl
  · have e : repeatVertex M i a.val = 0 := a.property
    have h := subVertices_map M i (![k] : Fin 1 → Fin 2) (SimplexCategory.σ (n := 0) 0) a.val
    rw [← repeatVertex, e, map_zero] at h
    refine Eq.trans ?_ h.symm
    congr 2
    funext j
    fin_cases j <;> rfl

variable {M} (N : VertexModules M X)

private def asSemi {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : A →ₛₗ[f] B where
  toFun := f
  map_add' := map_add f
  map_smul' := map_mul f

private def substitute {a : ℕ} (t : Fin (a + 1) → Fin 2) :
    VertexPullback N i a 0 →+ VertexPullback N i 1 (t 0) :=
  VertexTensor.map _ (RingHom.id _) (subVertices M i t) (subVertices_vertex M i t)
    (asSemi _) LinearMap.id

private theorem substitute_tmul {a : ℕ} (t : Fin (a + 1) → Fin 2)
    (b : ringAt M i a) (m : Value N i) :
    substitute i N t (VertexPullback.tmul 0 b m) =
      VertexPullback.tmul (t 0) (subVertices M i t b) m :=
  VertexTensor.map_tmul _ (RingHom.id _) (subVertices M i t) (subVertices_vertex M i t)
    (asSemi _) LinearMap.id b m

private theorem substitute_smul {a : ℕ} (t : Fin (a + 1) → Fin 2)
    (b : ringAt M i a) (z : VertexPullback N i a 0) :
    substitute i N t (b • z) = subVertices M i t b • substitute i N t z :=
  VertexTensor.map_smul _ (RingHom.id _) (subVertices M i t) (subVertices_vertex M i t)
    (asSemi _) LinearMap.id b z

private def edgeTerm (k l : Fin 2) : ConnTarget N i →+ VertexPullback N i 1 k :=
  (substitute i N ![k, l]).comp (ConnTarget.toPullback N i)

private theorem edgeTerm_tmul (k l : Fin 2) (a : diagonalIdeal M i) (m : Value N i) :
    edgeTerm i N k l (ConnTarget.tmul a m) =
      VertexPullback.tmul k (subVertices M i ![k, l] a.val) m := by
  exact (congrArg (substitute i N ![k, l]) (ConnTarget.toPullback_tmul N i a m)).trans
    (substitute_tmul i N ![k, l] a.val m)

private theorem connInduction {motive : ConnTarget N i → Prop} (z : ConnTarget N i)
    (tmul : ∀ (a : diagonalIdeal M i) (m : Value N i), motive (ConnTarget.tmul a m))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  VertexTensor.inductionOn _ (motive := motive) z tmul add

private theorem pullInduction {k : Fin 2} {motive : VertexPullback N i 1 k → Prop}
    (z : VertexPullback N i 1 k)
    (tmul : ∀ (b : ringAt M i 1) (m : Value N i), motive (VertexPullback.tmul k b m))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  VertexTensor.inductionOn _ (motive := motive) z tmul add

private theorem edgeTerm_smul (k l : Fin 2) (b : ringAt M i 1) (z : ConnTarget N i) :
    edgeTerm i N k l (b • z) = subVertices M i ![k, l] b • edgeTerm i N k l z := by
  induction z using connInduction i N with
  | tmul a m =>
    have e : b • ConnTarget.tmul a m = ConnTarget.tmul (b • a) m :=
      VertexTensor.smul_tmul (vertexMap M i 1 0).toRingHom b a m
    rw [e, edgeTerm_tmul, edgeTerm_tmul]
    exact (congrArg (fun c ↦ VertexPullback.tmul k c m)
      (map_mul (subVertices M i ![k, l]) b a.val)).trans
      (VertexTensor.smul_tmul (vertexMap M i 1 k).toRingHom
        (subVertices M i ![k, l] b) (subVertices M i ![k, l] a.val) m).symm
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

private theorem edgeTerm_first (k l : Fin 2) (z : ConnTarget N i) :
    substitute i N ![k, l, k] (ConnTarget.pullFirstEdge N i z) = edgeTerm i N k l z := by
  induction z using connInduction i N with
  | tmul a m =>
    rw [ConnTarget.pullFirstEdge_tmul, substitute_tmul, edgeTerm_tmul,
      (subVertices_edges M i k l a).1]
    rfl
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add]
    rfl

private theorem edgeTerm_id (z : ConnTarget N i) :
    edgeTerm i N 0 1 z = ConnTarget.toPullback N i z := by
  induction z using connInduction i N with
  | tmul a m =>
    rw [edgeTerm_tmul, subVertices_id, ConnTarget.toPullback_tmul]
  | add x y hx hy => rw [map_add, hx, hy, map_add]

private theorem coeff_smul (k : Fin 2) (a : ringAt M i 1) (m : Value N i) :
    VertexPullback.tmul k a m = a • VertexPullback.tmul k 1 m := by
  exact (congrArg (fun c ↦ VertexPullback.tmul k c m) (mul_one a).symm).trans
    (VertexTensor.smul_tmul (vertexMap M i 1 k).toRingHom a (1 : ringAt M i 1) m).symm

variable (C : ConnSystem M X)

private theorem existsTransport (k l : Fin 2) :
    ∃ T : VertexPullback C.N i 1 l →ₗ[ringAt M i 1] VertexPullback C.N i 1 k,
      ∀ m : Value C.N i, T (VertexPullback.tmul l 1 m) =
        VertexPullback.tmul k 1 m + edgeTerm i C.N k l (C.conn i m) := by
  let g : Value C.N i →+ VertexPullback C.N i 1 k :=
    AddMonoidHom.mk' (VertexPullback.tmul k 1) (VertexTensor.tmul_add _ _)
  let f := g + (edgeTerm i C.N k l).comp (C.conn i)
  have hf (b : ringAt M i 0) (m : Value C.N i) :
      f (b • m) = (vertexMap M i 1 l).toRingHom b • f m := by
    simp only [f, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, C.isConn.leibniz,
      map_add, edgeTerm_tmul, edgeTerm_smul, subVertices_one, smul_add, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, ← add_assoc]
    apply congrArg (· + vertexMap M i 1 l b • edgeTerm i C.N k l (C.conn i m))
    have h : subVertices M i ![k, l] (vertexDifference M i b).val =
        vertexMap M i 1 l b - vertexMap M i 1 k b := by
      rw [vertexDifference, map_sub, subVertices_one, subVertices_vertex]
      rfl
    have hg : g (b • m) = vertexMap M i 1 k b • g m :=
      (VertexTensor.tmul_smul (vertexMap M i 1 k).toRingHom b (1 : ringAt M i 1) m).trans
        (VertexTensor.smul_tmul (vertexMap M i 1 k).toRingHom
          (vertexMap M i 1 k b) (1 : ringAt M i 1) m).symm
    rw [h, hg, coeff_smul, sub_smul]
    exact add_sub_cancel _ _
  obtain ⟨T, hT⟩ := extendVertex (vertexMap M i 1 l).toRingHom f hf
  exact ⟨T, fun m ↦ (hT 1 m).trans (one_smul _ _)⟩

private theorem regroupTerms {A : Type} [AddCommGroup A] {n : ℕ} (f g h : Fin n → A)
    (e : (∑ j, (f j + g j)) + ∑ j, h j = 0) :
    (∑ j, f j) + ∑ j, (g j + h j) = 0 := by
  rw [Finset.sum_add_distrib, add_assoc] at e
  rw [Finset.sum_add_distrib]
  exact e

private theorem transportInverse (k l : Fin 2)
    (T : VertexPullback C.N i 1 l →ₗ[ringAt M i 1] VertexPullback C.N i 1 k)
    (U : VertexPullback C.N i 1 k →ₗ[ringAt M i 1] VertexPullback C.N i 1 l)
    (ht : ∀ m : Value C.N i, T (VertexPullback.tmul l 1 m) =
        VertexPullback.tmul k 1 m + edgeTerm i C.N k l (C.conn i m))
    (hu : ∀ m : Value C.N i, U (VertexPullback.tmul k 1 m) =
        VertexPullback.tmul l 1 m + edgeTerm i C.N l k (C.conn i m)) :
    Function.LeftInverse T U := by
  have gen (m : Value C.N i) : T (U (VertexPullback.tmul k 1 m)) =
      VertexPullback.tmul k 1 m := by
    obtain ⟨n, a, x, h⟩ := tensorExpansion _ (C.conn i m)
    have he : C.conn i m = ∑ j, ConnTarget.tmul (a j) (x j) := h
    have hc := congrArg (substitute i C.N ![k, l, k]) (C.isConn.integrable i m a x he)
    rw [map_add, map_sum, map_sum, map_zero] at hc
    have eq (b : diagonalIdeal M i) (y : Value C.N i) :
        substitute i C.N ![k, l, k] (VertexPullback.tmul 0
          (edgeMap M i 2 0 1 (by decide) b.val + edgeMap M i 2 1 2 (by decide) b.val -
            edgeMap M i 2 0 2 (by decide) b.val) y) =
        VertexPullback.tmul k (subVertices M i ![k, l] b.val) y +
          subVertices M i ![l, k] b.val • VertexPullback.tmul k 1 y := by
      rw [substitute_tmul, map_sub, map_add, (subVertices_edges M i k l b).1,
        (subVertices_edges M i k l b).2.1, (subVertices_edges M i k l b).2.2, sub_zero,
        ← coeff_smul]
      exact VertexTensor.add_tmul _ _ _ _
    simp only [eq, substitute_smul, edgeTerm_first, (subVertices_edges M i k l _).2.1] at hc
    rw [hu, map_add, ht, add_assoc, he, map_sum, map_sum, map_sum]
    have hT (b : diagonalIdeal M i) (y : Value C.N i) :
        T (edgeTerm i C.N l k (ConnTarget.tmul b y)) =
          subVertices M i ![l, k] b.val • VertexPullback.tmul k 1 y +
          subVertices M i ![l, k] b.val • edgeTerm i C.N k l (C.conn i y) := by
      rw [edgeTerm_tmul, coeff_smul, map_smul, ht, smul_add]
    simp only [hT]
    simp only [edgeTerm_tmul]
    have hz := regroupTerms (fun j ↦ VertexPullback.tmul k (subVertices M i ![k, l] (a j).val) (x j))
      (fun j ↦ subVertices M i ![l, k] (a j).val • VertexPullback.tmul k 1 (x j))
      (fun j ↦ subVertices M i ![l, k] (a j).val • edgeTerm i C.N k l (C.conn i (x j))) hc
    exact (congrArg (VertexPullback.tmul k 1 m + ·) hz).trans (add_zero _)
  intro z
  induction z using pullInduction i C.N with
  | tmul b m =>
    rw [coeff_smul, map_smul, map_smul, gen]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end StratificationHelpers

/-- Paper: Complete Theorem III.4.3.1.3, (III.4.3.1.6), p. 326. The stratification
`T_r : p_1^* N_r ≃ p_0^* N_r` of an integrable connection is the unique `A_r^1`-linear map with
`T_r(1 ⊗ m) = 1 ⊗ m + ∇_r(m)`, and it is an isomorphism. -/
theorem ConnSystem.stratification (C : ConnSystem M X) (i : ConnIndex X) :
    ∃! T : VertexPullback C.N i 1 1 ≃ₗ[ringAt M i 1] VertexPullback C.N i 1 0,
      ∀ m : Value C.N i, T (VertexPullback.tmul 1 1 m) =
        VertexPullback.tmul 0 1 m + ConnTarget.toPullback C.N i (C.conn i m) := by
  obtain ⟨T, ht⟩ := existsTransport i C 0 1
  obtain ⟨U, hu⟩ := existsTransport i C 1 0
  let e : VertexPullback C.N i 1 1 ≃ₗ[ringAt M i 1] VertexPullback C.N i 1 0 :=
    { __ := T
      invFun := U
      left_inv := transportInverse i C 1 0 U T hu ht
      right_inv := transportInverse i C 0 1 T U ht hu }
  have he (m : Value C.N i) : e (VertexPullback.tmul 1 1 m) =
      VertexPullback.tmul 0 1 m + ConnTarget.toPullback C.N i (C.conn i m) :=
    (ht m).trans (congrArg (_ + ·) (edgeTerm_id i C.N _))
  refine ⟨e, he, fun t h ↦ LinearEquiv.ext fun z ↦ ?_⟩
  induction z using pullInduction i C.N with
  | tmul b m =>
    rw [coeff_smul, map_smul, map_smul, h, he]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-! ### Theorem III.4.3.1.3 -/

variable (M X)

/-- Paper: Complete Theorem III.4.3.1.3, p. 326. Evaluation of a sheaf of modules on the whole
charts with one vertex, `ℳ ↦ (N_r)`. -/
@[expose] def evaluation :
    PresheafOfModules.{0} (siteRings M X ⋙ forget₂ _ RingCat) ⥤ VertexModules M X :=
  PresheafOfModules.pushforward (F := degreeCharts ⦋0⦌ ⋙ wholeChartFunctor M X)
    (R := siteRings M X ⋙ forget₂ _ RingCat)
    (Functor.whiskerRight (Functor.whiskerLeft (degreeCharts ⦋0⦌).op (chartRingsToSite M X))
      (forget₂ _ RingCat))

variable {M X}

/-- The value at an index of the evaluation of `ℳ` is its module of sections on `T_{Y,U,0,r}`. -/
def evaluationEquiv (ℳ : PresheafOfModules.{0} (siteRings M X ⋙ forget₂ _ RingCat))
    (i : ConnIndex X) :
    Value ((evaluation M X).obj ℳ) i ≃+ ℳ.obj (op (wholeChart (i.chart ⦋0⦌))) :=
  valueEquiv ((evaluation M X).obj ℳ) i

/-- The transition maps of the evaluation are the restriction maps of `ℳ` between the charts. -/
theorem evaluationEquiv_change (ℳ : PresheafOfModules.{0} (siteRings M X ⋙ forget₂ _ RingCat))
    {i' i : ConnIndex X} (f : i' ⟶ i) (m : Value ((evaluation M X).obj ℳ) i) :
    evaluationEquiv ℳ i' (Value.change _ f m) =
      ℳ.map (wholeChartHom (M := M) (ConnIndex.chartHom f (𝟙 ⦋0⦌))).op (evaluationEquiv ℳ i m) :=
  Value.change_def _ f m

/-- The evaluation of a map of sheaves of modules is its value on the charts. -/
theorem evaluationEquiv_map {ℳ 𝒩 : PresheafOfModules.{0} (siteRings M X ⋙ forget₂ _ RingCat)}
    (φ : ℳ ⟶ 𝒩) (i : ConnIndex X) (m : Value ((evaluation M X).obj ℳ) i) :
    evaluationEquiv 𝒩 i (Value.map ((evaluation M X).map φ) i m) =
      PresheafOfModules.Hom.app φ (op (wholeChart (i.chart ⦋0⦌))) (evaluationEquiv ℳ i m) :=
  Value.map_def _ i m

/-- The ring `A_r^0` acts on the evaluation through the functions on the chart. -/
theorem evaluationEquiv_smul (ℳ : PresheafOfModules.{0} (siteRings M X ⋙ forget₂ _ RingCat))
    (i : ConnIndex X) (b : ringAt M i 0) (m : Value ((evaluation M X).obj ℳ) i) :
    let b' : (siteRings M X ⋙ forget₂ CommRingCat RingCat).obj (op (wholeChart (i.chart ⦋0⦌))) :=
      ((chartRingsToSite M X).app (op (i.chart ⦋0⦌))).hom b
    evaluationEquiv ℳ i (b • m) = b' • evaluationEquiv ℳ i m :=
  valueEquiv_smul ((evaluation M X).obj ℳ) i b m

/-- The map on sections of `ℳ` from the chart with one vertex to the edge, at the vertex `k`. -/
def vertexSection (ℳ : PresheafOfModules.{0} (siteRings M X ⋙ forget₂ _ RingCat))
    (i : ConnIndex X) (k : Fin 2) :
    Value ((evaluation M X).obj ℳ) i →+ ℳ.obj (op (wholeChart (i.chart ⦋1⦌))) :=
  (ℳ.map (wholeChartHom (M := M)
    (ConnIndex.chartHom (𝟙 i) (SimplexCategory.const ⦋0⦌ ⦋1⦌ k))).op).hom.toAddMonoidHom.comp
    (evaluationEquiv ℳ i).toAddMonoidHom

theorem vertexSection_apply (ℳ : PresheafOfModules.{0} (siteRings M X ⋙ forget₂ _ RingCat))
    (i : ConnIndex X) (k : Fin 2) (m : Value ((evaluation M X).obj ℳ) i) :
    vertexSection ℳ i k m = ℳ.map (wholeChartHom (M := M)
      (ConnIndex.chartHom (𝟙 i) (SimplexCategory.const ⦋0⦌ ⦋1⦌ k))).op (evaluationEquiv ℳ i m) := by
  rfl

/-- The function on the whole edge chart given by an element of `A_r^1`. -/
@[expose] def edgeFunction (i : ConnIndex X) :
    ringAt M i 1 →+* (siteRings M X).obj (op (wholeChart (i.chart ⦋1⦌))) :=
  ((chartRingsToSite M X).app (op (i.chart ⦋1⦌))).hom

/-- Paper: Complete Theorem III.4.3.1.3, (III.4.3.1.6), p. 326. The connection `∇` on the values
`N_r` of a sheaf of modules is the difference of the two identifications on the double product:
if `∇_r(m) = ∑ a_λ ⊗ m_λ`, then the restriction of `m` along the second vertex is the
restriction along the first plus `∑ a_λ` times the restrictions of the `m_λ` along the first. -/
@[expose] def IsDifferenceConnection
    (ℳ : PresheafOfModules.{0} (siteRings M X ⋙ forget₂ _ RingCat)) (C : ConnSystem M X)
    (κ : C.N ⟶ (evaluation M X).obj ℳ) : Prop :=
  ∀ (i : ConnIndex X) (m : Value C.N i) {n : ℕ} (a : Fin n → diagonalIdeal M i)
    (x : Fin n → Value C.N i), C.conn i m = ∑ l, ConnTarget.tmul (a l) (x l) →
    vertexSection ℳ i 1 (Value.map κ i m) = vertexSection ℳ i 0 (Value.map κ i m) +
      ∑ l, (edgeFunction i (a l).val • vertexSection ℳ i 0 (Value.map κ i (x l)) :
        ℳ.obj (op (wholeChart (i.chart ⦋1⦌))))

variable (M X)

/-- Paper: Complete Theorem III.4.3.1.3, p. 326. The tensor product of crystals, on a category
of crystals `K` with inclusion `ι`. The tensor product is the one of sheaves of `𝒪`-modules: the
comparison with the tensor product of the presheaves is an isomorphism on every affine object, and
the unit is the structure sheaf. These conditions determine it, since a crystal is a sheaf and
the affine objects form a basis of the topology. -/
structure CrystalTensor {K : Type 1} [Category.{1} K]
    (ι : K ⥤ PresheafOfModules.{0} (siteRings M X ⋙ forget₂ _ RingCat)) where
  monoidal : MonoidalCategory K
  symmetric : SymmetricCategory K
  lax : ι.LaxBraided
  unit_iso : IsIso (Functor.LaxMonoidal.ε ι)
  tensor_iso (ℳ 𝒩 : K) (o : DeformationSiteObj M X) (_ : IsAffine o.etale.left) :
    IsIso (PresheafOfModules.Hom.app (Functor.LaxMonoidal.μ ι ℳ 𝒩) (op o))

/-- Paper: Complete Theorem III.4.3.1.3, p. 326. The tensor product of connections, on a category
`K` of systems with connection. The underlying system of modules is the tensor product over
the rings `A_r^0`, and the connection on `m ⊗ m'` has, besides the two terms in which one
connection is applied, the term `∇(m) ⊗ ∇'(m')` with multiplication of the coefficients in
`A_r^1`. -/
structure ConnTensor {K : Type 1} [Category.{1} K] (ι : K ⥤ ConnSystem M X) where
  monoidal : MonoidalCategory K
  symmetric : SymmetricCategory K
  strong : (ι ⋙ ConnSystem.forget M X).Monoidal
  braided : (ι ⋙ ConnSystem.forget M X).LaxBraided
  braided_eq : braided.toLaxMonoidal = strong.toLaxMonoidal
  conn_tensor (C D : K) (i : ConnIndex X) (m : Value (ι.obj C).N i) (m' : Value (ι.obj D).N i)
    {n n' : ℕ} (a : Fin n → diagonalIdeal M i) (x : Fin n → Value (ι.obj C).N i)
    (a' : Fin n' → diagonalIdeal M i) (x' : Fin n' → Value (ι.obj D).N i) :
    let t (y : Value (ι.obj C).N i) (y' : Value (ι.obj D).N i) : Value (ι.obj (C ⊗ D)).N i :=
      Value.map (Functor.LaxMonoidal.μ (ι ⋙ ConnSystem.forget M X) C D) i
        (tensorValue (ι.obj C).N (ι.obj D).N i y y')
    (ι.obj C).conn i m = ∑ l, ConnTarget.tmul (a l) (x l) →
    (ι.obj D).conn i m' = ∑ l, ConnTarget.tmul (a' l) (x' l) →
    (ι.obj (C ⊗ D)).conn i (t m m') =
      ∑ l, ConnTarget.tmul (a l) (t (x l) m') + ∑ l, ConnTarget.tmul (a' l) (t m (x' l)) +
        ∑ l, ∑ l', ConnTarget.tmul (a l * a' l') (t (x l) (x' l'))

/-- Paper: Complete Theorem III.4.3.1.3, p. 326. The assertion of the theorem for a class `P` of
crystals and a class `Q` of systems with connection: a symmetric monoidal equivalence which on
modules is evaluation on the charts with one vertex, and for which the connection is the
difference of the two identifications on the double product. -/
@[expose] def HasConnectionEquivalence
    (P : ObjectProperty (PresheafOfModules.{0} (siteRings M X ⋙ forget₂ _ RingCat)))
    (Q : ObjectProperty (ConnSystem M X)) : Prop :=
  ∃ (tP : CrystalTensor M X P.ι) (tQ : ConnTensor M X Q.ι)
    (e : P.FullSubcategory ≌ Q.FullSubcategory)
    (κ : e.functor ⋙ Q.ι ⋙ ConnSystem.forget M X ≅ P.ι ⋙ evaluation M X),
    (letI := tP.monoidal
     letI := tP.symmetric
     letI := tQ.monoidal
     letI := tQ.symmetric
     Nonempty e.functor.Braided) ∧
    ∀ ℳ : P.FullSubcategory, IsDifferenceConnection ℳ.obj (e.functor.obj ℳ).obj (κ.hom.app ℳ)

/-! ### Comparison through the diagram of whole charts

The intermediate category consists of Cartesian modules in every simplicial
degree. Restriction from the site and passage from charts to connections are
separate equivalences. We transport the symmetric tensor structure of the
intermediate category and check its two prescribed comparison formulas. -/

section TensorTransport

open Functor.LaxMonoidal

variable {D K V : Type 1} [Category.{1} D] [Category.{1} K] [Category.{1} V]
  [MonoidalCategory D] [SymmetricCategory D] [MonoidalCategory V] [SymmetricCategory V]

@[instance_reducible] private def braidedAlong {F G : D ⥤ V} [F.Braided] (i : F ≅ G) :
    G.Braided where
  toMonoidal := Functor.Monoidal.transport i
  braided X Y := by
    let := Functor.Monoidal.transport i
    change μ G X Y ≫ G.map _ = _ ≫ μ G Y X
    rw [Functor.Monoidal.transport_μ i, Functor.Monoidal.transport_μ i]
    simp only [Category.assoc, ← i.hom.naturality, Functor.LaxBraided.braided_assoc,
      ← BraidedCategory.braiding_naturality_assoc]

private theorem tensorTransport (e : D ≌ K) (R : K ⥤ V) [(e.functor ⋙ R).Braided] :
    ∃ (_ : MonoidalCategory K) (_ : SymmetricCategory K) (_ : R.Braided),
      Nonempty e.functor.Braided ∧
      ∀ x y : K, ∃ (A B : D) (f : x ⟶ e.functor.obj A) (g : y ⟶ e.functor.obj B)
        (h : e.functor.obj (A ⊗ B) ⟶ x ⊗ y),
        μ R x y = (R.map f ⊗ₘ R.map g) ≫ μ (e.functor ⋙ R) A B ≫ R.map h := by
  let : MonoidalCategory K := Monoidal.transport e
  let : SymmetricCategory K := Monoidal.Transported.instSymmetricCategory e
  let : e.inverse.Braided := (inferInstance : (Monoidal.equivalenceTransported e).inverse.Braided)
  let t := braidedAlong (e.invFunIdAssoc R)
  refine ⟨_, _, t, ⟨(inferInstance : (Monoidal.equivalenceTransported e).functor.Braided)⟩,
    fun x y ↦ ⟨e.inverse.obj x, e.inverse.obj y, e.counitInv.app x, e.counitInv.app y,
      e.functor.map (μ e.inverse x y) ≫ e.counit.app (x ⊗ y), ?_⟩⟩
  refine (Functor.Monoidal.transport_μ (e.invFunIdAssoc R) x y).trans ?_
  rw [Equivalence.invFunIdAssoc_inv_app, Equivalence.invFunIdAssoc_inv_app,
    Equivalence.invFunIdAssoc_hom_app, Functor.LaxMonoidal.comp_μ, Category.assoc, R.map_comp]
  rfl

end TensorTransport

section Forward

open Pullback

variable {M X}

private theorem difference_linear {N : VertexModules M X} (i : ConnIndex X)
    (d : Value N i →+ ConnTarget N i)
    (h : ∀ b : ringAt M i 0, ∀ m, d (b • m) =
      ConnTarget.tmul (vertexDifference M i b) m + vertexMap M i 1 1 b • d m)
    (s : S) (m : Value N i) :
    d (algebraMap S (ringAt M i 0) s • m) = algebraMap S (ringAt M i 1) s • d m := by
  have hz : vertexDifference M i (algebraMap S (ringAt M i 0) s) = 0 := by
    apply Subtype.ext
    exact sub_eq_zero.mpr (((vertexMap M i 1 1).commutes s).trans
      ((vertexMap M i 1 0).commutes s).symm)
  have ht : ConnTarget.tmul (0 : diagonalIdeal M i) m = 0 := by
    have e := VertexTensor.add_tmul (vertexMap M i 1 0).toRingHom (0 : diagonalIdeal M i) 0 m
    rw [add_zero] at e
    exact (add_left_cancel ((add_zero _).trans e)).symm
  rw [h, hz, ht, zero_add, AlgHom.commutes]

variable (M X)

private def fromSite : (IsCrystal M X).FullSubcategory ⥤ (Cartesian M X).FullSubcategory :=
  (Cartesian M X).lift ((IsCrystal M X).ι ⋙ wholeRestriction)
    (fun P ↦ fun {_ _} f ↦ wholeRestriction_cartesian P.obj P.property f)

private def chartConnection (P : (Cartesian M X).FullSubcategory) : ConnSystem M X where
  N := (zeroDegree M X).obj P.obj
  cartesian := zero_cartesian P.obj P.property
  conn := difference P.obj P.property
  isConn :=
    { linear := fun i ↦ difference_linear i _ (difference_leibniz_rule _ P.property i)
      leibniz := difference_leibniz_rule P.obj P.property
      compatible := difference_compatible P.obj P.property
      integrable := difference_integrable P.obj P.property }

local notation "AllConn" => (⊤ : ObjectProperty (ConnSystem M X))

private def fromCharts : (Cartesian M X).FullSubcategory ⥤ (AllConn).FullSubcategory where
  obj P := ⟨chartConnection M X P, trivial⟩
  map {P Q} φ := ObjectProperty.homMk
    (show chartConnection M X P ⟶ chartConnection M X Q from
      ⟨(zeroDegree M X).map φ.hom, difference_map P.property Q.property φ.hom⟩)
  map_id P := ObjectProperty.hom_ext _ (ConnSystem.Hom.ext ((zeroDegree M X).map_id P.obj))
  map_comp φ ψ := ObjectProperty.hom_ext _
    (ConnSystem.Hom.ext ((zeroDegree M X).map_comp φ.hom ψ.hom))

private theorem charts_full : (fromCharts M X).Full where
  map_surjective {P Q} φ := by
    obtain ⟨ψ, hψ, _⟩ := lift_horizontal P.property Q.property φ.hom.hom φ.hom.horizontal
    exact ⟨ObjectProperty.homMk ψ, ObjectProperty.hom_ext _ (ConnSystem.Hom.ext hψ)⟩

private theorem charts_faithful : (fromCharts M X).Faithful where
  map_injective {P Q} φ ψ h := by
    let t := (fromCharts M X).map φ
    have e := lift_horizontal P.property Q.property t.hom.hom t.hom.horizontal
    apply ObjectProperty.hom_ext _
    exact e.unique (y₁ := φ.hom) (y₂ := ψ.hom) rfl
      (congrArg (fun z ↦ ConnSystem.Hom.hom z.hom) h.symm)

-- Restriction to whole charts followed by degree zero is definitionally
-- the evaluation in the statement. Its comparison is the identity.
private theorem forward_formula (P : (IsCrystal M X).FullSubcategory) :
    IsDifferenceConnection P.obj (chartConnection M X ((fromSite M X).obj P))
      (𝟙 ((evaluation M X).obj P.obj)) := by
  intro i m n a x h
  let Q := (fromSite M X).obj P
  have d := (difference_iff Q.obj Q.property i m a x).mp h
  erw [Value.map_id_apply]
  have t (l : Fin n) : Value.map (𝟙 ((evaluation M X).obj P.obj)) i (x l) = x l :=
    Value.map_id_apply _ i _
  refine (sub_eq_iff_eq_add'.mp d).trans ?_
  exact congrArg (atV Q.obj i (0 : Fin 2) m + ·) (Finset.sum_congr rfl fun l _ ↦
    congrArg (fun z ↦ (a l).val • atV Q.obj i (0 : Fin 2) z) (t l).symm)

variable {M X}

private def TensorRule (C D E : ConnSystem M X) (u : C.N ⊗ D.N ⟶ E.N) : Prop :=
  ∀ (i : ConnIndex X) (m : Value C.N i) (m' : Value D.N i)
    {n n' : ℕ} (a : Fin n → diagonalIdeal M i) (x : Fin n → Value C.N i)
    (a' : Fin n' → diagonalIdeal M i) (x' : Fin n' → Value D.N i),
    let t (y : Value C.N i) (y' : Value D.N i) := Value.map u i (tensorValue C.N D.N i y y')
    C.conn i m = ∑ l, ConnTarget.tmul (a l) (x l) →
    D.conn i m' = ∑ l, ConnTarget.tmul (a' l) (x' l) →
    E.conn i (t m m') =
      ∑ l, ConnTarget.tmul (a l) (t (x l) m') + ∑ l, ConnTarget.tmul (a' l) (t m (x' l)) +
        ∑ l, ∑ j, ConnTarget.tmul (a l * a' j) (t (x l) (x' j))

private theorem conn_expansion_map {C D : ConnSystem M X} (f : C ⟶ D) (i : ConnIndex X)
    (m : Value C.N i) {n : ℕ} (a : Fin n → diagonalIdeal M i) (x : Fin n → Value C.N i)
    (h : C.conn i m = ∑ l, ConnTarget.tmul (a l) (x l)) :
    D.conn i (Value.map f.hom i m) =
      ∑ l, ConnTarget.tmul (a l) (Value.map f.hom i (x l)) := by
  rw [f.horizontal, h, map_sum]
  simp only [ConnTarget.map_tmul]

private theorem tensorRule_comp {C D E A B Z : ConnSystem M X} (f : C ⟶ A) (g : D ⟶ B)
    (h : Z ⟶ E) (u : A.N ⊗ B.N ⟶ Z.N) (hu : TensorRule A B Z u) :
    TensorRule C D E ((f.hom ⊗ₘ g.hom) ≫ u ≫ h.hom) := by
  intro i m m' n n' a x a' x' t e e'
  have he := hu i _ _ a (fun l ↦ Value.map f.hom i (x l)) a' (fun j ↦ Value.map g.hom i (x' j))
    (conn_expansion_map f i m a x e) (conn_expansion_map g i m' a' x' e')
  simp only [t, Value.map_comp_apply, tensorValue_map, h.horizontal, he, map_add, map_sum,
    ConnTarget.map_tmul]

variable (M X)

private theorem chart_tensor [(fromCharts M X).IsEquivalence] :
    ∃ t : ConnTensor M X (AllConn).ι,
      letI := t.monoidal
      letI := t.symmetric
      Nonempty (fromCharts M X).Braided := by
  let R := (AllConn).ι ⋙ ConnSystem.forget M X
  let e := (fromCharts M X).asEquivalence
  let : (e.functor ⋙ R).Braided := chartBraided M X
  obtain ⟨m, s, b, hb, hμ⟩ := tensorTransport e R
  refine ⟨⟨m, s, b.toMonoidal, b.toLaxBraided, rfl, ?_⟩, hb⟩
  intro C D
  obtain ⟨A, B, f, g, k, hk⟩ := hμ C D
  have ht : TensorRule (chartConnection M X A) (chartConnection M X B) (chartConnection M X (A ⊗ B))
      (Functor.LaxMonoidal.μ (e.functor ⋙ R) A B) := by
    intro i x y n n' a v a' v'
    exact difference_tensor A B i x y a v a' v'
  have hr : TensorRule C.obj D.obj (C ⊗ D).obj (Functor.LaxMonoidal.μ R C D) := by
    rw [hk]
    exact tensorRule_comp f.hom g.hom k.hom _ ht
  exact hr

/-- Paper: Complete Theorem III.4.3.1.3, p. 326. Realize a connection on the
diagram of whole charts. In degree a use the pullback from vertex zero and for
a simplicial operator θ use transport along the edge from zero to θ(0). -/
private theorem realize_on_charts (C : ConnSystem M X) :
    ∃ (P : (Cartesian M X).FullSubcategory) (e : C.N ≅ (zeroDegree M X).obj P.obj),
      ∀ i m, difference P.obj P.property i (Value.map e.hom i m) =
        ConnTarget.map e.hom i (C.conn i m) := by
  let D : EdgeData C.N :=
    ⟨C.conn, C.isConn.compatible, fun i ↦ (C.stratification i).exists.choose,
      fun i ↦ (C.stratification i).exists.choose_spec, C.isConn.integrable⟩
  exact D.realize C.cartesian

private def connectionIso {C D : ConnSystem M X} (e : C.N ≅ D.N)
    (h : ∀ i m, D.conn i (Value.map e.hom i m) = ConnTarget.map e.hom i (C.conn i m)) :
    C ≅ D where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, fun i m ↦ by
    have he := Value.map_comp_apply e.inv e.hom i m
    rw [e.inv_hom_id, Value.map_id_apply] at he
    have eq := h i (Value.map e.inv i m)
    rw [← he] at eq
    rw [eq, ← connTarget_map_comp, e.hom_inv_id, connTarget_map_id]⟩
  hom_inv_id := ConnSystem.Hom.ext e.hom_inv_id
  inv_hom_id := ConnSystem.Hom.ext e.inv_hom_id

private theorem charts_equivalence : (fromCharts M X).IsEquivalence where
  full := charts_full M X
  faithful := charts_faithful M X
  essSurj := ⟨fun C ↦ by
    obtain ⟨P, e, h⟩ := realize_on_charts M X C.obj
    exact ⟨P, ⟨ObjectProperty.isoMk _
      (connectionIso M X (C := C.obj) (D := chartConnection M X P) e h).symm⟩⟩⟩

/-- Paper: Complete Theorem III.4.3.1.3, p. 326. Object descent for arbitrary
Cartesian chart modules. Extend by étale pullback on each chart and glue to
a sheaf on the deformation site. -/
private theorem whole_chart_extension : (fromSite M X).EssSurj where
  mem_essImage P := by
    obtain ⟨Q, ⟨e⟩⟩ := extend_crystal P.obj P.property
    exact ⟨Q, ⟨ObjectProperty.isoMk _ e.symm⟩⟩

private theorem whole_chart_descent : (fromSite M X).IsEquivalence where
  full := ⟨fun {P Q} φ ↦ by
    obtain ⟨ψ, hψ⟩ := extend_map P.property.2 Q.property φ.hom
    exact ⟨ObjectProperty.homMk ψ, ObjectProperty.hom_ext _ hψ⟩⟩
  faithful := ⟨fun {P Q} _ _ h ↦ ObjectProperty.hom_ext _
    (map_ext P.property.2 Q.property (congrArg (fun z ↦ z.hom) h))⟩
  essSurj := whole_chart_extension M X

/-- Paper: Complete Theorem III.4.3.1.3, p. 326. The sheaf tensor product of
crystals agrees with the presheaf tensor on affines, with the structure sheaf
as unit. Restriction to the whole charts respects this symmetric tensor product. -/
private theorem whole_chart_tensor [(fromSite M X).IsEquivalence] :
    ∃ t : CrystalTensor M X (IsCrystal M X).ι,
      letI := t.monoidal
      letI := t.symmetric
      Nonempty (fromSite M X).Braided := by
  let e := (fromSite M X).asEquivalence.symm
  let m : MonoidalCategory (IsCrystal M X).FullSubcategory := Monoidal.transport e
  let s : SymmetricCategory (IsCrystal M X).FullSubcategory :=
    Monoidal.Transported.instSymmetricCategory e
  let b : (fromSite M X).Braided :=
    (inferInstance : (Monoidal.equivalenceTransported e).inverse.Braided)
  let : ((IsCrystal M X).ι ⋙ wholeRestriction).Braided :=
    (inferInstance : (fromSite M X ⋙ (Cartesian M X).ι).Braided)
  obtain ⟨t, hε, hμ⟩ := lift_tensor M X
  exact ⟨⟨m, s, t, hε, hμ⟩, ⟨b⟩⟩

end Forward

/-- Paper: Complete Theorem III.4.3.1.3, p. 326. For quasi-coherent crystals the same assertion
holds with arbitrary modules in place of finite projective modules. -/
theorem quasiCoherentCrystals_equiv_connections :
    HasConnectionEquivalence M X (IsCrystal M X) ⊤ := by
  have := whole_chart_descent M X
  have := charts_equivalence M X
  obtain ⟨tP, ⟨bP⟩⟩ := whole_chart_tensor M X
  obtain ⟨tQ, ⟨bQ⟩⟩ := chart_tensor M X
  let e := (fromSite M X).asEquivalence.trans (fromCharts M X).asEquivalence
  refine ⟨tP, tQ, e, Iso.refl _, ?_, forward_formula M X⟩
  let := tP.monoidal
  let := tP.symmetric
  let := tQ.monoidal
  let := tQ.symmetric
  let : (fromSite M X).Braided := bP
  let : (fromCharts M X).Braided := bQ
  exact ⟨(inferInstance : (fromSite M X ⋙ fromCharts M X).Braided)⟩

end Crystals

section FiniteCriterion

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
variable {X : (smoothBSchemes H).FullSubcategory}
variable {ℳ : PresheafOfModules.{0} (siteRings M X ⋙ forget₂ _ RingCat)}

private theorem w354_9_wholeChart_affine (ch : DeformationChart X) :
    IsAffine (wholeChart (M := M) ch).etale.left := by
  change IsAffine (Spec (CommRingCat.of (deformationChartRing M ch)))
  infer_instance

private def w354_9_firstVertex (o : DeformationSiteObj M X) : ConnIndex X :=
  ⟨o.chart.Y, o.chart.U, o.chart.gen, o.chart.r⟩

private def w354_9_firstVertexArrow (o : DeformationSiteObj M X) :
    o ⟶ wholeChart ((w354_9_firstVertex o).chart ⦋0⦌) := by
  let f : o.chart ⟶ (w354_9_firstVertex o).chart ⦋0⦌ :=
    ⟨𝟙 o.chart.Y, fun _ hu ↦ hu, SimplexCategory.const ⦋0⦌ o.chart.a 0, le_rfl⟩
  refine ⟨f, o.etale.hom ≫ deformationChartSchemeMap M f, ?_⟩
  exact Category.comp_id _

private theorem w354_9_extend_finite_projective
    {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    {P : ModuleCat.{0} A} {Q : ModuleCat.{0} B}
    (e : (ModuleCat.extendScalars f).obj P ≅ Q)
    (h : Module.Finite A P ∧ Module.Projective A P) :
    Module.Finite B Q ∧ Module.Projective B Q := by
  have := h.1
  have := h.2
  let _ := f.toAlgebra
  let e' : TensorProduct A B P ≃ₗ[B] Q := e.toLinearEquiv
  exact ⟨Module.Finite.equiv e', Module.Projective.of_equiv e'⟩

private theorem w354_9_locallyFree_on_vertices (hℳ : IsCrystal M X ℳ) :
    IsLocallyFreeCrystal M X ℳ ↔ ∀ i : ConnIndex X,
      let v := wholeChart (M := M) (i.chart ⦋0⦌)
      Module.Finite ((siteRings M X).obj (op v)) (ℳ.obj (op v)) ∧
        Module.Projective ((siteRings M X).obj (op v)) (ℳ.obj (op v)) := by
  constructor
  · intro h i
    exact h.2 _ (w354_9_wholeChart_affine (i.chart ⦋0⦌))
  · intro h
    refine ⟨hℳ, ?_⟩
    intro o ho
    let i := w354_9_firstVertex o
    let f := w354_9_firstVertexArrow o
    have hi := w354_9_wholeChart_affine (M := M) (i.chart ⦋0⦌)
    have hbase := hℳ.2 f hi ho
    exact w354_9_extend_finite_projective _ (asIso (chartPullback (siteRings M X) ℳ f.op)) (h i)

end FiniteCriterion

section FiniteProperties

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
variable {X : (smoothBSchemes H).FullSubcategory}

private theorem w354_9_finiteProjective_equiv
    {A B : Type} [CommRing A] [CommRing B] {E D : Type}
    [AddCommGroup E] [Module A E] [AddCommGroup D] [Module B D]
    (e : A ≃+* B) (φ : E ≃+ D) (hφ : ∀ (r : A) m, φ (r • m) = e r • φ m) :
    (Module.Finite A E ∧ Module.Projective A E) ↔ (Module.Finite B D ∧ Module.Projective B D) := by
  have : RingHomInvPair e.toRingHom e.symm.toRingHom := RingHomInvPair.of_ringEquiv e
  have : RingHomInvPair e.symm.toRingHom e.toRingHom := RingHomInvPair.of_ringEquiv e.symm
  let ψ : E ≃ₛₗ[e.toRingHom] D := { __ := φ, map_smul' := hφ }
  constructor
  · intro h
    have := h.1
    have := h.2
    exact ⟨Module.Finite.of_surjective ψ.toLinearMap ψ.surjective,
      Module.Projective.of_equiv (σ' := e.symm.toRingHom) ψ⟩
  · intro h
    have := h.1
    have := h.2
    exact ⟨Module.Finite.of_surjective ψ.symm.toLinearMap ψ.symm.surjective,
      Module.Projective.of_equiv (σ' := e.toRingHom) ψ.symm⟩

private theorem w354_9_finiteProjective_tensor
    {A : Type} [CommRing A] {E D : ModuleCat.{0} A}
    (hE : Module.Finite A E ∧ Module.Projective A E)
    (hD : Module.Finite A D ∧ Module.Projective A D) :
    Module.Finite A (E ⊗ D : ModuleCat.{0} A) ∧
      Module.Projective A (E ⊗ D : ModuleCat.{0} A) := by
  have := hE.1
  have := hE.2
  have := hD.1
  have := hD.2
  exact ⟨Module.Finite.tensorProduct A E D, Module.Projective.tensorProduct⟩

private theorem w354_9_finite_of_cartesian (C : ConnSystem M X) :
    ConnSystem.IsProjective M X C ↔
      ∀ i : (ConnIndex X)ᵒᵖ, Module.Finite ((vertexRings M X).obj i) (C.N.obj i) ∧
        Module.Projective ((vertexRings M X).obj i) (C.N.obj i) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, C.cartesian⟩⟩

private theorem w354_9_projective_of_iso {C D : ConnSystem M X} (e : C ≅ D) :
    ConnSystem.IsProjective M X C → ConnSystem.IsProjective M X D := by
  intro h
  apply (w354_9_finite_of_cartesian D).2
  intro i
  let E := PresheafOfModules.evaluation (vertexRings M X ⋙ forget₂ _ RingCat) i
  let φ := (E.mapIso ((ConnSystem.forget M X).mapIso e)).toLinearEquiv
  exact (w354_9_finiteProjective_equiv (RingEquiv.refl _) φ.toAddEquiv
    (fun r m ↦ φ.map_smul r m)).1 ((w354_9_finite_of_cartesian C).1 h i)

private theorem w354_9_projective_iff_locallyFree
    (ℳ : (IsCrystal M X).FullSubcategory) (C : ConnSystem M X)
    (e : C.N ≅ (evaluation M X).obj ℳ.obj) :
    ConnSystem.IsProjective M X C ↔ IsLocallyFreeCrystal M X ℳ.obj := by
  refine (w354_9_finite_of_cartesian C).trans ?_
  refine Iff.trans ?_ (w354_9_locallyFree_on_vertices ℳ.property).symm
  have hi (i : ConnIndex X) :
      (Module.Finite ((vertexRings M X).obj (op i)) (C.N.obj (op i)) ∧
        Module.Projective ((vertexRings M X).obj (op i)) (C.N.obj (op i))) ↔
      (Module.Finite ((siteRings M X).obj (op (wholeChart (i.chart ⦋0⦌))))
          (ℳ.obj.obj (op (wholeChart (i.chart ⦋0⦌)))) ∧
        Module.Projective ((siteRings M X).obj (op (wholeChart (i.chart ⦋0⦌))))
          (ℳ.obj.obj (op (wholeChart (i.chart ⦋0⦌))))) := by
    let ch := i.chart ⦋0⦌
    let a : ringAt M i 0 ≃+* (siteRings M X).obj (op (wholeChart ch)) :=
      (Scheme.ΓSpecIso (CommRingCat.of (deformationChartRing M ch))).symm.commRingCatIsoToRingEquiv
    let E := PresheafOfModules.evaluation (vertexRings M X ⋙ forget₂ _ RingCat) (op i)
    let ψ := (E.mapIso e).toLinearEquiv
    let N := (evaluation M X).obj ℳ.obj
    let ϕ := (ψ.toAddEquiv.trans (valueEquiv N i).symm).trans (evaluationEquiv ℳ.obj i)
    refine w354_9_finiteProjective_equiv a ϕ fun r m ↦ ?_
    have h := valueEquiv_smul N i r ((valueEquiv N i).symm (ψ m))
    have h' := h.trans (congrArg (r • ·) ((valueEquiv N i).apply_symm_apply (ψ m)))
    have h'' := ((valueEquiv N i).symm_apply_eq).mpr h'.symm
    exact (congrArg (evaluationEquiv ℳ.obj i) ((congrArg (valueEquiv N i).symm
      (ψ.map_smul r m)).trans h'')).trans
      (evaluationEquiv_smul ℳ.obj i r ((valueEquiv N i).symm (ψ m)))
  refine ⟨fun h i ↦ (hi i).mp (h (op i)), fun h i ↦ ?_⟩
  exact (hi i.unop).mpr (h i.unop)

end FiniteProperties


section TensorClosure

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
variable {X : (smoothBSchemes H).FullSubcategory}

private theorem w354_9_crystal_unit (t : CrystalTensor M X (IsCrystal M X).ι) :
    letI := t.monoidal
    IsLocallyFreeCrystal M X (𝟙_ (IsCrystal M X).FullSubcategory).obj := by
  let := t.monoidal
  let := t.symmetric
  let := t.lax
  have := t.unit_iso
  refine ⟨(𝟙_ (IsCrystal M X).FullSubcategory).property, fun o _ ↦ ?_⟩
  let R := siteRings M X ⋙ forget₂ CommRingCat RingCat
  let E := PresheafOfModules.evaluation R (op o)
  let φ := (E.mapIso (asIso (Functor.LaxMonoidal.ε (IsCrystal M X).ι))).toLinearEquiv
  let A := (siteRings M X).obj (op o)
  have hA : Module.Finite A A ∧ Module.Projective A A := ⟨inferInstance, inferInstance⟩
  exact (w354_9_finiteProjective_equiv (RingEquiv.refl _) φ.toAddEquiv
    (fun r m ↦ φ.map_smul r m)).1 hA

private theorem w354_9_crystal_tensor (t : CrystalTensor M X (IsCrystal M X).ι) :
    letI := t.monoidal
    ∀ A B : (IsCrystal M X).FullSubcategory, IsLocallyFreeCrystal M X A.obj →
      IsLocallyFreeCrystal M X B.obj → IsLocallyFreeCrystal M X (A ⊗ B).obj := by
  let := t.monoidal
  let := t.symmetric
  let := t.lax
  intro A B hA hB
  refine ⟨(A ⊗ B).property, fun o ho ↦ ?_⟩
  have := t.tensor_iso A B o ho
  let φ := (asIso (PresheafOfModules.Hom.app
    (Functor.LaxMonoidal.μ (IsCrystal M X).ι A B) (op o))).toLinearEquiv
  exact (w354_9_finiteProjective_equiv (RingEquiv.refl _) φ.toAddEquiv
    (fun r m ↦ φ.map_smul r m)).1 (w354_9_finiteProjective_tensor (hA.2 o ho) (hB.2 o ho))

local notation "TopConn" => ObjectProperty.FullSubcategory (C := ConnSystem M X) ⊤
local notation "underlying" => (ObjectProperty.ι (C := ConnSystem M X) ⊤) ⋙ ConnSystem.forget M X

private theorem w354_9_connection_unit (t : ConnTensor M X (ObjectProperty.ι (C := ConnSystem M X) ⊤)) :
    letI := t.monoidal
    ConnSystem.IsProjective M X (𝟙_ TopConn).obj := by
  let := t.monoidal
  let := t.strong
  apply (w354_9_finite_of_cartesian (𝟙_ TopConn).obj).2
  intro i
  let E := PresheafOfModules.evaluation (vertexRings M X ⋙ forget₂ CommRingCat RingCat) i
  let φ := (E.mapIso (Functor.Monoidal.εIso underlying)).toLinearEquiv
  let A := (vertexRings M X).obj i
  have hA : Module.Finite A A ∧ Module.Projective A A := ⟨inferInstance, inferInstance⟩
  exact (w354_9_finiteProjective_equiv (RingEquiv.refl _) φ.toAddEquiv
    (fun r m ↦ φ.map_smul r m)).1 hA

private theorem w354_9_connection_tensor (t : ConnTensor M X (ObjectProperty.ι (C := ConnSystem M X) ⊤)) :
    letI := t.monoidal
    ∀ A B : TopConn, ConnSystem.IsProjective M X A.obj → ConnSystem.IsProjective M X B.obj →
      ConnSystem.IsProjective M X (A ⊗ B).obj := by
  let := t.monoidal
  let := t.strong
  intro A B hA hB
  apply (w354_9_finite_of_cartesian (A ⊗ B).obj).2
  intro i
  let E := PresheafOfModules.evaluation (vertexRings M X ⋙ forget₂ CommRingCat RingCat) i
  let φ := (E.mapIso (Functor.Monoidal.μIso underlying A B)).toLinearEquiv
  exact (w354_9_finiteProjective_equiv (RingEquiv.refl _) φ.toAddEquiv
    (fun r m ↦ φ.map_smul r m)).1
      (w354_9_finiteProjective_tensor ((w354_9_finite_of_cartesian A.obj).1 hA i)
        ((w354_9_finite_of_cartesian B.obj).1 hB i))

end TensorClosure


section MonoidalRestriction

variable {A : Type*} [Category A] {P P' : ObjectProperty A}
variable [MonoidalCategory P'.FullSubcategory]

@[instance_reducible] private def w354_9_restrictionStruct (h : P ≤ P')
    (hu : P (𝟙_ P'.FullSubcategory).obj)
    (ht : ∀ a b : P.FullSubcategory, P ((ObjectProperty.ιOfLE h).obj a ⊗ (ObjectProperty.ιOfLE h).obj b).obj) : MonoidalCategoryStruct P.FullSubcategory where
  tensorObj a b := ⟨((ObjectProperty.ιOfLE h).obj a ⊗ (ObjectProperty.ιOfLE h).obj b).obj, ht a b⟩
  tensorUnit := ⟨(𝟙_ P'.FullSubcategory).obj, hu⟩
  whiskerLeft a _ _ f := ObjectProperty.homMk (((ObjectProperty.ιOfLE h).obj a ◁ (ObjectProperty.ιOfLE h).map f).hom)
  whiskerRight f b := ObjectProperty.homMk ((((ObjectProperty.ιOfLE h).map f) ▷ (ObjectProperty.ιOfLE h).obj b).hom)
  tensorHom f g := ObjectProperty.homMk (((ObjectProperty.ιOfLE h).map f ⊗ₘ (ObjectProperty.ιOfLE h).map g).hom)
  associator a b d := P.isoMk (P'.ι.mapIso (α_ ((ObjectProperty.ιOfLE h).obj a) ((ObjectProperty.ιOfLE h).obj b) ((ObjectProperty.ιOfLE h).obj d)))
  leftUnitor a := P.isoMk (P'.ι.mapIso (λ_ ((ObjectProperty.ιOfLE h).obj a)))
  rightUnitor a := P.isoMk (P'.ι.mapIso (ρ_ ((ObjectProperty.ιOfLE h).obj a)))

@[instance_reducible] private def w354_9_restrictionMonoidal (h : P ≤ P')
    (hu : P (𝟙_ P'.FullSubcategory).obj)
    (ht : ∀ a b : P.FullSubcategory, P ((ObjectProperty.ιOfLE h).obj a ⊗ (ObjectProperty.ιOfLE h).obj b).obj) : MonoidalCategory P.FullSubcategory := by
  letI := w354_9_restrictionStruct h hu ht
  let J := ObjectProperty.ιOfLE h
  refine Monoidal.induced J
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _
      whiskerLeft_eq := ?_
      whiskerRight_eq := ?_
      tensorHom_eq := ?_
      associator_eq := ?_
      leftUnitor_eq := ?_
      rightUnitor_eq := ?_ }
  all_goals intros
  all_goals simp only [Iso.refl_hom, Iso.refl_inv, Iso.trans_hom, Iso.symm_hom, tensorIso_hom,
    Category.comp_id, id_tensorHom_id]
  · exact (Category.id_comp _).symm
  · exact (Category.id_comp _).symm
  · exact (Category.id_comp _).symm
  · exact ((congrArg (· ≫ _) ((Category.id_comp _).trans (id_tensorHom_id _ _))).trans
      (Category.id_comp _)).symm
  · exact ((congrArg (· ≫ _) ((Category.id_comp _).trans (id_tensorHom_id _ _))).trans
      (Category.id_comp _)).symm
  · exact ((congrArg (· ≫ _) ((Category.id_comp _).trans (id_tensorHom_id _ _))).trans
      (Category.id_comp _)).symm

@[instance_reducible] private def w354_9_restrictionInclusion (h : P ≤ P')
    (hu : P (𝟙_ P'.FullSubcategory).obj)
    (ht : ∀ a b : P.FullSubcategory, P ((ObjectProperty.ιOfLE h).obj a ⊗ (ObjectProperty.ιOfLE h).obj b).obj) :
    letI := w354_9_restrictionMonoidal h hu ht
    (ObjectProperty.ιOfLE h).Monoidal := by
  letI := w354_9_restrictionMonoidal h hu ht
  refine Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ ↦ Iso.refl _
      μIso_hom_natural_left := ?_
      μIso_hom_natural_right := ?_
      associativity := ?_
      left_unitality := ?_
      right_unitality := ?_ }
  all_goals intros
  all_goals simp only [Iso.refl_hom, Category.id_comp, Category.comp_id,
    id_whiskerRight, whiskerLeft_id]
  all_goals rfl

variable [SymmetricCategory P'.FullSubcategory]

@[instance_reducible] private def w354_9_restrictionBraiding (h : P ≤ P')
    (hu : P (𝟙_ P'.FullSubcategory).obj)
    (ht : ∀ a b : P.FullSubcategory, P ((ObjectProperty.ιOfLE h).obj a ⊗ (ObjectProperty.ιOfLE h).obj b).obj) :
    letI := w354_9_restrictionMonoidal h hu ht
    BraidedCategory P.FullSubcategory := by
  letI := w354_9_restrictionMonoidal h hu ht
  letI := w354_9_restrictionInclusion h hu ht
  let J := ObjectProperty.ιOfLE h
  refine BraidedCategory.ofFaithful J (fun a b ↦ P.isoMk (P'.ι.mapIso (β_ (J.obj a) (J.obj b)))) ?_
  intro a b
  change 𝟙 _ ≫ (β_ (J.obj a) (J.obj b)).hom = (β_ (J.obj a) (J.obj b)).hom ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

@[instance_reducible] private def w354_9_restrictionBraided (h : P ≤ P')
    (hu : P (𝟙_ P'.FullSubcategory).obj)
    (ht : ∀ a b : P.FullSubcategory, P ((ObjectProperty.ιOfLE h).obj a ⊗ (ObjectProperty.ιOfLE h).obj b).obj) :
    letI := w354_9_restrictionMonoidal h hu ht
    letI := w354_9_restrictionBraiding h hu ht
    (ObjectProperty.ιOfLE h).Braided := by
  letI := w354_9_restrictionMonoidal h hu ht
  letI := w354_9_restrictionBraiding h hu ht
  refine { toMonoidal := w354_9_restrictionInclusion h hu ht, braided := ?_ }
  intro a b
  let J := ObjectProperty.ιOfLE h
  change 𝟙 _ ≫ (β_ (J.obj a) (J.obj b)).hom = (β_ (J.obj a) (J.obj b)).hom ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

@[instance_reducible] private def w354_9_restrictionSymmetric (h : P ≤ P')
    (hu : P (𝟙_ P'.FullSubcategory).obj)
    (ht : ∀ a b : P.FullSubcategory, P ((ObjectProperty.ιOfLE h).obj a ⊗ (ObjectProperty.ιOfLE h).obj b).obj) :
    letI := w354_9_restrictionMonoidal h hu ht
    SymmetricCategory P.FullSubcategory := by
  letI := w354_9_restrictionMonoidal h hu ht
  letI := w354_9_restrictionBraiding h hu ht
  letI := w354_9_restrictionBraided h hu ht
  exact SymmetricCategory.ofFaithful (ObjectProperty.ιOfLE h)

end MonoidalRestriction

section BraidedRestriction

variable {A B : Type*} [Category A] [Category B]
variable {P P' : ObjectProperty A} {Q Q' : ObjectProperty B}
variable [MonoidalCategory P'.FullSubcategory] [SymmetricCategory P'.FullSubcategory]
variable [MonoidalCategory Q'.FullSubcategory] [SymmetricCategory Q'.FullSubcategory]
private def w354_9_liftRestriction (hp : P ≤ P')
    (G : P'.FullSubcategory ⥤ Q'.FullSubcategory)
    (hG : ∀ a : P.FullSubcategory, Q (G.obj ((ObjectProperty.ιOfLE hp).obj a)).obj) : P.FullSubcategory ⥤ Q.FullSubcategory :=
  Q.lift (ObjectProperty.ιOfLE hp ⋙ G ⋙ Q'.ι) hG

private def w354_9_liftCoreMonoidal (hp : P ≤ P') (hq : Q ≤ Q')
    (up : P (𝟙_ P'.FullSubcategory).obj)
    (tp : ∀ a b : P.FullSubcategory, P ((ObjectProperty.ιOfLE hp).obj a ⊗ (ObjectProperty.ιOfLE hp).obj b).obj)
    (uq : Q (𝟙_ Q'.FullSubcategory).obj)
    (tq : ∀ a b : Q.FullSubcategory, Q ((ObjectProperty.ιOfLE hq).obj a ⊗ (ObjectProperty.ιOfLE hq).obj b).obj)
    (G : P'.FullSubcategory ⥤ Q'.FullSubcategory) [G.Braided]
    (hG : ∀ a : P.FullSubcategory, Q (G.obj ((ObjectProperty.ιOfLE hp).obj a)).obj) :
    letI := w354_9_restrictionMonoidal hp up tp
    letI := w354_9_restrictionMonoidal hq uq tq
    (w354_9_liftRestriction hp G hG).CoreMonoidal := by
  letI := w354_9_restrictionMonoidal hp up tp
  letI := w354_9_restrictionMonoidal hq uq tq
  let J := ObjectProperty.ιOfLE hp
  let K := ObjectProperty.ιOfLE hq
  refine
    { εIso := Q.isoMk (Q'.ι.mapIso (Functor.Monoidal.εIso G))
      μIso := fun a b ↦ Q.isoMk (Q'.ι.mapIso (Functor.Monoidal.μIso G (J.obj a) (J.obj b)))
      μIso_hom_natural_left := ?_
      μIso_hom_natural_right := ?_
      associativity := ?_
      left_unitality := ?_
      right_unitality := ?_ }
  · intro a b f c
    exact K.map_injective (Functor.LaxMonoidal.μ_natural_left G (J.map f) (J.obj c))
  · intro a b c f
    exact K.map_injective (Functor.LaxMonoidal.μ_natural_right G (J.obj c) (J.map f))
  · intro a b c
    exact K.map_injective (Functor.LaxMonoidal.associativity G (J.obj a) (J.obj b) (J.obj c))
  · intro a
    exact K.map_injective (Functor.LaxMonoidal.left_unitality G (J.obj a))
  · intro a
    exact K.map_injective (Functor.LaxMonoidal.right_unitality G (J.obj a))

@[instance_reducible] private def w354_9_liftBraided (hp : P ≤ P') (hq : Q ≤ Q')
    (up : P (𝟙_ P'.FullSubcategory).obj)
    (tp : ∀ a b : P.FullSubcategory, P ((ObjectProperty.ιOfLE hp).obj a ⊗ (ObjectProperty.ιOfLE hp).obj b).obj)
    (uq : Q (𝟙_ Q'.FullSubcategory).obj)
    (tq : ∀ a b : Q.FullSubcategory, Q ((ObjectProperty.ιOfLE hq).obj a ⊗ (ObjectProperty.ιOfLE hq).obj b).obj)
    (G : P'.FullSubcategory ⥤ Q'.FullSubcategory) [G.Braided]
    (hG : ∀ a : P.FullSubcategory, Q (G.obj ((ObjectProperty.ιOfLE hp).obj a)).obj) :
    letI := w354_9_restrictionMonoidal hp up tp
    letI := w354_9_restrictionMonoidal hq uq tq
    letI := w354_9_restrictionSymmetric hp up tp
    letI := w354_9_restrictionSymmetric hq uq tq
    (w354_9_liftRestriction hp G hG).Braided := by
  letI := w354_9_restrictionMonoidal hp up tp
  letI := w354_9_restrictionMonoidal hq uq tq
  letI := w354_9_restrictionSymmetric hp up tp
  letI := w354_9_restrictionSymmetric hq uq tq
  refine { toMonoidal := (w354_9_liftCoreMonoidal hp hq up tp uq tq G hG).toMonoidal, braided := ?_ }
  intro a b
  let J := ObjectProperty.ιOfLE hp
  let K := ObjectProperty.ιOfLE hq
  exact K.map_injective (Functor.LaxBraided.braided (F := G) (J.obj a) (J.obj b))

end BraidedRestriction

section CompositeComparisons
variable {A B : Type*} [Category A] [Category B] {P P' : ObjectProperty A}
variable [MonoidalCategory P'.FullSubcategory] [MonoidalCategory B]

private theorem w354_9_restriction_ε (hp : P ≤ P')
    (up : P (𝟙_ P'.FullSubcategory).obj)
    (tp : ∀ a b : P.FullSubcategory, P ((ObjectProperty.ιOfLE hp).obj a ⊗ (ObjectProperty.ιOfLE hp).obj b).obj)
    (G : P'.FullSubcategory ⥤ B) [G.LaxMonoidal] :
    letI := w354_9_restrictionMonoidal hp up tp
    letI := w354_9_restrictionInclusion hp up tp
    Functor.LaxMonoidal.ε (ObjectProperty.ιOfLE hp ⋙ G) = Functor.LaxMonoidal.ε G := by
  let := w354_9_restrictionMonoidal hp up tp
  let := w354_9_restrictionInclusion hp up tp
  exact (congrArg (Functor.LaxMonoidal.ε G ≫ ·) (G.map_id _)).trans (Category.comp_id _)

private theorem w354_9_restriction_μ (hp : P ≤ P')
    (up : P (𝟙_ P'.FullSubcategory).obj)
    (tp : ∀ a b : P.FullSubcategory, P ((ObjectProperty.ιOfLE hp).obj a ⊗ (ObjectProperty.ιOfLE hp).obj b).obj)
    (G : P'.FullSubcategory ⥤ B) [G.LaxMonoidal]
    (a b : P.FullSubcategory) :
    letI := w354_9_restrictionMonoidal hp up tp
    letI := w354_9_restrictionInclusion hp up tp
    Functor.LaxMonoidal.μ (ObjectProperty.ιOfLE hp ⋙ G) a b =
      Functor.LaxMonoidal.μ G ((ObjectProperty.ιOfLE hp).obj a) ((ObjectProperty.ιOfLE hp).obj b) := by
  let := w354_9_restrictionMonoidal hp up tp
  let := w354_9_restrictionInclusion hp up tp
  exact (congrArg (Functor.LaxMonoidal.μ G _ _ ≫ ·) (G.map_id _)).trans (Category.comp_id _)

end CompositeComparisons

section RestrictEquivalence

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
variable {X : (smoothBSchemes H).FullSubcategory}

private theorem w354_9_restrictEquivalence
    (h : HasConnectionEquivalence M X (IsCrystal M X) ⊤) :
    HasConnectionEquivalence M X (IsLocallyFreeCrystal M X) (ConnSystem.IsProjective M X) := by
  obtain ⟨tP, tQ, e, κ, hB, hδ⟩ := h
  let P := IsLocallyFreeCrystal M X
  let P' := IsCrystal M X
  let Q := ConnSystem.IsProjective M X
  let Q' : ObjectProperty (ConnSystem M X) := ⊤
  let hp : P ≤ P' := fun _ h ↦ h.1
  let hq : Q ≤ Q' := le_top
  let JP := ObjectProperty.ιOfLE hp
  let JQ := ObjectProperty.ιOfLE hq
  let U := Q'.ι ⋙ ConnSystem.forget M X
  let := tP.monoidal
  let := tP.symmetric
  let := tP.lax
  let := tQ.monoidal
  let := tQ.symmetric
  let : U.Monoidal := tQ.strong
  let up := w354_9_crystal_unit tP
  let tp (a b : P.FullSubcategory) := w354_9_crystal_tensor tP (JP.obj a) (JP.obj b) a.property b.property
  let uq := w354_9_connection_unit tQ
  let tq (a b : Q.FullSubcategory) := w354_9_connection_tensor tQ (JQ.obj a) (JQ.obj b) a.property b.property
  let := w354_9_restrictionMonoidal hp up tp
  let := w354_9_restrictionMonoidal hq uq tq
  let := w354_9_restrictionSymmetric hp up tp
  let := w354_9_restrictionSymmetric hq uq tq
  let : JP.Braided := w354_9_restrictionBraided hp up tp
  let : JQ.Braided := w354_9_restrictionBraided hq uq tq
  obtain ⟨hB⟩ := hB
  let : e.functor.Braided := hB
  have pt (A : P'.FullSubcategory) : Q (e.functor.obj A).obj ↔ P A.obj :=
    w354_9_projective_iff_locallyFree A (e.functor.obj A).obj (κ.app A)
  let hG (a : P.FullSubcategory) : Q (e.functor.obj (JP.obj a)).obj :=
    (pt (JP.obj a)).mpr a.property
  let F' := w354_9_liftRestriction hp e.functor hG
  have hsurj : F'.EssSurj := ⟨fun C ↦ by
    let C' := JQ.obj C
    let A := e.inverse.obj C'
    let ξ := Q'.ι.mapIso (e.counitIso.app C')
    have hQ : Q (e.functor.obj A).obj := w354_9_projective_of_iso ξ.symm C.property
    exact ⟨⟨A.obj, (pt A).mp hQ⟩, ⟨Q.isoMk ξ⟩⟩⟩
  have hfull : F'.Full := by
    dsimp only [F', w354_9_liftRestriction, JP, Q']
    infer_instance
  have hfaithful : F'.Faithful := by
    dsimp only [F', w354_9_liftRestriction, JP, Q']
    infer_instance
  have : F'.IsEquivalence := ⟨hfaithful, hfull, hsurj⟩
  let Lp : P.ι.LaxBraided := inferInstanceAs ((JP ⋙ P'.ι).LaxBraided)
  let sq : (Q.ι ⋙ ConnSystem.forget M X).Monoidal := inferInstanceAs ((JQ ⋙ U).Monoidal)
  let bq : (Q.ι ⋙ ConnSystem.forget M X).LaxBraided := by
    letI : U.LaxBraided := tQ.braided
    exact inferInstanceAs ((JQ ⋙ U).LaxBraided)
  have hLax : bq.toLaxMonoidal = sq.toLaxMonoidal := by
    let compLax (L : U.LaxMonoidal) : (JQ ⋙ U).LaxMonoidal :=
      letI := L
      inferInstance
    exact congrArg compLax tQ.braided_eq
  have hpε := w354_9_restriction_ε hp up tp P'.ι
  have hpμ := w354_9_restriction_μ hp up tp P'.ι
  have hqμ := w354_9_restriction_μ hq uq tq U
  let tP' : CrystalTensor M X P.ι := {
    monoidal := inferInstance
    symmetric := inferInstance
    lax := Lp
    unit_iso := by
      let := Lp
      change IsIso (Functor.LaxMonoidal.ε (JP ⋙ P'.ι))
      rw [hpε]
      exact tP.unit_iso
    tensor_iso := by
      intro a b o ho
      let := Lp
      change IsIso (PresheafOfModules.Hom.app
        (Functor.LaxMonoidal.μ (JP ⋙ P'.ι) a b) (op o))
      rw [hpμ]
      exact tP.tensor_iso (JP.obj a) (JP.obj b) o ho }
  let tQ' : ConnTensor M X Q.ι := {
    monoidal := inferInstance
    symmetric := inferInstance
    strong := sq
    braided := bq
    braided_eq := hLax
    conn_tensor := by
      intro a b i m m' n n' z x z' x'
      dsimp only
      intro hz hz'
      have hc : @Functor.LaxMonoidal.μ _ _ _ _ _ _ (Q.ι ⋙ ConnSystem.forget M X)
          bq.toLaxMonoidal a b =
          @Functor.LaxMonoidal.μ _ _ _ _ _ _ U tQ.braided.toLaxMonoidal
            (JQ.obj a) (JQ.obj b) := by
        rw [hLax, tQ.braided_eq]
        exact hqμ a b
      let formula (μ : (Q.ι.obj a).N ⊗ (Q.ι.obj b).N ⟶ (Q.ι.obj (a ⊗ b)).N) : Prop :=
        let t (y : Value (Q.ι.obj a).N i) (y' : Value (Q.ι.obj b).N i) :=
          Value.map μ i (tensorValue (Q.ι.obj a).N (Q.ι.obj b).N i y y')
        (Q.ι.obj (a ⊗ b)).conn i (t m m') =
          ∑ l, ConnTarget.tmul (z l) (t (x l) m') + ∑ l, ConnTarget.tmul (z' l) (t m (x' l)) +
            ∑ l, ∑ l', ConnTarget.tmul (z l * z' l') (t (x l) (x' l'))
      have he : formula (@Functor.LaxMonoidal.μ _ _ _ _ _ _ U tQ.braided.toLaxMonoidal
          (JQ.obj a) (JQ.obj b)) :=
        tQ.conn_tensor (JQ.obj a) (JQ.obj b) i m m' z x z' x' hz hz'
      exact (congrArg formula hc).mpr he }
  refine ⟨tP', tQ', F'.asEquivalence, Functor.isoWhiskerLeft JP κ, ?_, fun A ↦ hδ (JP.obj A)⟩
  exact ⟨w354_9_liftBraided hp hq up tp uq tq e.functor hG⟩

end RestrictEquivalence

section Crystals

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
variable (X : (smoothBSchemes H).FullSubcategory)

/-- Paper: Complete Theorem III.4.3.1.3, p. 326. The category `Crys^lf_G(X)` is equivalent, as a
symmetric monoidal category, to the category of systems of finite projective `A_r^0`-modules with
the base changes (III.4.3.1.2) and an integrable Grothendieck connection. -/
theorem crystals_equiv_connections :
    HasConnectionEquivalence M X (IsLocallyFreeCrystal M X) (ConnSystem.IsProjective M X) := by
  exact w354_9_restrictEquivalence (quasiCoherentCrystals_equiv_connections M X)

end Crystals

end Masullo.ADIII.LTCrystals
