module

public import Masullo.PartIII.Chapter4.LubinTateCrystals.Basic_Pullback

/-! Whole-chart realization of integrable connections in Complete III.4.3.1.3, p. 326. -/

public section

noncomputable section

namespace Masullo.ADIII.LTCrystals.Pullback

open NumberField IsDedekindDomain CategoryTheory Opposite AlgebraicGeometry
open Masullo.ADIV ModuleCat
open scoped Simplicial

section ScalarExtension

private theorem extendSemi {A B D L W : Type} [CommRing A] [CommRing B] [CommRing D]
    [AddCommGroup L] [Module A L] [AddCommGroup W] [Module D W]
    (p : A →+* B) (q : B →+* D) (f : L →+ W)
    (hf : ∀ (b : A) x, f (b • x) = q (p b) • f x) :
    ∃ r : VertexTensor p B L →ₛₗ[q] W, ∀ m, r (VertexTensor.tmul p (1 : B) m) = f m := by
  let W' := (restrictScalars q).obj (ModuleCat.of D W)
  let f' : L →+ W' := f
  obtain ⟨t, ht⟩ := extendVertex p f' hf
  exact ⟨{ toFun := t, map_add' := map_add t, map_smul' := map_smul t },
    fun m ↦ (ht 1 m).trans (one_smul B (f' m))⟩

end ScalarExtension

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
variable {X : (smoothBSchemes H).FullSubcategory} {N : VertexModules M X}

/-- Transport on edges with the difference formula and the triple-product identity. -/
structure EdgeData (N : VertexModules M X) where
  d : ∀ i, Value N i →+ ConnTarget N i
  compatible {i' i} (f : i' ⟶ i) (m : Value N i) :
    ConnTarget.change N f (d i m) = d i' (Value.change N f m)
  T : ∀ i, VertexPullback N i 1 1 ≃ₗ[ringAt M i 1] VertexPullback N i 1 0
  formula (i) (m : Value N i) :
    T i (VertexPullback.tmul 1 1 m) = VertexPullback.tmul 0 1 m + ConnTarget.toPullback N i (d i m)
  integrable (i) (m : Value N i) {n : ℕ} (a : Fin n → diagonalIdeal M i) (x : Fin n → Value N i) :
    d i m = ∑ l, ConnTarget.tmul (a l) (x l) →
      ∑ l, VertexPullback.tmul (N := N) (0 : Fin 3)
          (edgeMap M i 2 0 1 (by decide) (a l).val + edgeMap M i 2 1 2 (by decide) (a l).val -
            edgeMap M i 2 0 2 (by decide) (a l).val) (x l) +
        ∑ l, edgeMap M i 2 1 2 (by decide) (a l).val • ConnTarget.pullFirstEdge N i (d i (x l)) = 0

namespace EdgeData

variable (i : ConnIndex X)

private def unitAt (a : ℕ) (k : Fin (a + 1)) :
    Value N i →+ VertexPullback N i a k :=
  AddMonoidHom.mk' (VertexPullback.tmul k 1) (VertexTensor.tmul_add _ _)

private theorem unit_smul (a : ℕ) (k : Fin (a + 1)) (b : ringAt M i 0) (m : Value N i) :
    unitAt i a k (b • m) = vertexMap M i a k b • unitAt i a k m :=
  (VertexTensor.tmul_smul (vertexMap M i a k).toRingHom b (1 : ringAt M i a) m).trans
    (VertexTensor.smul_tmul (vertexMap M i a k).toRingHom (vertexMap M i a k b) (1 : ringAt M i a) m).symm

private theorem tmul_unit (a : ℕ) (b : ringAt M i a) (m : Value N i) :
    VertexPullback.tmul 0 b m = b • unitAt i a 0 m :=
  (congrArg (fun t ↦ VertexPullback.tmul 0 t m) (mul_one b).symm).trans
    (VertexTensor.smul_tmul (vertexMap M i a 0).toRingHom b (1 : ringAt M i a) m).symm

private def along {a b : ℕ} (p : ringAt M i a →+* ringAt M i b)
    (hp : ∀ x, p (vertexMap M i a 0 x) = vertexMap M i b 0 x) :
    VertexPullback N i a 0 →ₛₗ[p] VertexPullback N i b 0 :=
  (extendSemi (vertexMap M i a 0).toRingHom p (unitAt (N := N) i b 0)
    (fun x m ↦ (unit_smul i b 0 x m).trans (congrArg (· • unitAt i b 0 m) (hp x).symm))).choose

private theorem along_unit {a b : ℕ} (p : ringAt M i a →+* ringAt M i b)
    (hp : ∀ x, p (vertexMap M i a 0 x) = vertexMap M i b 0 x) (m : Value N i) :
    along i p hp (unitAt i a 0 m) = unitAt i b 0 m :=
  (extendSemi (vertexMap M i a 0).toRingHom p (unitAt (N := N) i b 0)
    (fun x y ↦ (unit_smul i b 0 x y).trans (congrArg (· • unitAt i b 0 y) (hp x).symm))).choose_spec m

private theorem along_tmul {a b : ℕ} (p : ringAt M i a →+* ringAt M i b)
    (hp : ∀ x, p (vertexMap M i a 0 x) = vertexMap M i b 0 x)
    (r : ringAt M i a) (m : Value N i) :
    along i p hp (VertexPullback.tmul 0 r m) = p r • unitAt i b 0 m := by
  rw [tmul_unit, map_smulₛₗ, along_unit]

-- All sections in degree a live in the pullback at vertex zero. To place m
-- at vertex k, transport along the edge (0,k) inside the simplex.
private def atPoint (D : EdgeData N) (i : ConnIndex X) {a : ℕ} (k : Fin (a + 1)) :
    Value N i →+ VertexPullback N i a 0 :=
  (along (N := N) i (edgeMap M i a 0 k (Fin.zero_le k)).toRingHom
    (fun b ↦ (edgeMap_vertexMap M i a 0 k (Fin.zero_le k) b).1)).toAddMonoidHom.comp
      ((D.T i).toAddEquiv.toAddMonoidHom.comp (unitAt i 1 1))

private theorem v_smul (D : EdgeData N) (i : ConnIndex X) {a : ℕ} (k : Fin (a + 1))
    (b : ringAt M i 0) (m : Value N i) :
    D.atPoint i k (b • m) = vertexMap M i a k b • D.atPoint i k m := by
  let u := along (N := N) i (edgeMap M i a 0 k (Fin.zero_le k)).toRingHom
    (fun y ↦ (edgeMap_vertexMap M i a 0 k (Fin.zero_le k) y).1)
  change u (D.T i (unitAt i 1 1 (b • m))) = _
  rw [unit_smul, map_smul, map_smulₛₗ]
  exact congrArg (· • D.atPoint i k m) (edgeMap_vertexMap M i a 0 k (Fin.zero_le k) b).2

private theorem v_eq (D : EdgeData N) (i : ConnIndex X) {a : ℕ} (k : Fin (a + 1)) (m : Value N i)
    {n : ℕ} (r : Fin n → diagonalIdeal M i) (x : Fin n → Value N i)
    (h : D.d i m = ∑ l, ConnTarget.tmul (r l) (x l)) :
    D.atPoint i k m = unitAt i a 0 m +
      ∑ l, edgeMap M i a 0 k (Fin.zero_le k) (r l).val • unitAt i a 0 (x l) := by
  let u := along (N := N) i (edgeMap M i a 0 k (Fin.zero_le k)).toRingHom
    (fun b ↦ (edgeMap_vertexMap M i a 0 k (Fin.zero_le k) b).1)
  refine (congrArg u (D.formula i m)).trans ?_
  rw [h, map_add, map_sum, map_sum]
  exact congrArg₂ (· + ·) (along_unit i _ _ m)
    (Finset.sum_congr rfl fun l _ ↦ (congrArg u (ConnTarget.toPullback_tmul N i _ _)).trans
      (along_tmul i _ _ _ _))

private theorem edge_const (a : ℕ) (r : diagonalIdeal M i) :
    edgeMap M i a 0 0 (Fin.zero_le _) r.val = 0 := by
  have he := ringMap_comp M (𝟙 i) (𝟙 i) (SimplexCategory.σ (n := 0) 0)
    (SimplexCategory.const ⦋0⦌ ⦋a⦌ 0) r.val
  have hz : repeatVertex M i r.val = 0 := r.property
  rw [← repeatVertex, hz, map_zero] at he
  refine Eq.trans ?_ he.symm
  exact congrArg (fun θ ↦ ringMap M (𝟙 i) θ r.val) (SimplexCategory.Hom.ext_one_left _ _)

private theorem v_zero (D : EdgeData N) (i : ConnIndex X) (a : ℕ) (m : Value N i) :
    D.atPoint i (0 : Fin (a + 1)) m = unitAt i a 0 m := by
  obtain ⟨n, r, x, h⟩ := tensorExpansion _ (D.d i m)
  rw [D.v_eq i 0 m r x h]
  simp only [edge_const, zero_smul, Finset.sum_const_zero, add_zero]

private theorem v_one (D : EdgeData N) (i : ConnIndex X) (m : Value N i) :
    D.atPoint i (1 : Fin 2) m = D.T i (VertexPullback.tmul 1 1 m) := by
  have he (x : ringAt M i 1) : edgeMap M i 1 0 1 (Fin.zero_le _) x = x := by
    exact (congrArg (fun θ ↦ ringMap M (𝟙 i) θ x)
      (show SimplexCategory.mkOfLe (0 : Fin 2) 1 (Fin.zero_le _) = 𝟙 ⦋1⦌ from
        SimplexCategory.Hom.ext_one_left _ _)).trans (ringMap_id M i 1 x)
  obtain ⟨n, r, x, h⟩ := tensorExpansion _ (D.d i m)
  have hh : D.d i m = ∑ l, ConnTarget.tmul (r l) (x l) := h
  rw [D.v_eq i 1 m r x hh, D.formula, hh, map_sum]
  simp only [ConnTarget.toPullback_tmul, tmul_unit, he]
  rw [one_smul]

private theorem image_edge {a b : ℕ} (θ : ⦋a⦌ ⟶ ⦋b⦌) (k l : Fin (a + 1)) (h : k ≤ l)
    (x : ringAt M i 1) :
    ringMap M (𝟙 i) θ (edgeMap M i a k l h x) =
      edgeMap M i b (θ.toOrderHom k) (θ.toOrderHom l) (θ.toOrderHom.monotone h) x := by
  refine (ringMap_comp M (𝟙 i) (𝟙 i) _ _ x).trans ?_
  exact congrArg (fun α ↦ ringMap M (𝟙 i) α x) (SimplexCategory.Hom.ext_one_left _ _)

private theorem first_image (D : EdgeData N) (i : ConnIndex X) {a : ℕ}
    (k l : Fin (a + 1)) (h : k ≤ l)
    (θ : ⦋2⦌ ⟶ ⦋a⦌) (hθ : θ = SimplexCategory.mkOfLeComp 0 k l (Fin.zero_le k) h)
    (hp : ∀ b, ringMap M (𝟙 i) θ (vertexMap M i 2 0 b) = vertexMap M i a 0 b)
    (m : Value N i) :
    along i (ringMap M (𝟙 i) θ).toRingHom hp (ConnTarget.pullFirstEdge N i (D.d i m)) =
      D.atPoint i k m - unitAt i a 0 m := by
  subst θ
  obtain ⟨n, r, x, he⟩ := tensorExpansion _ (D.d i m)
  have hh : D.d i m = ∑ l, ConnTarget.tmul (r l) (x l) := he
  rw [D.v_eq i k m r x hh, add_sub_cancel_left, hh, map_sum, map_sum]
  simp only [ConnTarget.pullFirstEdge_tmul, along_tmul]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, image_edge]
  rfl

private theorem rearrange {B L : Type} [CommRing B] [AddCommGroup L] [Module B L]
    {n : ℕ} (r s t : Fin n → B) (x y : Fin n → L) (m : L)
    (h : ∑ j, (r j + s j - t j) • x j + ∑ j, s j • (y j - x j) = 0) :
    m + ∑ j, t j • x j = m + ∑ j, r j • x j + ∑ j, s j • y j := by
  simp only [sub_smul, add_smul, smul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib] at h
  rw [add_assoc]
  apply congrArg (m + ·)
  symm
  apply sub_eq_zero.mp
  exact Eq.trans (by abel) h

-- Pull (III.4.3.1.5) back along (0,k,l). The term containing the connection
-- of each coefficient changes its vertex from zero to k.
private theorem cocycle (D : EdgeData N) (i : ConnIndex X) {a : ℕ}
    (k l : Fin (a + 1)) (h : k ≤ l) (m : Value N i)
    {n : ℕ} (r : Fin n → diagonalIdeal M i) (x : Fin n → Value N i)
    (e : D.d i m = ∑ j, ConnTarget.tmul (r j) (x j)) :
    D.atPoint i l m =
      D.atPoint i k m + ∑ j, edgeMap M i a k l h (r j).val • D.atPoint i k (x j) := by
  let θ := SimplexCategory.mkOfLeComp 0 k l (Fin.zero_le k) h
  have hp (b : ringAt M i 0) : ringMap M (𝟙 i) θ (vertexMap M i 2 0 b) = vertexMap M i a 0 b := by
    refine (ringMap_comp M (𝟙 i) (𝟙 i) _ _ b).trans ?_
    exact congrArg (fun η ↦ ringMap M (𝟙 i) η b) (SimplexCategory.Hom.ext _ _ (by ext; rfl))
  have eq := congrArg (along (N := N) i (ringMap M (𝟙 i) θ).toRingHom hp) (D.integrable i m r x e)
  rw [map_add, map_sum, map_sum, map_zero] at eq
  simp only [along_tmul, map_smulₛₗ, D.first_image i k l h θ rfl hp] at eq
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sub, map_add, image_edge] at eq
  rw [D.v_eq i l m r x e, D.v_eq i k m r x e]
  exact rearrange (fun j ↦ edgeMap M i a 0 k (Fin.zero_le k) (r j).val)
    (fun j ↦ edgeMap M i a k l h (r j).val) (fun j ↦ edgeMap M i a 0 l (Fin.zero_le l) (r j).val)
    (fun j ↦ unitAt i a 0 (x j)) (fun j ↦ D.atPoint i k (x j)) (unitAt i a 0 m) eq

private theorem ring_vertex {i' i : ConnIndex X} (f : i' ⟶ i) {a b : ℕ}
    (θ : ⦋a⦌ ⟶ ⦋b⦌) (x : ringAt M i 0) :
    ringMap M f θ (vertexMap M i a 0 x) =
      vertexMap M i' b (θ.toOrderHom 0) (ringMap M f (𝟙 ⦋0⦌) x) := by
  refine (ringMap_comp M f (𝟙 i) _ _ x).trans (Eq.trans ?_ (ringMap_comp M (𝟙 i') f _ _ x).symm)
  rw [Category.comp_id, Category.id_comp, Category.id_comp]
  exact congrArg (fun η ↦ ringMap M f η x) (SimplexCategory.Hom.ext _ _ (by ext; rfl))

private theorem ring_edge {i' i : ConnIndex X} (f : i' ⟶ i) {a b : ℕ}
    (θ : ⦋a⦌ ⟶ ⦋b⦌) (k : Fin (a + 1)) (r : diagonalIdeal M i) :
    ringMap M f θ (edgeMap M i a 0 k (Fin.zero_le k) r.val) =
      edgeMap M i' b (θ.toOrderHom 0) (θ.toOrderHom k) (θ.toOrderHom.monotone (Fin.zero_le k))
        (diagonalIdealMap f r).val := by
  rw [diagonalIdealMap_val]
  refine (ringMap_comp M f (𝟙 i) _ _ r.val).trans
    (Eq.trans ?_ (ringMap_comp M (𝟙 i') f _ _ r.val).symm)
  rw [Category.comp_id, Category.id_comp, Category.id_comp]
  exact congrArg (fun η ↦ ringMap M f η r.val) (SimplexCategory.Hom.ext_one_left _ _)

private theorem existsRes (D : EdgeData N) {i' i : ConnIndex X} (f : i' ⟶ i) {a b : ℕ}
    (θ : ⦋a⦌ ⟶ ⦋b⦌) :
    ∃ R : VertexPullback N i a 0 →ₛₗ[(ringMap M f θ).toRingHom] VertexPullback N i' b 0,
      ∀ m, R (unitAt i a 0 m) = D.atPoint i' (θ.toOrderHom 0) (Value.change N f m) := by
  let u := (D.atPoint i' (θ.toOrderHom 0)).comp (Value.change N f).toAddMonoidHom
  have hu (r : ringAt M i 0) (m : Value N i) :
      u (r • m) = ringMap M f θ (vertexMap M i a 0 r) • u m := by
    rw [ring_vertex]
    exact (congrArg (D.atPoint i' (θ.toOrderHom 0)) (map_smulₛₗ (Value.change N f) r m)).trans
      (D.v_smul i' _ _ _)
  exact extendSemi (vertexMap M i a 0).toRingHom (ringMap M f θ).toRingHom u hu

private def res (D : EdgeData N) {i' i : ConnIndex X} (f : i' ⟶ i) {a b : ℕ}
    (θ : ⦋a⦌ ⟶ ⦋b⦌) :
    VertexPullback N i a 0 →ₛₗ[(ringMap M f θ).toRingHom] VertexPullback N i' b 0 :=
  (D.existsRes f θ).choose

private theorem res_unit (D : EdgeData N) {i' i : ConnIndex X} (f : i' ⟶ i) {a b : ℕ}
    (θ : ⦋a⦌ ⟶ ⦋b⦌) (m : Value N i) :
    D.res f θ (unitAt i a 0 m) = D.atPoint i' (θ.toOrderHom 0) (Value.change N f m) :=
  (D.existsRes f θ).choose_spec m

-- The defining formula for restriction only specifies the image of vertex
-- zero. The cocycle forces the analogous formula at every other vertex.
private theorem res_v (D : EdgeData N) {i' i : ConnIndex X} (f : i' ⟶ i) {a b : ℕ}
    (θ : ⦋a⦌ ⟶ ⦋b⦌) (k : Fin (a + 1)) (m : Value N i) :
    D.res f θ (D.atPoint i k m) = D.atPoint i' (θ.toOrderHom k) (Value.change N f m) := by
  obtain ⟨n, r, x, e⟩ := tensorExpansion _ (D.d i m)
  have he : D.d i m = ∑ l, ConnTarget.tmul (r l) (x l) := e
  have he' : D.d i' (Value.change N f m) =
      ∑ l, ConnTarget.tmul (diagonalIdealMap f (r l)) (Value.change N f (x l)) := by
    rw [← D.compatible, he, map_sum]
    simp only [ConnTarget.change_tmul]
  rw [D.v_eq i k m r x he, map_add, map_sum, D.res_unit]
  simp only [map_smulₛₗ, D.res_unit]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ring_edge]
  exact (D.cocycle i' _ _ (θ.toOrderHom.monotone (Fin.zero_le k)) _
    (fun l ↦ diagonalIdealMap f (r l)) (fun l ↦ Value.change N f (x l)) he').symm

private theorem change_id (m : Value N i) : Value.change N (𝟙 i) m = m := by
  apply (valueEquiv N i).injective
  rw [Value.change_def]
  change N.map (𝟙 (op i)) (valueEquiv N i m) = _
  rw [N.map_id]
  rfl

private theorem unit_span {a : ℕ} (z : VertexPullback N i a 0) :
    ∃ (n : ℕ) (r : Fin n → ringAt M i a) (x : Fin n → Value N i),
      z = ∑ l, r l • unitAt i a 0 (x l) := by
  obtain ⟨n, r, x, h⟩ := tensorExpansion _ z
  exact ⟨n, r, x, h.trans (Finset.sum_congr rfl fun l _ ↦ tmul_unit i a _ _)⟩

private theorem res_id (D : EdgeData N) (i : ConnIndex X) (a : ℕ) (z : VertexPullback N i a 0) :
    D.res (𝟙 i) (𝟙 ⦋a⦌) z = z := by
  obtain ⟨n, r, x, rfl⟩ := unit_span i z
  simp only [map_sum, map_smulₛₗ, D.res_unit, change_id]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ringMap_id]
  exact Finset.sum_congr rfl fun l _ ↦ congrArg (r l • ·) (D.v_zero i a (x l))

private theorem res_comp (D : EdgeData N) {i'' i' i : ConnIndex X} (f : i'' ⟶ i') (k : i' ⟶ i)
    {a b d : ℕ} (θ : ⦋a⦌ ⟶ ⦋b⦌) (η : ⦋b⦌ ⟶ ⦋d⦌) (z : VertexPullback N i a 0) :
    D.res (f ≫ k) (θ ≫ η) z = D.res f η (D.res k θ z) := by
  obtain ⟨n, r, x, rfl⟩ := unit_span i z
  simp only [map_sum, map_smulₛₗ, D.res_unit, D.res_v, Value.change_comp]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ringMap_comp]
  rfl

private def idx (ch : DeformationChart X) : ConnIndex X := ⟨ch.Y, ch.U, ch.gen, ch.r⟩

private def idxMap {c' c : DeformationChart X} (f : c' ⟶ c) : idx c' ⟶ idx c :=
  ⟨f.y, f.genMap, f.levelLE⟩

private def sections (N : VertexModules M X) (ch : (DeformationChart X)ᵒᵖ) :
    ModuleCat.{0} ((chartRings M X ⋙ forget₂ _ RingCat).obj ch) :=
  ModuleCat.of (ringAt M (idx ch.unop) ch.unop.a.len)
    (VertexPullback N (idx ch.unop) ch.unop.a.len 0)

private def diagram (D : EdgeData N) :
    PresheafOfModules.{0} (chartRings M X ⋙ forget₂ _ RingCat) where
  obj := sections N
  map {x y} f := ModuleCat.homEquiv.symm
    { toFun := D.res (idxMap f.unop) (a := x.unop.a.len) (b := y.unop.a.len) f.unop.θ
      map_add' := map_add _
      map_smul' := (D.res (idxMap f.unop) (a := x.unop.a.len) (b := y.unop.a.len) f.unop.θ).map_smul' }
  map_id ch := ModuleCat.hom_ext (LinearMap.ext (D.res_id (idx ch.unop) ch.unop.a.len))
  map_comp {x y z} f g := ModuleCat.hom_ext (LinearMap.ext
    (D.res_comp (idxMap g.unop) (idxMap f.unop) (a := x.unop.a.len) (b := y.unop.a.len)
      (d := z.unop.a.len) f.unop.θ g.unop.θ))

private theorem vertex_zero_id (b : ringAt M i 0) : vertexMap M i 0 0 b = b := by
  rw [vertexMap, Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌)]
  exact ringMap_id M i 0 b

private theorem existsUnitEquiv :
    ∃ E : Value N i ≃ₗ[ringAt M i 0] VertexPullback N i 0 0, ∀ m, E m = unitAt i 0 0 m := by
  let L : Value N i →ₗ[ringAt M i 0] VertexPullback N i 0 0 :=
    { __ := unitAt i 0 0
      map_smul' := fun b m ↦ (unit_smul i 0 0 b m).trans
        (congrArg (· • unitAt i 0 0 m) (vertex_zero_id i b)) }
  have hid (b : ringAt M i 0) (m : Value N i) :
      (AddMonoidHom.id _) (b • m) = (vertexMap M i 0 0).toRingHom b • AddMonoidHom.id _ m :=
    congrArg (· • m) (vertex_zero_id i b).symm
  obtain ⟨T, hT⟩ := extendVertex (vertexMap M i 0 0).toRingHom _ hid
  let W : VertexPullback N i 0 0 →ₗ[ringAt M i 0] Value N i := T
  have hw (m : Value N i) : W (L m) = m := (hT 1 m).trans (one_smul _ _)
  refine ⟨LinearEquiv.ofBijective L ⟨Function.LeftInverse.injective hw, ?_⟩, fun _ ↦ rfl⟩
  intro z
  obtain ⟨n, r, x, rfl⟩ := unit_span i z
  exact ⟨∑ l, r l • x l, by rw [map_sum]; exact Finset.sum_congr rfl fun l _ ↦ map_smul L _ _⟩

private def atZero (D : EdgeData N) (i : ConnIndex X) :
    N.obj (op i) ≅ ((zeroDegree M X).obj D.diagram).obj (op i) := by
  letI : Module (ringAt M i 0) (N.obj (op i)) :=
    inferInstanceAs (Module ((vertexRings M X).obj (op i)) (N.obj (op i)))
  let e : Value N i ≃ₗ[ringAt M i 0] N.obj (op i) :=
    { __ := valueEquiv N i, map_smul' := valueEquiv_smul N i }
  exact (e.symm.trans (existsUnitEquiv (N := N) i).choose).toModuleIso

private theorem atZero_apply (D : EdgeData N) (i : ConnIndex X) (m : Value N i) :
    (D.atZero i).hom (valueEquiv N i m) = unitAt i 0 0 m := by
  let e := existsUnitEquiv (N := N) i
  exact (congrArg e.choose ((valueEquiv N i).symm_apply_apply m)).trans (e.choose_spec m)

private def onVertices (D : EdgeData N) : N ≅ (zeroDegree M X).obj D.diagram :=
  PresheafOfModules.isoMk (fun j ↦ D.atZero j.unop) fun {x y} f ↦ by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain ⟨m, rfl⟩ := (valueEquiv N x.unop).surjective z
    refine (congrArg (D.atZero y.unop).hom (Value.change_def N f.unop m).symm).trans ?_
    refine (D.atZero_apply y.unop _).trans (Eq.symm ?_)
    refine (congrArg (D.res f.unop (𝟙 ⦋0⦌)) (D.atZero_apply x.unop m)).trans ?_
    exact (D.res_unit f.unop (𝟙 ⦋0⦌) m).trans (D.v_zero y.unop 0 _)

private theorem res_vertex (D : EdgeData N) (i : ConnIndex X) {a : ℕ} (k : Fin (a + 1))
    (m : Value N i) :
    D.res (𝟙 i) (SimplexCategory.const ⦋0⦌ ⦋a⦌ k) (unitAt i 0 0 m) = D.atPoint i k m :=
  (D.res_unit _ _ m).trans (congrArg (D.atPoint i k) (change_id i m))

private def vertex (i : ConnIndex X) {a : ℕ} (k : Fin (a + 1)) :=
  (ConnIndex.chartHom (𝟙 i) (SimplexCategory.const ⦋0⦌ ⦋a⦌ k)).op

private theorem cart_vertex_of (D : EdgeData N) (i : ConnIndex X) {a : ℕ} (k : Fin (a + 1))
    (E : VertexPullback N i a k ≃ₗ[ringAt M i a] VertexPullback N i a 0)
    (he : ∀ m, E (VertexPullback.tmul k 1 m) = D.atPoint i k m) :
    IsIso (chartPullback (chartRings M X) D.diagram (vertex i k)) := by
  let : Module ((chartRings M X).obj (op (i.chart ⦋0⦌))) (Value N i) :=
    inferInstanceAs (Module (ringAt M i 0) (Value N i))
  obtain ⟨e, h⟩ := existsUnitEquiv (N := N) i
  refine cartesian_of_equiv _ _ _ (N := Value N i) e.toAddEquiv (map_smul e) E ?_
  intro m
  refine (he m).trans ((D.res_vertex i k m).symm.trans ?_)
  exact congrArg (D.res (𝟙 i) (SimplexCategory.const ⦋0⦌ ⦋a⦌ k)) (h m).symm

private theorem cart_first (D : EdgeData N) (i : ConnIndex X) (a : ℕ) :
    IsIso (chartPullback (chartRings M X) D.diagram (vertex i (0 : Fin (a + 1)))) :=
  D.cart_vertex_of i _ (LinearEquiv.refl _ _) (fun m ↦ (D.v_zero i a m).symm)

-- Both ends of the edge (0,k) give Cartesian maps. Cancel the first
-- endpoint to obtain base change for the edge, then compose with the second.
private theorem cart_vertex (D : EdgeData N) (i : ConnIndex X) {a : ℕ} (k : Fin (a + 1)) :
    IsIso (chartPullback (chartRings M X) D.diagram (vertex i k)) := by
  let f := (ConnIndex.chartHom (𝟙 i) (SimplexCategory.mkOfLe 0 k (Fin.zero_le k))).op
  have eq (j : Fin 2) : vertex i j ≫ f =
      vertex i ((SimplexCategory.mkOfLe 0 k (Fin.zero_le k)).toOrderHom j) :=
    Quiver.Hom.unop_inj (DeformationChartHom.ext rfl (SimplexCategory.Hom.ext _ _ (by ext; rfl)))
  have hf := (cartesian_comp_iff _ _ _ _ _ (eq 0) (D.cart_first i 1)).mp (D.cart_first i a)
  exact (cartesian_comp_iff _ _ _ _ _ (eq 1) (D.cart_vertex_of i (1 : Fin 2) (D.T i)
    (fun m ↦ (D.v_one i m).symm))).mpr hf

private theorem cart_map (D : EdgeData N) (hN : IsCartesian M X N)
    {i' i : ConnIndex X} (f : i' ⟶ i) {a b : ℕ} (θ : ⦋a⦌ ⟶ ⦋b⦌) :
    IsIso (chartPullback (chartRings M X) D.diagram (ConnIndex.chartHom f θ).op) := by
  have he := cartesian_of_iso (vertexRings M X) N D.onVertices f.op (hN f.op)
  have hc := chartPullback_pushforward₀ (chartRings M X) (degreeCharts ⦋0⦌) D.diagram f.op
  have hf : IsIso (chartPullback (chartRings M X) D.diagram (ConnIndex.chartHom f (𝟙 ⦋0⦌)).op) := by
    change IsIso (chartPullback (chartRings M X) D.diagram ((degreeCharts ⦋0⦌).op.map f.op))
    rw [← hc]
    exact he
  let q := (ConnIndex.chartHom f (𝟙 ⦋0⦌)).op ≫ vertex i' (θ.toOrderHom 0)
  have hq := (cartesian_comp_iff _ _ _ _ q rfl hf).mpr (D.cart_vertex i' (θ.toOrderHom 0))
  have h : vertex i (0 : Fin (a + 1)) ≫ (ConnIndex.chartHom f θ).op = q := by
    apply Quiver.Hom.unop_inj
    exact DeformationChartHom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (SimplexCategory.Hom.ext _ _ (by ext; rfl))
  exact (cartesian_comp_iff _ _ _ _ _ h (D.cart_first i a)).mp hq

private theorem cart (D : EdgeData N) (hN : IsCartesian M X N) :
    Cartesian M X D.diagram := by
  intro x y f
  exact D.cart_map hN (idxMap f.unop) (a := x.unop.a.len) (b := y.unop.a.len) f.unop.θ

private theorem res_onVertices (D : EdgeData N) (i : ConnIndex X) (k : Fin 2) (m : Value N i) :
    atV D.diagram i k (Value.map D.onVertices.hom i m) = D.atPoint i k m := by
  let R := D.res (𝟙 i) (SimplexCategory.const ⦋0⦌ ⦋1⦌ k)
  refine (congrArg R (Value.map_def D.onVertices.hom i m)).trans ?_
  exact (congrArg R (D.atZero_apply i m)).trans (D.res_vertex i k m)

private theorem horizontal (D : EdgeData N) (hN : IsCartesian M X N) (i : ConnIndex X) (m : Value N i) :
    difference D.diagram (D.cart hN) i (Value.map D.onVertices.hom i m) =
      ConnTarget.map D.onVertices.hom i (D.d i m) := by
  obtain ⟨n, r, x, h⟩ := tensorExpansion _ (D.d i m)
  have hh : D.d i m = ∑ l, ConnTarget.tmul (r l) (x l) := h
  rw [hh, map_sum]
  simp only [ConnTarget.map_tmul]
  apply (difference_iff D.diagram (D.cart hN) i _ r (fun l ↦ Value.map D.onVertices.hom i (x l))).mpr
  have hd : D.atPoint i (1 : Fin 2) m - D.atPoint i (0 : Fin 2) m =
      ∑ l, (r l).val • D.atPoint i (0 : Fin 2) (x l) := by
    rw [D.v_one, D.formula, hh, map_sum]
    simp only [ConnTarget.toPullback_tmul, tmul_unit, D.v_zero, one_smul, add_sub_cancel_left]
  refine (congrArg₂ (· - ·) (D.res_onVertices i 1 m) (D.res_onVertices i 0 m)).trans (hd.trans ?_)
  exact Finset.sum_congr rfl fun l _ ↦
    congrArg (fun z : VertexPullback N i 1 0 ↦ (r l).val • z) (D.res_onVertices i 0 (x l)).symm

/-- Paper: Complete Theorem III.4.3.1.3, p. 326. Extend the values at vertices to
a Cartesian diagram on all charts, recovering the given connection by differences. -/
theorem realize (D : EdgeData N) (hN : IsCartesian M X N) :
    ∃ (P : (Cartesian M X).FullSubcategory) (e : N ≅ (zeroDegree M X).obj P.obj),
      ∀ i m, difference P.obj P.property i (Value.map e.hom i m) =
        ConnTarget.map e.hom i (D.d i m) :=
  ⟨⟨D.diagram, D.cart hN⟩, D.onVertices, D.horizontal hN⟩

end EdgeData
end Masullo.ADIII.LTCrystals.Pullback
