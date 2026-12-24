module

public import Masullo.PartI.Chapter3.CompletedCrystals.FramedTaylorTriangle
public import Masullo.PartI.Chapter3.CompletedCrystals.CompletedStratificationNerve

/-! Changing from the coordinates of the vertex to the cosimplicial pullbacks.
We check the equations on generators of scalar extension. -/

public section
noncomputable section
namespace Masullo.ADII.Site.Frame.TaylorEquivalence
open CategoryTheory Masullo.Complete.Crystals
open scoped Simplicial TensorProduct NewtonTensor

local notation "A(" F ")" => PowerSeries (ObjectProperty.FullSubcategory.obj (Frame.R F) : CommRingCat)
local notation "B(" F "," n ")" => (Functor.obj (completedDiagonal F) ⦋n⦌ : CommRingCat)
local notation "I(" F ")" => Fin (Frame.dim F) → ℕ
local notation "T(" F "," M ")" => B(F,1) ⊗[A(F)] M

variable {F : Frame}

local notation "U(" F "," M ")" => B(F,2) ⊗[A(F)] M
open TensorProduct
open ModuleCat Lifting

local notation "P(" F "," i "," V ")" => pull (completedDiagonal F) i V
local notation "p(" F "," n "," i ")" =>
  CommRingCat.Hom.hom (CategoryTheory.Functor.map (completedDiagonal F) (SimplexCategory.const ⦋0⦌ ⦋n⦌ i))
local notation "Coord(" F "," M "," V ")" => M ≃ₛₗ[RingEquiv.toRingHom (RingEquiv.symm (vertexIso F))] V
local notation "IsoEdge(" F "," V ")" =>
  P(F,(1 : Fin 2),V) ≅ P(F,(0 : Fin 2),V)
scoped instance vertexInvPair (F : Frame) :
    RingHomInvPair F.vertexIso.toRingHom F.vertexIso.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv F.vertexIso

scoped instance vertexInvPairSymm (F : Frame) :
    RingHomInvPair F.vertexIso.symm.toRingHom F.vertexIso.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm F.vertexIso


section Gen
variable {R S : Type} [CommRing R] [CommRing S] (p : R →+* S)
    {V V' : ModuleCat.{0} R} {W : ModuleCat.{0} S}

theorem gen_add (x y : V) : gen p (x+y) = gen p x + gen p y :=
  map_add ((extendRestrictScalarsAdj p).unit.app V).hom x y

theorem gen_smul (a : R) (v : V) : gen p (a • v) = p a • gen p v :=
  map_smul ((extendRestrictScalarsAdj p).unit.app V).hom a v

theorem map_gen (g : V ⟶ V') (x : V) :
    (extendScalars p).map g (gen p x) = gen p (g x) :=
  congrArg (fun h => h x) ((extendRestrictScalarsAdj p).unit.naturality g).symm

private theorem gen_ext {g h : (extendScalars p).obj V ⟶ W}
    (w : ∀ x : V, g (gen p x) = h (gen p x)) : g = h := by
  apply ((extendRestrictScalarsAdj p).homEquiv V W).injective
  exact ModuleCat.hom_ext (LinearMap.ext w)

private def liftGen (f : V →+ W) (h : ∀ a v, f (a • v) = p a • f v) :
    (extendScalars p).obj V ⟶ W :=
  ((extendRestrictScalarsAdj p).homEquiv _ _).symm
    (ofHom (Y := (restrictScalars p).obj W) {toFun := f, map_add' := map_add f, map_smul' := h})

private theorem liftGen_apply (f : V →+ W) (h : ∀ a v, f (a • v) = p a • f v) (v : V) :
    liftGen p f h (gen p v) = f v := by
  let u : V ⟶ (restrictScalars p).obj W := ofHom (Y := (restrictScalars p).obj W)
    {toFun := f, map_add' := map_add f, map_smul' := h}
  exact congrArg (fun a => a v) (((extendRestrictScalarsAdj p).homEquiv V W).apply_symm_apply u)
end Gen

section Positions
variable {n : ℕ} {M : ModuleCat.{0} A(F)} {V : ModuleCat.{0} B(F,0)}
    (e : Coord(F,M,V))

/-- A generator at position i in the coordinates of the vertex isomorphism. -/
def pt (i : Fin (n+1)) : M →+ P(F,i,V) :=
  AddMonoidHom.mk' (fun v => gen p(F,n,i) (e v)) fun x y => by rw [map_add, gen_add]; rfl

theorem pt_eq (i : Fin (n+1)) (v : M) : pt e i v = gen p(F,n,i) (e v) := by rfl

theorem pt_smul (i : Fin (n+1)) (a : A(F)) (v : M) :
    pt e i (a • v) = F.powerEndpoint ⦋n⦌ i a • pt e i v := by
  rw [pt_eq, map_smulₛₗ, gen_smul, pt_eq, powerEndpoint_vertex]
  rfl

theorem pt_ext (i : Fin (n+1)) {W : ModuleCat.{0} B(F,n)} {f g : P(F,i,V) ⟶ W}
    (h : ∀ v : M, f (pt e i v) = g (pt e i v)) : f = g := by
  apply gen_ext p(F,n,i)
  intro x
  obtain ⟨v,rfl⟩ := e.surjective x
  exact h v

theorem pt_map {N : ModuleCat.{0} A(F)} {V' : ModuleCat.{0} B(F,0)}
    (e' : Coord(F,N,V')) (i : Fin (n+1)) (f : V ⟶ V') (g : M → N)
    (h : ∀ v, f (e v) = e' (g v)) (v : M) :
    pullMap (B := F.completedDiagonal) i f (pt e i v) = pt e' i (g v) := by
  exact (map_gen p(F,n,i) f (e v)).trans (congrArg (gen p(F,n,i)) (h v))

private theorem liftPt_scalar (i : Fin (n+1)) {W : ModuleCat.{0} B(F,n)} (f : M →+ W)
    (h : ∀ a v, f (a • v) = F.powerEndpoint ⦋n⦌ i a • f v) :
    ∀ b x, (f.comp e.symm.toLinearMap.toAddMonoidHom) (b • x) =
      p(F,n,i) b • (f.comp e.symm.toLinearMap.toAddMonoidHom) x := by
    intro b x
    obtain ⟨v,rfl⟩ := e.surjective x
    obtain ⟨a,rfl⟩ := F.vertexIso.symm.surjective b
    change f (e.symm (F.vertexIso.symm.toRingHom a • e v)) =
      p(F,n,i) (F.vertexIso.symm a) • f (e.symm (e v))
    rw [← map_smulₛₗ, e.symm_apply_apply, e.symm_apply_apply, h, powerEndpoint_vertex]

/-- Universal property of the pullback at i with the vertex in coordinates. -/
def liftPt (i : Fin (n+1)) {W : ModuleCat.{0} B(F,n)} (f : M →+ W)
    (h : ∀ a v, f (a • v) = F.powerEndpoint ⦋n⦌ i a • f v) : P(F,i,V) ⟶ W :=
  liftGen p(F,n,i) (f.comp e.symm.toLinearMap.toAddMonoidHom) (liftPt_scalar e i f h)

theorem liftPt_apply (i : Fin (n+1)) {W : ModuleCat.{0} B(F,n)} (f : M →+ W)
    (h : ∀ a v, f (a • v) = F.powerEndpoint ⦋n⦌ i a • f v) (v : M) :
    liftPt e i f h (pt e i v) = f v := by
  exact (liftGen_apply p(F,n,i) _ (liftPt_scalar e i f h) (e v)).trans
    (congrArg f (e.symm_apply_apply v))

private def asPullMap (n : ℕ) : B(F,n) ⊗[A(F)] M →ₗ[B(F,n)] P(F,(0 : Fin (n+1)),V) :=
  let p := RingHom.id B(F,n)
  let h : ∀ a v, pt e (0 : Fin (n+1)) (a • v) =
      p (algebraMap A(F) B(F,n) a) • pt e 0 v := fun a v => by
        rw [pt_smul, powerEndpoint_zero]; rfl
  { toFun := extend p (pt e (0 : Fin (n+1))) h
    map_add' := map_add _
    map_smul' := extend_smul p _ h }

private theorem asPullMap_tmul (n : ℕ) (b : B(F,n)) (v : M) :
    asPullMap e n (b ⊗ₜ[A(F)] v) = b • pt e (0 : Fin (n+1)) v := by
  unfold asPullMap
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [extend_tmul]; rfl

private def unitTensor (F : Frame) (n : ℕ) {M : ModuleCat.{0} A(F)} :
    M →+ B(F,n) ⊗[A(F)] M :=
  AddMonoidHom.mk' (fun v => (1 : B(F,n)) ⊗ₜ[A(F)] v) (tmul_add _)

private theorem unitTensor_smul (n : ℕ) (a : A(F)) (v : M) :
    unitTensor F n (a • v) = F.powerEndpoint ⦋n⦌ 0 a • unitTensor F n v := by
  rw [powerEndpoint_zero]
  change (1 : B(F,n)) ⊗ₜ[A(F)] (a • v) = F.powerAnchor ⦋n⦌ a • ((1 : B(F,n)) ⊗ₜ[A(F)] v)
  rw [← smul_tmul, Algebra.smul_def, RingHom.algebraMap_toAlgebra, smul_tmul', smul_eq_mul]

private def asTensor (n : ℕ) :
    P(F,(0 : Fin (n+1)),V) ⟶ ModuleCat.of B(F,n) (B(F,n) ⊗[A(F)] M) :=
  liftPt e 0 (unitTensor F n) (unitTensor_smul n)

private theorem asTensor_pt (n : ℕ) (v : M) :
    asTensor e n (pt e (0 : Fin (n+1)) v) = (1 : B(F,n)) ⊗ₜ[A(F)] v :=
  liftPt_apply e 0 (W := ModuleCat.of B(F,n) (B(F,n) ⊗[A(F)] M))
    (unitTensor F n) (unitTensor_smul n) v

/-- The pullback at zero agrees with the tensor used for Newton expansion. -/
def asPull (n : ℕ) : B(F,n) ⊗[A(F)] M ≃ₗ[B(F,n)] P(F,(0 : Fin (n+1)),V) :=
  LinearEquiv.ofLinearMap (asPullMap e n) (asTensor e n).hom (by
    have h : asTensor e n ≫ ofHom (asPullMap e n) = 𝟙 _ := by
      apply pt_ext e
      intro v
      change asPullMap e n (asTensor e n _) = _
      rw [asTensor_pt, asPullMap_tmul, one_smul]; rfl
    exact congrArg ModuleCat.Hom.hom h) (by
    apply LinearMap.ext
    intro z
    change asTensor e n (asPullMap e n z) = z
    induction z using TensorProduct.inductionOn with
    | tmul b v => rw [asPullMap_tmul, map_smul, asTensor_pt, smul_tmul', smul_eq_mul, mul_one]
    | add _ _ hx hy => rw [map_add, map_add, hx, hy])

theorem asPull_tmul (n : ℕ) (b : B(F,n)) (v : M) :
    asPull e n (b ⊗ₜ[A(F)] v) = b • pt e (0 : Fin (n+1)) v := asPullMap_tmul e n b v

/-- Read an edge isomorphism on generators in the module of Taylor series. -/
def readEdge (ε : IsoEdge(F,V)) : Edge F M where
  val := (asPull e 1).symm.toLinearMap.toAddMonoidHom.comp
    (ε.hom.hom.toAddMonoidHom.comp (pt e 1))
  scalar a v := by
    change (asPull e 1).symm (ε.hom (pt e 1 (a • v))) = _
    rw [pt_smul, map_smul, map_smul, pLast_apply]
    rfl

/-- The action of the edge on generators with the given vertex identification. -/
@[expose] def Realizes (ε : IsoEdge(F,V)) (L : Edge F M) : Prop :=
  ∀ v : M, ε.hom (pt e 1 v) = asPull e 1 (L.val v)

theorem realizes_read (ε : IsoEdge(F,V)) : Realizes e ε (readEdge e ε) :=
  fun _ => ((asPull e 1).apply_symm_apply _).symm

end Positions

section Exchange
variable {M : ModuleCat.{0} A(F)} {V : ModuleCat.{0} B(F,0)}
    (e : Coord(F,M,V)) (L : Edge F M)
private def flip : Fin 2 → Fin 2 := ![1,0]
private def loop : Fin 3 → Fin 2 := ![0,1,0]

private theorem flip_scalar (a : A(F)) :
    F.reindexBlocks flip (algebraMap A(F) B(F,1) a) = F.pLast 0 a := by
  rw [RingHom.algebraMap_toAlgebra, ← powerEndpoint_zero, reindexBlocks_endpoint, pLast_apply]
  rfl

private def reflect : T(F,M) →+ T(F,M) :=
  extend (F.reindexBlocks flip) L.val (fun a v => by rw [flip_scalar, L.scalar])

private theorem reflect_tmul (b : B(F,1)) (v : M) :
    reflect L (b ⊗ₜ[A(F)] v) = F.reindexBlocks flip b • L.val v := by
  rw [reflect, extend_tmul]

private theorem loop_via (x : T(F,M)) :
    (base loop (by decide)).rTensor M (L.via x) = reflect L x := by
  have he (v : M) : (base loop (by decide)).rTensor M (L.first v) = L.val v := by
    rw [Edge.first_apply]
    generalize L.val v = z
    induction z using TensorProduct.inductionOn with
    | tmul b v =>
      rw [base_tmul (face 2) (by decide), base_tmul loop (by decide),
        blocks_comp _ _ id (by decide), blocks_id]
    | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    rw [Edge.via_tmul, base_smul loop (by decide), he, blocks_comp _ _ flip (by decide),
      reflect_tmul]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add]

private theorem loop_direct (x : T(F,M)) :
    (base loop (by decide)).rTensor M ((base (face 1) (by decide)).rTensor M x) =
      (1 : B(F,1)) ⊗ₜ[A(F)] coeff₀ x 0 := by
  have he (b : B(F,1)) : F.reindexBlocks loop (F.reindexBlocks (face 1) b) =
      F.powerAnchor ⦋1⦌ (ev F b) := by
    rw [blocks_comp _ _ (fun _ => (0 : Fin 2)) (by decide),
      ← blocks_comp (fun _ : Fin 2 => (0 : Fin 1)) (fun _ => (0 : Fin 2)) _ (fun _ => rfl) b,
      taylorCoeff_zero, ← powerEndpoint_zero, reindexBlocks_endpoint, powerEndpoint_zero,
      ev_def, taylorCoeff_zero, vertex_anchor]
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    rw [base_tmul (face 1) (by decide), base_tmul loop (by decide), he, eval_tmul,
      ← smul_tmul, Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_one]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, coeff_add, tmul_add]

private theorem reflected (h : L.Normal) (t : L.Triangle) (v : M) :
    reflect L (L.val v) = (1 : B(F,1)) ⊗ₜ[A(F)] v := by
  rw [← loop_via, t v, loop_direct, h v]


private def exchange : T(F,M) →+ P(F,(1 : Fin 2),V) :=
  extend (F.reindexBlocks flip) (pt e 1) (fun a v => by
    rw [pt_smul, flip_scalar, pLast_apply]; rfl)

private theorem exchange_tmul (b : B(F,1)) (v : M) :
    exchange e (b ⊗ₜ[A(F)] v) = F.reindexBlocks flip b • pt e (1 : Fin 2) v := by
  rw [exchange, extend_tmul]

private theorem exchange_smul (b : B(F,1)) (x : T(F,M)) :
    exchange e (b • x) = F.reindexBlocks flip b • exchange e x := by
  rw [exchange, extend_smul]

private def forward : P(F,(1 : Fin 2),V) ⟶ P(F,(0 : Fin 2),V) :=
  liftPt e 1 ((asPull e 1).toLinearMap.toAddMonoidHom.comp L.val) (fun a v => by
    change asPull e 1 (L.val (a • v)) = _
    rw [L.scalar, map_smul, pLast_apply]
    rfl)

private theorem forward_pt (v : M) :
    forward e L (pt e 1 v) = asPull e 1 (L.val v) := by
  rw [forward, liftPt_apply]; rfl

private def backward : P(F,(0 : Fin 2),V) ⟶ P(F,(1 : Fin 2),V) :=
  liftPt e 0 ((exchange e).comp L.val) (fun a v => by
    rw [AddMonoidHom.comp_apply, L.scalar, exchange_smul, pLast_apply, reindexBlocks_endpoint]
    rfl)

private theorem backward_pt (v : M) :
    backward e L (pt e 0 v) = exchange e (L.val v) := by
  rw [backward, liftPt_apply]; rfl

private theorem forward_exchange (x : T(F,M)) :
    forward e L (exchange e x) = asPull e 1 (reflect L x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    rw [exchange_tmul, map_smul, forward_pt, reflect_tmul, map_smul]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

private theorem backward_asPull (x : T(F,M)) :
    backward e L (asPull e 1 x) = exchange e (reflect L x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b v =>
    rw [asPull_tmul, map_smul, backward_pt, reflect_tmul, exchange_smul,
      blocks_comp _ _ id (by decide), blocks_id]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- Paper: Complete Lemma I.3.4.2.3, p. 94. The inverse is obtained by exchanging
the two positions. Both inverse identities use the triangle at (x,y,x). -/
def edgeIso (h : L.Normal) (t : L.Triangle) : IsoEdge(F,V) where
  hom := forward e L
  inv := backward e L
  hom_inv_id := by
    apply pt_ext e
    intro v
    rw [ModuleCat.comp_apply, forward_pt, backward_asPull, reflected L h t, exchange_tmul,
      map_one, one_smul, ModuleCat.id_apply]
  inv_hom_id := by
    apply pt_ext e
    intro v
    rw [ModuleCat.comp_apply, backward_pt, forward_exchange, reflected L h t, asPull_tmul,
      one_smul, ModuleCat.id_apply]

theorem realizes_iso (h : L.Normal) (t : L.Triangle) : Realizes e (edgeIso e L h t) L :=
  forward_pt e L

end Exchange

end Masullo.ADII.Site.Frame.TaylorEquivalence
