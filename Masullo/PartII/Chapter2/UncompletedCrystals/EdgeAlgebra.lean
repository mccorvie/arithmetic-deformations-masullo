module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction

/-! # Scalar extension on generators

Complete, Part II, §II.2.2.1, p. 160. The notation `p^*N = T ⊗_{S,p} N` for a map of rings
`p : S → T`, the generators `1 ⊗ v`, and the pullback of a map `ε : p₁^*N → p₀^*N` along a ring map
`t`. The pullback is written on generators: `t^*ε (1 ⊗ v)` is the image of `ε (1 ⊗ v)` under
`b ⊗ w ↦ t(b) ⊗ w`. -/

public section
noncomputable section

namespace Masullo.PartII.Chapter2

open CategoryTheory MonoidalCategory ModuleCat
open scoped TensorProduct

universe u

variable {S S' T T' : Type u} [CommRing S] [CommRing S'] [CommRing T] [CommRing T']

/-- Paper: Complete §II.2.2.1, p. 160. The notation `p^*N = T ⊗_{S,p} N`. -/
@[expose] def Pull (p : S →+* T) (N : ModuleCat.{u} S) : ModuleCat.{u} T := (extendScalars p).obj N

/-- Paper: Complete §II.2.2.1, p. 160. The generator `1 ⊗ v` of `p^*N`, semilinear in `v`. -/
@[expose] def pullGen (p : S →+* T) (N : ModuleCat.{u} S) : N →ₛₗ[p] Pull p N where
  toFun v := (extendRestrictScalarsAdj p).unit.app N v
  map_add' := map_add ((extendRestrictScalarsAdj p).unit.app N).hom
  map_smul' := map_smul ((extendRestrictScalarsAdj p).unit.app N).hom

/-- Characterizing lemma for `pullGen`: the generator is the simple tensor `1 ⊗ v`. -/
theorem pullGen_apply (p : S →+* T) (N : ModuleCat.{u} S) (v : N) :
    letI := p.toAlgebra
    pullGen p N v = ((1 : T) ⊗ₜ[S] v : T ⊗[S] N) := by rfl

/-- A `p`-semilinear map out of `N` extends to a linear map out of `p^*N`. -/
@[expose] def pullLift (p : S →+* T) {N : ModuleCat.{u} S} {L : ModuleCat.{u} T}
    (g : N →ₛₗ[p] L) : Pull p N ⟶ L :=
  ((extendRestrictScalarsAdj p).homEquiv N L).symm
    (ofHom (Y := (restrictScalars p).obj L)
      { toFun := g, map_add' := g.map_add, map_smul' := g.map_smulₛₗ })

/-- Characterizing lemma for `pullLift`. -/
theorem pullLift_gen (p : S →+* T) {N : ModuleCat.{u} S} {L : ModuleCat.{u} T}
    (g : N →ₛₗ[p] L) (v : N) : pullLift p g (pullGen p N v) = g v := by
  have h := ((extendRestrictScalarsAdj p).homEquiv N L).apply_symm_apply
    (ofHom (Y := (restrictScalars p).obj L)
      { toFun := g, map_add' := g.map_add, map_smul' := g.map_smulₛₗ })
  exact congrArg (fun t => t.hom v) h

/-- An additive property of elements of `p^*N` may be checked on the elements `b • (1 ⊗ v)`. -/
theorem pull_induction (p : S →+* T) (N : ModuleCat.{u} S) {P : Pull p N → Prop}
    (h : ∀ (b : T) (v : N), P (b • pullGen p N v)) (hadd : ∀ x y, P x → P y → P (x + y))
    (x : Pull p N) : P x := by
  let := p.toAlgebra
  refine TensorProduct.inductionOn (motive := fun z : T ⊗[S] N => P z) x (fun b v => ?_) hadd
  have e : b • pullGen p N v = (b ⊗ₜ[S] v : T ⊗[S] N) :=
    (ExtendScalars.smul_tmul p b 1 v).trans (congrArg (fun c : T => (c ⊗ₜ[S] v : T ⊗[S] N))
      (mul_one b))
  exact e ▸ h b v

/-- Linear maps out of `p^*N` agree if they agree on the generators. -/
theorem pull_hom_ext {p : S →+* T} {N : ModuleCat.{u} S} {L : ModuleCat.{u} T}
    {g g' : Pull p N ⟶ L} (h : ∀ v, g (pullGen p N v) = g' (pullGen p N v)) : g = g' := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  refine pull_induction p N (P := fun x => g.hom x = g'.hom x) (fun b v => ?_)
    (fun x y hx hy => ?_) x
  · rw [map_smul, map_smul]
    exact congrArg (b • ·) (h v)
  · rw [map_add, map_add, hx, hy]

/-- Semilinear maps out of `p^*N` agree if they agree on the generators. -/
theorem pull_semilinear_ext {p : S →+* T} {N : ModuleCat.{u} S} {t : T →+* T'}
    {L : ModuleCat.{u} T'} {g g' : Pull p N →ₛₗ[t] L}
    (h : ∀ v, g (pullGen p N v) = g' (pullGen p N v)) : g = g' := by
  refine LinearMap.ext fun x => ?_
  refine pull_induction p N (P := fun x => g x = g' x) (fun b v => ?_)
    (fun x y hx hy => ?_) x
  · rw [map_smulₛₗ, map_smulₛₗ, h]
  · rw [map_add, map_add, hx, hy]

/-- The map `p^*N → p'^*N'`, `b ⊗ v ↦ t(b) ⊗ φ(v)`, attached to a commutative square of rings and a
semilinear map `φ`. -/
@[expose] def pullSquare {p : S →+* T} {p' : S' →+* T'} {r : S →+* S'} (t : T →+* T')
    (h : t.comp p = p'.comp r) {N : ModuleCat.{u} S} {N' : ModuleCat.{u} S'} (φ : N →ₛₗ[r] N') :
    Pull p N →ₛₗ[t] Pull p' N' :=
  let g : Pull p N ⟶ (restrictScalars t).obj (Pull p' N') :=
    pullLift p (L := (restrictScalars t).obj (Pull p' N'))
      { toFun := fun v => pullGen p' N' (φ v)
        map_add' := fun v w => by
          rw [map_add, map_add]
          rfl
        map_smul' := fun a v => by
          rw [map_smulₛₗ, map_smulₛₗ]
          exact congrArg (· • pullGen p' N' (φ v)) (RingHom.congr_fun h a).symm }
  { toFun := fun x => g x, map_add' := map_add g.hom, map_smul' := map_smul g.hom }

/-- Characterizing lemma for `pullSquare`. -/
theorem pullSquare_gen {p : S →+* T} {p' : S' →+* T'} {r : S →+* S'} (t : T →+* T')
    (h : t.comp p = p'.comp r) {N : ModuleCat.{u} S} {N' : ModuleCat.{u} S'} (φ : N →ₛₗ[r] N')
    (v : N) : pullSquare t h φ (pullGen p N v) = pullGen p' N' (φ v) := by
  exact pullLift_gen p (L := (restrictScalars t).obj (Pull p' N')) _ v

/-- The map `p^*N → q^*N`, `b ⊗ v ↦ t(b) ⊗ v`, for `q = t ∘ p`. -/
@[expose] def pullBase {p : S →+* T} {q : S →+* T'} (t : T →+* T') (h : t.comp p = q)
    (N : ModuleCat.{u} S) : Pull p N →ₛₗ[t] Pull q N :=
  pullSquare (r := RingHom.id S) t (h.trans (RingHom.comp_id q).symm) LinearMap.id

/-- Characterizing lemma for `pullBase`. -/
theorem pullBase_gen {p : S →+* T} {q : S →+* T'} (t : T →+* T') (h : t.comp p = q)
    (N : ModuleCat.{u} S) (v : N) : pullBase t h N (pullGen p N v) = pullGen q N v := by
  exact pullSquare_gen _ _ _ v

/-- The base change `p^*M → p^*N` of a linear map. -/
@[expose] def pullMap (p : S →+* T) {M N : ModuleCat.{u} S} (g : M ⟶ N) : Pull p M ⟶ Pull p N :=
  (extendScalars p).map g

/-- Characterizing lemma for `pullMap`. -/
theorem pullMap_gen (p : S →+* T) {M N : ModuleCat.{u} S} (g : M ⟶ N) (v : M) :
    pullMap p g (pullGen p M v) = pullGen p N (g v) := by
  exact congrArg (fun h => h.hom v) ((extendRestrictScalarsAdj p).unit.naturality g).symm

section Edge

variable {p₀ p₁ : S →+* T} {q₀ q₁ : S →+* T'}

/-- Paper: Complete Proposition II.2.2.1.1, p. 160. The pullback `t^*ε : q₁^*N → q₀^*N` of
`ε : p₁^*N → p₀^*N` along a map of rings `t` with `q_i = t ∘ p_i`. On generators `t^*ε (1 ⊗ v)` is
the image of `ε (1 ⊗ v)`. -/
@[expose] def edgePull (t : T →+* T') (h₀ : t.comp p₀ = q₀) (h₁ : t.comp p₁ = q₁)
    {N : ModuleCat.{u} S} (ε : Pull p₁ N ⟶ Pull p₀ N) : Pull q₁ N ⟶ Pull q₀ N :=
  pullLift q₁
    { toFun := fun v => pullBase t h₀ N (ε (pullGen p₁ N v))
      map_add' := fun v w => by rw [map_add, map_add, map_add]
      map_smul' := fun a v => by
        rw [map_smulₛₗ, map_smul, map_smulₛₗ]
        exact congrArg (· • _) (RingHom.congr_fun h₁ a) }

/-- Characterizing lemma for `edgePull`. -/
theorem edgePull_gen (t : T →+* T') (h₀ : t.comp p₀ = q₀) (h₁ : t.comp p₁ = q₁)
    {N : ModuleCat.{u} S} (ε : Pull p₁ N ⟶ Pull p₀ N) (v : N) :
    edgePull t h₀ h₁ ε (pullGen q₁ N v) = pullBase t h₀ N (ε (pullGen p₁ N v)) := by
  exact pullLift_gen _ _ v

/-- The pullback of `ε` is determined by `t^*ε ∘ t = t ∘ ε`. -/
theorem edgePull_base (t : T →+* T') (h₀ : t.comp p₀ = q₀) (h₁ : t.comp p₁ = q₁)
    {N : ModuleCat.{u} S} (ε : Pull p₁ N ⟶ Pull p₀ N) (x : Pull p₁ N) :
    edgePull t h₀ h₁ ε (pullBase t h₁ N x) = pullBase t h₀ N (ε x) := by
  refine pull_induction p₁ N (P := fun x => edgePull t h₀ h₁ ε (pullBase t h₁ N x) =
    pullBase t h₀ N (ε x)) (fun b v => ?_)
    (fun x y hx hy => ?_) x
  · rw [map_smulₛₗ, map_smul, pullBase_gen, edgePull_gen, map_smul, map_smulₛₗ]
  · rw [map_add, map_add, map_add, map_add, hx, hy]

end Edge

section Tensor

/-- The product `p^*M × p^*N → p^*(M ⊗ N)`, `(b ⊗ v, c ⊗ w) ↦ bc ⊗ (v ⊗ w)`. -/
@[expose] def pullMul (p : S →+* T) (M N : ModuleCat.{u} S) :
    Pull p M →ₗ[T] Pull p N →ₗ[T] Pull p (M ⊗ N) :=
  TensorProduct.curry (Functor.LaxMonoidal.μ (extendScalars p) M N).hom

/-- Characterizing lemma for `pullMul`. -/
theorem pullMul_gen (p : S →+* T) (M N : ModuleCat.{u} S) (v : M) (w : N) :
    pullMul p M N (pullGen p M v) (pullGen p N w) = pullGen p (M ⊗ N) (v ⊗ₜ[S] w) := by
  have h : Functor.LaxMonoidal.μ (extendScalars p) M N
      (Functor.OplaxMonoidal.δ (extendScalars p) M N (pullGen p (M ⊗ N) (v ⊗ₜ[S] w))) = _ :=
    congrArg (fun g => g.hom (pullGen p (M ⊗ N) (v ⊗ₜ[S] w)))
      (Functor.Monoidal.δ_μ (extendScalars p) M N)
  exact h

variable {p₀ p₁ : S →+* T} {q₀ q₁ : S →+* T'}

/-- Base change of rings is compatible with products. -/
theorem pullBase_mul {p : S →+* T} {q : S →+* T'} (t : T →+* T') (h : t.comp p = q)
    (M N : ModuleCat.{u} S) (x : Pull p M) (y : Pull p N) :
    pullBase t h (M ⊗ N) (pullMul p M N x y) =
      pullMul q M N (pullBase t h M x) (pullBase t h N y) := by
  refine pull_induction p M (P := fun x => pullBase t h (M ⊗ N) (pullMul p M N x y) =
    pullMul q M N (pullBase t h M x) (pullBase t h N y)) (fun b v => ?_) (fun x x' hx hx' => ?_) x
  · refine pull_induction p N (P := fun y => pullBase t h (M ⊗ N)
      (pullMul p M N (b • pullGen p M v) y) =
      pullMul q M N (pullBase t h M (b • pullGen p M v)) (pullBase t h N y))
      (fun c w => ?_) (fun y y' hy hy' => ?_) y
    · simp only [map_smulₛₗ, LinearMap.smul_apply, pullMul_gen, pullBase_gen, RingHom.id_apply]
    · simp only [map_add, hy, hy']
  · simp only [map_add, LinearMap.add_apply, hx, hx']

/-- Paper: Complete Theorem II.2.2.2.2, p. 162. "On tensor products the isomorphism is `T ⊗ T'`":
the map `p₁^*(M ⊗ N) → p₀^*(M ⊗ N)` given by `ε` and `ε'`. -/
@[expose] def edgeTensor {M N : ModuleCat.{u} S} (ε : Pull p₁ M ⟶ Pull p₀ M)
    (ε' : Pull p₁ N ⟶ Pull p₀ N) : Pull p₁ (M ⊗ N) ⟶ Pull p₀ (M ⊗ N) :=
  Functor.OplaxMonoidal.δ (extendScalars p₁) M N ≫ (ε ⊗ₘ ε') ≫
    Functor.LaxMonoidal.μ (extendScalars p₀) M N

/-- Characterizing lemma for `edgeTensor`. -/
theorem edgeTensor_gen {M N : ModuleCat.{u} S} (ε : Pull p₁ M ⟶ Pull p₀ M)
    (ε' : Pull p₁ N ⟶ Pull p₀ N) (v : M) (w : N) :
    edgeTensor ε ε' (pullGen p₁ (M ⊗ N) (v ⊗ₜ[S] w)) =
      pullMul p₀ M N (ε (pullGen p₁ M v)) (ε' (pullGen p₁ N w)) := by rfl

/-- `edgeTensor` on products. -/
theorem edgeTensor_mul {M N : ModuleCat.{u} S} (ε : Pull p₁ M ⟶ Pull p₀ M)
    (ε' : Pull p₁ N ⟶ Pull p₀ N) (x : Pull p₁ M) (y : Pull p₁ N) :
    edgeTensor ε ε' (pullMul p₁ M N x y) = pullMul p₀ M N (ε x) (ε' y) := by
  refine pull_induction p₁ M (P := fun x => edgeTensor ε ε' (pullMul p₁ M N x y) =
    pullMul p₀ M N (ε x) (ε' y)) (fun b v => ?_) (fun x x' hx hx' => ?_) x
  · refine pull_induction p₁ N (P := fun y => edgeTensor ε ε'
      (pullMul p₁ M N (b • pullGen p₁ M v) y) =
      pullMul p₀ M N (ε (b • pullGen p₁ M v)) (ε' y)) (fun c w => ?_) (fun y y' hy hy' => ?_) y
    · simp only [map_smul, LinearMap.smul_apply, pullMul_gen, edgeTensor_gen]
    · simp only [map_add, hy, hy']
  · simp only [map_add, LinearMap.add_apply, hx, hx']

/-- Linear maps out of `p^*(M ⊗ N)` agree if they agree on the generators `1 ⊗ (v ⊗ w)`. -/
theorem pull_tensor_ext {p : S →+* T} {M N : ModuleCat.{u} S} {L : ModuleCat.{u} T}
    {g g' : Pull p (M ⊗ N) ⟶ L} (h : ∀ (v : M) (w : N),
      g (pullGen p (M ⊗ N) (v ⊗ₜ[S] w)) = g' (pullGen p (M ⊗ N) (v ⊗ₜ[S] w))) : g = g' := by
  refine pull_hom_ext fun x => ?_
  refine TensorProduct.inductionOn (motive := fun x : M ⊗[S] N =>
    g (pullGen p (M ⊗ N) x) = g' (pullGen p (M ⊗ N) x)) x h (fun x y hx hy => ?_)
  rw [map_add, map_add, map_add, hx, hy]

/-- Paper: Complete Theorem II.2.2.2.2, p. 162. Pullback commutes with the tensor product of
transports. -/
theorem edgePull_tensor (t : T →+* T') (h₀ : t.comp p₀ = q₀) (h₁ : t.comp p₁ = q₁)
    {M N : ModuleCat.{u} S} (ε : Pull p₁ M ⟶ Pull p₀ M) (ε' : Pull p₁ N ⟶ Pull p₀ N) :
    edgePull t h₀ h₁ (edgeTensor ε ε') =
      edgeTensor (edgePull t h₀ h₁ ε) (edgePull t h₀ h₁ ε') := by
  refine pull_tensor_ext fun v w => ?_
  rw [edgePull_gen, edgeTensor_gen, edgeTensor_gen, pullBase_mul, edgePull_gen, edgePull_gen]

/-- The products `p^*M × p^*N → p^*(M ⊗ N)` are compatible with commutative squares of rings and a
semilinear map `χ` of the tensor products that is `φ ⊗ ψ` on simple tensors. -/
theorem pullSquare_mul {p : S →+* T} {p' : S' →+* T'} {r : S →+* S'} (t : T →+* T')
    (h : t.comp p = p'.comp r) {M N : ModuleCat.{u} S} {M' N' : ModuleCat.{u} S'}
    (φ : M →ₛₗ[r] M') (ψ : N →ₛₗ[r] N')
    (χ : (M ⊗ N : ModuleCat.{u} S) →ₛₗ[r] (M' ⊗ N' : ModuleCat.{u} S'))
    (hχ : ∀ (v : M) (w : N), χ (v ⊗ₜ[S] w) = φ v ⊗ₜ[S'] ψ w) (x : Pull p M) (y : Pull p N) :
    pullSquare t h χ (pullMul p M N x y) =
      pullMul p' M' N' (pullSquare t h φ x) (pullSquare t h ψ y) := by
  refine pull_induction p M (P := fun x => pullSquare t h χ (pullMul p M N x y) =
    pullMul p' M' N' (pullSquare t h φ x) (pullSquare t h ψ y)) (fun b v => ?_)
      (fun x x' hx hx' => ?_) x
  · refine pull_induction p N (P := fun y => pullSquare t h χ
      (pullMul p M N (b • pullGen p M v) y) =
      pullMul p' M' N' (pullSquare t h φ (b • pullGen p M v)) (pullSquare t h ψ y))
      (fun c w => ?_) (fun y y' hy hy' => ?_) y
    · simp only [map_smulₛₗ, LinearMap.smul_apply, pullMul_gen, pullSquare_gen, RingHom.id_apply,
        hχ]
    · simp only [map_add, hy, hy']
  · simp only [map_add, LinearMap.add_apply, hx, hx']

/-- The tensor product of identities of transports is the identity. -/
theorem edgeTensor_id (p : S →+* T) (M N : ModuleCat.{u} S) :
    edgeTensor (𝟙 (Pull p M)) (𝟙 (Pull p N)) = 𝟙 _ := by
  refine pull_tensor_ext fun v w => ?_
  rw [edgeTensor_gen]
  exact pullMul_gen p M N v w

/-- The tensor product of transports is compatible with composition. -/
theorem edgeTensor_comp {p₀ p₁ p₂ : S →+* T} {M N : ModuleCat.{u} S} (ε : Pull p₂ M ⟶ Pull p₁ M)
    (η : Pull p₁ M ⟶ Pull p₀ M) (ε' : Pull p₂ N ⟶ Pull p₁ N) (η' : Pull p₁ N ⟶ Pull p₀ N) :
    edgeTensor ε ε' ≫ edgeTensor η η' = edgeTensor (ε ≫ η) (ε' ≫ η') := by
  refine pull_tensor_ext fun v w => ?_
  rw [edgeTensor_gen]
  exact (congrArg (edgeTensor η η') (edgeTensor_gen ε ε' v w)).trans (edgeTensor_mul η η' _ _)

end Tensor

end Masullo.PartII.Chapter2
