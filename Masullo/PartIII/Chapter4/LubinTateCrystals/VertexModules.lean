module

public import Masullo.PartIII.Chapter4.LubinTateCrystals.VertexTensor
public import Masullo.PartIII.Chapter4.LubinTateCrystals.Charts
public import Mathlib.CategoryTheory.Monoidal.Functor

/-! Complete, Part III, Chapter 4, §III.4.3.1 (PDF pp. 325–326; TeX lines 29262–29330).

* `VertexModules`, `IsCartesian`, `IsProjectiveCartesian`: the systems `N_r` of (III.4.3.1.2).
* `VertexPullback`, `ConnTarget`: the modules `p_k^* N_r` and `I_r ⊗_{A_r^0, p_0} N_r`, with the maps
  used in (III.4.3.1.4) and (III.4.3.1.5). -/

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

/-! ### Systems of modules over the rings of the vertices -/

/-- Paper: Complete §III.4.3.1, (III.4.3.1.2), p. 325. The rings `A_r^0` in varying `(Y, U, r)`. -/
@[expose] def vertexRings : (ConnIndex X)ᵒᵖ ⥤ CommRingCat.{0} :=
  (degreeCharts ⦋0⦌).op ⋙ chartRings M X

/-- Paper: Complete §III.4.3.1, (III.4.3.1.2), p. 325. Systems of `A_r^0`-modules `N_r` with
transition maps that are the identity on identities and transitive for composition. -/
@[expose] def VertexModules : Type 1 :=
  PresheafOfModules.{0} (vertexRings M X ⋙ forget₂ _ RingCat)

instance instCategoryVertexModules : Category.{1} (VertexModules M X) :=
  inferInstanceAs (Category.{1} (PresheafOfModules.{0} (vertexRings M X ⋙ forget₂ _ RingCat)))

instance instMonoidalVertexModules : MonoidalCategory (VertexModules M X) :=
  inferInstanceAs (MonoidalCategory (PresheafOfModules.{0} (vertexRings M X ⋙ forget₂ _ RingCat)))

instance instSymmetricVertexModules : SymmetricCategory (VertexModules M X) :=
  inferInstanceAs (SymmetricCategory (PresheafOfModules.{0} (vertexRings M X ⋙ forget₂ _ RingCat)))

/-- Paper: Complete §III.4.3.1, (III.4.3.1.2), p. 325. The base change condition
`A'_{r'}^0 ⊗_{A_r^0} N_r ≃ N'_{r'}` for every map of indices. -/
@[expose] def IsCartesian : ObjectProperty (VertexModules M X) := fun N ↦
  ∀ {i j : (ConnIndex X)ᵒᵖ} (f : i ⟶ j), IsIso (chartPullback (vertexRings M X) N f)

/-- Paper: Complete §III.4.3.1, (III.4.3.1.2), p. 325. Systems of finite projective modules with
the base change isomorphisms. -/
@[expose] def IsProjectiveCartesian : ObjectProperty (VertexModules M X) := fun N ↦
  FiniteCartesian (vertexRings M X) N

variable {M X}

/-- The module `N_r` of a system at an index. -/
def Value (N : VertexModules M X) (i : ConnIndex X) : Type := N.obj (op i)

instance instAddCommGroupValue (N : VertexModules M X) (i : ConnIndex X) :
    AddCommGroup (Value N i) :=
  inferInstanceAs (AddCommGroup (N.obj (op i)))

instance instModuleValue (N : VertexModules M X) (i : ConnIndex X) :
    Module (ringAt M i 0) (Value N i) :=
  inferInstanceAs (Module ((vertexRings M X).obj (op i)) (N.obj (op i)))

/-- The identification of `Value N i` with the sections of the presheaf of modules. -/
def valueEquiv (N : VertexModules M X) (i : ConnIndex X) : Value N i ≃+ N.obj (op i) :=
  AddEquiv.refl _

theorem valueEquiv_smul (N : VertexModules M X) (i : ConnIndex X)
    (b : (vertexRings M X).obj (op i)) (m : Value N i) :
    valueEquiv N i ((show ringAt M i 0 from b) • m) = b • valueEquiv N i m := by rfl

/-- Paper: Complete §III.4.3.1, (III.4.3.1.2), p. 325. The semilinear transition map
`N_r → N'_{r'}`, written `m ↦ 1 ⊗ m` or `m ↦ m'` in the text. -/
def Value.change (N : VertexModules M X) {i' i : ConnIndex X} (f : i' ⟶ i) :
    Value N i →ₛₗ[(ringMap M f (𝟙 ⦋0⦌)).toRingHom] Value N i' where
  toFun := N.map f.op
  map_add' := map_add _
  map_smul' := PresheafOfModules.map_smul N f.op

theorem Value.change_def (N : VertexModules M X) {i' i : ConnIndex X} (f : i' ⟶ i)
    (m : Value N i) :
    valueEquiv N i' (Value.change N f m) = N.map f.op (valueEquiv N i m) := by rfl

/-- The element `m ⊗ m'` of the tensor product of two systems. -/
def tensorValue (N N' : VertexModules M X) (i : ConnIndex X) (m : Value N i) (m' : Value N' i) :
    Value (N ⊗ N') i :=
  (valueEquiv N i m ⊗ₜ[(vertexRings M X).obj (op i)] valueEquiv N' i m' :)

theorem tensorValue_def (N N' : VertexModules M X) (i : ConnIndex X) (m : Value N i)
    (m' : Value N' i) : valueEquiv (N ⊗ N') i (tensorValue N N' i m m') =
      (valueEquiv N i m ⊗ₜ[(vertexRings M X).obj (op i)] valueEquiv N' i m' :) := by rfl

/-- The component of a morphism of systems. -/
def Value.map {N N' : VertexModules M X} (φ : N ⟶ N') (i : ConnIndex X) :
    Value N i →ₗ[ringAt M i 0] Value N' i :=
  (PresheafOfModules.Hom.app φ (op i)).hom

theorem Value.map_def {N N' : VertexModules M X} (φ : N ⟶ N') (i : ConnIndex X) (m : Value N i) :
    valueEquiv N' i (Value.map φ i m) = PresheafOfModules.Hom.app φ (op i) (valueEquiv N i m) := by
  rfl

theorem Value.map_id_apply (N : VertexModules M X) (i : ConnIndex X) (m : Value N i) :
    Value.map (𝟙 N) i m = m := by rfl

theorem Value.map_comp_apply {N N' N'' : VertexModules M X} (φ : N ⟶ N') (ψ : N' ⟶ N'')
    (i : ConnIndex X) (m : Value N i) :
    Value.map (φ ≫ ψ) i m = Value.map ψ i (Value.map φ i m) := by rfl

theorem Value.change_comp (N : VertexModules M X) {i'' i' i : ConnIndex X} (f : i'' ⟶ i')
    (k : i' ⟶ i) (m : Value N i) :
    Value.change N f (Value.change N k m) = Value.change N (f ≫ k) m :=
  (PresheafOfModules.map_comp_apply N k.op f.op m).symm

theorem Value.map_change {N N' : VertexModules M X} (φ : N ⟶ N') {i' i : ConnIndex X}
    (f : i' ⟶ i) (m : Value N i) :
    Value.map φ i' (Value.change N f m) = Value.change N' f (Value.map φ i m) :=
  PresheafOfModules.naturality_apply φ f.op m

/-- Paper: Complete §III.4.3.1, p. 326. The pullback `p_k^* N_r` to `a + 1` vertices. -/
@[expose] def VertexPullback (N : VertexModules M X) (i : ConnIndex X) (a : ℕ) (k : Fin (a + 1)) :
    Type :=
  VertexTensor (vertexMap M i a k).toRingHom (ringAt M i a) (Value N i)

instance instAddCommGroupVertexPullback (N : VertexModules M X) (i : ConnIndex X) (a : ℕ)
    (k : Fin (a + 1)) : AddCommGroup (VertexPullback N i a k) :=
  inferInstanceAs (AddCommGroup (VertexTensor _ _ _))

instance instModuleVertexPullback (N : VertexModules M X) (i : ConnIndex X) (a : ℕ)
    (k : Fin (a + 1)) : Module (ringAt M i a) (VertexPullback N i a k) :=
  inferInstanceAs (Module (ringAt M i a) (VertexTensor _ _ _))

/-- The element `a ⊗ m` of `p_k^* N_r`. -/
@[expose] def VertexPullback.tmul {N : VertexModules M X} {i : ConnIndex X} {a : ℕ}
    (k : Fin (a + 1)) (x : ringAt M i a) (m : Value N i) : VertexPullback N i a k :=
  VertexTensor.tmul _ x m

/-- Paper: Complete Definition III.4.3.1.2, (III.4.3.1.4), p. 325. The target
`I_r ⊗_{A_r^0, p_0} N_r` of a Grothendieck connection. -/
@[expose] def ConnTarget (N : VertexModules M X) (i : ConnIndex X) : Type :=
  VertexTensor (vertexMap M i 1 0).toRingHom (diagonalIdeal M i) (Value N i)

instance instAddCommGroupConnTarget (N : VertexModules M X) (i : ConnIndex X) :
    AddCommGroup (ConnTarget N i) :=
  inferInstanceAs (AddCommGroup (VertexTensor _ _ _))

instance instModuleConnTarget (N : VertexModules M X) (i : ConnIndex X) :
    Module (ringAt M i 1) (ConnTarget N i) :=
  inferInstanceAs (Module (ringAt M i 1) (VertexTensor _ _ _))

/-- The element `a ⊗ m` of `I_r ⊗ N_r`. -/
@[expose] def ConnTarget.tmul {N : VertexModules M X} {i : ConnIndex X} (a : diagonalIdeal M i)
    (m : Value N i) : ConnTarget N i :=
  VertexTensor.tmul _ a m

private theorem ringMap_square {i' i : ConnIndex X} (f : i' ⟶ i) (b : ringAt M i 0) :
    ringMap M f (𝟙 ⦋1⦌) (vertexMap M i 1 0 b) = vertexMap M i' 1 0 (ringMap M f (𝟙 ⦋0⦌) b) := by
  refine (ringMap_comp M f (𝟙 i) _ _ b).trans (Eq.trans ?_ (ringMap_comp M (𝟙 i') f _ _ b).symm)
  rw [Category.comp_id, Category.id_comp, Category.comp_id, Category.id_comp]

private theorem ringMap_diagonal {i' i : ConnIndex X} (f : i' ⟶ i) (a : diagonalIdeal M i) :
    ringMap M f (𝟙 ⦋1⦌) a.val ∈ diagonalIdeal M i' := by
  have h : repeatVertex M i' (ringMap M f (𝟙 ⦋1⦌) a.val) =
      ringMap M f (𝟙 ⦋0⦌) (repeatVertex M i a.val) := by
    refine (ringMap_comp M (𝟙 i') f _ _ a.val).trans
      (Eq.trans ?_ (ringMap_comp M f (𝟙 i) _ _ a.val).symm)
    rw [Category.comp_id, Category.id_comp, Category.comp_id, Category.id_comp]
  rw [diagonalIdeal, RingHom.mem_ker]
  exact h.trans ((congrArg _ (RingHom.mem_ker.mp a.property)).trans (map_zero _))

/-- Paper: Complete Definition III.4.3.1.2, p. 325. Change of chart on the ideal `I_r`. -/
def diagonalIdealMap {i' i : ConnIndex X} (f : i' ⟶ i) :
    diagonalIdeal M i →ₛₗ[(ringMap M f (𝟙 ⦋1⦌)).toRingHom] diagonalIdeal M i' where
  toFun a := ⟨ringMap M f (𝟙 ⦋1⦌) a.val, ringMap_diagonal f a⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_mul _ _ _)

theorem diagonalIdealMap_val {i' i : ConnIndex X} (f : i' ⟶ i) (a : diagonalIdeal M i) :
    (diagonalIdealMap f a).val = ringMap M f (𝟙 ⦋1⦌) a.val := by rfl

/-- Paper: Complete Definition III.4.3.1.2, p. 325. Change of chart on the target,
`a ⊗ m ↦ a' ⊗ m'`. -/
def ConnTarget.change (N : VertexModules M X) {i' i : ConnIndex X} (f : i' ⟶ i) :
    ConnTarget N i →+ ConnTarget N i' :=
  VertexTensor.map _ (ringMap M f (𝟙 ⦋0⦌)).toRingHom (ringMap M f (𝟙 ⦋1⦌)).toRingHom
    (ringMap_square f) (diagonalIdealMap f) (Value.change N f)

theorem ConnTarget.change_tmul (N : VertexModules M X) {i' i : ConnIndex X} (f : i' ⟶ i)
    (a : diagonalIdeal M i) (m : Value N i) :
    ConnTarget.change N f (tmul a m) = tmul (diagonalIdealMap f a) (Value.change N f m) :=
  VertexTensor.map_tmul _ _ _ _ _ _ a m

/-- The map of targets induced by a morphism of systems. -/
def ConnTarget.map {N N' : VertexModules M X} (φ : N ⟶ N') (i : ConnIndex X) :
    ConnTarget N i →+ ConnTarget N' i :=
  VertexTensor.map _ (RingHom.id _) (RingHom.id _) (fun _ ↦ rfl) LinearMap.id (Value.map φ i)

theorem ConnTarget.map_tmul {N N' : VertexModules M X} (φ : N ⟶ N') (i : ConnIndex X)
    (a : diagonalIdeal M i) (m : Value N i) :
    ConnTarget.map φ i (tmul a m) = tmul a (Value.map φ i m) :=
  VertexTensor.map_tmul _ _ _ _ _ _ a m

/-- The inclusion `I_r ⊗ N_r → p_0^* N_r`. It is injective since `p_0` splits `s`. -/
def ConnTarget.toPullback (N : VertexModules M X) (i : ConnIndex X) :
    ConnTarget N i →+ VertexPullback N i 1 0 :=
  VertexTensor.map _ (RingHom.id _) (RingHom.id _) (fun _ ↦ rfl) (diagonalIdeal M i).subtype
    LinearMap.id

theorem ConnTarget.toPullback_tmul (N : VertexModules M X) (i : ConnIndex X)
    (a : diagonalIdeal M i) (m : Value N i) :
    ConnTarget.toPullback N i (tmul a m) = VertexPullback.tmul 0 a.val m :=
  VertexTensor.map_tmul _ _ _ _ _ _ a m

private def idealToTriple (i : ConnIndex X) :
    diagonalIdeal M i →ₛₗ[(edgeMap M i 2 0 1 (by decide)).toRingHom] ringAt M i 2 where
  toFun a := edgeMap M i 2 0 1 (by decide) a.val
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_mul _ _ _

/-- Paper: Complete Definition III.4.3.1.2, (III.4.3.1.5), p. 325. The map `p_{01}^*` from
`I_r ⊗ N_r` to `p_0^* N_r` on the triple product. -/
def ConnTarget.pullFirstEdge (N : VertexModules M X) (i : ConnIndex X) :
    ConnTarget N i →+ VertexPullback N i 2 0 :=
  VertexTensor.map _ (RingHom.id _) (edgeMap M i 2 0 1 (by decide)).toRingHom
    (fun b ↦ (edgeMap_vertexMap M i 2 0 1 (by decide) b).1) (idealToTriple i) LinearMap.id

theorem ConnTarget.pullFirstEdge_tmul (N : VertexModules M X) (i : ConnIndex X)
    (a : diagonalIdeal M i) (m : Value N i) :
    ConnTarget.pullFirstEdge N i (tmul a m) =
      VertexPullback.tmul 0 (edgeMap M i 2 0 1 (by decide) a.val) m :=
  VertexTensor.map_tmul _ _ _ _ _ _ a m

end Crystals

end Masullo.ADIII.LTCrystals
