module

public import Masullo.PartII.Chapter2.UncompletedCrystals.EdgeAlgebra
public import Masullo.PartII.Chapter2.Crystals.CartesianEquivalence
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-! # Stratified systems of modules over a diagram of cosimplicial rings

Complete, Part II, §II.2.2.1, pp. 160–161. The index category `K` is the category of the `(U, V, r)`
and `O` is the diagram of rings `(c, [a]) ↦ B^a_c`. A *transport* on a system of modules `N_c` over
the `B^0_c` is a compatible family of `B^1_c`-linear maps `ε : p₁^*N → p₀^*N` with `s^*ε = 1` and
`p₀₁^*ε ∘ p₁₂^*ε = p₀₂^*ε`. A *stratified system* is a transport on finite projective modules with
base change isomorphisms, for which `ε` is invertible. -/

public section
noncomputable section

namespace Masullo.PartII.Chapter2

open CategoryTheory MonoidalCategory Opposite ModuleCat Masullo.ADIV
open scoped TensorProduct

universe u v w

variable {K : Type v} [Category.{w} K] (O : ((K × SimplexCategory)ᵒᵖ)ᵒᵖ ⥤ CommRingCat.{u})

/-! ### The rings `B^a_c` and their maps -/

/-- Paper: Complete §II.2.2.1, p. 160. The ring `B^a_c`. -/
@[expose] def degRing (c : K) (a : ℕ) : CommRingCat.{u} := O.obj (op (op (c, SimplexCategory.mk a)))

variable {c c' c'' : K}

/-- Paper: Complete §II.2.2.1, p. 160. The map `B^a_c → B^b_{c'}` given by an arrow `c → c'` and an
order-preserving map `[a] → [b]`. -/
@[expose] def degMap (g : c ⟶ c') {a b : ℕ} (θ : SimplexCategory.mk a ⟶ SimplexCategory.mk b) :
    degRing O c a →+* degRing O c' b :=
  (O.map (Quiver.Hom.op (Quiver.Hom.op
    ((g, θ) : ((c, SimplexCategory.mk a) : K × SimplexCategory) ⟶ (c', SimplexCategory.mk b))))).hom

/-- The maps of the diagram compose. -/
theorem degMap_comp (g : c ⟶ c') (g' : c' ⟶ c'') {a b d : ℕ}
    (θ : SimplexCategory.mk a ⟶ SimplexCategory.mk b)
    (θ' : SimplexCategory.mk b ⟶ SimplexCategory.mk d) :
    (degMap O g' θ').comp (degMap O g θ) = degMap O (g ≫ g') (θ ≫ θ') :=
  (congrArg CommRingCat.Hom.hom (O.map_comp
    (Quiver.Hom.op (Quiver.Hom.op
      ((g, θ) : ((c, SimplexCategory.mk a) : K × SimplexCategory) ⟶ (c', SimplexCategory.mk b))))
    (Quiver.Hom.op (Quiver.Hom.op
      ((g', θ') : ((c', SimplexCategory.mk b) : K × SimplexCategory) ⟶
        (c'', SimplexCategory.mk d)))))).symm

/-- The maps of the diagram preserve identities. -/
theorem degMap_id (c : K) (a : ℕ) : degMap O (𝟙 c) (𝟙 (SimplexCategory.mk a)) = RingHom.id _ :=
  congrArg CommRingCat.Hom.hom (O.map_id (op (op (c, SimplexCategory.mk a))))

/-- Paper: Complete §II.2.2.1, p. 160. The map `p_i : B^0 → B^a` for the indicated position. -/
@[expose] def posMap (c : K) (a : ℕ) (i : Fin (a + 1)) : degRing O c 0 →+* degRing O c a :=
  degMap O (𝟙 c) (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk a) i)

/-- Maps of the diagram carry positions to positions. -/
theorem degMap_posMap (g : c ⟶ c') {a b : ℕ} (θ : SimplexCategory.mk a ⟶ SimplexCategory.mk b)
    (i : Fin (a + 1)) : (degMap O g θ).comp (posMap O c a i) =
      (posMap O c' b (θ.toOrderHom i)).comp (degMap O g (𝟙 (SimplexCategory.mk 0))) := by
  rw [posMap, posMap, degMap_comp, degMap_comp, Category.id_comp, Category.comp_id,
    Category.id_comp]
  rfl

/-- Simplicial operators carry positions to positions. -/
theorem simplex_posMap (c : K) {a b : ℕ}
    (θ : SimplexCategory.mk a ⟶ SimplexCategory.mk b) (i : Fin (a + 1)) :
    (degMap O (𝟙 c) θ).comp (posMap O c a i) = posMap O c b (θ.toOrderHom i) := by
  rw [degMap_posMap, degMap_id, RingHom.comp_id]

/-- Paper: Complete §II.2.2.1, p. 160. The degeneracy `s : B^1 → B^0` repeating a position. -/
@[expose] def degenMap (c : K) : degRing O c 1 →+* degRing O c 0 :=
  degMap O (𝟙 c) (SimplexCategory.σ (n := 0) 0)

/-- Paper: Complete §II.2.2.1, p. 160. `s ∘ p_i = 1`. -/
theorem degenMap_posMap (c : K) (i : Fin 2) :
    (degenMap O c).comp (posMap O c 1 i) = RingHom.id _ := by
  rw [degenMap, posMap, degMap_comp, ← degMap_id O c 0]
  exact congrArg₂ (fun x y => degMap O x y) (Category.id_comp _)
    (SimplexCategory.Hom.ext_zero_left _ _ (Subsingleton.elim (α := Fin 1) _ _))

/-- Paper: Complete §II.2.2.1, p. 160. The three maps `p₀₁ = edgeMap 2`, `p₀₂ = edgeMap 1`,
`p₁₂ = edgeMap 0` from `B^1` to `B^2`; `edgeMap i` omits the position `i`. -/
@[expose] def edgeMap (c : K) (i : Fin 3) : degRing O c 1 →+* degRing O c 2 :=
  degMap O (𝟙 c) (SimplexCategory.δ (n := 1) i)

/-- The edge omitting `i` has the vertices `i.succAbove 0` and `i.succAbove 1`. -/
theorem edgeMap_posMap (c : K) (i : Fin 3) (j : Fin 2) {l : Fin 3} (h : i.succAbove j = l) :
    (edgeMap O c i).comp (posMap O c 1 j) = posMap O c 2 l := by
  subst h
  exact simplex_posMap O c _ j

/-! ### Systems over the rings in degree zero -/

variable (K) in
/-- The inclusion of the indices `c` as the pairs `(c, [0])`. -/
@[expose] def zeroIndex : Kᵒᵖ ⥤ (K × SimplexCategory)ᵒᵖ := (Prod.sectL K (SimplexCategory.mk 0)).op

/-- Paper: Complete Proposition II.2.2.1.1, p. 160. Systems of modules `N_c` over the `B^0_c`, with
transitive semilinear maps `N_c → N_{c'}`. -/
@[expose] def DegreeZeroSystem : Type _ :=
  PresheafOfModulesOfCommRing.{u} ((zeroIndex K).op ⋙ O)

/-- Maps of systems are compatible families of linear maps. -/
instance instCategoryDegreeZeroSystem : Category (DegreeZeroSystem O) :=
  inferInstanceAs (Category (PresheafOfModulesOfCommRing.{u} ((zeroIndex K).op ⋙ O)))

/-- Paper: Complete Proposition II.2.2.1.1, p. 160. The tensor product of systems, formed over each
`B^0_c`. -/
instance instMonoidalDegreeZeroSystem : MonoidalCategory (DegreeZeroSystem O) :=
  inferInstanceAs (MonoidalCategory (PresheafOfModulesOfCommRing.{u} ((zeroIndex K).op ⋙ O)))

namespace DegreeZeroSystem

variable {O}

/-- The module `N_c`. -/
@[expose] def value (M : DegreeZeroSystem O) (c : K) : ModuleCat.{u} (degRing O c 0) :=
  PresheafOfModules.obj M (op (op c))

/-- The semilinear map `N_c → N_{c'}`. -/
@[expose] def trans (M : DegreeZeroSystem O) (g : c ⟶ c') :
    M.value c →ₛₗ[degMap O g (𝟙 (SimplexCategory.mk 0))] M.value c' where
  toFun := PresheafOfModules.map M g.op.op
  map_add' := map_add (PresheafOfModules.map M g.op.op).hom
  map_smul' := PresheafOfModules.map_smul M g.op.op

/-- The component at `c` of a map of systems. -/
@[expose] def component {M N : DegreeZeroSystem O} (φ : M ⟶ N) (c : K) : M.value c ⟶ N.value c :=
  PresheafOfModules.Hom.app φ (op (op c))

/-- Maps of systems commute with the transition maps. -/
theorem component_trans {M N : DegreeZeroSystem O} (φ : M ⟶ N) (g : c ⟶ c') (v : M.value c) :
    component φ c' (M.trans g v) = N.trans g (component φ c v) :=
  PresheafOfModules.naturality_apply φ g.op.op v

/-- Maps of systems agree if their components do. -/
theorem hom_ext {M N : DegreeZeroSystem O} {φ ψ : M ⟶ N}
    (h : ∀ c, component φ c = component ψ c) : φ = ψ :=
  PresheafOfModules.hom_ext fun i => h i.unop.unop

/-- The transition maps of a tensor product. -/
theorem trans_tmul (M N : DegreeZeroSystem O) (g : c ⟶ c') (v : M.value c) (w : N.value c) :
    (M ⊗ N).trans g (v ⊗ₜ[degRing O c 0] w : (M.value c ⊗ N.value c : ModuleCat _)) =
      (M.trans g v ⊗ₜ[degRing O c' 0] N.trans g w :
        (M.value c' ⊗ N.value c' : ModuleCat _)) := by rfl

end DegreeZeroSystem

/-! ### Transports -/

open DegreeZeroSystem

/-- Paper: Complete Proposition II.2.2.1.1, p. 160, (II.2.2.1.1). A system of modules with a
compatible family of `B^1_c`-linear maps `ε : p₁^*N → p₀^*N` satisfying `s^*ε = 1` and
`p₀₁^*ε ∘ p₁₂^*ε = p₀₂^*ε`. Invertibility of `ε` is imposed separately in `IsStratified`. -/
structure Transport where
  /-- The system `N_c`. -/
  system : DegreeZeroSystem O
  /-- The map `ε : p₁^*N_c → p₀^*N_c`. -/
  map (c : K) : Pull (posMap O c 1 1) (system.value c) ⟶ Pull (posMap O c 1 0) (system.value c)
  /-- `ε` is compatible with the base changes in `c`. -/
  natural {c c' : K} (g : c ⟶ c') (v : system.value c) :
    pullSquare (degMap O g (𝟙 (SimplexCategory.mk 1)))
      (degMap_posMap O g (𝟙 (SimplexCategory.mk 1)) 0) (system.trans g)
      (map c (pullGen _ _ v)) = map c' (pullGen _ _ (system.trans g v))
  /-- `s^*ε = 1`. -/
  unit (c : K) : edgePull (degenMap O c) (degenMap_posMap O c 0) (degenMap_posMap O c 1) (map c) =
    𝟙 _
  /-- `p₀₁^*ε ∘ p₁₂^*ε = p₀₂^*ε`. -/
  cocycle (c : K) :
    edgePull (edgeMap O c 0) (edgeMap_posMap O c 0 0 (l := 1) rfl)
        (edgeMap_posMap O c 0 1 (l := 2) rfl) (map c) ≫
      edgePull (edgeMap O c 2) (edgeMap_posMap O c 2 0 (l := 0) rfl)
        (edgeMap_posMap O c 2 1 (l := 1) rfl) (map c) =
    edgePull (edgeMap O c 1) (edgeMap_posMap O c 1 0 (l := 0) rfl)
      (edgeMap_posMap O c 1 1 (l := 2) rfl) (map c)

namespace Transport

variable {O}

/-- Paper: Complete Proposition II.2.2.1.1, p. 160. Maps of stratified systems: the maps of systems
commuting with `ε`. -/
@[ext] structure Hom (X Y : Transport O) where
  hom : X.system ⟶ Y.system
  comm (c : K) : pullMap _ (component hom c) ≫ Y.map c = X.map c ≫ pullMap _ (component hom c)

/-- The commutation of a map of systems with `ε`, on generators. -/
theorem comm_iff {X Y : Transport O} (φ : X.system ⟶ Y.system) (c : K) :
    pullMap _ (component φ c) ≫ Y.map c = X.map c ≫ pullMap _ (component φ c) ↔
      ∀ v, Y.map c (pullGen _ _ (component φ c v)) =
        pullMap _ (component φ c) (X.map c (pullGen _ _ v)) := by
  constructor
  · intro h v
    rw [← pullMap_gen]
    exact congrArg (fun t => t.hom (pullGen _ _ v)) h
  · intro h
    refine pull_hom_ext fun v => ?_
    exact (congrArg (Y.map c) (pullMap_gen _ _ v)).trans (h v)

/-- The category of systems with transport. -/
instance instCategoryTransport : Category (Transport O) where
  Hom := Hom
  id X := ⟨𝟙 _, fun c => (comm_iff _ c).2 fun v =>
    (congrArg (fun t => t.hom (X.map c (pullGen _ _ v)))
      ((extendScalars (posMap O c 1 0)).map_id (X.system.value c))).symm⟩
  comp {X Y Z} f g := ⟨f.hom ≫ g.hom, fun c => by
    have h (i : Fin 2) : pullMap (posMap O c 1 i) (component (f.hom ≫ g.hom) c) =
        pullMap _ (component f.hom c) ≫ pullMap _ (component g.hom c) :=
      (extendScalars (posMap O c 1 i)).map_comp (component f.hom c) (component g.hom c)
    rw [h, h, Category.assoc, g.comm, ← Category.assoc, f.comm, Category.assoc]⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

/-- Maps of transports agree if the maps of systems agree. -/
theorem hom_ext {X Y : Transport O} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := Hom.ext h

variable (O) in
/-- The system underlying a system with transport. -/
@[expose] def forget : Transport O ⥤ DegreeZeroSystem O where
  obj X := X.system
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A map of transports is determined by the map of systems. -/
instance instFaithfulForget : (forget O).Faithful where
  map_injective h := hom_ext h

/-- An isomorphism of systems commuting with `ε` is an isomorphism of transports. -/
@[expose] def isoMk {X Y : Transport O} (e : X.system ≅ Y.system)
    (h : ∀ c v, Y.map c (pullGen _ _ (component e.hom c v)) =
      pullMap _ (component e.hom c) (X.map c (pullGen _ _ v))) : X ≅ Y where
  hom := ⟨e.hom, fun c => (comm_iff _ c).2 (h c)⟩
  inv := ⟨e.inv, fun c => by
    have e₁ (i : Fin 2) : pullMap (posMap O c 1 i) (component e.hom c) ≫
        pullMap _ (component e.inv c) = 𝟙 _ := by
      refine ((extendScalars (posMap O c 1 i)).map_comp (component e.hom c)
        (component e.inv c)).symm.trans ?_
      rw [show component e.hom c ≫ component e.inv c = 𝟙 _ from
        congrArg (component · c) e.hom_inv_id]
      exact (extendScalars (posMap O c 1 i)).map_id _
    have e₂ (i : Fin 2) : pullMap (posMap O c 1 i) (component e.inv c) ≫
        pullMap _ (component e.hom c) = 𝟙 _ := by
      refine ((extendScalars (posMap O c 1 i)).map_comp (component e.inv c)
        (component e.hom c)).symm.trans ?_
      rw [show component e.inv c ≫ component e.hom c = 𝟙 _ from
        congrArg (component · c) e.inv_hom_id]
      exact (extendScalars (posMap O c 1 i)).map_id _
    have h' := (comm_iff e.hom c).2 (h c)
    calc pullMap _ (component e.inv c) ≫ X.map c
        = pullMap _ (component e.inv c) ≫ (X.map c ≫ pullMap _ (component e.hom c)) ≫
            pullMap _ (component e.inv c) := by rw [Category.assoc, e₁, Category.comp_id]
      _ = Y.map c ≫ pullMap _ (component e.inv c) := by
          rw [← h', Category.assoc, ← Category.assoc, e₂, Category.id_comp]⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

/-! ### Tensor products -/

/-- Maps out of a tensor product of two values agree if they agree on simple tensors. -/
theorem value_tensor_ext {X Y : DegreeZeroSystem O} {c : K} {T : Type u} [CommRing T]
    {t : degRing O c 0 →+* T} {L : ModuleCat.{u} T} {g g' : (X ⊗ Y).value c →ₛₗ[t] L}
    (h : ∀ (v : X.value c) (w : Y.value c),
      g (v ⊗ₜ[degRing O c 0] w : (X.value c ⊗ Y.value c : ModuleCat _)) =
        g' (v ⊗ₜ[degRing O c 0] w : (X.value c ⊗ Y.value c : ModuleCat _))) (x) : g x = g' x :=
  TensorProduct.inductionOn (motive := fun x : X.value c ⊗[degRing O c 0] Y.value c => g x = g' x)
    x h fun _ _ hx hy => (map_add g _ _).trans
      ((congrArg₂ (· + ·) hx hy).trans (map_add g' _ _).symm)

/-- Paper: Complete Theorem II.2.2.2.2, p. 162. The tensor product of two systems with transport,
with `ε ⊗ ε'`. -/
@[expose] def tensor (X Y : Transport O) : Transport O where
  system := X.system ⊗ Y.system
  map c := edgeTensor (X.map c) (Y.map c)
  natural {c c'} g x := by
    let L : (X.system.value c ⊗[degRing O c 0] Y.system.value c) →+
        Pull (posMap O c' 1 0) ((X.system ⊗ Y.system).value c') :=
      (pullSquare (degMap O g (𝟙 (SimplexCategory.mk 1)))
        (degMap_posMap O g (𝟙 (SimplexCategory.mk 1)) 0)
        ((X.system ⊗ Y.system).trans g)).toAddMonoidHom.comp
          ((edgeTensor (X.map c) (Y.map c)).hom.toAddMonoidHom.comp
            (pullGen (posMap O c 1 1) ((X.system ⊗ Y.system).value c)).toAddMonoidHom)
    let R : (X.system.value c ⊗[degRing O c 0] Y.system.value c) →+
        Pull (posMap O c' 1 0) ((X.system ⊗ Y.system).value c') :=
      (edgeTensor (X.map c') (Y.map c')).hom.toAddMonoidHom.comp
        ((pullGen (posMap O c' 1 1) ((X.system ⊗ Y.system).value c')).toAddMonoidHom.comp
          ((X.system ⊗ Y.system).trans g).toAddMonoidHom)
    have key : L = R := by
      refine AddMonoidHom.ext fun x => TensorProduct.inductionOn x (fun v w => ?_)
        fun x y hx hy => by rw [map_add, map_add, hx, hy]
      have e := pullSquare_mul (degMap O g (𝟙 (SimplexCategory.mk 1)))
        (degMap_posMap O g (𝟙 (SimplexCategory.mk 1)) 0) (X.system.trans g) (Y.system.trans g)
        ((X.system ⊗ Y.system).trans g) (trans_tmul X.system Y.system g)
        (X.map c (pullGen _ _ v)) (Y.map c (pullGen _ _ w))
      rw [X.natural, Y.natural] at e
      exact e
    exact DFunLike.congr_fun key x
  unit c := by
    refine (edgePull_tensor _ _ _ (X.map c) (Y.map c)).trans ?_
    rw [X.unit, Y.unit]
    exact edgeTensor_id _ _ _
  cocycle c := by
    refine (congrArg₂ (· ≫ ·) (edgePull_tensor _ _ _ (X.map c) (Y.map c))
      (edgePull_tensor _ _ _ (X.map c) (Y.map c))).trans ?_
    refine (edgeTensor_comp _ _ _ _).trans ?_
    rw [X.cocycle, Y.cocycle]
    exact (edgePull_tensor _ _ _ (X.map c) (Y.map c)).symm

end Transport

end Masullo.PartII.Chapter2
