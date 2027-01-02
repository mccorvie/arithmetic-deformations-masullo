module

public import Masullo.PartII.Chapter2.Globalisation.CrystallineDiagram
public import Masullo.PartII.Chapter2.Globalisation.Functoriality_Bounded
public import Masullo.PartII.Chapter2.Globalisation.Functoriality_Products

/-! # Chains of objects and the resolution of a diagram of algebras

Complete, Theorem II.2.3.2.1, pp. 166–167. For a diagram `F` of `B`-algebras on a category `D` the
cosimplicial algebra `chains F`, `[n] ↦ ∏_{σ₀ → ⋯ → σₙ} F(σₙ)`, computes the derived limit of `F`;
for the diagram of functions on thickenings it is `Thickening.chainAlgebras`. Its local version
`localChains F W`, with an arrow `W → σ₀` added to every chain, resolves `F(W)`. We record the
products of cochains on both and their compatibility.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2.AffineCup

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open FactorialNerve FactorialNerve.Chains
open scoped Simplicial

universe u

variable {B : Type u} [CommRing B] {D : Type (u + 1)} [Category.{u} D]

section Chains

variable (F : D ⥤ CommAlgCat.{u} B)

/-- The cosimplicial `B`-algebra `[n] ↦ ∏_{σ₀ → ⋯ → σₙ} F(σₙ)` of a diagram of algebras. -/
@[expose] def chains : CosimplicialObject (CommAlgCat.{u + 1} B) where
  obj a := CommAlgCat.of B (∀ σ : ComposableArrows D a.len, F.obj (σ.obj (Fin.last a.len)))
  map θ := CommAlgCat.ofHom (AlgHom.pi fun σ =>
    (F.map (finish θ σ)).hom.comp (Pi.evalAlgHom B _ (cut θ σ)))
  map_id a := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun σ => ?_)
    have h : finish (𝟙 a) σ = 𝟙 (σ.obj (Fin.last a.len)) := σ.map_id _
    change (F.map (finish (𝟙 a) σ)).hom (x σ) = x σ
    exact (congrArg (fun t => (F.map t).hom (x σ)) h).trans
      (congrArg (fun t => CommAlgCat.Hom.hom t (x σ)) (F.map_id _))
  map_comp {a b c} θ η := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun σ => ?_)
    have h : finish (θ ≫ η) σ = finish θ (cut η σ) ≫ finish η σ :=
      (σ.map_comp (homOfLE _) (homOfLE _))
    have h' := (F.congr_map h).trans (F.map_comp _ _)
    exact congrArg (fun t => CommAlgCat.Hom.hom t (x (cut θ (cut η σ)))) h'

/-- The chains of thickenings of `CrystallineDiagram`. -/
theorem chains_sections (R : CommAlgCat.{u} B) :
    chains (Thickening.sections R) = Thickening.chainAlgebras R := by rfl

/-- The value of a cosimplicial operator on a chain. -/
theorem chains_map_apply {a b : SimplexCategory} (θ : a ⟶ b) (x : (chains F).obj a)
    (σ : ComposableArrows D b.len) :
    ((chains F).map θ).hom x σ = (F.map (finish θ σ)).hom (x (cut θ σ)) := by rfl

end Chains

section Local

variable (F : D ⥤ CommAlgCat.{u} B)

/-- The cosimplicial algebra `[n] ↦ ∏_{W → σ₀ → ⋯ → σₙ} F(σₙ)`. The arrow `W → σ₀` is a tuple of
length one in the notation of `FactorialNerve.Chains`. -/
@[expose] def localChains (W : D) : CosimplicialObject (CommAlgCat.{u + 1} B) where
  obj a := CommAlgCat.of B (∀ σ : ComposableArrows D a.len,
    (Fin 1 → (coyoneda.obj (Opposite.op W)).obj (σ.obj 0)) → F.obj (σ.obj (Fin.last a.len)))
  map θ := CommAlgCat.ofHom
    { toFun := fun x σ t => (F.map (finish θ σ)).hom
        (x (cut θ σ) (fun i => (coyoneda.obj (Opposite.op W)).map (start θ σ) (t i)))
      map_one' := funext fun _ => funext fun _ => map_one _
      map_mul' := fun _ _ => funext fun _ => funext fun _ => map_mul _ _ _
      map_zero' := funext fun _ => funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => funext fun _ => map_add _ _ _
      commutes' := fun _ => funext fun _ => funext fun _ => AlgHom.commutes _ _ }
  map_id a := CommAlgCat.hom_ext (AlgHom.ext fun x =>
    ConcreteCategory.congr_hom ((strings F (coyoneda.obj (Opposite.op W)) 1).map_id a) x)
  map_comp θ η := CommAlgCat.hom_ext (AlgHom.ext fun x =>
    ConcreteCategory.congr_hom ((strings F (coyoneda.obj (Opposite.op W)) 1).map_comp θ η) x)

/-- The cochains of `localChains` are those of `FactorialNerve.Chains.column`. -/
theorem localChains_cochains (W : D) :
    algebraCochains.obj (localChains F W) = column F (coyoneda.obj (Opposite.op W)) 1 := by rfl

/-- The value of a cosimplicial operator on a chain under `W`. -/
theorem localChains_map_apply (W : D) {a b : SimplexCategory} (θ : a ⟶ b)
    (x : (localChains F W).obj a) (σ : ComposableArrows D b.len) (t : Fin 1 → (W ⟶ σ.obj 0)) :
    ((localChains F W).map θ).hom x σ t =
      (F.map (finish θ σ)).hom (x (cut θ σ) (fun i => t i ≫ start θ σ)) := by rfl

/-- Precomposition of the arrows `W' → σ₀` with `W → W'`. -/
@[expose] def localMap {W W' : D} (f : W ⟶ W') : localChains F W ⟶ localChains F W' where
  app a := CommAlgCat.ofHom
    { toFun := fun x σ t => x σ (fun i => f ≫ t i)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  naturality _ _ θ := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun σ => funext fun t => ?_)
    exact congrArg (fun s => (F.map (finish θ σ)).hom (x (cut θ σ) s))
      (funext fun i => Category.assoc f (t i) (start θ σ))

/-- The resolution as a diagram of cosimplicial algebras. -/
@[expose] def localDiagram : D ⥤ CosimplicialObject (CommAlgCat.{u + 1} B) where
  obj W := localChains F W
  map f := localMap F f
  map_id W := by
    refine NatTrans.ext (funext fun a => CommAlgCat.hom_ext (AlgHom.ext fun x =>
      funext fun σ => funext fun t => ?_))
    exact congrArg (x σ) (funext fun i => Category.id_comp _)
  map_comp f g := by
    refine NatTrans.ext (funext fun a => CommAlgCat.hom_ext (AlgHom.ext fun x =>
      funext fun σ => funext fun t => ?_))
    exact congrArg (x σ) (funext fun i => Category.assoc _ _ _)

/-- A cochain on all chains gives one on the chains under `W`. -/
@[expose] def spread (W : D) : chains F ⟶ localChains F W where
  app _ := CommAlgCat.ofHom
    { toFun := fun x σ _ => x σ
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  naturality _ _ _ := rfl

theorem spread_localMap {W W' : D} (f : W ⟶ W') : spread F W ≫ localMap F f = spread F W' := by
  rfl

/-- The map `F(W) → F(σₙ)` along a chain under `W`, in every degree. -/
@[expose] def scalar (W : D) (a : SimplexCategory) : F.obj W →ₐ[B] (localChains F W).obj a where
  toFun r σ t := (F.map (t 0 ≫ σ.map (homOfLE (Fin.zero_le _)))).hom r
  map_one' := funext fun _ => funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => funext fun _ => map_mul _ _ _
  map_zero' := funext fun _ => funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => funext fun _ => map_add _ _ _
  commutes' _ := funext fun _ => funext fun _ => AlgHom.commutes _ _

theorem scalar_apply (W : D) (a : SimplexCategory) (r : F.obj W) (σ : ComposableArrows D a.len)
    (t : Fin 1 → (W ⟶ σ.obj 0)) :
    scalar F W a r σ t = (F.map (t 0 ≫ σ.map (homOfLE (Fin.zero_le _)))).hom r := by rfl

/-- The scalars of `F(W)` are preserved by all cosimplicial operators. -/
theorem map_scalar (W : D) {a b : SimplexCategory} (θ : a ⟶ b) (r : F.obj W) :
    ((localChains F W).map θ).hom (scalar F W a r) = scalar F W b r := by
  refine funext fun σ => funext fun t => ?_
  have h : (t 0 ≫ start θ σ) ≫ (cut θ σ).map (homOfLE (Fin.zero_le (Fin.last a.len))) ≫
      finish θ σ = t 0 ≫ σ.map (homOfLE (Fin.zero_le (Fin.last b.len))) := by
    rw [Category.assoc]
    refine congrArg (t 0 ≫ ·) ?_
    exact (congrArg (start θ σ ≫ ·) (σ.map_comp (homOfLE _) (homOfLE _)).symm).trans
      (σ.map_comp (homOfLE _) (homOfLE _)).symm
  change (F.map (finish θ σ)).hom ((F.map ((t 0 ≫ start θ σ) ≫ (cut θ σ).map _)).hom r) =
    (F.map _).hom r
  rw [← h, ← Category.assoc, F.map_comp _ (finish θ σ)]
  rfl

theorem localMap_scalar {W W' : D} (f : W ⟶ W') (a : SimplexCategory) (r : F.obj W) :
    ((localMap F f).app a).hom (scalar F W a r) = scalar F W' a ((F.map f).hom r) := by
  refine funext fun σ => funext fun t => ?_
  change (F.map ((f ≫ t 0) ≫ _)).hom r = (F.map (t 0 ≫ _)).hom ((F.map f).hom r)
  rw [Category.assoc, F.map_comp]
  rfl

/-- The product of cochains is linear over `F(W)` in the second variable. -/
theorem frontBack_scalar (W : D) {i j n : ℕ} (h : i + j = n) (x : (localChains F W).obj ⦋i⦌)
    (r : F.obj W) (y : (localChains F W).obj ⦋j⦌) :
    frontBack (localChains F W) h x (scalar F W ⦋j⦌ r * y) =
      scalar F W ⦋n⦌ r * frontBack (localChains F W) h x y := by
  rw [frontBack_apply, frontBack_apply, map_mul, map_scalar]
  exact mul_left_comm _ _ _

/-- The product of a cochain with the unit. -/
theorem frontBack_unit (W : D) {i : ℕ} (x : (localChains F W).obj ⦋i⦌) :
    frontBack (localChains F W) (Nat.add_zero i) x 1 = x := by
  have h : SimplexCategory.subinterval 0 i (by omega : 0 + i ≤ i) = 𝟙 ⦋i⦌ := by
    ext v : 3
    exact Fin.ext (Nat.add_zero _)
  rw [frontBack_apply, map_one, mul_one, h, (localChains F W).map_id]
  rfl

end Local

section Naturality

variable {S : Type u} [CommRing S] {X Y : CosimplicialObject (CommAlgCat.{u + 1} S)}

/-- A map of cosimplicial algebras preserves the product of cochains. -/
theorem map_frontBack (f : X ⟶ Y) {i j n : ℕ} (h : i + j = n) (x : X.obj ⦋i⦌) (y : X.obj ⦋j⦌) :
    (f.app ⦋n⦌).hom (frontBack X h x y) =
      frontBack Y h ((f.app ⦋i⦌).hom x) ((f.app ⦋j⦌).hom y) := by
  have e {a b : SimplexCategory} (θ : a ⟶ b) (z : X.obj a) :
      (f.app b).hom ((X.map θ).hom z) = (Y.map θ).hom ((f.app a).hom z) :=
    congrArg (fun t => CommAlgCat.Hom.hom t z) (f.naturality θ)
  rw [frontBack_apply, frontBack_apply, map_mul, e, e]

/-- A map of cosimplicial algebras is multiplicative on cochains. -/
theorem multiplicative_map (f : X ⟶ Y) :
    Multiplicative (algebraCochains.map f) (alternatingProduct X) (alternatingProduct Y) :=
  fun _ _ x y => map_frontBack f rfl x y

end Naturality

end Masullo.PartII.Chapter2.AffineCup
