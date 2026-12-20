module

public import Masullo.PartI.Chapter2.Crystals.Charts
public import Masullo.PartI.Chapter3.CompletedCrystals.CartesianModules
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Masullo.PartI.Chapter2.Crystals.Stratifications_Imports

/-! Stratification data of §I.2.2.1: modules `M_c` over the chart rings in degree zero, with
an isomorphism `ε₀₁ : p₁^* M_c → p₀^* M_c` over the first diagonal, normalized and satisfying
the cocycle condition over the second diagonal, compatible with the chart arrows. -/

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory SimplexCategory Masullo.ADII.Site Masullo.ADII.Affine
open scoped Simplicial

variable {C : Type} [SmallCategory C]

section Pull

variable {A B D : CommRingCat.{0}}

/-- Base change along a composite of ring maps is the iterated base change. -/
@[expose] def pullComp (f : A ⟶ B) (g : B ⟶ D) (k : A ⟶ D) (hk : f ≫ g = k)
    (M : ModuleCat.{0} A) :
    (ModuleCat.extendScalars g.hom).obj ((ModuleCat.extendScalars f.hom).obj M) ≅
      (ModuleCat.extendScalars k.hom).obj M :=
  ((ModuleCat.extendScalarsComp f.hom g.hom).app M).symm ≪≫
    eqToIso (by subst hk; rfl)

end Pull

section Cosimplicial

variable (B : SimplexCategory ⥤ CommRingCat.{0})

/-- The pullback `p_i^* M` of a module over `B^0` along the position `i` of `[0] → [n]`. -/
@[expose] def pull {n : ℕ} (i : Fin (n + 1)) (M : ModuleCat.{0} (B.obj ⦋0⦌)) :
    ModuleCat.{0} (B.obj ⦋n⦌) :=
  (ModuleCat.extendScalars (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).hom).obj M

/-- Pulling `p_i^* M` back along `θ : [m] → [n]` gives `p_{θ(i)}^* M`. -/
@[expose] def pullTrans {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) (M : ModuleCat.{0} (B.obj ⦋0⦌)) :
    (ModuleCat.extendScalars (B.map θ).hom).obj (pull B i M) ≅ pull B (θ.toOrderHom i) M :=
  pullComp (B.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i)) (B.map θ)
    (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (θ.toOrderHom i))) (by rw [← B.map_comp]; rfl) M

/-- Equal positions give equal pullbacks. -/
@[expose] def pullCongr {n : ℕ} {i j : Fin (n + 1)} (h : i = j) (M : ModuleCat.{0} (B.obj ⦋0⦌)) :
    pull B i M ≅ pull B j M := eqToIso (by rw [h])

/-- The pullback along the unique position of `[0] → [0]` is the identity. -/
@[expose] def pullZero (M : ModuleCat.{0} (B.obj ⦋0⦌)) : pull B (0 : Fin 1) M ≅ M :=
  eqToIso (by
    show (ModuleCat.extendScalars (B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)).hom).obj M = _
    rw [SimplexCategory.const_eq_id, B.map_id]
    rfl) ≪≫ (ModuleCat.extendScalarsId _).app M

end Cosimplicial

section Strat

variable (B : SimplexCategory ⥤ CommRingCat.{0}) {M : ModuleCat.{0} (B.obj ⦋0⦌)}

/-- The isomorphism `ε` pulled back along `θ : [1] → [2]`, as an isomorphism between the
pullbacks of `M` along the positions `θ(1)` and `θ(0)` of the second diagonal. -/
@[expose] def stratAlong (ε : pull B (1 : Fin 2) M ≅ pull B (0 : Fin 2) M) (θ : ⦋1⦌ ⟶ ⦋2⦌) :
    pull B (θ.toOrderHom 1) M ≅ pull B (θ.toOrderHom 0) M :=
  (pullTrans B θ 1 M).symm ≪≫ (ModuleCat.extendScalars (B.map θ).hom).mapIso ε ≪≫
    pullTrans B θ 0 M

/-- Paper: Complete Proposition I.2.2.1.1, p. 57. The pullback `ε_{01}` over `B^2`, along the
positions `0, 1` of `[2]`. -/
@[expose] def stratEps01 (ε : pull B (1 : Fin 2) M ≅ pull B (0 : Fin 2) M) :
    pull B (1 : Fin 3) M ≅ pull B (0 : Fin 3) M :=
  pullCongr B (by decide : (1 : Fin 3) = (SimplexCategory.δ (2 : Fin 3)).toOrderHom 1) M ≪≫
    stratAlong B ε (SimplexCategory.δ (2 : Fin 3)) ≪≫
    pullCongr B (by decide : (SimplexCategory.δ (2 : Fin 3)).toOrderHom 0 = 0) M

/-- Paper: Complete Proposition I.2.2.1.1, p. 57. The pullback `ε_{12}` over `B^2`, along the
positions `1, 2` of `[2]`. -/
@[expose] def stratEps12 (ε : pull B (1 : Fin 2) M ≅ pull B (0 : Fin 2) M) :
    pull B (2 : Fin 3) M ≅ pull B (1 : Fin 3) M :=
  pullCongr B (by decide : (2 : Fin 3) = (SimplexCategory.δ (0 : Fin 3)).toOrderHom 1) M ≪≫
    stratAlong B ε (SimplexCategory.δ (0 : Fin 3)) ≪≫
    pullCongr B (by decide : (SimplexCategory.δ (0 : Fin 3)).toOrderHom 0 = 1) M

/-- Paper: Complete Proposition I.2.2.1.1, p. 57. The pullback `ε_{02}` over `B^2`, along the
positions `0, 2` of `[2]`. -/
@[expose] def stratEps02 (ε : pull B (1 : Fin 2) M ≅ pull B (0 : Fin 2) M) :
    pull B (2 : Fin 3) M ≅ pull B (0 : Fin 3) M :=
  pullCongr B (by decide : (2 : Fin 3) = (SimplexCategory.δ (1 : Fin 3)).toOrderHom 1) M ≪≫
    stratAlong B ε (SimplexCategory.δ (1 : Fin 3)) ≪≫
    pullCongr B (by decide : (SimplexCategory.δ (1 : Fin 3)).toOrderHom 0 = 0) M

/-- Paper: Complete Proposition I.2.2.1.1 (i), p. 57. The pullback of `ε₀₁` by the
codegeneracy `[1] → [0]` is the identity. -/
@[expose] def StratNormalized (ε : pull B (1 : Fin 2) M ≅ pull B (0 : Fin 2) M) : Prop :=
  (pullTrans B (SimplexCategory.σ (0 : Fin 1)) 1 M).inv ≫
      (ModuleCat.extendScalars (B.map (SimplexCategory.σ (0 : Fin 1))).hom).map ε.hom ≫
      (pullTrans B (SimplexCategory.σ (0 : Fin 1)) 0 M).hom =
    (pullCongr B ((by decide : ∀ a b : Fin (0 + 1), a = b) _ _) M).hom

/-- Paper: Complete Proposition I.2.2.1.1 (i), p. 57. Over `B^2` the three pullbacks satisfy
`ε₀₁ ε₁₂ = ε₀₂`. -/
@[expose] def StratCocycle (ε : pull B (1 : Fin 2) M ≅ pull B (0 : Fin 2) M) : Prop :=
  (stratEps12 B ε).hom ≫ (stratEps01 B ε).hom = (stratEps02 B ε).hom

variable (M) in
/-- Paper: Complete Proposition I.2.2.1.1 (i), p. 57. A stratification of a module `M` over
`B^0` (for a cosimplicial ring `B`): an isomorphism `ε₀₁ : p₁^* M → p₀^* M` over `B^1`, whose
pullback by the codegeneracy `[1] → [0]` is the identity, and with
`ε₀₁ ε₁₂ = ε₀₂` over `B^2`. -/
structure Stratification where
  ε : pull B (1 : Fin 2) M ≅ pull B (0 : Fin 2) M
  normalized : StratNormalized B ε
  cocycle : StratCocycle B ε

end Strat

section Naturality

variable {B B' : SimplexCategory ⥤ CommRingCat.{0}} (α : B' ⟶ B)

/-- Base change along a map of cosimplicial rings `α : B' → B` commutes with the pullbacks
along the positions of `[n]`. -/
@[expose] def pullSwap {M' : ModuleCat.{0} (B'.obj ⦋0⦌)} {n : ℕ} (i : Fin (n + 1)) :
    (ModuleCat.extendScalars (α.app ⦋n⦌).hom).obj (pull B' i M') ≅
      pull B i ((ModuleCat.extendScalars (α.app ⦋0⦌).hom).obj M') :=
  pullComp (B'.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) (α.app ⦋n⦌)
      (B'.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) ≫ α.app ⦋n⦌) rfl M' ≪≫
    eqToIso (by rw [α.naturality]) ≪≫
    (pullComp (α.app ⦋0⦌) (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i))
      (α.app ⦋0⦌ ≫ B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) rfl M').symm

/-- The functor `p_i^*` applied to an isomorphism of modules over `B^0`. -/
@[expose] def pullMapIso {M N : ModuleCat.{0} (B.obj ⦋0⦌)} {n : ℕ} (i : Fin (n + 1)) (τ : M ≅ N) :
    pull B i M ≅ pull B i N :=
  (ModuleCat.extendScalars (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).hom).mapIso τ

/-- The functor `p_i^*` applied to a morphism of modules over `B^0`. -/
@[expose] def pullMap {M N : ModuleCat.{0} (B.obj ⦋0⦌)} {n : ℕ} (i : Fin (n + 1)) (φ : M ⟶ N) :
    pull B i M ⟶ pull B i N :=
  (ModuleCat.extendScalars (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).hom).map φ

end Naturality

section Cartesian

variable {D : Type*} [Category* D] {B : Dᵒᵖ ⥤ CommRingCat.{0}} {M : PresheafOfModulesOfCommRing.{0} B}

/-- Paper: Complete Proposition I.2.2.1.1 (ii), p. 57. For a Cartesian module the base-change
map along an arrow is an isomorphism `B_{c'} ⊗_{B_c} M_c ≅ M_{c'}`. -/
@[expose] def cartIso (hM : Cartesian B M) {X Z : Dᵒᵖ} (f : X ⟶ Z) :
    (ModuleCat.extendScalars (B.map f).hom).obj (M.obj X) ≅ M.obj Z :=
  @asIso _ _ _ _ _ (hM f)

end Cartesian

section Systems

variable (R : C ⥤ smoothRings.FullSubcategory)

variable {R} in
/-- Paper: Complete Proposition I.2.2.1.1 (ii), p. 57. The base change isomorphisms along arrows
of charts respect the isomorphisms `ε₀₁` on the first diagonal. -/
@[expose] def StratNatural (M : PresheafOfModulesOfCommRing.{0} (chartRings0 R))
    (cart : finiteCartesian (chartRings0 R) M)
    (strat : ∀ c : Chart R, Stratification (cosimp R c) (M.obj (Opposite.op c))) : Prop :=
  ∀ {c c' : Chart R} (f : c ⟶ c'),
    (pullSwap (cosimpMap R f) (M' := M.obj (Opposite.op c')) 1 ≪≫
      pullMapIso (B := cosimp R c) 1 (cartIso cart.1 f.op) ≪≫ (strat c).ε).hom =
    ((ModuleCat.extendScalars ((cosimpMap R f).app ⦋1⦌).hom).mapIso (strat c').ε ≪≫
      pullSwap (cosimpMap R f) (M' := M.obj (Opposite.op c')) 0 ≪≫
      pullMapIso (B := cosimp R c) 0 (cartIso cart.1 f.op)).hom

/-- Paper: Complete Proposition I.2.2.1.1, p. 57. The data (i)–(ii) of the proposition:
for every chart `c`, a finite projective `B^0_c`-module `M_c` with an isomorphism
`ε₀₁ : p₁^*M_c → p₀^*M_c` over `B^1_c` (normalized, and satisfying the cocycle condition
over `B^2_c`); for every arrow `c ⟶ c'` of charts (a change of étale chart, a substitution of
generators, or a reduction of precision) an isomorphism `B^0_{c'} ⊗_{B^0_c} M_c ≅ M_{c'}` (in
the direction of ring maps), satisfying the identity and composition laws and respecting the
isomorphisms `ε₀₁` on the first diagonal.

The modules with their base change maps and the identity and composition laws are a finite
projective Cartesian presheaf of modules `M` over the degree zero rings `B^0_c`. -/
structure Stratified where
  M : PresheafOfModulesOfCommRing.{0} (chartRings0 R)
  cart : finiteCartesian (chartRings0 R) M
  strat : ∀ c : Chart R, Stratification (cosimp R c) (M.obj (Opposite.op c))
  natural : StratNatural M cart strat

variable {R}

/-- Paper: Complete Proposition I.2.2.1.1, p. 57. "Morphisms commute with all the indicated
isomorphisms": a morphism of the underlying presheaves of modules commuting with the
isomorphisms `ε₀₁` of every chart. -/
@[ext] structure Stratified.Hom (X Y : Stratified R) where
  hom : X.M ⟶ Y.M
  comm : ∀ c : Chart R,
    pullMap (B := cosimp R c) 1 (hom.app (Opposite.op c)) ≫ (Y.strat c).ε.hom =
      (X.strat c).ε.hom ≫ pullMap (B := cosimp R c) 0 (hom.app (Opposite.op c))

theorem Stratified.comm_id (X : Stratified R) (c : Chart R) :
    pullMap (B := cosimp R c) 1 ((𝟙 X.M : X.M ⟶ X.M).app (Opposite.op c)) ≫ (X.strat c).ε.hom =
      (X.strat c).ε.hom ≫ pullMap (B := cosimp R c) 0 ((𝟙 X.M : X.M ⟶ X.M).app (Opposite.op c)) := by
  sorry

theorem Stratified.comm_comp {X Y Z : Stratified R} (f : Stratified.Hom X Y) (g : Stratified.Hom Y Z)
    (c : Chart R) :
    pullMap (B := cosimp R c) 1 ((f.hom ≫ g.hom).app (Opposite.op c)) ≫ (Z.strat c).ε.hom =
      (X.strat c).ε.hom ≫ pullMap (B := cosimp R c) 0 ((f.hom ≫ g.hom).app (Opposite.op c)) := by
  sorry

instance instCategoryStratified : Category (Stratified R) where
  Hom := Stratified.Hom
  id X := ⟨𝟙 X.M, Stratified.comm_id X⟩
  comp f g := ⟨f.hom ≫ g.hom, Stratified.comm_comp f g⟩
  id_comp f := Stratified.Hom.ext (Category.id_comp f.hom)
  comp_id f := Stratified.Hom.ext (Category.comp_id f.hom)
  assoc f g h := Stratified.Hom.ext (Category.assoc f.hom g.hom h.hom)

theorem Stratified.comp_hom {X Y Z : Stratified R} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom := by rfl

theorem Stratified.id_hom (X : Stratified R) : (𝟙 X : X ⟶ X).hom = 𝟙 X.M := by rfl

section Monoidal

open MonoidalCategory

variable (B : SimplexCategory ⥤ CommRingCat.{0})

/-- Base change is monoidal: `p_i^*(M ⊗ N) ≅ p_i^*M ⊗ p_i^*N`. -/
@[expose] def pullTensor (M N : ModuleCat.{0} (B.obj ⦋0⦌)) {n : ℕ} (i : Fin (n + 1)) :
    pull B i (M ⊗ N) ≅ pull B i M ⊗ pull B i N :=
  (Functor.Monoidal.μIso (ModuleCat.extendScalars (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).hom)
    M N).symm

/-- Base change preserves the tensor unit: `p_i^* 𝟙 ≅ 𝟙`. -/
@[expose] def pullUnit {n : ℕ} (i : Fin (n + 1)) : pull B i (𝟙_ (ModuleCat.{0} (B.obj ⦋0⦌))) ≅ 𝟙_ _ :=
  (Functor.Monoidal.εIso (ModuleCat.extendScalars (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).hom)).symm

variable {B} {M N : ModuleCat.{0} (B.obj ⦋0⦌)}

/-- Paper: Complete Proposition I.2.2.1.1, p. 57. The isomorphism of a tensor product of
stratified modules: `ε_M ⊗ ε_N`. -/
@[expose] def stratTensorEps (εM : pull B (1 : Fin 2) M ≅ pull B (0 : Fin 2) M)
    (εN : pull B (1 : Fin 2) N ≅ pull B (0 : Fin 2) N) :
    pull B (1 : Fin 2) (M ⊗ N) ≅ pull B (0 : Fin 2) (M ⊗ N) :=
  pullTensor B M N 1 ≪≫ tensorIso εM εN ≪≫ (pullTensor B M N 0).symm

theorem stratTensorEps_normalized {εM : pull B (1 : Fin 2) M ≅ pull B (0 : Fin 2) M}
    {εN : pull B (1 : Fin 2) N ≅ pull B (0 : Fin 2) N}
    (hM : StratNormalized B εM) (hN : StratNormalized B εN) :
    StratNormalized B (stratTensorEps εM εN) := by
  sorry

theorem stratTensorEps_cocycle {εM : pull B (1 : Fin 2) M ≅ pull B (0 : Fin 2) M}
    {εN : pull B (1 : Fin 2) N ≅ pull B (0 : Fin 2) N}
    (hM : StratCocycle B εM) (hN : StratCocycle B εN) :
    StratCocycle B (stratTensorEps εM εN) := by
  sorry

/-- Paper: Complete Proposition I.2.2.1.1, p. 57. The tensor product of stratifications. -/
@[expose] def Stratification.tensor (σM : Stratification B M) (σN : Stratification B N) :
    Stratification B (M ⊗ N) where
  ε := stratTensorEps σM.ε σN.ε
  normalized := stratTensorEps_normalized σM.normalized σN.normalized
  cocycle := stratTensorEps_cocycle σM.cocycle σN.cocycle

variable (B) in
/-- Paper: Complete Proposition I.2.2.1.1, p. 57. The unit stratification of the ring `B^0`. -/
@[expose] def stratUnitEps : pull B (1 : Fin 2) (𝟙_ (ModuleCat.{0} (B.obj ⦋0⦌))) ≅
    pull B (0 : Fin 2) (𝟙_ (ModuleCat.{0} (B.obj ⦋0⦌))) :=
  pullUnit B 1 ≪≫ (pullUnit B 0).symm

theorem stratUnitEps_normalized : StratNormalized B (stratUnitEps B) := by
  sorry

theorem stratUnitEps_cocycle : StratCocycle B (stratUnitEps B) := by
  sorry

variable (B) in
/-- Paper: Complete Proposition I.2.2.1.1, p. 57. The unit stratification. -/
@[expose] def Stratification.unit : Stratification B (𝟙_ (ModuleCat.{0} (B.obj ⦋0⦌))) where
  ε := stratUnitEps B
  normalized := stratUnitEps_normalized
  cocycle := stratUnitEps_cocycle

end Monoidal

section StratifiedMonoidal

open MonoidalCategory

theorem Stratified.tensor_natural (X Y : Stratified R) :
    StratNatural (X.M ⊗ Y.M) ((tensor_closed (chartRings0 R)).prop_tensor _ _ X.cart Y.cart)
      (fun c => Stratification.tensor (X.strat c) (Y.strat c)) := by
  sorry

/-- Paper: Complete Proposition I.2.2.1.1, p. 57. The tensor product of stratified modules,
computed chartwise with `ε_M ⊗ ε_N`. -/
@[expose] def Stratified.tensor (X Y : Stratified R) : Stratified R where
  M := X.M ⊗ Y.M
  cart := (tensor_closed (chartRings0 R)).prop_tensor _ _ X.cart Y.cart
  strat c := Stratification.tensor (X.strat c) (Y.strat c)
  natural := Stratified.tensor_natural X Y

theorem Stratified.unit_natural :
    StratNatural (PresheafOfModulesOfCommRing.unit (chartRings0 R)) (unit_cartesian (chartRings0 R))
      (fun c => Stratification.unit (cosimp R c)) := by
  sorry

variable (R) in
/-- Paper: Complete Proposition I.2.2.1.1, p. 57. The unit stratified module: the structure
sheaf with the identity stratification. -/
@[expose] def Stratified.unit : Stratified R where
  M := PresheafOfModulesOfCommRing.unit (chartRings0 R)
  cart := unit_cartesian (chartRings0 R)
  strat c := Stratification.unit (cosimp R c)
  natural := Stratified.unit_natural

end StratifiedMonoidal

section StratifiedSymmetric

open MonoidalCategory

/-- The underlying degree zero presheaf of a stratified module. -/
@[expose] def Stratified.forgetM : Stratified R ⥤ PresheafOfModulesOfCommRing.{0} (chartRings0 R) where
  obj X := X.M
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

instance instFaithfulStratifiedForgetM : (Stratified.forgetM (R := R)).Faithful where
  map_injective h := Stratified.Hom.ext h

/-- An isomorphism of the underlying presheaves of modules that commutes with the isomorphisms
`ε₀₁` of every chart is an isomorphism of stratified modules: its inverse commutes as well. -/
theorem Stratified.comm_inv (X Y : Stratified R) (e : X.M ≅ Y.M)
    (h : ∀ c : Chart R, pullMap (B := cosimp R c) 1 (e.hom.app (Opposite.op c)) ≫
      (Y.strat c).ε.hom = (X.strat c).ε.hom ≫ pullMap (B := cosimp R c) 0 (e.hom.app (Opposite.op c)))
    (c : Chart R) :
    pullMap (B := cosimp R c) 1 (e.inv.app (Opposite.op c)) ≫ (X.strat c).ε.hom =
      (Y.strat c).ε.hom ≫ pullMap (B := cosimp R c) 0 (e.inv.app (Opposite.op c)) := by
  sorry

/-- An isomorphism of stratified modules from a commuting isomorphism of the underlying
presheaves of modules. -/
@[expose] def Stratified.isoMk (X Y : Stratified R) (e : X.M ≅ Y.M)
    (h : ∀ c : Chart R, pullMap (B := cosimp R c) 1 (e.hom.app (Opposite.op c)) ≫
      (Y.strat c).ε.hom = (X.strat c).ε.hom ≫ pullMap (B := cosimp R c) 0 (e.hom.app (Opposite.op c))) :
    X ≅ Y where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, Stratified.comm_inv X Y e h⟩
  hom_inv_id := Stratified.Hom.ext e.hom_inv_id
  inv_hom_id := Stratified.Hom.ext e.inv_hom_id

theorem Stratified.isoMk_hom_hom (X Y : Stratified R) (e : X.M ≅ Y.M) (h) :
    (Stratified.isoMk X Y e h).hom.hom = e.hom := by rfl

/-! The obligations that the structure morphisms of the presheaf of modules commute with the
isomorphisms `ε₀₁` (the tensor product of stratifications is `ε_M ⊗ ε_N`). -/

theorem Stratified.whiskerLeft_comm (X : Stratified R) {Y Z : Stratified R} (f : Y ⟶ Z)
    (c : Chart R) :
    pullMap (B := cosimp R c) 1 ((X.M ◁ f.hom).app (Opposite.op c)) ≫
      ((Stratified.tensor X Z).strat c).ε.hom =
    ((Stratified.tensor X Y).strat c).ε.hom ≫
      pullMap (B := cosimp R c) 0 ((X.M ◁ f.hom).app (Opposite.op c)) := by
  sorry

theorem Stratified.whiskerRight_comm {X Y : Stratified R} (f : X ⟶ Y) (Z : Stratified R)
    (c : Chart R) :
    pullMap (B := cosimp R c) 1 ((f.hom ▷ Z.M).app (Opposite.op c)) ≫
      ((Stratified.tensor Y Z).strat c).ε.hom =
    ((Stratified.tensor X Z).strat c).ε.hom ≫
      pullMap (B := cosimp R c) 0 ((f.hom ▷ Z.M).app (Opposite.op c)) := by
  sorry

theorem Stratified.associator_comm (X Y Z : Stratified R) (c : Chart R) :
    pullMap (B := cosimp R c) 1 ((α_ X.M Y.M Z.M).hom.app (Opposite.op c)) ≫
      ((Stratified.tensor X (Stratified.tensor Y Z)).strat c).ε.hom =
    ((Stratified.tensor (Stratified.tensor X Y) Z).strat c).ε.hom ≫
      pullMap (B := cosimp R c) 0 ((α_ X.M Y.M Z.M).hom.app (Opposite.op c)) := by
  sorry

theorem Stratified.leftUnitor_comm (X : Stratified R) (c : Chart R) :
    pullMap (B := cosimp R c) 1 ((λ_ X.M).hom.app (Opposite.op c)) ≫ (X.strat c).ε.hom =
    ((Stratified.tensor (Stratified.unit R) X).strat c).ε.hom ≫
      pullMap (B := cosimp R c) 0 ((λ_ X.M).hom.app (Opposite.op c)) := by
  sorry

theorem Stratified.rightUnitor_comm (X : Stratified R) (c : Chart R) :
    pullMap (B := cosimp R c) 1 ((ρ_ X.M).hom.app (Opposite.op c)) ≫ (X.strat c).ε.hom =
    ((Stratified.tensor X (Stratified.unit R)).strat c).ε.hom ≫
      pullMap (B := cosimp R c) 0 ((ρ_ X.M).hom.app (Opposite.op c)) := by
  sorry

theorem Stratified.braiding_comm (X Y : Stratified R) (c : Chart R) :
    pullMap (B := cosimp R c) 1 ((β_ X.M Y.M).hom.app (Opposite.op c)) ≫
      ((Stratified.tensor Y X).strat c).ε.hom =
    ((Stratified.tensor X Y).strat c).ε.hom ≫
      pullMap (B := cosimp R c) 0 ((β_ X.M Y.M).hom.app (Opposite.op c)) := by
  sorry

/-- The data of the monoidal structure on stratified modules: the tensor product
`Stratified.tensor` and the unit `Stratified.unit`, with the structure morphisms of presheaves of
modules (which commute with the isomorphisms `ε₀₁` by the obligations above). -/
instance instMonoidalCategoryStructStratified : MonoidalCategoryStruct (Stratified R) where
  tensorObj := Stratified.tensor
  whiskerLeft X _ _ f := ⟨X.M ◁ f.hom, Stratified.whiskerLeft_comm X f⟩
  whiskerRight f Z := ⟨f.hom ▷ Z.M, Stratified.whiskerRight_comm f Z⟩
  tensorUnit := Stratified.unit R
  associator X Y Z := Stratified.isoMk _ _ (α_ X.M Y.M Z.M) (Stratified.associator_comm X Y Z)
  leftUnitor X := Stratified.isoMk _ _ (λ_ X.M) (Stratified.leftUnitor_comm X)
  rightUnitor X := Stratified.isoMk _ _ (ρ_ X.M) (Stratified.rightUnitor_comm X)

/-- The inducing data of `Stratified.forgetM`: the underlying presheaf of a tensor product is
the tensor product of the underlying presheaves, on the nose. -/
@[expose] def Stratified.forgetMData : Monoidal.InducingFunctorData (Stratified.forgetM (R := R)) where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  whiskerLeft_eq := by
    intros; simp only [Iso.refl_inv, Iso.refl_hom]; erw [Category.id_comp, Category.comp_id]; rfl
  whiskerRight_eq := by
    intros; simp only [Iso.refl_inv, Iso.refl_hom]; erw [Category.id_comp, Category.comp_id]; rfl
  tensorHom_eq := by
    intros
    erw [Category.id_comp, Category.comp_id]
    exact (tensorHom_def (C := PresheafOfModulesOfCommRing.{0} (chartRings0 R)) _ _).symm
  associator_eq := by
    intros; dsimp [Stratified.forgetM, MonoidalCategoryStruct.tensorObj, Stratified.tensor]
    simp; rfl
  leftUnitor_eq := by
    intros
    dsimp [Stratified.forgetM, MonoidalCategoryStruct.tensorObj, Stratified.tensor,
      MonoidalCategoryStruct.tensorUnit, Stratified.unit]
    simp; rfl
  rightUnitor_eq := by
    intros
    dsimp [Stratified.forgetM, MonoidalCategoryStruct.tensorObj, Stratified.tensor,
      MonoidalCategoryStruct.tensorUnit, Stratified.unit]
    simp; rfl

/-- Paper: Complete Proposition I.2.2.1.1, p. 57. The monoidal structure on stratified modules,
induced by the faithful forgetful functor to presheaves of modules. -/
instance instMonoidalCategoryStratified : MonoidalCategory (Stratified R) :=
  Monoidal.induced Stratified.forgetM Stratified.forgetMData

/-- `Stratified.forgetM` is a strong monoidal functor (the identity on the underlying objects). -/
instance instMonoidalStratifiedForgetM : (Stratified.forgetM (R := R)).Monoidal :=
  Monoidal.fromInducedMonoidal _ Stratified.forgetMData

/-- The braiding of stratified modules is the braiding of the underlying presheaves of modules. -/
instance instBraidedCategoryStratified : BraidedCategory (Stratified R) :=
  BraidedCategory.ofFaithful Stratified.forgetM
    (fun X Y => Stratified.isoMk _ _ (β_ X.M Y.M) (Stratified.braiding_comm X Y))
    (fun X Y => (Category.id_comp _).trans (Category.comp_id _).symm)

instance instBraidedStratifiedForgetM : (Stratified.forgetM (R := R)).Braided where
  braided X Y := (Category.id_comp _).trans (Category.comp_id _).symm

/-- Paper: Complete Proposition I.2.2.1.1, p. 57. Stratified modules form a symmetric monoidal
category (the tensor product `ε_M ⊗ ε_N` and unit `Stratified.unit`). -/
instance instSymmetricCategoryStratified : SymmetricCategory (Stratified R) :=
  SymmetricCategory.ofFaithful Stratified.forgetM

end StratifiedSymmetric

end Systems

end Masullo.Complete.Crystals
