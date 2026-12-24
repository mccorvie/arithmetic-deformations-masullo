module

public import Masullo.PartI.Chapter2.Crystals.Stratifications
public import Masullo.PartI.Chapter2.Crystals.Systems_Taylor
public import Masullo.PartI.Chapter2.Crystals.Systems_Towers
public import Masullo.PartII.Chapter2.Crystals.CartesianEquivalence
public import Masullo.PartII.Chapter2.UncompletedCrystals.EdgeAlgebra
public import Masullo.PartII.Chapter2.UncompletedCrystals.StratifyMonoidal
public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.PushforwardZeroMonoidal

/-!
# Reconstruction over an arbitrary diagram of chart rings

Proof tools for NativeFConnections. This generalizes the private vertex and
edge-pair argument of Crystals/StratificationComparison.lean from the single
diagram of tensor envelopes to arbitrary coefficients O on the same indices.
No choice of envelope, change of rings, or connection enters reconstruction.
-/

public section
noncomputable section
namespace Masullo.Complete.Globalisation.ChartReconstruction
open CategoryTheory ModuleCat Opposite Masullo.ADII Masullo.ADII.Site Masullo.ADII.Site.ChartLabels
open Masullo.ADIV.ChartDescent Masullo.ADII.Affine Masullo.Complete.Crystals
open scoped Simplicial
variable {C : Type} [SmallCategory C] {R : C ⥤ smoothRings.FullSubcategory}
local notation "CrystalCategory" O:max => ObjectProperty.FullSubcategory (finiteCartesian O)
local notation "restrictDegreeZero" O:max =>
  PresheafOfModules.pushforward₀OfCommRingCat (chartIncl _) O
variable (O : (Index R)ᵒᵖ ⥤ CommRingCat.{0})

/-- Restriction of the diagram to one simplex category. -/
@[expose] def row (c : Chart R) : SimplexCategory ⥤ CommRingCat.{0} where
  obj a := O.obj (op ⟨c, a⟩)
  map θ := O.map (Index.degMap R c θ).op
  map_id a := O.map_id (op ⟨c, a⟩)
  map_comp θ θ' := by
    rw [← O.map_comp]
    exact congrArg O.map (Quiver.Hom.unop_inj (Index.degMap_comp R c θ θ').symm)

/-- The cosimplicial map attached to a chart substitution. -/
@[expose] def rowMap {c c' : Chart R} (f : c ⟶ c') : row O c' ⟶ row O c where
  app a := O.map (Index.chartMap R f a).op
  naturality _ _ θ := by
    simp only [row, ← O.map_comp]
    exact congrArg O.map (Quiver.Hom.unop_inj (Index.chartMap_degMap R f θ))

/-- Degree-zero data for reconstruction. -/
structure Data where
  M : PresheafOfModulesOfCommRing.{0} ((chartIncl R).op ⋙ O)
  cart : finiteCartesian ((chartIncl R).op ⋙ O) M
  strat : ∀ c : Chart R, Stratification (row O c) (M.obj (op c))
  natural : ∀ {c c' : Chart R} (f : c ⟶ c'),
    (pullSwap (rowMap O f) (M' := M.obj (Opposite.op c')) 1 ≪≫
      pullMapIso (B := row O c) 1 (cartIso cart.1 f.op) ≪≫ (strat c).ε).hom =
    ((ModuleCat.extendScalars ((rowMap O f).app ⦋1⦌).hom).mapIso (strat c').ε ≪≫
      pullSwap (rowMap O f) (M' := M.obj (Opposite.op c')) 0 ≪≫
      pullMapIso (B := row O c) 0 (cartIso cart.1 f.op)).hom

variable {O}

section
variable {S T U : Type} [CommRing S] [CommRing T] [CommRing U]

private theorem gen_ext (f : S →+* T) {M : ModuleCat.{0} S} {N : ModuleCat.{0} T}
    {g h : (extendScalars f).obj M ⟶ N} (w : ∀ x : M, g (gen f x) = h (gen f x)) :
    g = h := by
  apply ((extendRestrictScalarsAdj f).homEquiv M N).injective
  exact ModuleCat.hom_ext (LinearMap.ext w)

private theorem map_gen (f : S →+* T) {M N : ModuleCat.{0} S} (g : M ⟶ N) (x : M) :
    (extendScalars f).map g (gen f x) = gen f (g x) :=
  congrArg (fun h => h x) ((extendRestrictScalarsAdj f).unit.naturality g).symm

private theorem gen_ext₂ (p : S →+* T) (s : T →+* U)
    {L : ModuleCat.{0} S} {N : ModuleCat.{0} U}
    {g h : (extendScalars s).obj ((extendScalars p).obj L) ⟶ N}
    (w : ∀ x : L, g (gen s (gen p x)) = h (gen s (gen p x))) : g = h := by
  apply ((extendRestrictScalarsAdj s).homEquiv _ _).injective
  apply gen_ext p
  exact w
end

section
variable {A B D : CommRingCat.{0}} (f : A ⟶ B) (g : B ⟶ D) (k : A ⟶ D)

private theorem comp_gen (h : f ≫ g = k) (M : ModuleCat.{0} A) (x : M) :
    (pullComp f g k h M).inv (gen k.hom x) = gen g.hom (gen f.hom x) := by
  subst k
  exact extendScalarsComp_hom_app_one_tmul f.hom g.hom M x

private theorem comp_gen_hom (h : f ≫ g = k) (M : ModuleCat.{0} A) (x : M) :
    (pullComp f g k h M).hom (gen g.hom (gen f.hom x)) = gen k.hom x := by
  rw [← comp_gen f g k h M x]
  exact congrArg (fun a => a (gen k.hom x)) (pullComp f g k h M).inv_hom_id

private theorem eq_gen (M : ModuleCat.{0} A) (k' : A ⟶ D) (e : k = k') (x : M) :
    (eqToIso (congrArg (fun a : A ⟶ D => (extendScalars a.hom).obj M) e)).hom
      (gen k.hom x) = gen k'.hom x := by
  subst k'
  rfl
end

section
variable {B B' : SimplexCategory ⥤ CommRingCat.{0}} (α : B' ⟶ B)
private theorem swap_gen {M : ModuleCat.{0} (B'.obj ⦋0⦌)} {n : ℕ} (i : Fin (n+1)) (x : M) :
    (pullSwap α (M' := M) i).hom (gen (α.app ⦋n⦌).hom
      (gen (B'.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).hom x)) =
    gen (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).hom (gen (α.app ⦋0⦌).hom x) := by
  let θ := SimplexCategory.const ⦋0⦌ ⦋n⦌ i
  let e := α.naturality θ
  let t := eqToIso (congrArg (fun a : B'.obj ⦋0⦌ ⟶ B.obj ⦋n⦌ =>
    (extendScalars a.hom).obj M) e)
  let j := pullComp (α.app ⦋0⦌) (B.map θ) _ rfl M
  exact (congrArg j.inv ((congrArg t.hom
    (comp_gen_hom (B'.map θ) (α.app ⦋n⦌) _ rfl M x)).trans (eq_gen _ M _ e x))).trans
      (comp_gen _ _ _ rfl M x)
end

section
variable {D : Type} [SmallCategory D] {B : Dᵒᵖ ⥤ CommRingCat.{0}}
  {M : PresheafOfModulesOfCommRing.{0} B}
private theorem cart_gen (hM : Cartesian B M) {X Y : Dᵒᵖ} (f : X ⟶ Y) (x : M.obj X) :
    (cartIso hM f).hom (gen (B.map f).hom x) = M.map f x :=
  congrArg (fun a => a x) (((ModuleCat.extendRestrictScalarsAdj (B.map f).hom).homEquiv
    (M.obj X) (M.obj Y)).apply_symm_apply (M.map f))

private theorem cart_comp (hM : Cartesian B M) {X Y Z : Dᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z)
    (h : f ≫ g = k) :
    (pullComp (B.map f) (B.map g) (B.map k)
      ((B.map_comp f g).symm.trans (congrArg B.map h)) (M.obj X)).hom ≫ (cartIso hM k).hom =
    (extendScalars (B.map g).hom).map (cartIso hM f).hom ≫ (cartIso hM g).hom := by
  subst k
  apply gen_ext₂
  intro x
  simp only [ModuleCat.comp_apply, comp_gen_hom, map_gen, cart_gen]
  exact (M.map_comp_apply f g x).trans (cart_gen hM g (M.map f x)).symm

private theorem cart_morphism (hM : Cartesian B M) {N : PresheafOfModulesOfCommRing.{0} B}
    (hN : Cartesian B N) (t : M ⟶ N) {X Y : Dᵒᵖ} (f : X ⟶ Y) :
    (extendScalars (B.map f).hom).map (t.app X) ≫ (cartIso hN f).hom =
      (cartIso hM f).hom ≫ t.app Y := by
  apply gen_ext
  intro x
  simp only [ModuleCat.comp_apply, map_gen, cart_gen]
  exact (PresheafOfModules.naturality_apply t f x).symm
end

section
variable {D E : Type*} [Category* D] [Category* E]
variable {A B C T L' : D} {L M N : E}
private theorem eps_cancel (p : A ≅ C) (q : B ≅ C) :
    (p ≪≫ q.symm).hom ≫ q.hom = p.hom := by
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem eps_pull (F : D ⥤ E) (p : A ≅ C) (q : B ≅ C)
    (a : F.obj A ≅ L) (b : F.obj B ≅ M) (u : L ≅ N) (v : M ≅ N)
    (r : F.obj C ⟶ N) (e : A ≅ B) (he : e.hom ≫ q.hom = p.hom)
    (ha : a.hom ≫ u.hom = F.map p.hom ≫ r) (hb : b.hom ≫ v.hom = F.map q.hom ≫ r) :
    a.inv ≫ F.map e.hom ≫ b.hom ≫ v.hom = u.hom := by
  rw [← cancel_epi a.hom, Iso.hom_inv_id_assoc, ha, hb, ← Category.assoc, ← F.map_comp, he]

private theorem eps_normal (a : A ≅ B) (b : B ⟶ C) (c : C ≅ A) (v : A ≅ L')
    (h : a.hom ≫ b ≫ c.hom ≫ v.hom = v.hom) :
    a.hom ≫ b ≫ c.hom = 𝟙 A := by
  rw [← cancel_mono v.hom, Category.assoc, Category.assoc, h, Category.id_comp]

private theorem eps_cocycle (u : A ≅ T) (v : B ≅ T) (w : C ≅ T) (a : A ⟶ B) (b : B ⟶ C) (c : A ⟶ C)
    (ha : a ≫ v.hom = u.hom) (hb : b ≫ w.hom = v.hom) (hc : c ≫ w.hom = u.hom) :
    a ≫ b = c := by
  rw [← cancel_mono w.hom, Category.assoc, hb, ha, hc]

private theorem eps_morphism {A' B' C' : D}
    (u : A ≅ C) (v : B ≅ C) (u' : A' ≅ C') (v' : B' ≅ C') (e : A ≅ B) (e' : A' ≅ B')
    (a : A ⟶ A') (b : B ⟶ B') (t : C ⟶ C')
    (he : e.hom ≫ v.hom = u.hom) (he' : e'.hom ≫ v'.hom = u'.hom)
    (ha : a ≫ u'.hom = u.hom ≫ t) (hb : b ≫ v'.hom = v.hom ≫ t) :
    a ≫ e'.hom = e.hom ≫ b := by
  rw [← cancel_mono v'.hom, Category.assoc, he', ha, Category.assoc, hb, ← Category.assoc, he]

private theorem eps_natural (F : D ⥤ E) (u : A ≅ C) (v : B ≅ C) (e : A ≅ B)
    (u' : L ≅ N) (v' : M ≅ N) (e' : L ≅ M)
    {X Y : E} (a : F.obj A ≅ X) (b : F.obj B ≅ Y) (c : X ≅ L) (d : Y ≅ M) (t : F.obj C ⟶ N)
    (he : e.hom ≫ v.hom = u.hom) (he' : e'.hom ≫ v'.hom = u'.hom)
    (ha : a.hom ≫ c.hom ≫ u'.hom = F.map u.hom ≫ t)
    (hb : b.hom ≫ d.hom ≫ v'.hom = F.map v.hom ≫ t) :
    (a ≪≫ c ≪≫ e').hom = (F.mapIso e ≪≫ b ≪≫ d).hom := by
  simp only [Iso.trans_hom, Functor.mapIso_hom]
  rw [← cancel_mono v'.hom, Category.assoc, Category.assoc, he', ha, Category.assoc,
    Category.assoc, hb, ← Category.assoc, ← F.map_comp, he]
end
section
variable (X : CrystalCategory O) (c : Chart R)
@[expose] def vertex {n : ℕ} (i : Fin (n+1)) :
    pull (row O c) i (X.obj.obj (op ⟨c, ⦋0⦌⟩)) ≅ X.obj.obj (op ⟨c, ⦋n⦌⟩) :=
  cartIso X.2.1 (Index.degMap R c (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).op

@[expose] def epsilon : pull (row O c) (1 : Fin 2) (X.obj.obj (op ⟨c, ⦋0⦌⟩)) ≅
    pull (row O c) (0 : Fin 2) (X.obj.obj (op ⟨c, ⦋0⦌⟩)) :=
  vertex X c 1 ≪≫ (vertex X c (0 : Fin 2)).symm

private theorem vertex_trans {n : ℕ} (θ : ⦋1⦌ ⟶ ⦋n⦌) (i : Fin 2) :
    (pullTrans (row O c) θ i (X.obj.obj (op ⟨c, ⦋0⦌⟩))).hom ≫
      (vertex X c (θ.toOrderHom i)).hom =
    (extendScalars ((row O c).map θ).hom).map (vertex X c i).hom ≫
      (cartIso X.2.1 (Index.degMap R c θ).op).hom :=
  cart_comp X.2.1 (Index.degMap R c (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).op
    (Index.degMap R c θ).op
    (Index.degMap R c (SimplexCategory.const ⦋0⦌ ⦋n⦌ (θ.toOrderHom i))).op
    (Quiver.Hom.unop_inj (Index.degMap_comp R c _ _))

private theorem vertex_edge {n : ℕ} (θ : ⦋1⦌ ⟶ ⦋n⦌) :
    (pullTrans (row O c) θ 1 (X.obj.obj (op ⟨c, ⦋0⦌⟩))).inv ≫
      (extendScalars ((row O c).map θ).hom).map (epsilon X c).hom ≫
      (pullTrans (row O c) θ 0 _).hom ≫ (vertex X c (θ.toOrderHom 0)).hom =
    (vertex X c (θ.toOrderHom 1)).hom := by
  exact eps_pull (extendScalars ((row O c).map θ).hom) (vertex X c (1 : Fin 2))
    (vertex X c (0 : Fin 2)) (pullTrans (row O c) θ 1 _) (pullTrans (row O c) θ 0 _)
    (vertex X c (θ.toOrderHom 1)) (vertex X c (θ.toOrderHom 0))
    (cartIso X.2.1 (Index.degMap R c θ).op).hom (epsilon X c)
    (eps_cancel (vertex X c (1 : Fin 2)) (vertex X c (0 : Fin 2))) (vertex_trans X c θ 1) (vertex_trans X c θ 0)

private theorem vertex_normal : StratNormalized (row O c) (epsilon X c) := by
  let θ := SimplexCategory.σ (0 : Fin 1)
  exact eps_normal (pullTrans (row O c) θ 1 (X.obj.obj (op ⟨c, ⦋0⦌⟩))).symm
    ((extendScalars ((row O c).map θ).hom).map (epsilon X c).hom)
    (pullTrans (row O c) θ 0 _) (vertex X c (0 : Fin 1)) (vertex_edge X c θ)

private theorem vertex_along (θ : ⦋1⦌ ⟶ ⦋2⦌) :
    (stratAlong (row O c) (epsilon X c) θ).hom ≫ (vertex X c (θ.toOrderHom 0)).hom =
    (vertex X c (θ.toOrderHom 1)).hom := by
  exact (Category.assoc _ _ _).trans ((congrArg (fun f =>
    (pullTrans (row O c) θ 1 (X.obj.obj (op ⟨c, ⦋0⦌⟩))).inv ≫ f)
    (Category.assoc _ _ _)).trans (vertex_edge X c θ))

private theorem vertex_along_congr (θ : ⦋1⦌ ⟶ ⦋2⦌) {i j : Fin 3}
    (hi : i = θ.toOrderHom 1) (hj : θ.toOrderHom 0 = j) :
    (pullCongr (row O c) hi _ ≪≫ stratAlong (row O c) (epsilon X c) θ ≪≫
      pullCongr (row O c) hj _).hom ≫ (vertex X c j).hom = (vertex X c i).hom := by
  subst i j
  simp only [pullCongr, eqToIso_refl, Iso.refl_trans, Iso.trans_refl]
  exact vertex_along X c θ

private theorem vertex_cocycle : StratCocycle (row O c) (epsilon X c) := by
  have h01 : (stratEps01 (row O c) (epsilon X c)).hom ≫ (vertex X c (0 : Fin 3)).hom =
      (vertex X c 1).hom :=
    vertex_along_congr X c (SimplexCategory.δ (2 : Fin 3)) rfl rfl
  have h12 : (stratEps12 (row O c) (epsilon X c)).hom ≫ (vertex X c (1 : Fin 3)).hom =
      (vertex X c 2).hom :=
    vertex_along_congr X c (SimplexCategory.δ (0 : Fin 3)) rfl rfl
  have h02 : (stratEps02 (row O c) (epsilon X c)).hom ≫ (vertex X c (0 : Fin 3)).hom =
      (vertex X c 2).hom :=
    vertex_along_congr X c (SimplexCategory.δ (1 : Fin 3)) rfl rfl
  exact eps_cocycle (vertex X c (2 : Fin 3)) (vertex X c (1 : Fin 3)) (vertex X c (0 : Fin 3))
    _ _ _ h12 h01 h02

private theorem vertex_morphism {Y : CrystalCategory O} (φ : X ⟶ Y) (i : Fin 2) :
    pullMap (B := row O c) i (φ.hom.app (op ⟨c, ⦋0⦌⟩)) ≫ (vertex Y c i).hom =
      (vertex X c i).hom ≫ φ.hom.app (op ⟨c, ⦋1⦌⟩) :=
  cart_morphism X.2.1 Y.2.1 φ.hom (Index.degMap R c (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).op

private theorem epsilon_vertex : (epsilon X c).hom ≫ (vertex X c (0 : Fin 2)).hom = (vertex X c 1).hom := by
  exact eps_cancel (vertex X c (1 : Fin 2)) (vertex X c (0 : Fin 2))

theorem epsilon_morphism {Y : CrystalCategory O} (φ : X ⟶ Y) :
    pullMap (B := row O c) 1 (φ.hom.app (op ⟨c, ⦋0⦌⟩)) ≫ (epsilon Y c).hom =
      (epsilon X c).hom ≫ pullMap (B := row O c) 0 (φ.hom.app (op ⟨c, ⦋0⦌⟩)) := by
  exact eps_morphism (vertex X c (1 : Fin 2)) (vertex X c (0 : Fin 2)) (vertex Y c (1 : Fin 2)) (vertex Y c (0 : Fin 2))
    (epsilon X c) (epsilon Y c) _ _ _ (epsilon_vertex X c) (epsilon_vertex Y c)
    (vertex_morphism X c φ 1) (vertex_morphism X c φ 0)

private theorem vertex_chart {c' : Chart R} (f : c ⟶ c') (i : Fin 2) :
    (pullSwap (rowMap O f) (M' := X.obj.obj (op ⟨c', ⦋0⦌⟩)) i).hom ≫
      pullMap (B := row O c) i (cartIso X.2.1 (Index.chartMap R f ⦋0⦌).op).hom ≫
      (vertex X c i).hom =
    (extendScalars ((rowMap O f).app ⦋1⦌).hom).map (vertex X c' i).hom ≫
      (cartIso X.2.1 (Index.chartMap R f ⦋1⦌).op).hom := by
  let θ := SimplexCategory.const ⦋0⦌ ⦋1⦌ i
  let a := (Index.chartMap R f ⦋0⦌).op
  let b := (Index.degMap R c θ).op
  let d := (Index.degMap R c' θ).op
  let e := (Index.chartMap R f ⦋1⦌).op
  have H : d ≫ e = a ≫ b := Quiver.Hom.unop_inj (Index.chartMap_degMap R f θ)
  apply gen_ext₂ (O.map d).hom (O.map e).hom
  intro x
  have w : X.obj.map b (X.obj.map a x) = X.obj.map e (X.obj.map d x) :=
    (X.obj.map_comp_apply a b x).symm.trans
      ((congrArg (fun t : op (⟨c', ⦋0⦌⟩ : Index R) ⟶ op (⟨c, ⦋1⦌⟩ : Index R) => (X.obj.map t x : X.obj.obj (op ⟨c, ⦋1⦌⟩))) H.symm).trans (X.obj.map_comp_apply d e x))
  have w' (p q r : (Index R)ᵒᵖ) (u : p ⟶ q) (v : q ⟶ r) (y : X.obj.obj p) :
      ((extendScalars (O.map v).hom).map (cartIso X.2.1 u).hom ≫
        (cartIso X.2.1 v).hom) (gen (O.map v).hom (gen (O.map u).hom y)) =
          X.obj.map v (X.obj.map u y) := by
    simp only [ModuleCat.comp_apply, map_gen, cart_gen]
    exact cart_gen X.2.1 v (X.obj.map u y)
  exact (congrArg ((extendScalars (O.map b).hom).map (cartIso X.2.1 a).hom ≫
    (cartIso X.2.1 b).hom) (swap_gen (rowMap O f) i x)).trans
      ((w' _ _ _ a b x).trans (w.trans (w' _ _ _ d e x).symm))

@[expose] def forwardStrat : Stratification (row O c) (X.obj.obj (op ⟨c, ⦋0⦌⟩)) :=
  ⟨epsilon X c, by exact vertex_normal X c, by exact vertex_cocycle X c⟩

private theorem zero_cart : finiteCartesian ((chartIncl R).op ⋙ O) ((restrictDegreeZero O).obj X.obj) :=
  ⟨fun _ _ f => X.2.1 ((chartIncl R).op.map f), fun i => X.2.2 ((chartIncl R).op.obj i)⟩

@[expose] def forwardObj : Data O where
  M := (restrictDegreeZero O).obj X.obj
  cart := by exact zero_cart X
  strat := forwardStrat X
  natural := by
    intro c c' f
    let T := extendScalars ((rowMap O f).app ⦋1⦌).hom
    let p := cartIso X.2.1 (Index.chartMap R f ⦋0⦌).op
    exact eps_natural T (vertex X c' (1 : Fin 2)) (vertex X c' (0 : Fin 2)) (epsilon X c')
      (vertex X c (1 : Fin 2)) (vertex X c (0 : Fin 2)) (epsilon X c)
      (pullSwap (rowMap O f) (M' := X.obj.obj (op ⟨c', ⦋0⦌⟩)) (1 : Fin 2))
      (pullSwap (rowMap O f) (M' := X.obj.obj (op ⟨c', ⦋0⦌⟩)) (0 : Fin 2))
      (pullMapIso (B := row O c) (1 : Fin 2) p) (pullMapIso (B := row O c) (0 : Fin 2) p)
      (cartIso X.2.1 (Index.chartMap R f ⦋1⦌).op).hom (epsilon_vertex X c')
      (epsilon_vertex X c) (vertex_chart X c f 1) (vertex_chart X c f 0)

end

section
variable {D : Type} [SmallCategory D] (B : Dᵒᵖ ⥤ CommRingCat.{0})
  {M N : PresheafOfModulesOfCommRing.{0} B}

private def compatible {i j : Dᵒᵖ} (p : i ⟶ j)
    (f : M.obj i ⟶ N.obj i) (g : M.obj j ⟶ N.obj j) : Prop :=
  ∀ x, g (M.map p x) = N.map p (f x)

private theorem compatible_iff (hM : Cartesian B M) (hN : Cartesian B N)
    {i j : Dᵒᵖ} (p : i ⟶ j) (f : M.obj i ⟶ N.obj i) (g : M.obj j ⟶ N.obj j) :
    compatible B p f g ↔
      (cartIso hM p).hom ≫ g = (extendScalars (B.map p).hom).map f ≫ (cartIso hN p).hom := by
  constructor
  · intro h
    apply gen_ext
    intro x
    simp only [ModuleCat.comp_apply, map_gen, cart_gen]
    exact h x
  · intro h x
    have e := congrArg (fun t => t (gen (B.map p).hom x)) h
    simp only [ModuleCat.comp_apply, map_gen, cart_gen] at e
    exact e

private theorem compatible_unique (hM : Cartesian B M) (hN : Cartesian B N)
    {i j : Dᵒᵖ} (p : i ⟶ j) {f : M.obj i ⟶ N.obj i} {g g' : M.obj j ⟶ N.obj j}
    (h : compatible B p f g) (h' : compatible B p f g') : g = g' := by
  rw [compatible_iff B hM hN] at h h'
  exact (cancel_epi (cartIso hM p).hom).mp (h.trans h'.symm)

private theorem compatible_exists (hM : Cartesian B M) (hN : Cartesian B N)
    {i j : Dᵒᵖ} (p : i ⟶ j) (f : M.obj i ⟶ N.obj i) : ∃ g, compatible B p f g :=
  ⟨(cartIso hM p).inv ≫ (extendScalars (B.map p).hom).map f ≫ (cartIso hN p).hom,
    (compatible_iff B hM hN p f _).mpr (by rw [Iso.hom_inv_id_assoc])⟩

private theorem compatible_trans {i j k : Dᵒᵖ} {p : i ⟶ j} {q : j ⟶ k}
    {f : M.obj i ⟶ N.obj i} {g : M.obj j ⟶ N.obj j} {t : M.obj k ⟶ N.obj k}
    (h : compatible B p f g) (h' : compatible B q g t) : compatible B (p ≫ q) f t := by
  intro x
  exact (congrArg t (M.map_comp_apply p q x)).trans ((h' _).trans
    ((congrArg (N.map q) (h x)).trans (N.map_comp_apply p q (f x)).symm))

private theorem compatible_congr {i j : Dᵒᵖ} {p q : i ⟶ j}
    (e : p = q) {f : M.obj i ⟶ N.obj i} {g : M.obj j ⟶ N.obj j}
    (h : compatible B p f g) : compatible B q f g := e ▸ h

private theorem compatible_id {i : Dᵒᵖ} (f : M.obj i ⟶ N.obj i) :
    compatible B (𝟙 i) f f := by
  intro x
  rw [M.map_id_apply, N.map_id_apply]

private theorem compatible_of_hom (f : M ⟶ N) {i j : Dᵒᵖ} (p : i ⟶ j) :
    compatible B p (f.app i) (f.app j) := fun x => PresheafOfModules.naturality_apply f p x

end

section
variable (R)

private def zeroAt (X : (Index R)ᵒᵖ) : (Index R)ᵒᵖ := op ⟨X.unop.chart, ⦋0⦌⟩

private def vertexArrow (X : (Index R)ᵒᵖ) (i : Fin (X.unop.a.len + 1)) :
    zeroAt R X ⟶ X := (Index.degMap R X.unop.chart (SimplexCategory.const ⦋0⦌ X.unop.a i)).op

private def edgeArrow (X : (Index R)ᵒᵖ) (i : Fin (X.unop.a.len + 1)) :
    op (⟨X.unop.chart, ⦋1⦌⟩ : Index R) ⟶ X :=
  (Index.degMap R X.unop.chart (SimplexCategory.mkOfLe 0 i (Fin.zero_le i))).op

private theorem vertex_self (c : Chart R) :
    vertexArrow R (op ⟨c, ⦋0⦌⟩) 0 = 𝟙 (op (⟨c, ⦋0⦌⟩ : Index R)) := by
  apply Quiver.Hom.unop_inj
  exact Index.Hom.ext rfl (SimplexCategory.const_eq_id)

private theorem vertex_edge_comp (X : (Index R)ᵒᵖ) (i : Fin (X.unop.a.len + 1)) :
    vertexArrow R (op ⟨X.unop.chart, ⦋1⦌⟩) 0 ≫ edgeArrow R X i = vertexArrow R X 0 ∧
    vertexArrow R (op ⟨X.unop.chart, ⦋1⦌⟩) 1 ≫ edgeArrow R X i = vertexArrow R X i := by
  constructor <;> apply Quiver.Hom.unop_inj <;> exact Index.Hom.ext (Category.id_comp _) rfl

private theorem vertex_arrow_comp {X Y : (Index R)ᵒᵖ} (g : X ⟶ Y) (i : Fin (X.unop.a.len + 1)) :
    vertexArrow R X i ≫ g =
    (chartIncl R).op.map g.unop.chart.op ≫ vertexArrow R Y (g.unop.θ.toOrderHom i) := by
  apply Quiver.Hom.unop_inj
  exact Index.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.id_comp _).symm.trans (Category.id_comp _))
end

section

/-- A morphism compatible with the two vertices. -/
structure Map (X Y : CrystalCategory O) where
  hom : (restrictDegreeZero O).obj X.obj ⟶ (restrictDegreeZero O).obj Y.obj
  comm : ∀ c : Chart R,
    pullMap (B := row O c) 1 (hom.app (op c)) ≫ (epsilon Y c).hom =
      (epsilon X c).hom ≫ pullMap (B := row O c) 0 (hom.app (op c))

private theorem edge_compat_exists (X Y : CrystalCategory O)
    (φ : Map X Y) (c : Chart R) :
    ∃ χ : X.obj.obj (op ⟨c, ⦋1⦌⟩) ⟶ Y.obj.obj (op ⟨c, ⦋1⦌⟩),
      compatible O (vertexArrow R (op ⟨c, ⦋1⦌⟩) 0)
        (φ.hom.app (op c)) χ ∧
      compatible O (vertexArrow R (op ⟨c, ⦋1⦌⟩) 1)
        (φ.hom.app (op c)) χ := by
  obtain ⟨χ, hχ⟩ := compatible_exists O X.2.1 Y.2.1
    (vertexArrow R (op ⟨c, ⦋1⦌⟩) 0) (φ.hom.app (op c))
  refine ⟨χ, hχ, (compatible_iff O X.2.1 Y.2.1 _ _ _).mpr ?_⟩
  have h0 : (vertex X c (0 : Fin 2)).hom ≫ χ =
      pullMap (B := row O c) 0 (φ.hom.app (op c)) ≫ (vertex Y c (0 : Fin 2)).hom :=
    (compatible_iff O X.2.1 Y.2.1 _ _ _).mp hχ
  have h1 : pullMap (B := row O c) 1 (φ.hom.app (op c)) ≫ (epsilon Y c).hom =
      (epsilon X c).hom ≫ pullMap (B := row O c) 0 (φ.hom.app (op c)) := φ.comm c
  change (vertex X c (1 : Fin 2)).hom ≫ χ =
    pullMap (B := row O c) 1 (φ.hom.app (op c)) ≫ (vertex Y c (1 : Fin 2)).hom
  exact (congrArg (· ≫ χ) (epsilon_vertex X c).symm).trans
    ((Category.assoc _ _ _).trans ((congrArg ((epsilon X c).hom ≫ ·) h0).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (vertex Y c (0 : Fin 2)).hom) h1.symm).trans
        ((Category.assoc _ _ _).trans (congrArg (pullMap (B := row O c) 1
          (φ.hom.app (op c)) ≫ ·) (epsilon_vertex Y c)))))))

theorem unique_lift (X Y : CrystalCategory O)
    (φ : Map X Y) : ∃! t : X ⟶ Y, (restrictDegreeZero O).map t.hom = φ.hom := by
  have hex (Z : (Index R)ᵒᵖ) := compatible_exists O X.2.1 Y.2.1
    (vertexArrow R Z 0) (φ.hom.app (op Z.unop.chart))
  let t : ∀ Z, X.obj.obj Z ⟶ Y.obj.obj Z := fun Z => (hex Z).choose
  have ht (Z : (Index R)ᵒᵖ) : compatible O (vertexArrow R Z 0)
      (φ.hom.app (op Z.unop.chart)) (t Z) := (hex Z).choose_spec
  have hv (Z : (Index R)ᵒᵖ) (i : Fin (Z.unop.a.len + 1)) :
      compatible O (vertexArrow R Z i)
        (φ.hom.app (op Z.unop.chart)) (t Z) := by
    obtain ⟨χ, h0, h1⟩ := edge_compat_exists X Y φ Z.unop.chart
    obtain ⟨ω, hω⟩ := compatible_exists O X.2.1 Y.2.1 (edgeArrow R Z i) χ
    have he := vertex_edge_comp R Z i
    have e : ω = t Z := compatible_unique O X.2.1 Y.2.1 (vertexArrow R Z 0)
      (compatible_congr _ he.1 (compatible_trans _ h0 hω)) (ht Z)
    rw [← e]
    exact compatible_congr _ he.2 (compatible_trans _ h1 hω)
  have hnat {Z W : (Index R)ᵒᵖ} (g : Z ⟶ W) :
      compatible O g (t Z) (t W) := by
    obtain ⟨ω, hω⟩ := compatible_exists O X.2.1 Y.2.1 g (t Z)
    have h1 := compatible_trans _ (ht Z) hω
    have hh : compatible O ((chartIncl R).op.map g.unop.chart.op)
        (φ.hom.app (op Z.unop.chart)) (φ.hom.app (op W.unop.chart)) :=
      compatible_of_hom ((chartIncl R).op ⋙ O) φ.hom g.unop.chart.op
    have h2 := compatible_trans _ hh (hv W (g.unop.θ.toOrderHom 0))
    have e : ω = t W := compatible_unique O X.2.1 Y.2.1 _ h1
      (compatible_congr _ (vertex_arrow_comp R g 0).symm h2)
    rw [← e]
    exact hω
  let T : X ⟶ Y := ObjectProperty.homMk
    { app := t
      naturality g := ModuleCat.hom_ext (LinearMap.ext (hnat g)) }
  have hT : (restrictDegreeZero O).map T.hom = φ.hom := by
    apply PresheafOfModules.hom_ext
    intro c
    exact compatible_unique O X.2.1 Y.2.1 (vertexArrow R (op ⟨c.unop, ⦋0⦌⟩) 0)
      (ht _) (compatible_congr _ (vertex_self R c.unop).symm (compatible_id _ _))
  refine ⟨T, hT, fun T' hT' => ?_⟩
  apply ObjectProperty.hom_ext
  apply PresheafOfModules.hom_ext
  intro Z
  have hZ : T'.hom.app (zeroAt R Z) = φ.hom.app (op Z.unop.chart) :=
    congrArg (fun f => f.app (op Z.unop.chart)) hT'
  exact compatible_unique O X.2.1 Y.2.1 _
    (hZ ▸ compatible_of_hom O T'.hom (vertexArrow R Z 0)) (ht Z)
end
-- The following scalar-extension and edge-pair calculations adapt the Part II
-- reconstruction in UncompletedCrystals.SiteCrystals to the chart diagram of Part I.
open Masullo.ADIV Masullo.PartII.Chapter2
open scoped TensorProduct
section
variable {S T U : Type} [CommRing S] [CommRing T] [CommRing U]
private def scalarComp (f : S →+* T) (g : T →+* U) (h : S →+* U)
    (w : g.comp f = h) (M : ModuleCat.{0} S) :
    (extendScalars h).obj M ≅ (extendScalars g).obj ((extendScalars f).obj M) :=
  eqToIso (congrArg (fun z => (extendScalars z).obj M) w.symm) ≪≫
    (extendScalarsComp f g).app M

private theorem scalarComp_generator (f : S →+* T) (g : T →+* U) (h : S →+* U)
    (w : g.comp f = h) {M : ModuleCat.{0} S} (x : M) :
    (scalarComp f g h w M).hom (ChartDescent.gen h x) =
      gen g (ChartDescent.gen f x) := by
  subst h
  simp only [scalarComp, eqToIso_refl, Iso.refl_trans]
  exact extendScalarsComp_hom_app_one_tmul f g M x

end
section ScalarExtension

variable {S T U : Type} [CommRing S] [CommRing T] [CommRing U]
    {L : ModuleCat.{0} S} {M : ModuleCat.{0} T} {N : ModuleCat.{0} U}

/-- A function exhibiting its target as the indicated extension of scalars. -/
private def BaseMap (p : S →+* T) (a : L → M) : Prop :=
  ∃ e : (extendScalars p).obj L ≅ M, ∀ x, e.hom (ChartDescent.gen p x) = a x

private theorem BaseMap.congr {p q : S →+* T} {a : L → M}
    (ha : BaseMap p a) (h : p = q) : BaseMap q a := h ▸ ha

private theorem BaseMap.gen (p : S →+* T) (L : ModuleCat.{0} S) :
    BaseMap p (ChartDescent.gen p (M := L)) :=
  ⟨Iso.refl _, fun _ => rfl⟩

private theorem BaseMap.id (p : S →+* S) (h : p = RingHom.id _) (L : ModuleCat.{0} S) :
    BaseMap p (fun x : L => x) := by
  subst p
  exact ⟨(extendScalarsId S).app L, extendScalarsId_hom_app_one_tmul L⟩

private theorem BaseMap.comp {p : S →+* T} {s : T →+* U} {q : S →+* U}
    {a : L → M} {b : M → N} (ha : BaseMap p a) (hb : BaseMap s b) (h : s.comp p = q) :
    BaseMap q (fun x => b (a x)) := by
  obtain ⟨e, he⟩ := ha
  obtain ⟨d, hd⟩ := hb
  refine ⟨scalarComp p s q h L ≪≫ (extendScalars s).mapIso e ≪≫ d, fun x => ?_⟩
  simp only [Iso.trans_hom, Functor.mapIso_hom, ModuleCat.comp_apply, scalarComp_generator,
    map_gen, he, hd]

private theorem BaseMap.factor {p : S →+* T} (s : T →+* U) {q : S →+* U}
    {a : L → M} {b : L → N} (ha : BaseMap p a) (hb : BaseMap q b) (h : s.comp p = q) :
    ∃ c : M → N, BaseMap s c ∧ ∀ x, c (a x) = b x := by
  obtain ⟨e, he⟩ := ha
  obtain ⟨d, hd⟩ := hb
  let i := scalarComp p s q h L ≪≫ (extendScalars s).mapIso e
  let j := i.symm ≪≫ d
  refine ⟨fun y => j.hom (ChartDescent.gen s y), ⟨j, fun _ => rfl⟩, fun x => ?_⟩
  have hi : i.hom (ChartDescent.gen q x) = ChartDescent.gen s (a x) := by
    simp only [i, Iso.trans_hom, Functor.mapIso_hom, ModuleCat.comp_apply, scalarComp_generator,
      map_gen, he]
  dsimp only
  rw [← hi, ← ModuleCat.comp_apply, show i.hom ≫ j.hom = d.hom from i.hom_inv_id_assoc _, hd]

private theorem BaseMap.ext {p : S →+* T} {s : T →+* U}
    {a : L → M} {b c : M → N} (ha : BaseMap p a)
    (hb : BaseMap s b) (hc : BaseMap s c)
    (h : ∀ x, b (a x) = c (a x)) : b = c := by
  obtain ⟨e, he⟩ := ha
  obtain ⟨d, hd⟩ := hb
  obtain ⟨i, hi⟩ := hc
  have hdi : d.hom = i.hom := by
    rw [← cancel_epi ((extendScalars s).map e.hom)]
    apply gen_ext₂
    intro x
    simp only [ModuleCat.comp_apply, map_gen, he, hd, hi, h]
  funext y
  rw [← hd, ← hi, hdi]

private theorem finiteProjective_extension (p : S →+* T) (L : ModuleCat.{0} S)
    (h : Module.Finite S L ∧ Module.Projective S L) :
    Module.Finite T ((extendScalars p).obj L) ∧ Module.Projective T ((extendScalars p).obj L) := by
  let := p.toAlgebra
  obtain ⟨_, _⟩ := h
  exact ⟨inferInstanceAs (Module.Finite T (TensorProduct S T L)),
    inferInstanceAs (Module.Projective T (TensorProduct S T L))⟩

end ScalarExtension

section EdgePairs

variable {S T U V : Type} [CommRing S] [CommRing T] [CommRing U] [CommRing V]
    {L : ModuleCat.{0} S} {N : ModuleCat.{0} U} {p₀ p₁ : S →+* T}
    {E : (extendScalars p₁).obj L ≅ (extendScalars p₀).obj L}

/-- The two maps from a vertex module into a common module are related by
the edge if they are induced by one base change from the edge module. -/
private def EdgePair (ε : (extendScalars p₁).obj L ≅ (extendScalars p₀).obj L)
    (t : T →+* U) (a b : L → N) : Prop :=
  ∃ d : (extendScalars p₀).obj L → N, BaseMap t d ∧
    (∀ x, d (ChartDescent.gen p₀ x) = a x) ∧ (∀ x, d (ε.hom (ChartDescent.gen p₁ x)) = b x)

private theorem EdgePair.congr {t t' : T →+* U} {a b a' b' : L → N}
    (h : EdgePair E t a b) (ht : t = t') (ha : ∀ x, a x = a' x) (hb : ∀ x, b x = b' x) :
    EdgePair E t' a' b' := by
  rw [← ht, ← funext ha, ← funext hb]
  exact h

private theorem EdgePair.unique {t : T →+* U} {a b a' b' : L → N}
    (h : EdgePair E t a b) (h' : EdgePair E t a' b') (h₀ : ∀ x, a x = a' x) :
    ∀ x, b x = b' x := by
  obtain ⟨d, hd, ha, hb⟩ := h
  obtain ⟨d', hd', ha', hb'⟩ := h'
  have he := (BaseMap.gen p₀ L).ext hd hd' fun x => (ha x).trans ((h₀ x).trans (ha' x).symm)
  subst d'
  exact fun x => (hb x).symm.trans (hb' x)

private theorem EdgePair.post {t : T →+* U} {s : U →+* V} {q : T →+* V}
    {a b : L → N} {P : ModuleCat.{0} V} {c : N → P}
    (h : EdgePair E t a b) (hc : BaseMap s c) (w : s.comp t = q) :
    EdgePair E q (fun x => c (a x)) (fun x => c (b x)) := by
  obtain ⟨d, hd, ha, hb⟩ := h
  exact ⟨_, hd.comp hc w, fun x => congrArg c (ha x), fun x => congrArg c (hb x)⟩

/-- A semilinear map from a scalar extension is cartesian if its composite
with the generator map exhibits the target as the composite scalar extension. -/
private theorem base_of_square {p : S →+* T} {s : T →+* V} {q : S →+* V}
    {P : ModuleCat.{0} V} (d : Pull p L →ₛₗ[s] P)
    (hb : BaseMap q (fun x => d (pullGen p L x))) (w : s.comp p = q) :
    BaseMap s (fun x => d x) := by
  obtain ⟨e, he⟩ := hb
  let i := scalarComp p s q w L
  let j := i.symm ≪≫ e
  refine ⟨j, ?_⟩
  have h : j.hom = pullLift s d := by
    apply (cancel_epi i.hom).mp
    apply gen_ext
    intro x
    have hi : i.hom (ChartDescent.gen q x) = pullGen s (Pull p L) (pullGen p L x) :=
      scalarComp_generator p s q w x
    refine (congrArg (fun f => f (ChartDescent.gen q x))
      (show i.hom ≫ j.hom = e.hom from i.hom_inv_id_assoc _)).trans ((he x).trans ?_)
    exact ((congrArg (pullLift s d) hi).trans (pullLift_gen s d _)).symm
  intro x
  exact (congrArg (fun f => f (ChartDescent.gen s x)) h).trans (pullLift_gen s d x)

private theorem edgePair_pull (t : T →+* U) (q₁ q₀ : S →+* U)
    (w₁ : t.comp p₁ = q₁) (w₀ : t.comp p₀ = q₀)
    (ε : (extendScalars p₁).obj L ≅ (extendScalars p₀).obj L) :
    BaseMap q₁ (fun x => edgePull t w₀ w₁ ε.hom (ChartDescent.gen q₁ x)) ∧
    EdgePair ε t (ChartDescent.gen q₀)
      (fun x => edgePull t w₀ w₁ ε.hom (ChartDescent.gen q₁ x)) := by
  let d := pullBase t w₀ L
  have hd : BaseMap t (fun x => d x) :=
    base_of_square d ⟨Iso.refl _, fun x => (pullBase_gen t w₀ L x).symm⟩ w₀
  have h₁ : BaseMap p₁ (fun x => ε.hom (ChartDescent.gen p₁ x)) := ⟨ε, fun _ => rfl⟩
  refine ⟨?_, _, hd, pullBase_gen t w₀ L, fun x => (edgePull_gen t w₀ w₁ ε.hom x).symm⟩
  have h := h₁.comp hd w₁
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun x => (he x).trans (edgePull_gen t w₀ w₁ ε.hom x).symm⟩

private theorem edgePair_exists (t : T →+* U) {q₀ q₁ : S →+* U}
    (w₀ : t.comp p₀ = q₀) (w₁ : t.comp p₁ = q₁)
    (ε : (extendScalars p₁).obj L ≅ (extendScalars p₀).obj L)
    {a : L → N} (ha : BaseMap q₀ a) :
    ∃ b : L → N, BaseMap q₁ b ∧ EdgePair ε t a b := by
  obtain ⟨d, hd, e⟩ := (BaseMap.gen p₀ L).factor t ha w₀
  have h₁ : BaseMap p₁ (fun x => ε.hom (ChartDescent.gen p₁ x)) := ⟨ε, fun _ => rfl⟩
  exact ⟨_, h₁.comp hd w₁, d, hd, e, fun _ => rfl⟩

private theorem pairs_of_cocycle
    (t₀ t₁ t₂ : T →+* U) (q₀ q₁ q₂ : S →+* U)
    (ε : (extendScalars p₁).obj L ≅ (extendScalars p₀).obj L)
    (h₀₂ : t₀.comp p₁ = q₂) (h₀₁ : t₀.comp p₀ = q₁)
    (h₂₁ : t₂.comp p₁ = q₁) (h₂₀ : t₂.comp p₀ = q₀)
    (h₁₂ : t₁.comp p₁ = q₂) (h₁₀ : t₁.comp p₀ = q₀)
    (law : edgePull t₀ h₀₁ h₀₂ ε.hom ≫ edgePull t₂ h₂₀ h₂₁ ε.hom =
      edgePull t₁ h₁₀ h₁₂ ε.hom) :
    ∃ b c : L → (extendScalars q₀).obj L,
      EdgePair ε t₂ (ChartDescent.gen q₀) b ∧
      EdgePair ε t₁ (ChartDescent.gen q₀) c ∧ EdgePair ε t₀ b c := by
  obtain ⟨ha, a⟩ := edgePair_pull t₂ q₁ q₀ h₂₁ h₂₀ ε
  obtain ⟨_, b⟩ := edgePair_pull t₁ q₂ q₀ h₁₂ h₁₀ ε
  refine ⟨_, _, a, b, ?_⟩
  let d := (edgePull t₂ h₂₀ h₂₁ ε.hom).hom.comp (pullBase t₀ h₀₁ L)
  have hd : BaseMap t₀ (fun x => d x) := by
    refine base_of_square d ?_ h₀₁
    simp only [d, LinearMap.comp_apply, pullBase_gen]
    exact ha
  refine ⟨_, hd, fun x => congrArg (edgePull t₂ h₂₀ h₂₁ ε.hom) (pullBase_gen t₀ h₀₁ L x), ?_⟩
  intro x
  exact (congrArg (edgePull t₂ h₂₀ h₂₁ ε.hom) (edgePull_gen t₀ h₀₁ h₀₂ ε.hom x).symm).trans
    (congrArg (fun f => f.hom (ChartDescent.gen q₂ x)) law)

end EdgePairs

section Assembly

variable {C : Type} [SmallCategory C] (F : Cᵒᵖ ⥤ CommRingCat.{0})
    (A : ∀ X, ModuleCat.{0} (F.obj X)) (f : ∀ {X Y : Cᵒᵖ}, (X ⟶ Y) → A X → A Y)

private def assembleMap
    (hf : ∀ {X Y : Cᵒᵖ} (g : X ⟶ Y), BaseMap (F.map g).hom (f g)) {X Y : Cᵒᵖ} (g : X ⟶ Y) :
    A X ⟶ (restrictScalars (F.map g).hom).obj (A Y) :=
  (extendRestrictScalarsAdj (F.map g).hom).homEquiv _ _ (hf g).choose.hom

private theorem assembleMap_apply
    (hf : ∀ {X Y : Cᵒᵖ} (g : X ⟶ Y), BaseMap (F.map g).hom (f g)) {X Y : Cᵒᵖ} (g : X ⟶ Y) (x : A X) :
    assembleMap F A f hf g x = f g x := (hf g).choose_spec x

private def assemble (hf : ∀ {X Y : Cᵒᵖ} (g : X ⟶ Y), BaseMap (F.map g).hom (f g))
    (hid : ∀ X (x : A X), f (𝟙 X) x = x)
    (hcomp : ∀ {X Y Z : Cᵒᵖ} (g : X ⟶ Y) (h : Y ⟶ Z) (x : A X), f (g ≫ h) x = f h (f g x)) :
    PresheafOfModules.{0} (F ⋙ forget₂ _ RingCat) where
  obj := A
  map := assembleMap F A f hf
  map_id X := ModuleCat.hom_ext (LinearMap.ext fun x =>
    (assembleMap_apply F A f hf (𝟙 X) x).trans (hid X x))
  map_comp g h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change assembleMap F A f hf (g ≫ h) x =
      assembleMap F A f hf h (assembleMap F A f hf g x)
    rw [assembleMap_apply, assembleMap_apply, assembleMap_apply, hcomp]

private theorem assemble_cartesian
    (hf : ∀ {X Y : Cᵒᵖ} (g : X ⟶ Y), BaseMap (F.map g).hom (f g))
    (hid : ∀ X (x : A X), f (𝟙 X) x = x)
    (hcomp : ∀ {X Y Z : Cᵒᵖ} (g : X ⟶ Y) (h : Y ⟶ Z) (x : A X), f (g ≫ h) x = f h (f g x))
    (hA : ∀ X, Module.Finite (F.obj X) (A X) ∧ Module.Projective (F.obj X) (A X)) :
    finiteCartesian F (assemble F A f hf hid hcomp) := by
  refine ⟨fun {X Y} g => ?_, hA⟩
  have he : Masullo.ADIV.chartPullback F (assemble F A f hf hid hcomp) g = (hf g).choose.hom := by
    apply gen_ext
    intro x
    exact (chartPullback_one_tmul _ _ g x).trans
      ((assembleMap_apply F A f hf g x).trans ((hf g).choose_spec x).symm)
  rw [← Masullo.ADIV.chartPullback_eq, he]
  exact (hf g).choose.isIso_hom

private theorem baseMap_of_cartesian (M : PresheafOfModules.{0} (F ⋙ forget₂ _ RingCat))
    (hM : finiteCartesian F M) {X Y : Cᵒᵖ} (g : X ⟶ Y) :
    BaseMap (F.map g).hom (fun x : M.obj X => (M.map g x : M.obj Y)) := by
  exact ⟨cartIso hM.1 g, cart_gen hM.1 g⟩

end Assembly

section BaseIso

variable {S : Type} [CommRing S]

private theorem BaseMap.iso {L M : ModuleCat.{0} S} {p : S →+* S}
    {a : L → M} (ha : BaseMap p a) (hp : p = RingHom.id _) :
    ∃ e : L ≅ M, ∀ x, e.hom x = a x := by
  subst p
  obtain ⟨e, he⟩ := ha
  exact ⟨((extendScalarsId S).app L).symm ≪≫ e, he⟩

private theorem iso_of_baseMaps {C : Type} [SmallCategory C] (F : Cᵒᵖ ⥤ CommRingCat.{0})
    (M N : PresheafOfModules.{0} (F ⋙ forget₂ _ RingCat)) (v : ∀ i, M.obj i → N.obj i)
    (hv : ∀ i, BaseMap (RingHom.id (F.obj i)) (v i))
    (hr : ∀ {i j : Cᵒᵖ} (g : i ⟶ j) x, N.map g (v i x) = v j (M.map g x)) :
    ∃ e : M ≅ N, ∀ i x, e.hom.app i x = v i x := by
  choose e he using fun i => (hv i).iso rfl
  refine ⟨PresheafOfModules.isoMk e ?_, he⟩
  intro i j g
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (he j (M.map g x)).trans ((hr g x).symm.trans (congrArg (N.map g) (he i x).symm))

end BaseIso


section
variable (O) (S : Data O)
local notation "ρ" f:max => CommRingCat.Hom.hom (CategoryTheory.Functor.map O f)
local notation "L" c:max => PresheafOfModules.obj S.M (op c)

private theorem scalar_triangle {X Y Z : (Index R)ᵒᵖ} {f : X ⟶ Y} {g : Y ⟶ Z}
    {h : X ⟶ Z} (w : f ≫ g = h) : (ρ g).comp (ρ f) = ρ h := by
  rw [← w, Functor.map_comp]
  rfl

private theorem scalar_self {X : (Index R)ᵒᵖ} {g : X ⟶ X} (h : g = 𝟙 _) :
    ρ g = RingHom.id _ := by
  exact (congrArg (fun k => (O.map k).hom) h).trans
    (congrArg CommRingCat.Hom.hom (O.map_id X))

variable (R)
private def edgeBetween (X : (Index R)ᵒᵖ) (i j : Fin (X.unop.a.len + 1)) (h : i ≤ j) :
    op (⟨X.unop.chart, ⦋1⦌⟩ : Index R) ⟶ X :=
  (Index.degMap R X.unop.chart (SimplexCategory.mkOfLe i j h)).op

private def tripleTo (X : (Index R)ᵒᵖ) (i j : Fin (X.unop.a.len + 1)) (h : i ≤ j) :
    op (⟨X.unop.chart, ⦋2⦌⟩ : Index R) ⟶ X :=
  (Index.degMap R X.unop.chart (SimplexCategory.mkOfLeComp 0 i j (Fin.zero_le _) h)).op

private def faceTo (c : Chart R) (k : Fin 3) :=
  (Index.degMap R c (SimplexCategory.δ (n := 1) k)).op

private theorem faceTo_tripleTo (X : (Index R)ᵒᵖ) (i j : Fin (X.unop.a.len + 1)) (h : i ≤ j) :
    faceTo R X.unop.chart 2 ≫ tripleTo R X i j h = edgeArrow R X i ∧
    faceTo R X.unop.chart 1 ≫ tripleTo R X i j h = edgeArrow R X j ∧
    faceTo R X.unop.chart 0 ≫ tripleTo R X i j h = edgeBetween R X i j h := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    apply Quiver.Hom.unop_inj
    exact Index.Hom.ext (Category.id_comp _) (SimplexCategory.Hom.ext_one_left _ _ rfl rfl)

private theorem edgePull_along {B : SimplexCategory ⥤ CommRingCat.{0}}
    {M : ModuleCat.{0} (B.obj ⦋0⦌)} (ε : pull B (1 : Fin 2) M ≅ pull B (0 : Fin 2) M)
    (θ : ⦋1⦌ ⟶ ⦋2⦌) :
    let h (i : Fin 2) : (B.map θ).hom.comp (B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).hom =
      (B.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (θ.toOrderHom i))).hom := by
        rw [← CommRingCat.hom_comp, ← Functor.map_comp]
        rfl
    edgePull (B.map θ).hom (h 0) (h 1) ε.hom = (stratAlong B ε θ).hom := by
  intro h
  let p₀ := B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
  let p₁ := B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
  let t := B.map θ
  let q₀ := B.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (θ.toOrderHom 0))
  let q₁ := B.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (θ.toOrderHom 1))
  have w₀ : p₀ ≫ t = q₀ := by rw [← B.map_comp]; rfl
  have w₁ : p₁ ≫ t = q₁ := by rw [← B.map_comp]; rfl
  apply gen_ext q₁.hom
  intro x
  have hbase : pullBase t.hom (h 0) M =
      (pullComp p₀ t q₀ w₀ M).hom.hom.comp
        (pullGen t.hom ((extendScalars p₀.hom).obj M)) := by
    apply pull_semilinear_ext
    intro y
    exact (pullBase_gen t.hom (h 0) M y).trans (comp_gen_hom p₀ t q₀ w₀ M y).symm
  have e := (edgePull_gen t.hom (h 0) (h 1) ε.hom x).trans
    (congrArg (fun k => k (ε.hom (ChartDescent.gen p₁.hom x))) hbase)
  exact e.trans (((congrArg (fun a => (pullComp p₀ t q₀ w₀ M).hom
    ((extendScalars t.hom).map ε.hom a)) (comp_gen p₁ t q₁ w₁ M x)).trans
      (congrArg (pullComp p₀ t q₀ w₀ M).hom (map_gen t.hom ε.hom (ChartDescent.gen p₁.hom x)))).symm)

variable {R}
private theorem triple_pairs (c : Chart R) :
    let p := ρ (vertexArrow R (op ⟨c, ⦋2⦌⟩) 0)
    let a := ChartDescent.gen p (M := L c)
    ∃ b d : L c → (extendScalars p).obj (L c),
      EdgePair (S.strat c).ε (ρ (faceTo R c 2)) a b ∧
      EdgePair (S.strat c).ε (ρ (faceTo R c 1)) a d ∧
      EdgePair (S.strat c).ε (ρ (faceTo R c 0)) b d := by
  let B := row O c
  let ε := (S.strat c).ε
  let p (i : Fin 3) := (B.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ i)).hom
  let t (i : Fin 3) := (B.map (SimplexCategory.δ (n := 1) i)).hom
  have h (i : Fin 3) (j : Fin 2) :
      (t i).comp (B.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)).hom =
        p ((SimplexCategory.δ (n := 1) i).toOrderHom j) := by
    dsimp only [p, t]
    rw [← CommRingCat.hom_comp, ← B.map_comp]
    rfl
  have law : (edgePull (t 0) (h 0 0) (h 0 1) ε.hom) ≫
      (edgePull (t 2) (h 2 0) (h 2 1) ε.hom) = edgePull (t 1) (h 1 0) (h 1 1) ε.hom := by
    have e0 := edgePull_along ε (SimplexCategory.δ (0 : Fin 3))
    have e1 := edgePull_along ε (SimplexCategory.δ (1 : Fin 3))
    have e2 := edgePull_along ε (SimplexCategory.δ (2 : Fin 3))
    have hc := (S.strat c).cocycle
    have hc' : (stratAlong B ε (SimplexCategory.δ (0 : Fin 3))).hom ≫
        (stratAlong B ε (SimplexCategory.δ (2 : Fin 3))).hom =
          (stratAlong B ε (SimplexCategory.δ (1 : Fin 3))).hom := by
      have h12 : (stratEps12 B ε).hom = (stratAlong B ε (SimplexCategory.δ (0 : Fin 3))).hom := by
        change (Iso.refl _ ≪≫ stratAlong B ε (SimplexCategory.δ (0 : Fin 3)) ≪≫ Iso.refl _).hom = _
        rw [Iso.refl_trans, Iso.trans_refl]
      have h01 : (stratEps01 B ε).hom = (stratAlong B ε (SimplexCategory.δ (2 : Fin 3))).hom := by
        change (Iso.refl _ ≪≫ stratAlong B ε (SimplexCategory.δ (2 : Fin 3)) ≪≫ Iso.refl _).hom = _
        rw [Iso.refl_trans, Iso.trans_refl]
      have h02 : (stratEps02 B ε).hom = (stratAlong B ε (SimplexCategory.δ (1 : Fin 3))).hom := by
        change (Iso.refl _ ≪≫ stratAlong B ε (SimplexCategory.δ (1 : Fin 3)) ≪≫ Iso.refl _).hom = _
        rw [Iso.refl_trans, Iso.trans_refl]
      exact (congrArg₂ (· ≫ ·) h12 h01).symm.trans (hc.trans h02)
    exact (congrArg₂ (· ≫ ·) e0 e2).trans (hc'.trans e1.symm)
  exact pairs_of_cocycle (t 0) (t 1) (t 2) (p 0) (p 1) (p 2) ε
    (h 0 1) (h 0 0) (h 2 1) (h 2 0) (h 1 1) (h 1 0) law

private def simplexModule (X : (Index R)ᵒᵖ) : ModuleCat.{0} (O.obj X) :=
  (extendScalars (ρ (vertexArrow R X 0))).obj (L X.unop.chart)

private theorem vertex_maps (X : (Index R)ᵒᵖ) :
    ∃ v : Fin (X.unop.a.len + 1) → L X.unop.chart → simplexModule O S X,
      (∀ i, BaseMap (ρ (vertexArrow R X i)) (v i)) ∧
      ∀ i j (h : i ≤ j), EdgePair (S.strat X.unop.chart).ε
        (ρ (edgeBetween R X i j h)) (v i) (v j) := by
  let c := X.unop.chart
  let p := ρ (vertexArrow R X 0)
  have hex (i : Fin (X.unop.a.len + 1)) :
      ∃ b : L c → simplexModule O S X,
        BaseMap (ρ (vertexArrow R X i)) b ∧
        EdgePair (S.strat c).ε (ρ (edgeArrow R X i)) (ChartDescent.gen p) b :=
    edgePair_exists (ρ (edgeArrow R X i))
      (scalar_triangle O (vertex_edge_comp R X i).1)
      (scalar_triangle O (vertex_edge_comp R X i).2)
      (S.strat c).ε (BaseMap.gen p (L c))
  choose v hv hw using hex
  refine ⟨v, hv, fun i j h => ?_⟩
  let q := ρ (vertexArrow R (op ⟨c, ⦋2⦌⟩) 0)
  let t := ρ (tripleTo R X i j h)
  obtain ⟨d, hd, he⟩ := (BaseMap.gen q (L c)).factor t (BaseMap.gen p (L c))
    (scalar_triangle O (f := vertexArrow R (op ⟨c, ⦋2⦌⟩) 0) (g := tripleTo R X i j h)
      (h := vertexArrow R X 0) (by
        apply Quiver.Hom.unop_inj
        exact Index.Hom.ext (Category.id_comp _) rfl))
  obtain ⟨b, d', hb, hc, hbc⟩ := triple_pairs O S c
  obtain ⟨fi, fj, fij⟩ := faceTo_tripleTo R X i j h
  have hi := (hb.post hd (scalar_triangle O fi)).unique (hw i) he
  have hj := (hc.post hd (scalar_triangle O fj)).unique (hw j) he
  exact (hbc.post hd (scalar_triangle O fij)).congr rfl hi hj

private theorem chart_pair {c c' : Chart R} (f : c ⟶ c') :
    EdgePair (S.strat c').ε (ρ (Index.chartMap R f ⦋1⦌).op)
      (fun x => ChartDescent.gen ((row O c).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).hom
        (S.M.map f.op x : L c))
      (fun x => (S.strat c).ε.hom (ChartDescent.gen
        ((row O c).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom (S.M.map f.op x : L c))) := by
  let α := rowMap O f
  let p := cartIso S.cart.1 f.op
  let d (i : Fin 2) := pullSwap α (M' := L c') i ≪≫ pullMapIso (B := row O c) i p
  let t := (α.app ⦋1⦌).hom
  let a : (extendScalars ((row O c').map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).hom).obj
      (L c') → pull (row O c) 0 (L c) := fun y => (d 0).hom (ChartDescent.gen t y)
  have hgen (i : Fin 2) (x : L c') :
      (d i).hom (ChartDescent.gen t (ChartDescent.gen
        ((row O c').map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).hom x)) =
        ChartDescent.gen ((row O c).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).hom
          (S.M.map f.op x : L c) := by
    exact (congrArg (pullMap (B := row O c) i p.hom) (swap_gen α i x)).trans
      ((map_gen _ p.hom _).trans (congrArg (ChartDescent.gen _) (cart_gen S.cart.1 f.op x)))
  refine ⟨a, ⟨d 0, fun _ => rfl⟩, hgen 0, fun x => ?_⟩
  have hn := congrArg (fun k => k (ChartDescent.gen t (ChartDescent.gen
    ((row O c').map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom x))) (S.natural f)
  exact (congrArg (d 0).hom (map_gen t (S.strat c').ε.hom _)).symm.trans
    (hn.symm.trans (congrArg (S.strat c).ε.hom (hgen 1 x)))

variable (R) in
private theorem edgeArrow_comp {X Y : (Index R)ᵒᵖ} (g : X ⟶ Y)
    (i : Fin (X.unop.a.len + 1)) :
    let θ := g.unop.θ.toOrderHom
    edgeArrow R X i ≫ g = (Index.chartMap R g.unop.chart ⦋1⦌).op ≫
      edgeBetween R Y (θ 0) (θ i) (θ.monotone (Fin.zero_le _)) := by
  intro θ
  apply Quiver.Hom.unop_inj
  exact Index.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    (SimplexCategory.Hom.ext_one_left _ _ rfl rfl)

private theorem arrow_map
    (v : ∀ X : (Index R)ᵒᵖ, Fin (X.unop.a.len + 1) → L X.unop.chart → simplexModule O S X)
    (hv : ∀ X i, BaseMap (ρ (vertexArrow R X i)) (v X i))
    (hw : ∀ X i j (h : i ≤ j), EdgePair (N := simplexModule O S X) (S.strat X.unop.chart).ε
      (ρ (edgeBetween R X i j h)) (v X i) (v X j))
    {X Y : (Index R)ᵒᵖ} (g : X ⟶ Y) :
    ∃ f : simplexModule O S X → simplexModule O S Y, BaseMap (ρ g) f ∧
      ∀ i x, f (v X i x) = v Y (g.unop.θ.toOrderHom i) (S.M.map g.unop.chart.op x) := by
  let t := g.unop.chart
  let θ := g.unop.θ.toOrderHom
  have hm := (baseMap_of_cartesian ((chartIncl R).op ⋙ O) S.M S.cart t.op).comp (hv Y (θ 0))
    (q := ρ (vertexArrow R X 0 ≫ g)) (scalar_triangle O (vertex_arrow_comp R g 0).symm)
  obtain ⟨f, hf, h⟩ := (hv X 0).factor (ρ g) hm (scalar_triangle O rfl)
  refine ⟨f, hf, fun i => ?_⟩
  have h₁ := (hw X 0 i (Fin.zero_le _)).post hf (scalar_triangle O (edgeArrow_comp R g i))
  obtain ⟨d, hd, ha, hb⟩ := hw Y (θ 0) (θ i) (θ.monotone (Fin.zero_le _))
  have h₂ := (chart_pair O S t).post hd
    (scalar_triangle O (f := (Index.chartMap R t ⦋1⦌).op)
      (g := edgeBetween R Y (θ 0) (θ i) (θ.monotone (Fin.zero_le _))) rfl)
  exact fun x => (h₁.unique h₂ (fun y => (h y).trans (ha _).symm) x).trans (hb _)

private theorem diagram
    (v : ∀ X : (Index R)ᵒᵖ, Fin (X.unop.a.len + 1) → L X.unop.chart → simplexModule O S X)
    (hv : ∀ X i, BaseMap (ρ (vertexArrow R X i)) (v X i))
    (hw : ∀ X i j (h : i ≤ j), EdgePair (N := simplexModule O S X) (S.strat X.unop.chart).ε
      (ρ (edgeBetween R X i j h)) (v X i) (v X j)) :
    ∃ f : ∀ {X Y : (Index R)ᵒᵖ}, (X ⟶ Y) → simplexModule O S X → simplexModule O S Y,
      (∀ {X Y} (g : X ⟶ Y), BaseMap (ρ g) (f g)) ∧
      (∀ X x, f (𝟙 X) x = x) ∧
      (∀ {X Y Z} (g : X ⟶ Y) (h : Y ⟶ Z) x, f (g ≫ h) x = f h (f g x)) ∧
      ∀ {X Y} (g : X ⟶ Y) i x, f g (v X i x) =
        v Y (g.unop.θ.toOrderHom i) (S.M.map g.unop.chart.op x) := by
  have maps {X Y : (Index R)ᵒᵖ} (g : X ⟶ Y) := arrow_map O S v hv hw g
  let f {X Y : (Index R)ᵒᵖ} (g : X ⟶ Y) := (maps g).choose
  have hf {X Y : (Index R)ᵒᵖ} (g : X ⟶ Y) : BaseMap (ρ g) (f g) := (maps g).choose_spec.1
  have ht {X Y : (Index R)ᵒᵖ} (g : X ⟶ Y) i x : f g (v X i x) =
      v Y (g.unop.θ.toOrderHom i) (S.M.map g.unop.chart.op x) := (maps g).choose_spec.2 i x
  refine ⟨@f, @hf, ?_, ?_, @ht⟩
  · intro X x
    refine congrFun ((hv X 0).ext (hf (𝟙 X))
      (BaseMap.id _ (scalar_self O (g := 𝟙 X) rfl) _) ?_) x
    intro x
    exact (ht (𝟙 X) 0 x).trans (congrArg (v X 0) (S.M.map_id_apply _ x))
  · intro X Y Z g h y
    have hc := (hf g).comp (hf h) (scalar_triangle O (f := g) (g := h) (h := g ≫ h) rfl)
    refine congrFun ((hv X 0).ext (hf (g ≫ h)) hc ?_) y
    intro x
    let i := g.unop.θ.toOrderHom 0
    let j := h.unop.θ.toOrderHom i
    have w := congrArg (v Z j) (S.M.map_comp_apply g.unop.chart.op h.unop.chart.op x)
    exact (ht (g ≫ h) 0 x).trans (w.trans ((ht h i (S.M.map g.unop.chart.op x)).symm.trans
      (congrArg (f h) (ht g 0 x).symm)))

variable (R) in
private theorem edgeBetween_self (c : Chart R) :
    edgeBetween R (op ⟨c, ⦋1⦌⟩) 0 1 (Fin.zero_le _) = 𝟙 _ := by
  apply Quiver.Hom.unop_inj
  exact Index.Hom.ext rfl (SimplexCategory.Hom.ext_one_left _ _ rfl rfl)

private theorem cartesian_presentation :
    ∃ (X : CrystalCategory O) (v : ∀ Z : (Index R)ᵒᵖ, Fin (Z.unop.a.len + 1) → L Z.unop.chart → X.obj.obj Z),
      (∀ Z i, BaseMap (ρ (vertexArrow R Z i)) (v Z i)) ∧
      (∀ Z i j (h : i ≤ j), EdgePair (N := X.obj.obj Z) (S.strat Z.unop.chart).ε
        (ρ (edgeBetween R Z i j h)) (v Z i) (v Z j)) ∧
      ∀ {Z W} (g : Z ⟶ W) i x, X.obj.map g (v Z i x) =
        v W (g.unop.θ.toOrderHom i) (S.M.map g.unop.chart.op x) := by
  choose v hv hw using vertex_maps O S
  obtain ⟨f, hf, hid, hc, ht⟩ := diagram O S v hv hw
  let A := simplexModule O S
  let P := assemble O A (@f) (@hf) hid (@hc)
  have hP : finiteCartesian O P :=
    assemble_cartesian O A (@f) (@hf) hid (@hc) fun Z =>
      finiteProjective_extension (ρ (vertexArrow R Z 0)) _ (S.cart.2 (op Z.unop.chart))
  have hr {Z W : (Index R)ᵒᵖ} (g : Z ⟶ W) i x :
      P.map g (v Z i x) = v W (g.unop.θ.toOrderHom i) (S.M.map g.unop.chart.op x) :=
    (assembleMap_apply O A (@f) (@hf) g _).trans (ht g i x)
  exact ⟨⟨P, hP⟩, v, hv, hw, @hr⟩

end


section
variable {A B : CommRingCat.{0}} {M N : ModuleCat.{0} A} {P : ModuleCat.{0} B}
    {p₀ p₁ : A ⟶ B}

private theorem edge_pair_comm
    (ε : (extendScalars p₁.hom).obj M ≅ (extendScalars p₀.hom).obj M)
    (v₀ : (extendScalars p₀.hom).obj N ≅ P)
    (v₁ : (extendScalars p₁.hom).obj N ≅ P)
    (f : M ⟶ N)
    (h : EdgePair ε (RingHom.id B)
      (fun x => v₀.hom (ChartDescent.gen p₀.hom (f x)))
      (fun x => v₁.hom (ChartDescent.gen p₁.hom (f x)))) :
    (extendScalars p₁.hom).map f ≫ (v₁ ≪≫ v₀.symm).hom =
      ε.hom ≫ (extendScalars p₀.hom).map f := by
  obtain ⟨d, hd, h₀, h₁⟩ := h
  obtain ⟨e, he⟩ := hd.iso rfl
  have e₀ : e.hom = (extendScalars p₀.hom).map f ≫ v₀.hom := by
    apply gen_ext
    intro x
    exact (he _).trans ((h₀ x).trans (congrArg v₀.hom (map_gen p₀.hom f x)).symm)
  have e₁ : ε.hom ≫ e.hom = (extendScalars p₁.hom).map f ≫ v₁.hom := by
    apply gen_ext
    intro x
    exact (he _).trans ((h₁ x).trans (congrArg v₁.hom (map_gen p₁.hom f x)).symm)
  apply (cancel_mono v₀.hom).mp
  rw [Category.assoc, eps_cancel, Category.assoc, ← e₀, e₁]

end

section
variable (O) (S : Data O)
local notation "ρ" f:max => CommRingCat.Hom.hom (CategoryTheory.Functor.map O f)

/-- Every compatible family of normalized edges satisfying the triangle
has a Cartesian realization with the indicated comparison on degree zero. -/
theorem realize :
    ∃ (X : CrystalCategory O) (e : S.M ≅ (restrictDegreeZero O).obj X.obj),
    ∀ c : Chart R, pullMap (B := row O c) 1 (e.hom.app (op c)) ≫ (epsilon X c).hom =
      (S.strat c).ε.hom ≫ pullMap (B := row O c) 0 (e.hom.app (op c)) := by
    obtain ⟨X, v, hv, hw, hr⟩ := cartesian_presentation O S
    let a : ∀ c : (Chart R)ᵒᵖ, S.M.obj c → ((restrictDegreeZero O).obj X.obj).obj c :=
      fun c => v (op ⟨c.unop, ⦋0⦌⟩) 0
    have ha (c : (Chart R)ᵒᵖ) : BaseMap (RingHom.id (((chartIncl R).op ⋙ O).obj c)) (a c) :=
      (hv (op ⟨c.unop, ⦋0⦌⟩) 0).congr (scalar_self O (vertex_self R c.unop))
    obtain ⟨e, he⟩ := iso_of_baseMaps ((chartIncl R).op ⋙ O) S.M ((restrictDegreeZero O).obj X.obj) a ha
      (fun {c c'} g x => hr ((chartIncl R).op.map g) 0 x)
    refine ⟨X, e, ?_⟩
    intro c
    let Z : (Index R)ᵒᵖ := op ⟨c, ⦋1⦌⟩
    let b (i : Fin 2) (x : S.M.obj (op c)) :=
      (X.obj.map (vertexArrow R Z i) (e.hom.app (op c) x) : X.obj.obj Z)
    have h (i : Fin 2) (x : S.M.obj (op c)) : b i x = v Z i x :=
      (congrArg (X.obj.map (vertexArrow R Z i)) (he (op c) x)).trans
        ((hr (vertexArrow R Z i) 0 x).trans (congrArg (v Z i) (S.M.map_id_apply (op c) x)))
    have hpair := (hw Z 0 1 (Fin.zero_le _)).congr
      (scalar_self O (edgeBetween_self R c)) (fun x => (h 0 x).symm) (fun x => (h 1 x).symm)
    have hpair' : EdgePair (S.strat c).ε (RingHom.id ((row O c).obj ⦋1⦌))
        (fun x => (vertex X c (0 : Fin 2)).hom.hom (ChartDescent.gen
          ((row O c).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).hom (e.hom.app (op c) x)))
        (fun x => (vertex X c (1 : Fin 2)).hom.hom (ChartDescent.gen
          ((row O c).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).hom (e.hom.app (op c) x))) :=
      hpair.congr rfl (fun x => (cart_gen X.2.1 (vertexArrow R Z 0) (e.hom.app (op c) x)).symm)
        (fun x => (cart_gen X.2.1 (vertexArrow R Z 1) (e.hom.app (op c) x)).symm)
    exact edge_pair_comm (S.strat c).ε (vertex X c 0) (vertex X c 1) (e.hom.app (op c)) hpair'
end

end Masullo.Complete.Globalisation.ChartReconstruction

/-! ## Change of scalars for the pointwise tensor product -/

namespace Masullo.Complete.Globalisation.ChartReconstruction

section Tensor
open CategoryTheory Opposite ModuleCat MonoidalCategory Functor.LaxMonoidal
open Functor.OplaxMonoidal (η δ)
open scoped TensorProduct

variable {A B : Type} [CommRing A] [CommRing B] (e : B ≃+* A)

private def mapUnit : 𝟙_ (ModuleCat.{0} B) ≅ (restrictScalars e.toRingHom).obj (𝟙_ (ModuleCat A)) :=
  let l : B ≃ₗ[B] (restrictScalars e.toRingHom).obj (𝟙_ (ModuleCat A)) :=
    { toAddEquiv := e.toAddEquiv
      map_smul' := fun a b => e.map_mul a b }
  l.toModuleIso

private def mapTensor (X Y : ModuleCat.{0} A) :
    (restrictScalars e.toRingHom).obj X ⊗ (restrictScalars e.toRingHom).obj Y ⟶
      (restrictScalars e.toRingHom).obj (X ⊗ Y) :=
  let H := restrictScalars e.toRingHom
  let f : H.obj X →ₗ[B] H.obj Y →ₗ[B] H.obj (X ⊗ Y) := {
    toFun := fun x => {
      toFun := fun y => show (restrictScalars e.toRingHom).obj (X ⊗ Y) from (x : X) ⊗ₜ[A] (y : Y)
      map_add' := fun _ _ => TensorProduct.tmul_add _ _ _
      map_smul' := fun b y => TensorProduct.tmul_smul (R := A) (M := X) (N := Y) (e b) x y }
    map_add' := fun _ _ => LinearMap.ext fun _ => TensorProduct.add_tmul _ _ _
    map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
  let l := ofHom (TensorProduct.lift f)
  l

private theorem mapTensor_iso (X Y : ModuleCat.{0} A) : IsIso (mapTensor e X Y) := by
  have h : mapTensor e X Y = μ (restrictScalars e.toRingHom) X Y := by
    exact MonoidalCategory.tensor_ext fun x y => (restrictScalars_μ_tmul e.toRingHom X Y x y).symm
  rw [h]
  let adj := extendRestrictScalarsAdj e.toRingHom
  change IsIso (adj.homEquiv _ _ (δ (extendScalars e.toRingHom) _ _ ≫
    (adj.counit.app X ⊗ₘ adj.counit.app Y)))
  rw [Adjunction.homEquiv_unit]
  infer_instance

variable {D : Type} [SmallCategory D] {P Q : Dᵒᵖ ⥤ CommRingCat.{0}} (u : P ≅ Q)
local notation "scalar" i:max => Iso.commRingCatIsoToRingEquiv (u.app i)
@[expose] def scalarRes : PresheafOfModulesOfCommRing.{0} Q ⥤ PresheafOfModulesOfCommRing.{0} P :=
  PresheafOfModules.restrictScalars
    (Functor.whiskerRight u.hom (forget₂ _ RingCat))

/-- The unit and pure-tensor maps of restriction along a ring diagram isomorphism
give a strong symmetric monoidal functor on presheaves. -/
theorem scalarBraided : Nonempty (scalarRes u).Braided := by
  let m : (scalarRes u).CoreMonoidal :=
    { εIso := PresheafOfModules.isoMk (fun i => mapUnit (scalar i)) (fun _ _ f =>
        ModuleCat.hom_ext (LinearMap.ext fun x => ConcreteCategory.congr_hom (u.hom.naturality f) x))
      μIso := fun X Y => PresheafOfModules.isoMk
        (fun i => @asIso _ _ _ _ _ (mapTensor_iso (scalar i) (X.obj i) (Y.obj i)))
        (fun _ _ _ => ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl)
      μIso_hom_natural_left := fun f Z => by ext1; exact ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl
      μIso_hom_natural_right := fun X f => by ext1; exact ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl
      associativity := fun _ _ _ => by ext1; exact ModuleCat.MonoidalCategory.tensor_ext₃' fun _ _ _ => rfl
      left_unitality := fun _ => by ext1; exact ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl
      right_unitality := fun _ => by ext1; exact ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl }
  let := m.toMonoidal
  exact ⟨{ braided := fun _ _ => by ext1; exact ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl }⟩

end Tensor
end Masullo.Complete.Globalisation.ChartReconstruction

namespace Masullo.Complete.Globalisation.ChartReconstruction
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.Monoidal BraidedCategory

section Lift
variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C]
  [BraidedCategory A] [BraidedCategory B] [BraidedCategory C]

@[instance_reducible, expose] def inverseBraided (e : A ≌ B) [e.functor.Braided] : e.inverse.Braided := by
  let := e.inverseMonoidal
  refine { braided := ?_ }
  intro X Y
  apply e.functor.map_injective
  have hn : e.functor.map (e.inverse.map (β_ X Y).hom) ≫ e.counitIso.hom.app (Y ⊗ X) =
      e.counitIso.hom.app (X ⊗ Y) ≫ (β_ X Y).hom :=
    e.counitIso.hom.naturality (β_ X Y).hom
  rw [Functor.map_comp, Functor.map_comp, ← cancel_mono (e.counitIso.hom.app (Y ⊗ X)),
    Category.assoc, Category.assoc, hn, e.functor_map_μ_inverse_comp_counitIso_hom_app_tensor,
    ← Category.assoc, e.functor_map_μ_inverse_comp_counitIso_hom_app_tensor,
    Functor.map_braiding]
  simp only [Category.assoc, μ_δ_assoc]
  exact congrArg (fun f => Functor.OplaxMonoidal.δ e.functor (e.inverse.obj X)
    (e.inverse.obj Y) ≫ f) (braiding_naturality (e.counitIso.hom.app X) (e.counitIso.hom.app Y))

private theorem liftComparison (U : A ⥤ C) (F : A ⥤ B) [F.Braided]
    (e : C ≌ B) [e.functor.Braided] (i : U ⋙ e.functor ≅ F) :
    ∃ b : U.Braided, letI := b; i.hom.IsMonoidal := by
  let := e.inverseMonoidal
  let := inverseBraided e
  let j : U ≅ F ⋙ e.inverse :=
    Functor.isoWhiskerLeft U e.unitIso ≪≫ Functor.isoWhiskerRight i e.inverse
  let := Functor.Monoidal.transport j.symm
  have : j.symm.hom.IsMonoidal := Functor.Monoidal.natTransIsMonoidal_of_transport j.symm
  let b : U.Braided := { braided := (Functor.LaxBraided.ofNatIso j.symm).braided }
  refine ⟨b, ?_⟩
  let k := Functor.whiskerRight j.hom e.functor ≫
    (Functor.associator F e.inverse e.functor).hom ≫ Functor.whiskerLeft F e.counit ≫ F.rightUnitor.hom
  have h : i.hom = k := by
    ext X
    change i.hom.app X = e.functor.map (e.unit.app (U.obj X) ≫ e.inverse.map (i.hom.app X)) ≫
      𝟙 _ ≫ e.counit.app (F.obj X) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, Functor.map_comp, Category.assoc,
      e.counit_naturality (i.hom.app X), ← Category.assoc]
    exact (Category.id_comp (i.hom.app X)).symm.trans
      (congrArg (· ≫ i.hom.app X) (e.functor_unit_comp (U.obj X)).symm)
  have jmon : j.hom.IsMonoidal := inferInstanceAs (NatTrans.IsMonoidal j.symm.inv)
  have kmon : k.IsMonoidal := by unfold k; infer_instance
  rw [h]
  exact kmon

theorem braidedLeg (U : A ⥤ C) (G : C ⥤ B) [G.Braided] [G.IsEquivalence]
    (F : A ⥤ B) [F.Braided] (i : U ⋙ G ≅ F) :
    ∃ b : U.Braided, letI := b; i.hom.IsMonoidal := by
  let : G.asEquivalence.functor.Braided := inferInstanceAs G.Braided
  exact liftComparison U F G.asEquivalence i

/-- Descend the symmetric monoidal structure of the composite along an
equivalence, with the given comparison as a monoidal natural isomorphism. -/
theorem braidedAfter (e : A ≌ C) [e.functor.Braided]
    (U : C ⥤ B) (F : A ⥤ B) [F.Braided] (i : e.functor ⋙ U ≅ F) :
    ∃ b : U.Braided, letI := b; i.hom.IsMonoidal := by
  let := e.inverseMonoidal
  let := inverseBraided e
  let j : U ≅ e.inverse ⋙ F :=
    (e.invFunIdAssoc U).symm ≪≫ Functor.isoWhiskerLeft e.inverse i
  let := Functor.Monoidal.transport j.symm
  have : j.symm.hom.IsMonoidal := Functor.Monoidal.natTransIsMonoidal_of_transport j.symm
  let b : U.Braided := { braided := (Functor.LaxBraided.ofNatIso j.symm).braided }
  refine ⟨b, ?_⟩
  let k := Functor.whiskerLeft e.functor j.hom ≫ (e.funInvIdAssoc F).hom
  have h : i.hom = k := by
    ext X
    change i.hom.app X = ((e.invFunIdAssoc U).inv.app (e.functor.obj X) ≫
      i.hom.app (e.inverse.obj (e.functor.obj X))) ≫ (e.funInvIdAssoc F).hom.app X
    have hn : U.map (e.functor.map (e.unit.app X)) ≫
        i.hom.app (e.inverse.obj (e.functor.obj X)) = i.hom.app X ≫ F.map (e.unit.app X) :=
      i.hom.naturality (e.unit.app X)
    rw [e.invFunIdAssoc_inv_app, e.funInvIdAssoc_hom_app, e.counitInv_app_functor, hn,
      Category.assoc, ← F.map_comp, e.unitIso_hom_inv_id_app, F.map_id, Category.comp_id]
  have jmon : j.hom.IsMonoidal := inferInstanceAs (NatTrans.IsMonoidal j.symm.inv)
  have umon : e.unitIso.hom.IsMonoidal := inferInstanceAs (NatTrans.IsMonoidal e.unit)
  have dmon : (e.funInvIdAssoc F).hom.IsMonoidal := by
    change NatTrans.IsMonoidal ((Functor.associator e.functor e.inverse F).inv ≫
      Functor.whiskerRight e.unitIso.inv F ≫ F.leftUnitor.hom)
    infer_instance
  have kmon : k.IsMonoidal := by unfold k; infer_instance
  rw [h]
  exact kmon

theorem push_braided {B D : Type} [SmallCategory B] [SmallCategory D]
    (F : B ⥤ D) (O : Dᵒᵖ ⥤ CommRingCat.{0}) :
    Nonempty (PresheafOfModules.pushforward₀OfCommRingCat F O).Braided := by
  let : (PresheafOfModules.pushforward₀OfCommRingCat F O).Monoidal :=
      Functor.CoreMonoidal.toMonoidal
        { εIso := Iso.refl _
          μIso _ _ := PresheafOfModules.isoMk (fun _ => Iso.refl _)
            (fun _ _ _ => ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl)
          associativity _ _ _ := by ext1; exact ModuleCat.MonoidalCategory.tensor_ext₃' fun _ _ _ => rfl
          left_unitality _ := by ext1; exact ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl
          right_unitality _ := by ext1; exact ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl }
  refine ⟨{ braided := ?_ }⟩
  intro X Y
  ext1
  exact ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl

end Lift

end Masullo.Complete.Globalisation.ChartReconstruction
