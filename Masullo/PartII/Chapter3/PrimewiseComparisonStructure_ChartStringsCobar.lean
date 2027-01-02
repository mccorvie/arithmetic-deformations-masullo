module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_JointMap
import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsCobar_Imports

/-!
# The cobar resolution of a diagram of modules

Complete, Lemma II.2.1.2.1, p. 159, and Theorem II.3.7.1.2, p. 202 (setup). The resolution of a
diagram `G` by the products `k ↦ ∏ G(iₙ)` over the strings `k → i₀ → ⋯ → iₙ`. This is the
construction of `Masullo.ForMathlib.CategoryTheory.Limits.Roos.Cobar`, which uses a single universe
for the ring, the index and the arrows. Here the index category of charts is one universe above the
ring and its arrows, and the modules are in the universe of the index.
-/

public section
noncomputable section

namespace Masullo.ADIV.StringCobar

open CategoryTheory CategoryTheory.Limits

universe u

variable {B : Type u} [CommRing B] {J : Type (u + 1)} [Category.{u} J]

section CoRep
variable {S : Type (u + 1)} (j : S → J) (M : S → ModuleCat.{u + 1} B)

/-- Precomposition on families indexed by arrows out of a variable object. -/
@[expose] def coRepMapₗ {k k' : J} (g : k ⟶ k') :
    (∀ s, (k ⟶ j s) → M s) →ₗ[B] (∀ s, (k' ⟶ j s) → M s) where
  toFun x s h := x s (g ≫ h)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The diagram `k ↦ ∏_s (k ⟶ j s) → M s`. -/
@[expose] def coRep : J ⥤ ModuleCat.{u + 1} B where
  obj k := ModuleCat.of B (∀ s, (k ⟶ j s) → M s)
  map g := ModuleCat.ofHom (coRepMapₗ j M g)
  map_id k := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun s => funext fun h => ?_)
    change x s (𝟙 k ≫ h) = x s h
    rw [Category.id_comp]
  map_comp g g' := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun s => funext fun h => ?_)
    change x s ((g ≫ g') ≫ h) = x s (g ≫ g' ≫ h)
    rw [Category.assoc]

variable {j M}

/-- Evaluation of a family at an index and an arrow. -/
@[expose] def evₗ {k : J} (s : S) (h : k ⟶ j s) : (coRep j M).obj k →ₗ[B] M s :=
  ((LinearMap.proj h).comp (LinearMap.proj s : (∀ s, (k ⟶ j s) → M s) →ₗ[B] _))

/-- Build a family. -/
@[expose] def coRepMk {k : J} (f : ∀ s, (k ⟶ j s) → M s) : (coRep j M).obj k := f

theorem evₗ_coRepMk {k : J} (f : ∀ s, (k ⟶ j s) → M s) (s : S) (h : k ⟶ j s) :
    evₗ s h (coRepMk f) = f s h := rfl

theorem evₗ_map {k k' : J} (g : k ⟶ k') (x : (coRep j M).obj k) (s : S) (h : k' ⟶ j s) :
    evₗ s h (((coRep j M).map g).hom x) = evₗ s (g ≫ h) x := rfl

theorem coRep_ext {k : J} {x y : (coRep j M).obj k} (H : ∀ s h, evₗ s h x = evₗ s h y) :
    x = y :=
  funext fun s => funext fun h => H s h

theorem coRepMk_evₗ {k : J} (x : (coRep j M).obj k) : coRepMk (fun s h => evₗ s h x) = x := rfl

/-- The components of a product of co-representables with injective values are injective. -/
theorem injective_coRep_obj [∀ s, Injective (M s)] (k : J) : Injective ((coRep j M).obj k) := by
  have : ∀ s, Module.Injective B (M s) := fun s =>
    Module.injective_module_of_injective_object B (M s)
  exact Module.injective_object_of_injective_module B (∀ s, (k ⟶ j s) → M s)

/-- A product of co-representables with injective values is injective. -/
theorem injective_coRep [∀ s, Injective (M s)] : Injective (coRep j M) where
  factors {A A'} g f hf := by
    have hfa : ∀ k, Mono (f.app k) := (NatTrans.mono_iff_mono_app f).mp hf
    let gs : ∀ s, A.obj (j s) ⟶ M s := fun s => g.app (j s) ≫ ModuleCat.ofHom (evₗ s (𝟙 _))
    let es : ∀ s, A'.obj (j s) ⟶ M s := fun s => Injective.factorThru (gs s) (f.app (j s))
    have hes : ∀ s, f.app (j s) ≫ es s = gs s := fun s => Injective.comp_factorThru _ _
    let happ : ∀ k, A'.obj k ⟶ (coRep j M).obj k := fun k => ModuleCat.ofHom
      (LinearMap.pi fun s => LinearMap.pi fun h => (es s).hom.comp (A'.map h).hom)
    refine ⟨{ app := happ, naturality := fun k k' g' => ?_ }, ?_⟩
    · refine ModuleCat.hom_ext (LinearMap.ext fun a => coRep_ext fun s h => ?_)
      change (es s).hom ((A'.map h).hom ((A'.map g').hom a)) =
        (es s).hom ((A'.map (g' ≫ h)).hom a)
      rw [A'.map_comp]
      rfl
    · refine NatTrans.ext (funext fun k =>
        ModuleCat.hom_ext (LinearMap.ext fun a => coRep_ext fun s h => ?_))
      change ((f.app k ≫ A'.map h) ≫ es s).hom a = evₗ s h ((g.app k).hom a)
      rw [← f.naturality, Category.assoc, hes s]
      change evₗ s (𝟙 _) ((A.map h ≫ g.app (j s)).hom a) = _
      rw [g.naturality, ModuleCat.hom_comp, LinearMap.comp_apply, evₗ_map, Category.comp_id]

end CoRep

section Enough

/-- Every diagram embeds into a product of co-representables with injective values. -/
@[expose] def toCoRep (G : J ⥤ ModuleCat.{u + 1} B) :
    G ⟶ coRep (S := J) id (fun k => Injective.under (G.obj k)) where
  app k := ModuleCat.ofHom
    (LinearMap.pi fun j => LinearMap.pi fun h => (Injective.ι (G.obj j)).hom.comp (G.map h).hom)
  naturality k k' g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a => coRep_ext fun s h => ?_)
    change (Injective.ι (G.obj s)).hom ((G.map h).hom ((G.map g).hom a)) =
      (Injective.ι (G.obj s)).hom ((G.map (g ≫ h)).hom a)
    rw [G.map_comp]
    rfl

instance mono_toCoRep (G : J ⥤ ModuleCat.{u + 1} B) : Mono (toCoRep G) := by
  rw [NatTrans.mono_iff_mono_app]
  intro k
  rw [ModuleCat.mono_iff_injective]
  intro a b hab
  have h := congrArg (evₗ (j := (id : J → J)) (M := fun k => Injective.under (G.obj k)) k (𝟙 k))
    hab
  change (Injective.ι (G.obj k)).hom ((G.map (𝟙 k)).hom a) =
    (Injective.ι (G.obj k)).hom ((G.map (𝟙 k)).hom b) at h
  rw [G.map_id] at h
  exact (ModuleCat.mono_iff_injective _).mp inferInstance h

instance injective_coRep_under (G : J ⥤ ModuleCat.{u + 1} B) :
    Injective (coRep (S := J) id (fun k => Injective.under (G.obj k))) :=
  injective_coRep

instance enoughInjectives : EnoughInjectives (J ⥤ ModuleCat.{u + 1} B) where
  presentation G := ⟨⟨_, inferInstance, toCoRep G, inferInstance⟩⟩

/-- Injective diagrams are pointwise injective. -/
theorem injective_obj_of_injective (I : J ⥤ ModuleCat.{u + 1} B) [Injective I] (k : J) :
    Injective (I.obj k) := by
  let r : Retract I (coRep (S := J) id (fun k => Injective.under (I.obj k))) :=
    { i := toCoRep I
      r := Injective.factorThru (𝟙 I) (toCoRep I)
      retract := Injective.comp_factorThru _ _ }
  have : Injective (((evaluation J (ModuleCat.{u + 1} B)).obj k).obj
      (coRep (S := J) id (fun k => Injective.under (I.obj k)))) :=
    injective_coRep_obj k
  exact (r.map ((evaluation J (ModuleCat.{u + 1} B)).obj k)).injective

end Enough

variable (G : J ⥤ ModuleCat.{u + 1} B)

/-- Degree `n` of the cobar resolution: `k ↦ ∏_{σ, k ⟶ σ 0} G (σ n)`. -/
@[expose] def cbObj (n : ℕ) : J ⥤ ModuleCat.{u + 1} B :=
  coRep (S := Fin (n + 1) ⥤ J) (fun σ => σ.obj 0) (fun σ => G.obj (σ.obj (Fin.last n)))

/-- Evaluation of a cobar cochain. -/
abbrev cbEv {n : ℕ} {k : J} (σ : Fin (n + 1) ⥤ J) (g : k ⟶ σ.obj 0) :
    (cbObj G n).obj k →ₗ[B] G.obj (σ.obj (Fin.last n)) :=
  evₗ (j := fun σ : Fin (n + 1) ⥤ J => σ.obj 0) σ g

theorem cbObj_ext {n : ℕ} {k : J} {x y : (cbObj G n).obj k}
    (H : ∀ σ g, cbEv G σ g x = cbEv G σ g y) : x = y := coRep_ext H

theorem cbEv_map {n : ℕ} {k k' : J} (h : k ⟶ k') (x : (cbObj G n).obj k)
    (σ : Fin (n + 1) ⥤ J) (g : k' ⟶ σ.obj 0) :
    cbEv G σ g (((cbObj G n).map h).hom x) = cbEv G σ (h ≫ g) x := rfl

/-- Cosimplicial structure maps of the cobar resolution, pointwise. -/
@[expose] def cbMapApp {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) (k : J) :
    (cbObj G m).obj k →ₗ[B] (cbObj G n).obj k :=
  LinearMap.pi fun σ => LinearMap.pi fun g =>
    (G.map (σ.map (homOfLE (Fin.le_last (θ (Fin.last m)))))).hom.comp
      (cbEv G (θ.monotone.functor ⋙ σ) (g ≫ σ.map (homOfLE (Fin.zero_le (θ 0)))))

theorem cbEv_cbMapApp {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) {k : J}
    (x : (cbObj G m).obj k) (σ : Fin (n + 1) ⥤ J) (g : k ⟶ σ.obj 0) :
    cbEv G σ g (cbMapApp G θ k x) =
      (G.map (σ.map (homOfLE (Fin.le_last (θ (Fin.last m)))))).hom
        (cbEv G (θ.monotone.functor ⋙ σ) (g ≫ σ.map (homOfLE (Fin.zero_le (θ 0)))) x) := rfl

/-- Cosimplicial structure maps of the cobar resolution. -/
@[expose] def cbMap {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) : cbObj G m ⟶ cbObj G n where
  app k := ModuleCat.ofHom (cbMapApp G θ k)
  naturality k k' h := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => cbObj_ext G fun σ g => ?_)
    change cbEv G σ g (cbMapApp G θ k' (((cbObj G m).map h).hom x)) =
      cbEv G σ (h ≫ g) (cbMapApp G θ k x)
    rw [cbEv_cbMapApp, cbEv_cbMapApp, cbEv_map, Category.assoc]

theorem cbMap_app_apply {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) (k : J)
    (x : (cbObj G m).obj k) : ((cbMap G θ).app k).hom x = cbMapApp G θ k x := rfl

theorem cbMap_id (n : ℕ) : cbMap G (OrderHom.id : Fin (n + 1) →o Fin (n + 1)) = 𝟙 _ := by
  refine NatTrans.ext (funext fun k => ModuleCat.hom_ext (LinearMap.ext fun x =>
    cbObj_ext G fun σ g => ?_))
  change cbEv G σ g (cbMapApp G OrderHom.id k x) = cbEv G σ g x
  rw [cbEv_cbMapApp]
  change (G.map (σ.map (𝟙 (Fin.last n)))).hom (cbEv G σ (g ≫ σ.map (𝟙 0)) x) = _
  rw [σ.map_id, σ.map_id, G.map_id, Category.comp_id]
  rfl

theorem cbMap_comp {l m n : ℕ} (θ : Fin (l + 1) →o Fin (m + 1))
    (θ' : Fin (m + 1) →o Fin (n + 1)) : cbMap G (θ'.comp θ) = cbMap G θ ≫ cbMap G θ' := by
  refine NatTrans.ext (funext fun k => ModuleCat.hom_ext (LinearMap.ext fun x =>
    cbObj_ext G fun σ g => ?_))
  change cbEv G σ g (cbMapApp G (θ'.comp θ) k x) =
    cbEv G σ g (cbMapApp G θ' k (cbMapApp G θ k x))
  simp only [cbEv_cbMapApp]
  conv_rhs => rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← G.map_comp]
  change _ = (G.map (σ.map _ ≫ σ.map _)).hom _
  rw [← σ.map_comp, Category.assoc]
  change _ = (G.map (σ.map _)).hom (cbEv G (θ.monotone.functor ⋙ θ'.monotone.functor ⋙ σ)
    (g ≫ σ.map _ ≫ σ.map _) x)
  rw [← σ.map_comp]
  rfl

/-- The cobar cosimplicial diagram. -/
@[expose] def cbCosimp : CosimplicialObject (J ⥤ ModuleCat.{u + 1} B) where
  obj x := cbObj G x.len
  map θ := cbMap G θ.toOrderHom
  map_id x := cbMap_id G x.len
  map_comp θ θ' := cbMap_comp G θ.toOrderHom θ'.toOrderHom

/-- The cobar complex (indexed by `ℕ`). -/
@[expose] def cobar : CochainComplex (J ⥤ ModuleCat.{u + 1} B) ℕ :=
  (AlgebraicTopology.alternatingCofaceMapComplex _).obj (cbCosimp G)

theorem cobar_X (n : ℕ) : (cobar G).X n = cbObj G n := rfl

theorem cobar_d (n : ℕ) : (cobar G).d n (n + 1) =
    ∑ j : Fin (n + 2), (-1 : ℤ) ^ j.val • cbMap G (SimplexCategory.δ (n := n) j).toOrderHom :=
  CochainComplex.of_d (fun n => (cbCosimp G).obj (SimplexCategory.mk n))
    (AlgebraicTopology.AlternatingCofaceMapComplex.objD (cbCosimp G)) n

theorem cobar_d_app_hom (n : ℕ) (k : J) :
    ((((cobar G).d n (n + 1)).app k).hom : (cbObj G n).obj k →ₗ[B] (cbObj G (n + 1)).obj k) =
      ∑ j : Fin (n + 2), (-1 : ℤ) ^ j.val •
        cbMapApp G (SimplexCategory.δ (n := n) j).toOrderHom k := by
  have h1 : ((cobar G).d n (n + 1)).app k = ∑ j : Fin (n + 2), (-1 : ℤ) ^ j.val •
      (cbMap G (SimplexCategory.δ (n := n) j).toOrderHom).app k := by
    rw [cobar_d, NatTrans.app_sum]
    simp only [NatTrans.app_zsmul]
    rfl
  have h2 : ∀ f : Fin (n + 2) → ((cbObj G n).obj k ⟶ (cbObj G (n + 1)).obj k),
      (∑ j, f j).hom = ∑ j, (f j).hom := fun f => ModuleCat.hom_sum _ _
  rw [h1]
  exact (h2 _).trans (by simp only [ModuleCat.hom_zsmul]; rfl)

/-- The cobar differential at a fixed object, as a linear map of families. -/
@[expose] def cbDₗ (n : ℕ) (k : J) : (cbObj G n).obj k →ₗ[B] (cbObj G (n + 1)).obj k :=
  (((cobar G).d n (n + 1)).app k).hom

theorem cbEv_cobar_d (n : ℕ) {k : J} (x : (cbObj G n).obj k) (σ : Fin (n + 2) ⥤ J)
    (g : k ⟶ σ.obj 0) :
    cbEv G σ g (cbDₗ G n k x) =
      ∑ j : Fin (n + 2),
        let θ := (SimplexCategory.δ (n := n) j).toOrderHom
        (-1 : ℤ) ^ j.val • (G.map (σ.map (homOfLE (Fin.le_last (θ (Fin.last n)))))).hom
          (cbEv G (θ.monotone.functor ⋙ σ) (g ≫ σ.map (homOfLE (Fin.zero_le (θ 0)))) x) := by
  have := congrArg (fun f : (cbObj G n).obj k →ₗ[B] (cbObj G (n + 1)).obj k => cbEv G σ g (f x))
    (cobar_d_app_hom G n k)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul] at this
  exact this

section Strings

theorem finFunctor_ext {a b : ℕ} {F F' : Fin a ⥤ Fin b} (h : ∀ i, F.obj i = F'.obj i) : F = F' :=
  CategoryTheory.Functor.ext h (fun _ _ _ => Subsingleton.elim _ _)

theorem precomp_comp_functor {C D : Type*} [Category C] [Category D] {n : ℕ}
    (F : ComposableArrows C n) {X : C} (f : X ⟶ F.left) (P : C ⥤ D) :
    ComposableArrows.precomp (F ⋙ P) (P.map f) = ComposableArrows.precomp F f ⋙ P :=
  ComposableArrows.ext_succ rfl rfl (by
    change P.map f = 𝟙 _ ≫ P.map f ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id])

theorem δ_zero_precomp {n : ℕ} (σ : Fin (n + 1) ⥤ J) {k : J} (g : k ⟶ σ.obj 0) :
    (SimplexCategory.δ (n := n) 0).toOrderHom.monotone.functor ⋙
      ComposableArrows.precomp σ g = σ := rfl

theorem δ_succ_fin {n : ℕ} (j : Fin (n + 2)) :
    (SimplexCategory.δ (n := n + 1) j.succ).toOrderHom.monotone.functor =
      ComposableArrows.precomp ((SimplexCategory.δ (n := n) j).toOrderHom.monotone.functor ⋙
        Fin.succFunctor (n + 2)) (homOfLE (Fin.zero_le _)) := by
  refine finFunctor_ext fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · change Fin.succAbove j.succ i.succ = (Fin.succAbove j i).succ
    exact Fin.succ_succAbove_succ j i

theorem δ_succ_precomp {n : ℕ} (σ : Fin (n + 2) ⥤ J) {k : J} (g : k ⟶ σ.obj 0)
    (j : Fin (n + 2)) :
    (SimplexCategory.δ (n := n + 1) j.succ).toOrderHom.monotone.functor ⋙
        ComposableArrows.precomp σ g =
      ComposableArrows.precomp ((SimplexCategory.δ (n := n) j).toOrderHom.monotone.functor ⋙ σ)
        (g ≫ σ.map (homOfLE (Fin.zero_le _))) := by
  rw [δ_succ_fin, ← precomp_comp_functor]
  congr 1
  change (ComposableArrows.precomp σ g).map (homOfLE (Fin.zero_le _)) =
    (ComposableArrows.precomp σ g).map (homOfLE (Fin.zero_le 1)) ≫
      (ComposableArrows.precomp σ g).map (homOfLE (Fin.succ_le_succ_iff.mpr (Fin.zero_le _)))
  rw [← CategoryTheory.Functor.map_comp]
  rfl

end Strings

section Contraction

theorem cbEv_transport {m : ℕ} {k : J} (x : (cbObj G m).obj k) {F₁ F₂ : Fin (m + 1) ⥤ J}
    (e : F₁ = F₂) {Y : J} (u₁ : F₁.obj (Fin.last m) ⟶ Y) (u₂ : F₂.obj (Fin.last m) ⟶ Y)
    (hu : HEq u₁ u₂) (g₁ : k ⟶ F₁.obj 0) (g₂ : k ⟶ F₂.obj 0) (hg : HEq g₁ g₂) :
    (G.map u₁).hom (cbEv G F₁ g₁ x) = (G.map u₂).hom (cbEv G F₂ g₂ x) := by
  subst e
  cases hu
  cases hg
  rfl

theorem map_homOfLE_heq {N : ℕ} (P : Fin N ⥤ J) {a a' b : Fin N} (e : a = a') (h : a ≤ b)
    (h' : a' ≤ b) : HEq (P.map (homOfLE h)) (P.map (homOfLE h')) := by
  subst e
  rfl

/-- The contracting homotopy of the cobar resolution at a fixed object: prepend the object. -/
@[expose] def cbContr (n : ℕ) (k : J) : (cbObj G (n + 1)).obj k →ₗ[B] (cbObj G n).obj k :=
  LinearMap.pi fun σ => LinearMap.pi fun g => cbEv G (ComposableArrows.precomp σ g) (𝟙 k)

theorem cbEv_cbContr (n : ℕ) {k : J} (x : (cbObj G (n + 1)).obj k) (σ : Fin (n + 1) ⥤ J)
    (g : k ⟶ σ.obj 0) :
    cbEv G σ g (cbContr G n k x) = cbEv G (ComposableArrows.precomp σ g) (𝟙 k) x := rfl

theorem cbContr_spec (n : ℕ) (k : J) (x : (cbObj G (n + 1)).obj k) :
    cbDₗ G n k (cbContr G n k x) + cbContr G (n + 1) k (cbDₗ G (n + 1) k x) = x := by
  refine cbObj_ext G fun σ g => ?_
  set P := ComposableArrows.precomp σ g
  have e2 := cbEv_cobar_d G (n + 1) x P (𝟙 k)
  rw [Fin.sum_univ_succ] at e2
  have e1 := cbEv_cobar_d G n (cbContr G n k x) σ g
  simp only [cbEv_cbContr] at e1
  have h0 : (G.map (P.map (homOfLE (Fin.le_last
      ((SimplexCategory.δ (n := n + 1) 0).toOrderHom (Fin.last (n + 1))))))).hom
      (cbEv G ((SimplexCategory.δ (n := n + 1) 0).toOrderHom.monotone.functor ⋙ P)
        (𝟙 k ≫ P.map (homOfLE (Fin.zero_le
          ((SimplexCategory.δ (n := n + 1) 0).toOrderHom 0)))) x) = cbEv G σ g x := by
    change (G.map (P.map (𝟙 (Fin.last (n + 2))))).hom (cbEv G σ (𝟙 k ≫ g) x) = _
    rw [CategoryTheory.Functor.map_id, G.map_id, Category.id_comp]
    rfl
  have hs : ∀ j : Fin (n + 2),
      (G.map (P.map (homOfLE (Fin.le_last
        ((SimplexCategory.δ (n := n + 1) j.succ).toOrderHom (Fin.last (n + 1))))))).hom
        (cbEv G ((SimplexCategory.δ (n := n + 1) j.succ).toOrderHom.monotone.functor ⋙ P)
          (𝟙 k ≫ P.map (homOfLE (Fin.zero_le
            ((SimplexCategory.δ (n := n + 1) j.succ).toOrderHom 0)))) x) =
      (G.map (σ.map (homOfLE (Fin.le_last
        ((SimplexCategory.δ (n := n) j).toOrderHom (Fin.last n)))))).hom
        (cbEv G (ComposableArrows.precomp
          ((SimplexCategory.δ (n := n) j).toOrderHom.monotone.functor ⋙ σ)
          (g ≫ σ.map (homOfLE (Fin.zero_le ((SimplexCategory.δ (n := n) j).toOrderHom 0)))))
          (𝟙 k) x) := by
    intro j
    refine cbEv_transport G x (δ_succ_precomp σ g j) _ _ ?_ _ _ ?_
    · exact map_homOfLE_heq P (Fin.succ_succAbove_succ j (Fin.last n)) _
        (Fin.succ_le_succ_iff.mpr (Fin.le_last _))
    · refine heq_of_eq ?_
      change 𝟙 k ≫ P.map (𝟙 (0 : Fin (n + 3))) = 𝟙 k
      rw [CategoryTheory.Functor.map_id]
      exact Category.id_comp _
  dsimp only at e2
  have key := e2.trans (c := cbEv G σ g x + ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j.val + 1) •
      (G.map (σ.map (homOfLE (Fin.le_last
        ((SimplexCategory.δ (n := n) j).toOrderHom (Fin.last n)))))).hom
        (cbEv G (ComposableArrows.precomp
          ((SimplexCategory.δ (n := n) j).toOrderHom.monotone.functor ⋙ σ)
          (g ≫ σ.map (homOfLE (Fin.zero_le ((SimplexCategory.δ (n := n) j).toOrderHom 0)))))
          (𝟙 k) x)) (by
    congr 1
    · simp only [Fin.val_zero, pow_zero, one_smul]
      exact h0
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Fin.val_succ]
      congr 1
      exact hs j)
  rw [map_add, e1]
  refine (congrArg (fun t : G.obj (σ.obj (Fin.last (n + 1))) => _ + t) key).trans ?_
  rw [add_left_comm, ← Finset.sum_add_distrib, Finset.sum_eq_zero (fun j _ => by
    rw [pow_succ, mul_neg_one, neg_smul]
    exact add_neg_cancel _), add_zero]

theorem cobar_exact_succ (n : ℕ) (k : J) (x : (cbObj G (n + 1)).obj k)
    (hx : cbDₗ G (n + 1) k x = 0) : ∃ c, cbDₗ G n k c = x := by
  refine ⟨cbContr G n k x, ?_⟩
  have := cbContr_spec G n k x
  rwa [hx, map_zero, add_zero] at this

end Contraction

section Aug

/-- The augmentation of the cobar resolution. -/
@[expose] def cbAug : G ⟶ cbObj G 0 where
  app k := ModuleCat.ofHom (LinearMap.pi fun σ => LinearMap.pi fun g => (G.map g).hom)
  naturality k k' h := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a => cbObj_ext G fun σ g => ?_)
    change (G.map g).hom ((G.map h).hom a) = (G.map (h ≫ g)).hom a
    rw [G.map_comp]
    rfl

theorem cbEv_cbAug {k : J} (a : G.obj k) (σ : Fin 1 ⥤ J) (g : k ⟶ σ.obj 0) :
    cbEv G σ g (((cbAug G).app k).hom a) = (G.map g).hom a := rfl

theorem cbAug_injective (k : J) : Function.Injective ((cbAug G).app k).hom := by
  intro a b h
  have := congrArg (cbEv G (ComposableArrows.mk₀ k) (𝟙 k)) h
  rw [cbEv_cbAug, cbEv_cbAug, G.map_id] at this
  exact this

theorem cbAug_d (k : J) (a : G.obj k) : cbDₗ G 0 k (((cbAug G).app k).hom a) = 0 := by
  refine cbObj_ext G fun τ g => ?_
  rw [cbEv_cobar_d, Fin.sum_univ_two]
  dsimp only
  simp only [cbEv_cbAug, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← G.map_comp, Category.assoc, ← τ.map_comp,
    ← LinearMap.comp_apply (G.map _).hom, ← ModuleCat.hom_comp, ← G.map_comp, Category.assoc,
    ← τ.map_comp]
  exact add_neg_cancel _

theorem cbAug_spec (k : J) (x : (cbObj G 0).obj k) :
    ((cbAug G).app k).hom (cbEv G (ComposableArrows.mk₀ k) (𝟙 k) x) +
      cbContr G 0 k (cbDₗ G 0 k x) = x := by
  refine cbObj_ext G fun σ g => ?_
  set P := ComposableArrows.precomp σ g
  have e2 := cbEv_cobar_d G 0 x P (𝟙 k)
  rw [Fin.sum_univ_two] at e2
  dsimp only at e2
  have h0 : (G.map (P.map (homOfLE (Fin.le_last
      ((SimplexCategory.δ (n := 0) 0).toOrderHom (Fin.last 0)))))).hom
      (cbEv G ((SimplexCategory.δ (n := 0) 0).toOrderHom.monotone.functor ⋙ P)
        (𝟙 k ≫ P.map (homOfLE (Fin.zero_le
          ((SimplexCategory.δ (n := 0) 0).toOrderHom 0)))) x) = cbEv G σ g x := by
    change (G.map (P.map (𝟙 (Fin.last 1)))).hom (cbEv G σ (𝟙 k ≫ g) x) = _
    rw [CategoryTheory.Functor.map_id, G.map_id, Category.id_comp]
    rfl
  have h1 : (G.map (P.map (homOfLE (Fin.le_last
      ((SimplexCategory.δ (n := 0) 1).toOrderHom (Fin.last 0)))))).hom
      (cbEv G ((SimplexCategory.δ (n := 0) 1).toOrderHom.monotone.functor ⋙ P)
        (𝟙 k ≫ P.map (homOfLE (Fin.zero_le
          ((SimplexCategory.δ (n := 0) 1).toOrderHom 0)))) x) =
      cbEv G σ g (((cbAug G).app k).hom (cbEv G (ComposableArrows.mk₀ k) (𝟙 k) x)) := by
    change _ = (G.map g).hom (cbEv G (ComposableArrows.mk₀ k) (𝟙 k) x)
    have e : (SimplexCategory.δ (n := 0) 1).toOrderHom.monotone.functor ⋙ P =
        ComposableArrows.mk₀ k := ComposableArrows.ext₀ rfl
    refine cbEv_transport G x e _ g (heq_of_eq ?_) _ _ (heq_of_eq ?_)
    · rfl
    · change 𝟙 k ≫ P.map (𝟙 (0 : Fin 2)) = 𝟙 k
      rw [CategoryTheory.Functor.map_id]
      exact Category.id_comp _
  have key := e2.trans (c := cbEv G σ g x -
      cbEv G σ g (((cbAug G).app k).hom (cbEv G (ComposableArrows.mk₀ k) (𝟙 k) x))) (by
    rw [sub_eq_add_neg]
    congr 1
    · simp only [Fin.val_zero, pow_zero, one_smul]
      exact h0
    · simp only [Fin.val_one, pow_one, neg_smul, one_smul, neg_inj]
      exact h1)
  rw [map_add]
  refine (congrArg (fun t => _ + t) key).trans ?_
  abel

theorem cobar_exact_zero (k : J) (x : (cbObj G 0).obj k) (hx : cbDₗ G 0 k x = 0) :
    ((cbAug G).app k).hom (cbEv G (ComposableArrows.mk₀ k) (𝟙 k) x) = x := by
  have := cbAug_spec G k x
  rwa [hx, map_zero, add_zero] at this

end Aug

section QuasiIso

theorem shortComplex_exact_of_pointwise (S : ShortComplex (J ⥤ ModuleCat.{u + 1} B))
    (h : ∀ k (x : S.X₂.obj k), (S.g.app k).hom x = 0 → ∃ y, (S.f.app k).hom y = x) :
    S.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology]
  refine Functor.isZero _ fun k => ?_
  have hk : (S.map ((evaluation J (ModuleCat.{u + 1} B)).obj k)).Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    exact h k
  exact (ShortComplex.exact_iff_isZero_homology _).mp hk |>.of_iso (S.mapHomologyIso ((evaluation J (ModuleCat.{u + 1} B)).obj k)).symm

/-- The augmentation as a map from the complex concentrated in degree zero. -/
@[expose] def cobarι : (CochainComplex.single₀ (J ⥤ ModuleCat.{u + 1} B)).obj G ⟶ cobar G :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨cbAug G, by
    refine NatTrans.ext (funext fun k => ModuleCat.hom_ext (LinearMap.ext fun a => ?_))
    exact cbAug_d G k a⟩

theorem cobar_exactAt_succ (n : ℕ) : (cobar G).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)]
  refine shortComplex_exact_of_pointwise _ fun k x hx => ?_
  exact cobar_exact_succ G n k x hx

instance quasiIso_cobarι : QuasiIso (cobarι G) := ⟨fun n => by
  cases n
  · rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    · constructor
      · refine shortComplex_exact_of_pointwise _ fun k x hx => ?_
        exact ⟨_, cobar_exact_zero G k x hx⟩
      · rw [NatTrans.mono_iff_mono_app]
        intro k
        rw [ModuleCat.mono_iff_injective]
        exact cbAug_injective G k
    all_goals rfl
  · rw [quasiIsoAt_iff_exactAt]
    · exact cobar_exactAt_succ G _
    · exact CochainComplex.exactAt_succ_single_obj _ _⟩

end QuasiIso


end Masullo.ADIV.StringCobar
