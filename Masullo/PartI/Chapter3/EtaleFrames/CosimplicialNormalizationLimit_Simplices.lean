module

public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit_Equivalence
public import TauCeti.AlgebraicTopology.Quasicategory.Localization
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

/-!
# The category of simplices and the first vertex map

The nerve of the category of simplices of a simplicial set `X` maps to `X` by the first vertex.
For the nerve of a category this is the nerve of a functor. Maps out of the nerve of the category
of simplices are families of maps, one for each simplex.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial

universe u

namespace Masullo.Complete.EInfinity.SectionLimit

open SSet

section FirstVertex

variable {X Y : SSet.{u}}

/-- The vertices of the first simplex of a chain hit by the first vertices of the simplices of the
chain. -/
@[expose] def firstPath {n : ℕ} (c : ComposableArrows X.Elements n) :
    ⦋n⦌ ⟶ (c.obj 0).obj.unop :=
  SimplexCategory.mkHom
    { toFun := fun i ↦ (c.map (homOfLE (Fin.zero_le i))).hom.unop.toOrderHom 0
      monotone' := fun i j h ↦ by
        have e : c.map (homOfLE (Fin.zero_le j)) =
            c.map (homOfLE (Fin.zero_le i)) ≫ c.map (homOfLE h) := by
          rw [← Functor.map_comp]; rfl
        dsimp only
        rw [e]
        exact ((c.map (homOfLE (Fin.zero_le i))).hom.unop.toOrderHom).monotone (Fin.zero_le _) }

theorem firstPath_reindex {n m : ℕ} (c : ComposableArrows X.Elements n) (f : ⦋m⦌ ⟶ ⦋n⦌) :
    firstPath (f.toOrderHom.monotone.functor ⋙ c) ≫
      (c.map (homOfLE (Fin.zero_le (f.toOrderHom 0)))).hom.unop = f ≫ firstPath c := by
  ext i
  apply congrArg Fin.val
  change _ = (c.map (homOfLE (Fin.zero_le (f.toOrderHom i)))).hom.unop.toOrderHom 0
  have e : c.map (homOfLE (Fin.zero_le (f.toOrderHom i))) =
      c.map (homOfLE (Fin.zero_le (f.toOrderHom 0))) ≫
        c.map (homOfLE (f.toOrderHom.monotone (Fin.zero_le i))) := by
    rw [← Functor.map_comp]; rfl
  rw [e]
  rfl

/-- **The first vertex map** from the nerve of the category of simplices of `X` to `X`. -/
@[expose] def firstVertex (X : SSet.{u}) : nerve X.Elements ⟶ X where
  app n := ↾fun c : ComposableArrows X.Elements n.unop.len ↦ X.map (firstPath c).op (c.obj 0).val
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro (c : ComposableArrows X.Elements n.unop.len)
    change X.map (firstPath (f.unop.toOrderHom.monotone.functor ⋙ c)).op
        (c.obj (f.unop.toOrderHom 0)).val = X.map f (X.map (firstPath c).op (c.obj 0).val)
    have h := (c.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0)))).map_val
    rw [← h]
    erw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
    exact congrArg (fun g ↦ X.map g (c.obj 0).val)
      (Quiver.Hom.unop_inj (firstPath_reindex (n := n.unop.len) (m := m.unop.len) c f.unop))

theorem firstVertex_app {n : ℕ} (c : ComposableArrows X.Elements n) :
    (firstVertex X).app (op ⦋n⦌) c = X.map (firstPath c).op (c.obj 0).val := rfl

theorem firstVertex_natural (f : X ⟶ Y) :
    nerveMap (NatTrans.mapElements f) ≫ firstVertex Y = firstVertex X ≫ f := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun
    (c : ComposableArrows X.Elements n.unop.len) ↦ ?_)
  exact (NatTrans.naturality_apply f (firstPath c).op (c.obj 0).val).symm

/-- The edges of the category of simplices which preserve the first vertex. -/
@[expose] def firstMarking (X : SSet.{u}) : Set ((nerve X.Elements) _⦋1⦌) :=
  {w | (w.map (homOfLE (Fin.zero_le (1 : Fin 2)))).hom.unop.toOrderHom 0 = 0}

theorem mem_firstMarking_iff {x y : X.Elements} (φ : x ⟶ y) :
    (nerve.edgeMk φ).edge ∈ firstMarking X ↔ φ.hom.unop.toOrderHom 0 = 0 := Iff.rfl

theorem mapElements_mem_firstMarking (f : X ⟶ Y) (w : (nerve X.Elements) _⦋1⦌)
    (hw : w ∈ firstMarking X) : (nerveMap (NatTrans.mapElements f)).app _ w ∈ firstMarking Y := hw

private theorem arrow_cases_aux {F : SimplexCategoryᵒᵖ ⥤ Type u} {x : F.Elements}
    {motive : ∀ y : F.Elements, (x ⟶ y) → Prop}
    (h : ∀ (o : SimplexCategoryᵒᵖ) (f : x.obj ⟶ o), motive (.mk (F.map f x.val)) ⟨f, rfl⟩)
    (o : SimplexCategoryᵒᵖ) (f : x.obj ⟶ o) (y : F.obj o) (k : F.map f x.val = y) :
    motive (.mk y) ⟨f, k⟩ := by
  subst k
  exact h _ f

/-- An arrow out of an element is determined by its underlying arrow. -/
private theorem arrow_cases {F : SimplexCategoryᵒᵖ ⥤ Type u} {x : F.Elements}
    {motive : ∀ y : F.Elements, (x ⟶ y) → Prop}
    (h : ∀ (o : SimplexCategoryᵒᵖ) (f : x.obj ⟶ o), motive (.mk (F.map f x.val)) ⟨f, rfl⟩)
    (y : F.Elements) (φ : x ⟶ y) : motive y φ := by
  exact arrow_cases_aux h y.obj φ.hom y.val φ.map_val

/-- The first object of a string of arrows. -/
@[expose] def firstObject (C : Type u) [Category.{0} C] : (nerve C).Elements ⥤ C where
  obj x := x.val.obj 0
  map {x y} φ := x.val.map (homOfLE (Fin.zero_le (φ.hom.unop.toOrderHom 0))) ≫
    eqToHom (by rw [← φ.map_val]; rfl)
  map_id x := by
    exact (Category.comp_id _).trans (x.val.map_id _)
  map_comp {x y z} φ ψ := by
    induction z, ψ using arrow_cases with | _ o₂ ψ
    induction y, φ using arrow_cases with | _ o₁ φ
    refine (Category.comp_id _).trans (Eq.trans ?_
      (congrArg₂ (· ≫ ·) (Category.comp_id _) (Category.comp_id _)).symm)
    exact x.val.map_comp (homOfLE (Fin.zero_le (φ.unop.toOrderHom 0)))
      (homOfLE (φ.unop.toOrderHom.monotone (Fin.zero_le (ψ.unop.toOrderHom 0))))

private theorem firstObject_map (C : Type u) [Category.{0} C] {x y z : (nerve C).Elements}
    (φ : x ⟶ y) (ψ : y ⟶ z) :
    ∃ (h₁ : (firstObject C).obj y = x.val.obj (φ.hom.unop.toOrderHom 0))
      (h₂ : x.val.obj ((φ ≫ ψ).hom.unop.toOrderHom 0) = (firstObject C).obj z),
      (firstObject C).map ψ = eqToHom h₁ ≫ x.val.map
        (homOfLE (φ.hom.unop.toOrderHom.monotone (Fin.zero_le _))) ≫ eqToHom h₂ := by
  induction z, ψ using arrow_cases with | _ o₂ ψ
  induction y, φ using arrow_cases with | _ o₁ φ
  refine ⟨rfl, rfl, ?_⟩
  exact (Category.id_comp _).symm

private theorem conj_twice {C : Type u} [Category.{0} C] {k : ℕ} (F : ComposableArrows C k)
    {a b b' : Fin (k + 1)} (e : b' = b) (h : a ≤ b) (h' : a ≤ b') {A₁ B₁ : C}
    (h₀ : F.obj a = A₁) (h₁ : A₁ = F.obj a) (h₂ : F.obj b' = B₁) (k : B₁ = F.obj b) :
    F.map (homOfLE h) = eqToHom h₀ ≫ eqToHom h₁ ≫ F.map (homOfLE h') ≫ eqToHom h₂ ≫ eqToHom k := by
  subst e h₀ h₂
  simp

theorem firstVertex_nerve (C : Type u) [Category.{0} C] :
    firstVertex (nerve C) = nerveMap (firstObject C) := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun
    (c : ComposableArrows (nerve C).Elements n.unop.len) ↦ ?_)
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun i j h ↦ ?_)
  · change (c.obj 0).val.obj _ = (c.obj i).val.obj 0
    rw [← (c.map (homOfLE (Fin.zero_le i))).map_val]
    rfl
  · obtain ⟨h₁, h₂, e⟩ := firstObject_map C (c.map (homOfLE (Fin.zero_le i))) (c.map h)
    change _ = eqToHom _ ≫ (firstObject C).map (c.map h) ≫ eqToHom _
    rw [e]
    rw [Category.assoc, Category.assoc]
    refine conj_twice (c.obj 0).val ?_ _ _ _ h₁ h₂ _
    rw [← Functor.map_comp]
    rfl

end FirstVertex

section Cells

variable {X Y W W' : SSet.{u}}

/-- The nerve of the category of simplices. -/
@[expose] def cells (X : SSet.{u}) : SSet.{u} := nerve X.Elements

/-- The functoriality of the nerve of the category of simplices. -/
@[expose] def cellsMap (f : X ⟶ Y) : cells X ⟶ cells Y := nerveMap (NatTrans.mapElements f)

/-- The first vertex map, with source written as `cells X`. -/
@[expose] def first (X : SSet.{u}) : cells X ⟶ X := firstVertex X

@[reassoc]
theorem cellsMap_first (f : X ⟶ Y) : cellsMap f ≫ first Y = first X ≫ f := firstVertex_natural f

@[reassoc]
theorem cellsMap_comp {Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    cellsMap (f ≫ g) = cellsMap f ≫ cellsMap g := rfl

theorem cellsMap_id : cellsMap (𝟙 X) = 𝟙 _ := rfl

/-- The families of maps, one from the nerve of simplices of each simplex. -/
@[expose] def pieces (W : SSet.{u}) : SSet.{u} where
  obj n := cells (stdSimplex.obj n.unop) ⟶ W
  map f := ↾fun g ↦ cellsMap (SSet.stdSimplex.map f.unop) ≫ g
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro g
    change cellsMap (SSet.stdSimplex.map (𝟙 _)) ≫ g = g
    rw [CategoryTheory.Functor.map_id, cellsMap_id, Category.id_comp]
  map_comp f f' := by
    apply ConcreteCategory.hom_ext
    intro g
    change cellsMap (SSet.stdSimplex.map (f'.unop ≫ f.unop)) ≫ g = _
    rw [CategoryTheory.Functor.map_comp, cellsMap_comp, Category.assoc]
    rfl

/-- The restrictions of a map on the nerve of simplices to the single simplices. -/
@[expose] def restrictPieces (g : cells X ⟶ W) : X ⟶ pieces W where
  app n := ↾fun x ↦ cellsMap (yonedaEquiv (n := n.unop).symm x) ≫ g
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro x
    change cellsMap (yonedaEquiv.symm (X.map f x)) ≫ g =
      cellsMap (SSet.stdSimplex.map f.unop) ≫ cellsMap (yonedaEquiv.symm x) ≫ g
    rw [← cellsMap_comp_assoc]
    congr 2
    exact yonedaEquiv_symm_map f.unop x

/-- A chain of elements over a given chain of simplices. -/
@[expose] def chainOf {F : SimplexCategoryᵒᵖ ⥤ Type u} {k : ℕ}
    (G : ComposableArrows SimplexCategoryᵒᵖ k) (v : ∀ i, F.obj (G.obj i))
    (hv : ∀ (i j) (f : i ⟶ j), F.map (G.map f) (v i) = v j) : ComposableArrows F.Elements k where
  obj i := .mk (v i)
  map f := ⟨G.map f, hv _ _ f⟩
  map_id i := Functor.Elements.Hom.ext (G.map_id i)
  map_comp f g := Functor.Elements.Hom.ext (G.map_comp f g)

private theorem chainOf_congr {F : SimplexCategoryᵒᵖ ⥤ Type u} {k : ℕ}
    (G : ComposableArrows SimplexCategoryᵒᵖ k) {v v' : ∀ i, F.obj (G.obj i)}
    (hv : ∀ (i j) (f : i ⟶ j), F.map (G.map f) (v i) = v j)
    (hv' : ∀ (i j) (f : i ⟶ j), F.map (G.map f) (v' i) = v' j) (h : ∀ i, v i = v' i) :
    chainOf G v hv = chainOf G v' hv' := by
  obtain rfl : v = v' := funext h
  rfl

private theorem chainOf_inj (f : X ⟶ Y) (hf : ∀ n, Function.Injective (f.app n)) {k : ℕ}
    {G G' : ComposableArrows SimplexCategoryᵒᵖ k} (hG : G = G')
    {v : ∀ i, X.obj (G.obj i)} {v' : ∀ i, X.obj (G'.obj i)}
    (hv : ∀ (i j) (f : i ⟶ j), X.map (G.map f) (v i) = v j)
    (hv' : ∀ (i j) (f : i ⟶ j), X.map (G'.map f) (v' i) = v' j)
    (h : chainOf G v hv ⋙ NatTrans.mapElements f = chainOf G' v' hv' ⋙ NatTrans.mapElements f) :
    chainOf G v hv = chainOf G' v' hv' := by
  subst hG
  refine chainOf_congr G hv hv' fun i ↦ hf _ ?_
  have h' := Functor.congr_obj h i
  injection h'

instance cellsMap_mono (f : X ⟶ Y) [Mono f] : Mono (cellsMap f) := by
  have (n : SimplexCategoryᵒᵖ) : Mono ((cellsMap f).app n) := by
    refine (mono_iff_injective _).2 ?_
    intro (c : ComposableArrows X.Elements n.unop.len)
      (d : ComposableArrows X.Elements n.unop.len) h
    exact chainOf_inj f (fun n ↦ (mono_iff_injective _).1 inferInstance)
      (congrArg (· ⋙ Functor.Elements.π Y) h) (fun i j f ↦ (c.map f).map_val)
      (fun i j f ↦ (d.map f).map_val) h
  exact NatTrans.mono_of_mono_app _

/-- The chain in the simplices of the first simplex of a chain. -/
@[expose] def unwind {k : ℕ} (c : ComposableArrows X.Elements k) :
    ComposableArrows (SSet.stdSimplex.{u}.obj (c.obj 0).obj.unop).Elements k :=
  chainOf (c ⋙ Functor.Elements.π X)
    (fun i ↦ stdSimplex.objEquiv.symm (c.map (homOfLE (Fin.zero_le i))).hom.unop) (fun i j f ↦ by
      have e : c.map (homOfLE (Fin.zero_le j)) = c.map (homOfLE (Fin.zero_le i)) ≫ c.map f := by
        rw [← Functor.map_comp]; rfl
      rw [e]
      rfl)

private theorem unwind_map {k : ℕ} (c : ComposableArrows X.Elements k) :
    (cellsMap (yonedaEquiv.symm (c.obj 0).val)).app (op ⦋k⦌) (unwind c) = c := by
  refine chainOf_congr (c ⋙ Functor.Elements.π X) _ (fun i j f ↦ (c.map f).map_val) (fun i ↦ ?_)
  refine Eq.trans ?_ (c.map (homOfLE (Fin.zero_le i))).map_val
  exact yonedaEquiv_symm_app_objEquiv_symm _ _

/-- Every chain of simplices comes from the simplices of a single simplex. -/
theorem cells_surjective (n : ℕ) (c : (cells X) _⦋n⦌) :
    ∃ (m : ℕ) (x : Δ[m] ⟶ X) (c' : (cells Δ[m]) _⦋n⦌), (cellsMap x).app _ c' = c :=
  ⟨_, _, _, unwind_map (show ComposableArrows X.Elements n from c)⟩

private theorem unwind_reindex {k m : ℕ} (c : ComposableArrows X.Elements k)
    (f : ⦋m⦌ ⟶ ⦋k⦌) :
    (cellsMap (SSet.stdSimplex.map (c.map (homOfLE (Fin.zero_le (f.toOrderHom 0)))).hom.unop)).app
      (op ⦋m⦌) (unwind (f.toOrderHom.monotone.functor ⋙ c)) =
        f.toOrderHom.monotone.functor ⋙ unwind c := by
  refine chainOf_congr (f.toOrderHom.monotone.functor ⋙ c ⋙ Functor.Elements.π X) _
    (fun i j g ↦ ((unwind c).map (f.toOrderHom.monotone.functor.map g)).map_val) (fun i ↦ ?_)
  have e : c.map (homOfLE (Fin.zero_le (f.toOrderHom i))) =
      c.map (homOfLE (Fin.zero_le (f.toOrderHom 0))) ≫
        c.map (homOfLE (f.toOrderHom.monotone (Fin.zero_le i))) := by
    rw [← Functor.map_comp]; rfl
  exact congrArg (fun g ↦ stdSimplex.objEquiv.symm (Functor.Elements.Hom.hom g).unop) e.symm

/-- The map on the nerve of simplices glued from its restrictions to the single simplices. -/
@[expose] def gluePieces (l : X ⟶ pieces W) : cells X ⟶ W where
  app n := ↾fun c : ComposableArrows X.Elements n.unop.len ↦
    (show cells _ ⟶ W from l.app _ (c.obj 0).val).app (op ⦋n.unop.len⦌) (unwind c)
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro (c : ComposableArrows X.Elements n.unop.len)
    have h₁ := unwind_reindex (m := m.unop.len) c f.unop
    have h₂ := (c.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0)))).map_val
    have h₃ := NatTrans.naturality_apply l
      (c.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0)))).hom (c.obj 0).val
    rw [h₂] at h₃
    refine (congrArg (fun g : cells _ ⟶ W ↦ g.app (op ⦋m.unop.len⦌)
      (unwind (f.unop.toOrderHom.monotone.functor ⋙ c))) h₃).trans ?_
    refine (congrArg ((show cells _ ⟶ W from l.app _ (c.obj 0).val).app (op ⦋m.unop.len⦌))
      h₁).trans ?_
    exact NatTrans.naturality_apply (show cells _ ⟶ W from l.app _ (c.obj 0).val) f (unwind c)

theorem glue_restrict (g : cells X ⟶ W) : gluePieces (restrictPieces g) = g := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun
    (c : ComposableArrows X.Elements n.unop.len) ↦ ?_)
  exact congrArg (g.app (op ⦋n.unop.len⦌)) (unwind_map c)

theorem restrict_glue (l : X ⟶ pieces W) : restrictPieces (gluePieces l) = l := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun
    (c : ComposableArrows (SSet.stdSimplex.obj n.unop).Elements m.unop.len) ↦ ?_)
  let φ : (c.obj 0).obj.unop ⟶ n.unop := stdSimplex.objEquiv (c.obj 0).val
  have hφ : SSet.stdSimplex.map φ = yonedaEquiv.symm (c.obj 0).val := by
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_map]
    exact stdSimplex.objEquiv.symm_apply_apply _
  have h₁ : (yonedaEquiv.symm x).app _ (c.obj 0).val = X.map φ.op x := by
    rw [← yonedaEquiv_symm_app_objEquiv_symm x φ]
    exact congrArg ((yonedaEquiv.symm x).app _) (stdSimplex.objEquiv.symm_apply_apply _).symm
  have h₃ := NatTrans.naturality_apply l φ.op x
  rw [← h₁] at h₃
  refine (congrArg (fun g : cells _ ⟶ W ↦ g.app (op ⦋m.unop.len⦌) (unwind
    ((nerveMap (NatTrans.mapElements (yonedaEquiv.symm x))).app (op ⦋m.unop.len⦌) c))) h₃).trans ?_
  refine congrArg ((show cells _ ⟶ W from l.app _ x).app (op ⦋m.unop.len⦌)) ?_
  change (cellsMap (SSet.stdSimplex.map φ)).app (op ⦋m.unop.len⦌) (unwind c) = c
  rw [hφ]
  exact unwind_map c

theorem restrictPieces_natural (f : X ⟶ Y) (g : cells Y ⟶ W) :
    restrictPieces (cellsMap f ≫ g) = f ≫ restrictPieces g := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  change cellsMap (yonedaEquiv.symm x) ≫ cellsMap f ≫ g =
    cellsMap (yonedaEquiv.symm (f.app _ x)) ≫ g
  rw [← cellsMap_comp_assoc, yonedaEquiv_symm_comp]

/-- Maps out of the nerve of simplices are determined on the cells. -/
theorem cells_hom_ext {g g' : cells X ⟶ W}
    (h : ∀ (n : ℕ) (x : Δ[n] ⟶ X), cellsMap x ≫ g = cellsMap x ≫ g') : g = g' := by
  rw [← glue_restrict g, ← glue_restrict g']
  congr 1
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  exact h n.unop.len (yonedaEquiv.symm x)

end Cells

end Masullo.Complete.EInfinity.SectionLimit
