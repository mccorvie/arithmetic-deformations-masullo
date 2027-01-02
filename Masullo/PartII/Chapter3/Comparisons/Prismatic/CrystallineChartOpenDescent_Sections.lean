module

public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Sections of an abelian presheaf on a presheaf of sets

Complete, Theorem II.3.8.2.1, pp. 208–209.

Let `F` be an abelian presheaf and `P` a presheaf of sets on a category. The maps from `P` to the
underlying presheaf of sets of `F` form an abelian group `(sectionsOn.obj F).obj (op P)`.

* On a representable presheaf these are the values of `F` (`evalAt_bijective`).
* The compatible families of `F` restrict to sections on every `P` (`augment`).
* If `P` is the restriction along a functor `j` of the presheaf represented by an object `W`, then
  these are the values at `W` of the right Kan extension of `F` along `j` (`kanSections_bijective`).
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.OpenDescent

open CategoryTheory CategoryTheory.Limits Opposite

universe v w v' u'

variable {𝒞 : Type w} [Category.{v} 𝒞]

section Sections

variable (F : 𝒞ᵒᵖ ⥤ AddCommGrpCat.{w}) (P : 𝒞ᵒᵖ ⥤ Type w)

/-- The group of natural families of sections of `F` indexed by the elements of `P`. -/
@[expose] def sectionsGroup : AddSubgroup (∀ V : 𝒞ᵒᵖ, P.obj V → F.obj V) where
  carrier := {s | ∀ ⦃V W : 𝒞ᵒᵖ⦄ (k : V ⟶ W) (x : P.obj V), F.map k (s V x) = s W (P.map k x)}
  add_mem' hs ht _ _ k x := (map_add (F.map k).hom _ _).trans
    (congrArg₂ (· + ·) (hs k x) (ht k x))
  zero_mem' _ _ k _ := map_zero (F.map k).hom
  neg_mem' hs _ _ k x := (map_neg (F.map k).hom _).trans (congrArg (- ·) (hs k x))

theorem mem_sectionsGroup_iff (s : ∀ V : 𝒞ᵒᵖ, P.obj V → F.obj V) :
    s ∈ sectionsGroup F P ↔
      ∀ ⦃V W : 𝒞ᵒᵖ⦄ (k : V ⟶ W) (x : P.obj V), F.map k (s V x) = s W (P.map k x) := Iff.rfl

/-- The sections of `F` on `P` are the maps of presheaves of sets from `P` to `F`. -/
@[expose] def sectionsEquiv :
    sectionsGroup F P ≃ (P ⟶ F ⋙ CategoryTheory.forget AddCommGrpCat.{w}) where
  toFun s :=
    { app := fun V => ↾(s.val V)
      naturality := fun _ _ k => ConcreteCategory.hom_ext _ _ fun x => (s.property k x).symm }
  invFun t := ⟨fun V x => t.app V x, fun _ _ k x =>
    (ConcreteCategory.congr_hom (t.naturality k) x).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Sections

/-- Sections of an abelian presheaf on a presheaf of sets, as a functor of both. -/
@[expose] def sectionsOn :
    (𝒞ᵒᵖ ⥤ AddCommGrpCat.{w}) ⥤ (𝒞ᵒᵖ ⥤ Type w)ᵒᵖ ⥤ AddCommGrpCat.{w} where
  obj F :=
    { obj := fun P => AddCommGrpCat.of (sectionsGroup F P.unop)
      map := fun a => AddCommGrpCat.ofHom
        { toFun := fun s => ⟨fun V x => s.val V (a.unop.app V x), fun _ W k x =>
            (s.property k _).trans (congrArg (s.val W)
              (ConcreteCategory.congr_hom (a.unop.naturality k) x).symm)⟩
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map g :=
    { app := fun _ => AddCommGrpCat.ofHom
        { toFun := fun s => ⟨fun V x => g.app V (s.val V x), fun V W k x =>
            (ConcreteCategory.congr_hom (g.naturality k) (s.val V x)).symm.trans
              (congrArg (g.app W) (s.property k x))⟩
          map_zero' := Subtype.ext (funext fun V => funext fun _ => map_zero (g.app V).hom)
          map_add' := fun _ _ => Subtype.ext (funext fun V => funext fun _ =>
            map_add (g.app V).hom _ _) }
      naturality := fun _ _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Restriction of sections along a map of presheaves of sets. -/
theorem sectionsOn_restrict (F : 𝒞ᵒᵖ ⥤ AddCommGrpCat.{w}) {P Q : 𝒞ᵒᵖ ⥤ Type w} (a : P ⟶ Q)
    (s : (sectionsOn.obj F).obj (op Q)) (V : 𝒞ᵒᵖ) (x : P.obj V) :
    (show sectionsGroup F P from (sectionsOn.obj F).map a.op s).val V x =
      (show sectionsGroup F Q from s).val V (a.app V x) := rfl

/-- The action of a map of abelian presheaves on sections. -/
theorem sectionsOn_coefficient {F F' : 𝒞ᵒᵖ ⥤ AddCommGrpCat.{w}} (g : F ⟶ F') (P : 𝒞ᵒᵖ ⥤ Type w)
    (s : (sectionsOn.obj F).obj (op P)) (V : 𝒞ᵒᵖ) (x : P.obj V) :
    (show sectionsGroup F' P from (sectionsOn.map g).app (op P) s).val V x =
      g.app V ((show sectionsGroup F P from s).val V x) := rfl

/-- Two sections on `P` agree if their values agree. -/
theorem sectionsOn_ext (F : 𝒞ᵒᵖ ⥤ AddCommGrpCat.{w}) {P : 𝒞ᵒᵖ ⥤ Type w}
    {s t : (sectionsOn.obj F).obj (op P)}
    (h : ∀ V x, (show sectionsGroup F P from s).val V x =
      (show sectionsGroup F P from t).val V x) : s = t :=
  Subtype.ext (funext fun V => funext fun x => h V x)

instance sectionsOn_additive : (sectionsOn (𝒞 := 𝒞)).Additive where
  map_add := rfl

section Evaluation

variable (F : 𝒞ᵒᵖ ⥤ AddCommGrpCat.{w}) {P Q : 𝒞ᵒᵖ ⥤ Type w}

/-- The value of a section on `P` at an element of `P`. -/
@[expose] def evalAt (V : 𝒞ᵒᵖ) (x : P.obj V) : (sectionsOn.obj F).obj (op P) ⟶ F.obj V :=
  AddCommGrpCat.ofHom
    { toFun := fun s => (show sectionsGroup F P from s).val V x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

theorem evalAt_apply (V : 𝒞ᵒᵖ) (x : P.obj V) (s : (sectionsOn.obj F).obj (op P)) :
    evalAt F V x s = (show sectionsGroup F P from s).val V x := rfl

/-- Values are compatible with the restriction maps of `F`. -/
theorem evalAt_map {V W : 𝒞ᵒᵖ} (k : V ⟶ W) (x : P.obj V) :
    evalAt F V x ≫ F.map k = evalAt F W (P.map k x) :=
  ConcreteCategory.hom_ext _ _ fun s => (show sectionsGroup F P from s).property k x

/-- Values are compatible with maps of presheaves of sets. -/
theorem restrict_evalAt (a : P ⟶ Q) (V : 𝒞ᵒᵖ) (x : P.obj V) :
    (sectionsOn.obj F).map a.op ≫ evalAt F V x = evalAt F V (a.app V x) := rfl

/-- Values are natural in `F`. -/
theorem coefficient_evalAt {F' : 𝒞ᵒᵖ ⥤ AddCommGrpCat.{w}} (g : F ⟶ F') (V : 𝒞ᵒᵖ) (x : P.obj V) :
    (sectionsOn.map g).app (op P) ≫ evalAt F' V x = evalAt F V x ≫ g.app V := rfl

end Evaluation

section Augmentation

variable (F : 𝒞ᵒᵖ ⥤ AddCommGrpCat.{w})

/-- A cone over `F` gives sections of `F` on every presheaf of sets. -/
@[expose] def augment (c : Cone F) (P : 𝒞ᵒᵖ ⥤ Type w) : c.pt ⟶ (sectionsOn.obj F).obj (op P) :=
  AddCommGrpCat.ofHom
    { toFun := fun s => (⟨fun V _ => c.π.app V s, fun _ _ k _ =>
        ConcreteCategory.congr_hom (c.w k) s⟩ : sectionsGroup F P)
      map_zero' := Subtype.ext (funext fun V => funext fun _ => map_zero (c.π.app V).hom)
      map_add' := fun _ _ => Subtype.ext (funext fun V => funext fun _ =>
        map_add (c.π.app V).hom _ _) }

/-- The values of the sections from a cone are its projections. -/
theorem augment_evalAt (c : Cone F) {P : 𝒞ᵒᵖ ⥤ Type w} (V : 𝒞ᵒᵖ) (x : P.obj V) :
    augment F c P ≫ evalAt F V x = c.π.app V := rfl

/-- The sections from a cone are compatible with maps of presheaves of sets. -/
theorem augment_restrict (c : Cone F) {P Q : 𝒞ᵒᵖ ⥤ Type w} (a : P ⟶ Q) :
    augment F c Q ≫ (sectionsOn.obj F).map a.op = augment F c P := rfl

end Augmentation


section Representable

variable {ℒ : Type (v+1)} [LargeCategory.{v} ℒ] (F : ℒᵒᵖ ⥤ AddCommGrpCat.{v+1})

/-- On a representable presheaf the sections are the values of `F`. -/
theorem evalAt_bijective (V : ℒ) :
    Function.Bijective (evalAt F (P := uliftYoneda.{v+1}.obj V) (op V) (ULift.up (𝟙 V))) := by
  constructor
  · intro s t h
    refine sectionsOn_ext F fun W x => ?_
    have hx : (uliftYoneda.{v+1}.obj V).map x.down.op (ULift.up (𝟙 V)) = x :=
      ULift.down_injective (Category.comp_id x.down)
    have hs := (show sectionsGroup F _ from s).property x.down.op (ULift.up (𝟙 V))
    have ht := (show sectionsGroup F _ from t).property x.down.op (ULift.up (𝟙 V))
    rw [hx] at hs ht
    exact hs.symm.trans ((congrArg (F.map x.down.op) h).trans ht)
  · intro y
    refine ⟨show sectionsGroup F _ from ⟨fun W x => F.map x.down.op y, fun W W' k x => ?_⟩, ?_⟩
    · exact (ConcreteCategory.congr_hom (F.map_comp x.down.op k) y).symm
    · exact ConcreteCategory.congr_hom (F.map_id (op V)) y

variable {𝒟 : Type u'} [Category.{v} 𝒟] (j : ℒ ⥤ 𝒟)

/-- The restriction along `j` of the presheaf represented by `W`, in the universe of `F`. -/
@[expose] def under (W : 𝒟) : ℒᵒᵖ ⥤ Type (v+1) :=
  j.op ⋙ yoneda.obj W ⋙ uliftFunctor.{v+1}

/-- An arrow `W ⟶ W'` acts on the restrictions of the represented presheaves. -/
@[expose] def underMap {W W' : 𝒟} (k : W ⟶ W') : under j W ⟶ under j W' :=
  Functor.whiskerLeft j.op (Functor.whiskerRight (yoneda.map k) uliftFunctor.{v+1})

variable {F j}

/-- The values of an extension of `F` along `j` give sections of `F` on the objects over `W`. -/
@[expose] def extensionSections (E : j.op.RightExtension F) (W : 𝒟) :
    E.left.obj (op W) ⟶ (sectionsOn.obj F).obj (op (under j W)) :=
  AddCommGrpCat.ofHom
    { toFun := fun s => (⟨fun V x => E.hom.app V (E.left.map x.down.op s), fun _ V' k x =>
        (ConcreteCategory.congr_hom (E.hom.naturality k) _).symm.trans
          (congrArg (E.hom.app V') (ConcreteCategory.congr_hom
            (E.left.map_comp x.down.op (j.op.map k)) s).symm)⟩ : sectionsGroup F (under j W))
      map_zero' := Subtype.ext (funext fun V => funext fun x =>
        (congrArg (E.hom.app V) (map_zero (E.left.map x.down.op).hom)).trans
          (map_zero (E.hom.app V).hom))
      map_add' := fun _ _ => Subtype.ext (funext fun V => funext fun x =>
        (congrArg (E.hom.app V) (map_add (E.left.map x.down.op).hom _ _)).trans
          (map_add (E.hom.app V).hom _ _)) }

theorem extensionSections_evalAt (E : j.op.RightExtension F) (W : 𝒟) (V : ℒ) (x : j.obj V ⟶ W) :
    extensionSections E W ≫ evalAt F (P := under j W) (op V) (ULift.up x) =
      E.left.map x.op ≫ E.hom.app (op V) := rfl

/-- These maps are natural in the object `W`. -/
theorem extensionSections_naturality (E : j.op.RightExtension F) {W W' : 𝒟} (k : W ⟶ W') :
    E.left.map k.op ≫ extensionSections E W =
      extensionSections E W' ≫ (sectionsOn.obj F).map (underMap j k).op :=
  ConcreteCategory.hom_ext _ _ fun s => sectionsOn_ext F fun V x =>
    congrArg (E.hom.app V) (ConcreteCategory.congr_hom (E.left.map_comp k.op x.down.op) s).symm

/-- For a pointwise right Kan extension the sections of `F` on the objects over `W` are the value
of the extension at `W`. -/
theorem extensionSections_bijective (E : j.op.RightExtension F)
    (hE : E.IsPointwiseRightKanExtension) (W : 𝒟) :
    Function.Bijective (extensionSections E W) := by
  have h := (Types.isLimit_iff _).mp
    ⟨isLimitOfPreserves (CategoryTheory.forget AddCommGrpCat.{v+1}) (hE (op W))⟩
  constructor
  · intro s t e
    let σ (z : StructuredArrow (op W) j.op) : F.obj z.right := E.hom.app _ (E.left.map z.hom s)
    obtain ⟨y, _, hy⟩ := h (fun z => σ z) (fun {z z'} k => by
      exact ConcreteCategory.congr_hom ((E.coneAt (op W)).w k) s)
    exact (hy s fun _ => rfl).trans (hy t fun z =>
      (congrArg (fun r => evalAt F (P := under j W) z.right (ULift.up z.hom.unop) r) e).symm).symm
  · intro t
    obtain ⟨y, hy, _⟩ := h (fun z => evalAt F (P := under j W) z.right (ULift.up z.hom.unop) t)
      (fun {z z'} k => by
        refine ((show sectionsGroup F _ from t).property k.right (ULift.up z.hom.unop)).trans ?_
        refine congrArg (fun r => (show sectionsGroup F (under j W) from t).val z'.right
          (ULift.up r)) ?_
        exact congrArg Quiver.Hom.unop (StructuredArrow.w k))
    exact ⟨y, sectionsOn_ext F fun V x => hy (StructuredArrow.mk x.down.op)⟩

end Representable

end Masullo.ADIV.PrimeComparison.CrystallineTower.OpenDescent
