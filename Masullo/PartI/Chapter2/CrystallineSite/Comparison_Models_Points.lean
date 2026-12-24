module

public import Mathlib.CategoryTheory.Sites.Point.Conservative
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Masullo.PartI.Chapter2.CrystallineSite.Comparison_Models_Points_Imports

/-!
# Local cones and restriction of injectives (Complete I.2.1.2.1, p. 56)

The left adjoint to restriction is sheafified left Kan extension.
To test preservation of monomorphisms, compose with each fibre functor.
The right adjoint then takes a module to the diagram of products indexed
by lifts at that point. Its injectivity follows from exactness of colimits
over the opposite category of elements, where spans have cocones and
parallel arrows can be coequalized.
-/

noncomputable section
namespace Masullo.Complete.CrystallineSite.Comparison.Presentation
open CategoryTheory Limits Opposite

variable {C J : Type} [SmallCategory C] [SmallCategory J] {D : Type 1} [Category.{0} D]
  {Y : D} {U : C ⥤ D} {q : J ⥤ C} {H : GrothendieckTopology C}

/-- The empty, discrete pair and parallel pair cases of the local cone condition.
The chart maps are written in the small category. -/
public structure Local (H : GrothendieckTopology C) (U : C ⥤ D) (q : J ⥤ C)
    (p : q ⋙ U ⟶ (Functor.const J).obj Y) : Prop where
  cover {A : C} (f : U.obj A ⟶ Y) : ∃ S ∈ H A, ∀ ⦃B⦄ (b : B ⟶ A), S b →
    ∃ (j : J) (g : B ⟶ q.obj j), U.map g ≫ p.app j = U.map b ≫ f
  pair {A : C} {i j : J} (f : A ⟶ q.obj i) (g : A ⟶ q.obj j)
      (h : U.map f ≫ p.app i = U.map g ≫ p.app j) :
    ∃ S ∈ H A, ∀ ⦃B⦄ (b : B ⟶ A), S b →
      ∃ (k : J) (u : k ⟶ i) (v : k ⟶ j) (a : B ⟶ q.obj k),
        a ≫ q.map u = b ≫ f ∧ a ≫ q.map v = b ≫ g
  parallel {A : C} {i j : J} (u v : i ⟶ j) (f : A ⟶ q.obj i)
      (h : f ≫ q.map u = f ≫ q.map v) :
    ∃ S ∈ H A, ∀ ⦃B⦄ (b : B ⟶ A), S b →
      ∃ (k : J) (t : k ⟶ i) (a : B ⟶ q.obj k),
        t ≫ u = t ≫ v ∧ a ≫ q.map t = b ≫ f

variable {p : q ⋙ U ⟶ (Functor.const J).obj Y}
  (Φ : GrothendieckTopology.Point.{0} H)

section Fibres
local notation "F" => (q ⋙ Φ.fiber)

private theorem map_apply {A B E : C} (f : A ⟶ B) (g : B ⟶ E) (w : Φ.fiber.obj A) :
    Φ.fiber.map (f ≫ g) w = Φ.fiber.map g (Φ.fiber.map f w) :=
  ConcreteCategory.congr_hom (Φ.fiber.map_comp f g) w

private theorem equalize (h : Local H U q p) {x y : (F).Elements} (u v : x ⟶ y) :
    ∃ (z : (F).Elements) (t : z ⟶ x), t ≫ u = t ≫ v := by
  let u' : Φ.fiber.elementsMk _ x.val ⟶ Φ.fiber.elementsMk _ y.val :=
    ⟨q.map u.hom, u.map_val⟩
  let v' : Φ.fiber.elementsMk _ x.val ⟶ Φ.fiber.elementsMk _ y.val :=
    ⟨q.map v.hom, v.map_val⟩
  obtain ⟨A, f, e⟩ := IsCofilteredOrEmpty.cone_maps u' v'
  obtain ⟨S, hS, hs⟩ := h.parallel u.hom v.hom f.hom (congrArg Functor.Elements.Hom.hom e)
  obtain ⟨B, b, hb, w, hw⟩ := Φ.jointly_surjective S hS A.val
  obtain ⟨k, t, a, ht, ha⟩ := hs b hb
  have hx : Φ.fiber.map (q.map t) (Φ.fiber.map a w) = x.val := by
    rw [← map_apply, ha, map_apply, hw]
    exact f.map_val
  exact ⟨(F).elementsMk k (Φ.fiber.map a w), ⟨t, hx⟩, Functor.Elements.Hom.ext ht⟩

private theorem refinePair (h : Local H U q p)
    {x y z : (F).Elements} (u : y ⟶ x) (v : z ⟶ x) :
    ∃ (w : (F).Elements) (_ : w ⟶ y) (_ : w ⟶ z), True := by
  let u' : Φ.fiber.elementsMk _ y.val ⟶ Φ.fiber.elementsMk _ x.val :=
    ⟨q.map u.hom, u.map_val⟩
  let v' : Φ.fiber.elementsMk _ z.val ⟶ Φ.fiber.elementsMk _ x.val :=
    ⟨q.map v.hom, v.map_val⟩
  obtain ⟨A, f, g, e⟩ := IsCofiltered.cospan u' v'
  have ee : f.hom ≫ q.map u.hom = g.hom ≫ q.map v.hom :=
    congrArg Functor.Elements.Hom.hom e
  have nat {i j : J} (a : i ⟶ j) : U.map (q.map a) ≫ p.app j = p.app i :=
    (p.naturality a).trans (Category.comp_id _)
  have he : U.map f.hom ≫ p.app y.obj = U.map g.hom ≫ p.app z.obj := by
    rw [← nat u.hom, ← nat v.hom, ← Category.assoc, ← Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp, ee]
  obtain ⟨S, hS, hs⟩ := h.pair f.hom g.hom he
  obtain ⟨B, b, hb, w, hw⟩ := Φ.jointly_surjective S hS A.val
  obtain ⟨k, i, j, a, hi, hj⟩ := hs b hb
  refine ⟨(F).elementsMk k (Φ.fiber.map a w), ⟨i, ?_⟩, ⟨j, ?_⟩, trivial⟩
  · change Φ.fiber.map (q.map i) (Φ.fiber.map a w) = y.val
    rw [← map_apply, hi, map_apply, hw]
    exact f.map_val
  · change Φ.fiber.map (q.map j) (Φ.fiber.map a w) = z.val
    rw [← map_apply, hj, map_apply, hw]
    exact g.map_val

variable (R : Type) [CommRing R]
private theorem exactFibres (h : Local H U q p) :
    HasExactColimitsOfShape (F).Elementsᵒᵖ (ModuleCat.{0} R) := by
  apply hasExactColimitsOfShape_of_isPseudofiltered
  · intro x y z u v
    obtain ⟨w, i, j, _⟩ := refinePair Φ h u.unop v.unop
    obtain ⟨t, a, e⟩ := equalize Φ h (i ≫ u.unop) (j ≫ v.unop)
    exact ⟨op t, (a ≫ i).op, (a ≫ j).op, Quiver.Hom.unop_inj
      ((Category.assoc _ _ _).trans (e.trans (Category.assoc _ _ _).symm))⟩
  · intro x y u v
    obtain ⟨w, t, e⟩ := equalize Φ h u.unop v.unop
    exact ⟨op w, t.op, Quiver.Hom.unop_inj e⟩

end Fibres

section Products
variable {R : Type} [CommRing R]
local notation "M" => (ModuleCat R : Type 1)
variable (F : J ⥤ Type) (I : ModuleCat.{0} R)
local notation "P" => (Functor.op F ⋙ (piConst.obj I))
local notation "π₀" => Functor.op (Functor.Elements.π F)

private theorem product_map {a b : J} (f : a ⟶ b) (x : F.obj a) :
    (P).map f.op ≫ Pi.π (fun _ : F.obj a => I) x =
      Pi.π (fun _ : F.obj b => I) (F.map f x) := by
  exact (Pi.map'_comp_π (f := fun _ : F.obj b => I) (g := fun _ : F.obj a => I)
    (F.map f) (fun _ => 𝟙 I) x).trans (Category.comp_id _)

private def fibresCocone {A : Jᵒᵖ ⥤ M} (g : A ⟶ P) : Cocone (π₀ ⋙ A) where
  pt := I
  ι := {
    app := fun i => g.app (op i.unop.obj) ≫ Pi.π (fun _ : F.obj i.unop.obj => I) i.unop.val
    naturality := by
      intro a b f
      erw [Functor.const_obj_map, Category.comp_id, ← Category.assoc,
        g.naturality f.unop.hom.op, Category.assoc, product_map]
      rw [f.unop.map_val]
      rfl }

private theorem injective_product [HasExactColimitsOfShape F.Elementsᵒᵖ M] [Injective I] :
    Injective (P) where
  factors {A B} g f hf := by
    let a := Functor.whiskerLeft (π₀) f
    have : Mono a := (NatTrans.mono_iff_mono_app a).mpr fun e =>
      (NatTrans.mono_iff_mono_app f).mp hf ((π₀).obj e)
    have : Mono (colimMap a) := inferInstanceAs (Mono (colim.map a))
    let d : colimit ((π₀) ⋙ A) ⟶ I := colimit.desc _ (fibresCocone F I g)
    let l := Injective.factorThru d (colimMap a)
    let v (j : Jᵒᵖ) := Pi.lift (f := fun _ : F.obj j.unop => I)
      (fun x => colimit.ι ((π₀) ⋙ B) (op (F.elementsMk j.unop x)) ≫ l)
    refine ⟨{ app := v, naturality := ?_ }, ?_⟩
    · intro i j t
      apply Pi.hom_ext
      intro x
      let u : F.elementsMk j.unop x ⟶ F.elementsMk i.unop (F.map t.unop x) :=
        ⟨t.unop, rfl⟩
      dsimp only [v]
      erw [Category.assoc, Pi.lift_comp_π, Category.assoc, product_map F I t.unop,
        Pi.lift_comp_π]
      exact colimit.w_assoc ((π₀) ⋙ B) u.op l
    · refine NatTrans.ext (funext fun j => Pi.hom_ext _ _ fun x => ?_)
      let e := op (F.elementsMk j.unop x)
      dsimp only [v, NatTrans.comp_app]
      erw [Category.assoc, Pi.lift_comp_π]
      have hv := congrArg (colimit.ι ((π₀) ⋙ A) e ≫ ·) (Injective.comp_factorThru d (colimMap a))
      rw [← Category.assoc, ι_colimMap, Category.assoc] at hv
      exact hv.trans (colimit.ι_desc (fibresCocone F I g) e)

end Products

variable (R : Type) [CommRing R]
local notation "M" => (ModuleCat R : Type 1)

private theorem point_mono (h : Local H U q p) :
    (q.op.lan ⋙ presheafToSheaf H M ⋙ Φ.sheafFiber (A := M)).PreservesMonomorphisms := by
  let adj := (q.op.lanAdjunction M).comp
    ((sheafificationAdjunction H M).comp (Φ.skyscraperSheafAdjunction (A := M)))
  have : HasExactColimitsOfShape (q ⋙ Φ.fiber).Elementsᵒᵖ M := exactFibres Φ R h
  have : ((Φ.skyscraperSheafFunctor (A := M) ⋙ sheafToPresheaf H M) ⋙
      (Functor.whiskeringLeft _ _ M).obj q.op).PreservesInjectiveObjects :=
    ⟨fun {I} hI => injective_product (q ⋙ Φ.fiber) I⟩
  exact Functor.preservesMonomorphisms_of_adjunction_of_preservesInjectiveObjects adj

/-- Paper: Complete I.2.1.2.1, p. 56.
Reconstruction: the local pair and equalizer conditions make the restriction
of any injective module sheaf an injective diagram on the presentations. -/
public theorem injective (h : Local H U q p)
    (hc : (⊤ : ObjectProperty (GrothendieckTopology.Point.{0} H)).IsConservativeFamilyOfPoints)
    (A : Sheaf H M) (ha : Injective A) : Injective (q.op ⋙ A.obj) := by
  have : (q.op.lan ⋙ presheafToSheaf H M).PreservesMonomorphisms := by
    constructor
    intro X Z f hf
    refine @(hc.jointlyReflectMonomorphisms M).mono _ _ _ _ _ ?_
    intro Ψ
    have := point_mono Ψ.obj R h
    exact (q.op.lan ⋙ presheafToSheaf H M ⋙ Ψ.obj.sheafFiber).map_mono f
  exact ((q.op.lanAdjunction M).comp (sheafificationAdjunction H M)).map_injective A ha

section Glue
variable {E : Type*} [Category* E] {G : Cᵒᵖ ⥤ E}

private theorem independent (h : Local H U q p) (hs : Presheaf.IsSheaf H G)
    (d : Cone (q.op ⋙ G)) {A : C} {i j : J} (f : A ⟶ q.obj i) (g : A ⟶ q.obj j)
    (e : U.map f ≫ p.app i = U.map g ≫ p.app j) :
    d.π.app (op i) ≫ G.map f.op = d.π.app (op j) ≫ G.map g.op := by
  obtain ⟨S, hS, hl⟩ := h.pair f g e
  apply hs.hom_ext ⟨S, hS⟩
  intro I
  obtain ⟨k, u, v, a, hu, hv⟩ := hl I.f I.hf
  have w {x y : J} (m : x ⟶ y) :
      d.π.app (op y) ≫ G.map (q.map m).op = d.π.app (op x) := d.w m.op
  rw [Category.assoc, Category.assoc, ← G.map_comp, ← G.map_comp, ← op_comp, ← op_comp,
    ← hu, ← hv, op_comp, op_comp, G.map_comp, G.map_comp, ← Category.assoc, w,
    ← Category.assoc, w]

private structure Lift {A : C} (f : U.obj A ⟶ Y) where
  B : C
  b : B ⟶ A
  j : J
  g : B ⟶ q.obj j
  w : U.map g ≫ p.app j = U.map b ≫ f

private theorem liftCover (h : Local H U q p) {A : C} (f : U.obj A ⟶ Y) :
    Sieve.ofArrows _ (fun i : Lift (p := p) f => i.b) ∈ H A := by
  obtain ⟨S, hS, hl⟩ := h.cover f
  refine H.superset_covering ?_ hS
  intro B b hb
  obtain ⟨j, g, e⟩ := hl b hb
  exact Sieve.ofArrows_mk _ _ (⟨B, b, j, g, e⟩ : Lift (p := p) f)

private theorem glue (h : Local H U q p) (hs : Presheaf.IsSheaf H G)
    (d : Cone (q.op ⋙ G)) {A : C} (f : U.obj A ⟶ Y) :
    ∃! m : d.pt ⟶ G.obj (op A), ∀ i : Lift (p := p) f,
      m ≫ G.map i.b.op = d.π.app (op i.j) ≫ G.map i.g.op := by
  refine hs.existsUnique_amalgamation_ofArrows _ (liftCover h f) _ ?_
  intro W i j a b e
  rw [Category.assoc, Category.assoc, ← G.map_comp, ← G.map_comp, ← op_comp, ← op_comp]
  apply independent h hs
  rw [U.map_comp, U.map_comp, Category.assoc, Category.assoc, i.w, j.w,
    ← Category.assoc, ← Category.assoc, ← U.map_comp, ← U.map_comp, e]

private def extend (h : Local H U q p) (hs : Presheaf.IsSheaf H G)
    (d : Cone (q.op ⋙ G)) : Cone ((CostructuredArrow.proj U Y).op ⋙ G) where
  pt := d.pt
  π := {
    app := fun i => (glue h hs d i.unop.hom).choose
    naturality := by
      intro i j u
      erw [Functor.const_obj_map, Category.id_comp]
      refine ((glue h hs d j.unop.hom).unique (glue h hs d j.unop.hom).choose_spec.1 ?_)
      intro r
      have e : U.map r.g ≫ p.app r.j = U.map (r.b ≫ u.unop.left) ≫ i.unop.hom := by
        rw [r.w, Functor.map_comp, Category.assoc, CostructuredArrow.w]
      erw [Category.assoc, ← G.map_comp, ← op_comp]
      exact (glue h hs d i.unop.hom).choose_spec.1 ⟨_, _, _, _, e⟩ }

variable (c : Cone ((CostructuredArrow.proj U Y).op ⋙ G))

/-- Restrict a cone over all maps to the chosen presentation. -/
@[expose] public def induced (p : q ⋙ U ⟶ (Functor.const J).obj Y) :
    Cone (q.op ⋙ G) where
  pt := c.pt
  π := {
    app := fun j => c.π.app (op (CostructuredArrow.mk (S := U) (p.app j.unop)))
    naturality := by
      intro i j f
      erw [Functor.const_obj_map, Category.id_comp]
      let v : CostructuredArrow.mk (S := U) (p.app j.unop) ⟶
          CostructuredArrow.mk (S := U) (p.app i.unop) :=
        CostructuredArrow.homMk (q.map f.unop) ((p.naturality f.unop).trans (Category.comp_id _))
      exact (c.w v.op).symm }

/-- Paper: Complete I.2.1.2.1, p. 56.
Reconstruction: local existence of lifts and common refinements allow
compatible sections over the presentation to glue on every chart. -/
public def inducedLimit (h : Local H U q p) (hs : Presheaf.IsSheaf H G)
    (hc : IsLimit c) : IsLimit (induced c p) where
  lift s := hc.lift (extend h hs s)
  fac s j := by
    let i := op (CostructuredArrow.mk (S := U) (p.app j.unop))
    refine (hc.fac (extend h hs s) i).trans ?_
    have e := (glue h hs s (p.app j.unop)).choose_spec.1
      ⟨_, 𝟙 _, j.unop, 𝟙 _, rfl⟩
    erw [op_id, G.map_id, Category.comp_id, Category.comp_id] at e
    exact e
  uniq s m hm := by
    apply hc.hom_ext
    intro i
    erw [hc.fac]
    refine (glue h hs s i.unop.hom).unique ?_ (glue h hs s i.unop.hom).choose_spec.1
    intro r
    let k := CostructuredArrow.mk (S := U) (U.map r.b ≫ i.unop.hom)
    let l := CostructuredArrow.mk (S := U) (p.app r.j)
    let u : k ⟶ i.unop := CostructuredArrow.homMk r.b rfl
    let v : k ⟶ l := CostructuredArrow.homMk r.g r.w
    erw [Category.assoc, ← hm (op r.j), Category.assoc]
    exact congrArg (m ≫ ·) ((c.w u.op).trans (c.w v.op).symm)

end Glue
section Neighbourhoods
open GrothendieckTopology.Point.ofIsCofiltered

/-- A sieve that is surjective on every fibre contains a neighbourhood
from each cofiltered basis of monomorphisms admitting local refinements. -/
public theorem neighbourhood {A : C} {S : Sieve A}
    (hs : ∀ (Φ : (⊤ : ObjectProperty (GrothendieckTopology.Point.{0} H)).FullSubcategory)
      (x : Φ.obj.fiber.obj A), ∃ (Y : C) (g : Y ⟶ A) (_ : S g) (y : Φ.obj.fiber.obj Y),
        Φ.obj.fiber.map g y = x)
    (P : ∀ (B : C), (B ⟶ A) → Prop) (hid : P A (𝟙 A))
    (hm : ∀ {B} (f : B ⟶ A), P B f → Mono f)
    (hr : ∀ {B T} (f : B ⟶ A) (g : T ⟶ A), P B f → P T g →
      ∃ (E : C) (a : E ⟶ B) (b : E ⟶ T), a ≫ f = b ≫ g ∧ P E (a ≫ f))
    (hl : ∀ {B} (f : B ⟶ A), P B f → ∀ (R : Sieve B), R ∈ H B →
      ∃ (T : C) (a : T ⟶ B), R a ∧ P T (a ≫ f)) :
    ∃ (B : C) (f : B ⟶ A), S f ∧ P B f := by
  let N : ObjectProperty (Over A) := fun V => P _ V.hom
  let F := N.ι ⋙ Over.forget A
  have : InitiallySmall.{0} N.FullSubcategory := initiallySmall_of_essentiallySmall _
  let top : N.FullSubcategory := ⟨Over.mk (𝟙 A), hid⟩
  have : IsCofiltered N.FullSubcategory := by
    refine { nonempty := ⟨top⟩, cone_objs := ?_, cone_maps := ?_ }
    · intro X Y
      obtain ⟨E, a, b, e, ha⟩ := hr X.obj.hom Y.obj.hom X.property Y.property
      refine ⟨⟨Over.mk (a ≫ X.obj.hom), ha⟩, ObjectProperty.homMk (Over.homMk a rfl),
        ObjectProperty.homMk (Over.homMk b e.symm), trivial⟩
    · intro X Y f g
      have : Mono Y.obj.hom := hm _ Y.property
      refine ⟨X, 𝟙 _, congrArg (𝟙 X ≫ ·) ?_⟩
      exact ObjectProperty.hom_ext N (Over.OverMorphism.ext
        ((cancel_mono Y.obj.hom).mp ((Over.w f.hom).trans (Over.w g.hom).symm)))
  let Φ : GrothendieckTopology.Point.{0} H :=
    GrothendieckTopology.Point.ofIsCofiltered F (by
      intro X R hR V f
      obtain ⟨T, a, ha, ht⟩ := hl V.obj.hom V.property _ (H.pullback_stable f hR)
      refine ⟨T, a ≫ f, ha, ⟨Over.mk (a ≫ V.obj.hom), ht⟩,
        ObjectProperty.homMk (Over.homMk a rfl), 𝟙 _, Category.id_comp _⟩)
  obtain ⟨Y, g, hg, y, e⟩ := hs ⟨Φ, trivial⟩ (fiberMk (p := F) (U := top) (𝟙 A))
  obtain ⟨V, f, hf⟩ := fiberMk_jointly_surjective (p := F) y
  have ev : fiberMk.{0} (p := F) (U := V) (f ≫ g) = fiberMk (p := F) (U := V) V.obj.hom := by
    let u : V ⟶ top := ObjectProperty.homMk (Over.homMk V.obj.hom (Category.comp_id _))
    exact (fiber_map_fiberMk F f g).symm.trans
      ((congrArg ((fiber F).map g) hf).trans (e.trans (fiberMk_map F u).symm))
  obtain ⟨W, w, hw⟩ := exists_of_fiberMk_eq_fiberMk ev
  refine ⟨_, W.obj.hom, ?_, W.property⟩
  have eq : (F.map w ≫ f) ≫ g = W.obj.hom :=
    (Category.assoc _ _ _).trans (hw.trans (Over.w w.hom))
  rw [← eq]
  exact S.downward_closed hg _

end Neighbourhoods

end Masullo.Complete.CrystallineSite.Comparison.Presentation
