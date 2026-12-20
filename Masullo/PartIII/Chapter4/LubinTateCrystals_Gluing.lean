module

public import Masullo.PartIII.Chapter4.LubinTateCrystals_Cover

/-! Complete III.4.3.5.1, p. 335. The ordinary section comparison for a
diagram of thickenings follows from local contractibility of the categories
of lifts. No acyclicity or affineness is needed for this step. -/

public section
noncomputable section
namespace Masullo.ADIII.LTCrystals.Points.LocalContraction
open CategoryTheory Limits Opposite

section Gluing
variable {I C : Type 1} [Category.{0} I] [Category.{0} C]
    {A : Type*} [Category* A] {J : GrothendieckTopology C} {K : I ⥤ Cᵒᵖ}
    {P : Cᵒᵖ ⥤ A}

local notation "L[" T "]" => CostructuredArrow K (op T)

private theorem same {D : Type*} [Category* D] (h : Contracts D) {V : Type*}
    (v : D → V) (hv : ∀ {a b}, (a ⟶ b) → v a = v b) (a b : D) : v a = v b := by
  obtain ⟨p, hp⟩ := h
  have he (x : D) : v x = v p := by
    suffices ∀ (f g : D ⥤ D),
        Relation.EqvGen (fun F G : D ⥤ D ↦ Nonempty (F ⟶ G)) f g →
        v (f.obj x) = v (g.obj x) from this _ _ hp
    intro f g e
    induction e with
    | rel _ _ i => exact hv (i.some.app x)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ e₁ e₂ => exact e₁.trans e₂
  exact (he a).trans (he b).symm

private def enough (J : GrothendieckTopology C) (K : I ⥤ Cᵒᵖ) : Prop :=
  ∀ T : C, ∀ s : Sieve T, (∀ ⦃U : C⦄ (f : U ⟶ T), Contracts (CostructuredArrow K (op U)) → s f) → s ∈ J T

private def points (h : enough J K) (T : C) : J.Cover T :=
  let s : Sieve T :=
    { arrows := fun U _ ↦ Nonempty L[U]
      downward_closed := by
        rintro U V f ⟨x⟩ g
        exact ⟨CostructuredArrow.mk (x.hom ≫ g.op)⟩ }
  ⟨s, h T s fun _ _ e ↦ ⟨e.choose⟩⟩

private theorem ext (h : enough J K) (hP : Presheaf.IsSheaf J P) {T : C} {D : A}
    (a b : D ⟶ P.obj (op T)) (he : ∀ {U : C} (f : U ⟶ T), Contracts L[U] →
      a ≫ P.map f.op = b ≫ P.map f.op) : a = b := by
  let s : Sieve T :=
    { arrows := fun _ f ↦ a ≫ P.map f.op = b ≫ P.map f.op
      downward_closed := by
        intro U V f hf g
        rw [op_comp, P.map_comp, ← Category.assoc, hf, Category.assoc] }
  exact hP.hom_ext ⟨s, h T s (fun _ f ↦ he f)⟩ _ _ fun x ↦ x.hf

variable [HasLimit (K ⋙ P)]

private def value {T : C} (x : L[T]) : limit (K ⋙ P) ⟶ P.obj (op T) :=
  limit.π (K ⋙ P) x.left ≫ P.map x.hom

private theorem mk_hom {i : I} {Y : Cᵒᵖ} (g : K.obj i ⟶ Y) :
    (CostructuredArrow.mk g).hom = g := rfl

private theorem agree (h : enough J K) (hP : Presheaf.IsSheaf J P) {T : C} (x y : L[T]) :
    value (P := P) x = value y := by
  apply ext h hP
  intro U f hf
  have hv {a b : L[U]} (g : a ⟶ b) : value (P := P) a = value b := by
    unfold value
    rw [← CostructuredArrow.w g, P.map_comp, ← Category.assoc]
    exact congrArg (· ≫ P.map b.hom) (limit.w (K ⋙ P) g.left)
  have he := same hf (value (P := P)) hv
    (CostructuredArrow.mk (x.hom ≫ f.op)) (CostructuredArrow.mk (y.hom ≫ f.op))
  simpa only [value, CostructuredArrow.mk_left, mk_hom, P.map_comp,
    Category.assoc] using he

private def localPoint (h : enough J K) {T : C} (x : (points h T).Arrow) : L[x.Y] :=
  (show Nonempty L[x.Y] from x.hf).some

private theorem extend (h : enough J K) (hP : Presheaf.IsSheaf J P) (T : C) :
    ∃ a : limit (K ⋙ P) ⟶ P.obj (op T), ∀ {U : C} (f : U ⟶ T) (x : L[U]),
      a ≫ P.map f.op = value x := by
  let b (x : (points h T).Arrow) := value (P := P) (localPoint h x)
  have hb {x y : (points h T).Arrow} (r : x.Relation y) :
      b x ≫ P.map r.g₁.op = b y ≫ P.map r.g₂.op := by
    have e := agree h hP (CostructuredArrow.mk ((localPoint h x).hom ≫ r.g₁.op))
      (CostructuredArrow.mk ((localPoint h y).hom ≫ r.g₂.op))
    simpa only [b, value, CostructuredArrow.mk_left, mk_hom,
      P.map_comp, Category.assoc] using e
  refine ⟨hP.amalgamate _ b @hb, ?_⟩
  intro U f x
  let p : (points h T).Arrow := ⟨U, f, show Nonempty L[U] from ⟨x⟩⟩
  exact (hP.amalgamate_map _ b @hb p).trans (agree h hP _ x)

private theorem pre_iso [HasLimit P] (h : enough J K) (hP : Presheaf.IsSheaf J P) :
    IsIso (limit.pre P K) := by
  choose a ha using extend h hP
  let c : Cone P :=
    { pt := limit (K ⋙ P)
      π :=
        { app := fun T ↦ a T.unop
          naturality := by
            intro U V f
            change 𝟙 _ ≫ a V.unop = a U.unop ≫ P.map f
            rw [Category.id_comp]
            apply ext h hP (T := V.unop)
            intro T g hg
            rw [Category.assoc, ← P.map_comp]
            exact (ha _ g hg.choose).trans (ha _ (g ≫ f.unop) hg.choose).symm } }
  refine ⟨limit.lift P c, ?_, ?_⟩
  · apply limit.hom_ext
    intro T
    rw [Category.assoc, limit.lift_π, Category.id_comp]
    change limit.pre P K ≫ a T.unop = _
    apply ext h hP (T := T.unop)
    intro U f hf
    let x := hf.choose
    rw [Category.assoc, ha _ f x, value, ← Category.assoc, limit.pre_π, limit.w, limit.w]
  · apply limit.hom_ext
    intro i
    rw [Category.assoc, limit.pre_π, limit.lift_π, Category.id_comp]
    let x : L[(K.obj i).unop] := CostructuredArrow.mk (𝟙 (K.obj i))
    have e := ha _ (𝟙 (K.obj i).unop) x
    change a (K.obj i).unop = _
    refine Eq.trans ?_ (Category.comp_id (limit.π (K ⋙ P) i))
    simp only [value, x, op_id, CostructuredArrow.mk_left, mk_hom, P.map_id,
      Category.comp_id] at e
    exact e

end Gluing

open NumberField

/-- Taking the limit of a sheaf over the diagram computes its ordinary
global sections, naturally in the sheaf. -/
def sections {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
    {X : (smoothBSchemes H).FullSubcategory} {I : Type 1} [Category.{0} I]
    {K : I ⥤ (RamifiedCrisObj M X.obj)ᵒᵖ} (h : LocalContraction K)
    (A : Type*) [Category* A] [HasLimitsOfSize.{0,1} A] :
    sheafToPresheaf (ramifiedCrisTopology M X.obj) A ⋙ lim ≅
      sheafToPresheaf (ramifiedCrisTopology M X.obj) A ⋙ (Functor.whiskeringLeft _ _ _).obj K ⋙ lim := by
  have hi (P : Sheaf (ramifiedCrisTopology M X.obj) A) : IsIso (limit.pre P.obj K) :=
    pre_iso h P.property
  exact NatIso.ofComponents (fun P ↦ asIso (limit.pre P.obj K))
    (fun φ ↦ limit.map_pre φ.hom K)

end Masullo.ADIII.LTCrystals.Points.LocalContraction
