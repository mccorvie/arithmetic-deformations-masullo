module

public import Masullo.PartI.Chapter3.EtaleFrames.BEAlgebraToDerivedCAlg_Underlying

/-!
# Diagrams with parameters in an ordinary category

Paper: Complete I.1.6.4.3, p. 46. A functor `G : S ⥤ J ⥤ D` and a functor of quasicategories out of
the nerve of `D` give a diagram on `J` in the quasicategory of functors on `S`. All arrows of `S` are
retained. An arrow in that quasicategory of functors gives a natural transformation of the ordinary
functors to the homotopy category.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.CAlgEndpoint

open CategoryTheory SSet SSet.HomotopyCategory
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open Masullo.ADII.Affine.DerivedPilot (intoNerve)
open scoped Simplicial

section Families

variable {S S' J D : Type 1} [Category.{0} S] [Category.{0} S'] [Category.{0} J] [Category.{0} D]
  {X Y : SSet.{1}}

/-- The nerve of the evaluation of a family of diagrams. -/
@[expose] def pairing (G : S ⥤ J ⥤ D) : nerve S ⊗ nerve J ⟶ nerve D where
  app _ := ↾fun x ↦ Functor.prod' x.1 x.2 ⋙ Functor.uncurry.obj G
  naturality _ _ _ := rfl

theorem pairing_at (G : S ⥤ J ⥤ D) (s : S) :
    lift (SSet.const (nerveEquiv.symm s)) (𝟙 _) ≫ pairing G = nerveMap (G.obj s) := by
  ext n x
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun i j f ↦ ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change (G.map (𝟙 s)).app _ ≫ (G.obj s).map _ = _
  rw [G.map_id, NatTrans.id_app, Category.id_comp]
  rfl

theorem pairing_pre (H : S' ⥤ S) (G : S ⥤ J ⥤ D) :
    nerveMap H ▷ nerve J ≫ pairing G = pairing (H ⋙ G) := rfl

/-- A family of diagrams on `J`, as one diagram on `J` in the functors on `S`. -/
@[expose] def families (G : S ⥤ J ⥤ D) (p : nerve D ⟶ X) : nerve J ⟶ (ihom (nerve S)).obj X :=
  curry (pairing G ≫ p)

/-- At each parameter the family is the given diagram. -/
theorem families_at (G : S ⥤ J ⥤ D) (p : nerve D ⟶ X) (s : S) :
    families G p ≫ evalAt (nerveEquiv.symm s) X = nerveMap (G.obj s) ≫ p := by
  refine (curry_evalAt _ _).trans ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) (pairing_at G s))

theorem families_comp (G : S ⥤ J ⥤ D) (p : nerve D ⟶ X) (f : X ⟶ Y) :
    families G p ≫ (ihom (nerve S)).map f = families G (p ≫ f) := by
  rw [families, families, ← curry_natural_right, Category.assoc]

theorem families_pre (H : S' ⥤ S) (G : S ⥤ J ⥤ D) (p : nerve D ⟶ X) :
    families G p ≫ (MonoidalClosed.pre (nerveMap H)).app X = families (H ⋙ G) p := by
  rw [families, curry_pre_app, ← Category.assoc, pairing_pre, families]

/-- At an object of `J` the family is the functor obtained by evaluation there. -/
theorem families_vertex (G : S ⥤ J ⥤ D) (p : nerve D ⟶ X) (j : J) :
    (families G p).app (.op ⦋0⦌) (nerveEquiv.symm j) =
      (ihomObj₀Equiv _ _).symm (nerveMap (G.flip.obj j) ≫ p) := by
  refine (Equiv.eq_symm_apply _).2 ?_
  refine (ihomObj₀Equiv_app _ _).trans ?_
  rw [families, uncurry_curry]
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) ?_)
  ext n x
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun i j f ↦ ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change (G.map _).app _ ≫ (G.obj _).map (𝟙 _) = _
  rw [(G.obj _).map_id, Category.comp_id]
  rfl

theorem evalAt_natural {K : SSet.{1}} (x : K _⦋0⦌) (f : X ⟶ Y) :
    (ihom K).map f ≫ evalAt x Y = evalAt x X ≫ f := by
  rw [evalAt_eq, evalAt_eq, comp_lift_assoc, comp_const, Category.comp_id, Category.assoc,
    ← ihom.ev_naturality, lift_whiskerLeft_assoc, Category.id_comp]

end Families

section Transformations

variable {K X Y : SSet.{1}} {p q r : K ⟶ X}

/-- The component of an arrow of functors at a vertex. -/
def component (e : Edge ((ihomObj₀Equiv _ _).symm p) ((ihomObj₀Equiv _ _).symm q)) (x : K _⦋0⦌) :
    Edge (p.app _ x) (q.app _ x) :=
  (e.map (evalAt x X)).ofEq (evalAt_app_ihomObj₀Equiv_symm _ _) (evalAt_app_ihomObj₀Equiv_symm _ _)

theorem component_edge (e : Edge ((ihomObj₀Equiv _ _).symm p) ((ihomObj₀Equiv _ _).symm q))
    (x : K _⦋0⦌) : (component e x).edge = (evalAt x X).app _ e.edge := by rfl

theorem component_isEquivalence (e : Edge ((ihomObj₀Equiv _ _).symm p) ((ihomObj₀Equiv _ _).symm q))
    (he : e.IsEquivalence) (x : K _⦋0⦌) : (component e x).IsEquivalence := by
  rw [component, Edge.isEquivalence_ofEq_iff]
  exact he.map _

/-- The natural transformation on homotopy categories carried by an arrow of coherent functors. -/
def transform (e : Edge ((ihomObj₀Equiv _ _).symm p) ((ihomObj₀Equiv _ _).symm q)) :
    mapHomotopyCategory p ⟶ mapHomotopyCategory q :=
  eqToHom (ihomHoFunctor_obj_mk_ihomObj₀Equiv_symm p).symm ≫
    (ihomHoFunctor _ _).map (homMk e) ≫ eqToHom (ihomHoFunctor_obj_mk_ihomObj₀Equiv_symm q)

private theorem hom_eq {a b a' b' : X _⦋0⦌} (e : Edge a b) (e' : Edge a' b') (h : e.edge = e'.edge)
    (ha : HomotopyCategory.mk a' = HomotopyCategory.mk a)
    (hb : HomotopyCategory.mk b = HomotopyCategory.mk b') :
    eqToHom ha ≫ homMk e ≫ eqToHom hb = homMk e' := by
  have ha' : a' = a := congrArg HomotopyCategory.objEquiv ha
  have hb' : b = b' := congrArg HomotopyCategory.objEquiv hb
  subst ha' hb'
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, Edge.ext h]

theorem transform_app (e : Edge ((ihomObj₀Equiv _ _).symm p) ((ihomObj₀Equiv _ _).symm q))
    (x : K _⦋0⦌) : (transform e).app (.mk x) = homMk (component e x) := by
  rw [transform, NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app,
    ihomHoFunctor_map_homMk_app]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  refine hom_eq _ _ ?_ _ _
  refine Eq.trans ?_ ((component_edge e x).trans (congrArg
    (fun k : (ihom K).obj X ⟶ X ↦ k.app _ e.edge) (evalAt_eq x X))).symm
  have h : K.σ 0 x = (SSet.const x : (ihom K).obj X ⟶ K).app (.op ⦋1⦌) e.edge :=
    congrArg (fun k ↦ K.map (Quiver.Hom.op k) x) (Subsingleton.elim _ _)
  exact congrArg (fun k ↦ ((ihom.ev K).app X).app (.op ⦋1⦌) (k, e.edge)) h

theorem isIso_transform (e : Edge ((ihomObj₀Equiv _ _).symm p) ((ihomObj₀Equiv _ _).symm q))
    (he : e.IsEquivalence) : IsIso (transform e) := by
  have := he.isIso_homotopyCategoryHomMk
  rw [transform]
  infer_instance

/-- Triangles of coherent functors give commuting triangles. -/
theorem transform_comp {e : Edge ((ihomObj₀Equiv _ _).symm p) ((ihomObj₀Equiv _ _).symm q)}
    {f : Edge ((ihomObj₀Equiv _ _).symm q) ((ihomObj₀Equiv _ _).symm r)}
    {g : Edge ((ihomObj₀Equiv _ _).symm p) ((ihomObj₀Equiv _ _).symm r)} (h : e.CompStruct f g) :
    transform e ≫ transform f = transform g := by
  rw [transform, transform, transform, ← homMk_comp_homMk h, Functor.map_comp]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Applying a functor to the values of an arrow of functors. -/
theorem component_map (f : X ⟶ Y)
    (e : Edge ((ihomObj₀Equiv _ _).symm p) ((ihomObj₀Equiv _ _).symm q))
    (e' : Edge ((ihomObj₀Equiv _ _).symm (p ≫ f)) ((ihomObj₀Equiv _ _).symm (q ≫ f)))
    (h : e'.edge = ((ihom K).map f).app _ e.edge) (x : K _⦋0⦌) :
    ((component e x).map f).edge = (component e' x).edge := by
  rw [Edge.map_edge, component_edge, component_edge, h, ← NatTrans.comp_app_apply,
    ← NatTrans.comp_app_apply, evalAt_natural]

end Transformations

section Ordinary

variable {C : Type 1} [Category.{0} C] {X Y : SSet.{1}} {p q r : nerve C ⟶ X}

/-- The natural transformation of ordinary functors carried by an arrow of coherent functors. -/
def diagramMap (e : Edge ((ihomObj₀Equiv _ _).symm p) ((ihomObj₀Equiv _ _).symm q)) :
    diagram p ⟶ diagram q :=
  Functor.whiskerLeft (intoNerve C) (transform e)

theorem diagramMap_app (e : Edge ((ihomObj₀Equiv _ _).symm p) ((ihomObj₀Equiv _ _).symm q)) (c : C) :
    (diagramMap e).app c = homMk (component e (nerveEquiv.symm c)) :=
  transform_app e _

theorem isIso_diagramMap (e : Edge ((ihomObj₀Equiv _ _).symm p) ((ihomObj₀Equiv _ _).symm q))
    (he : e.IsEquivalence) : IsIso (diagramMap e) := by
  have := isIso_transform e he
  exact (Functor.isoWhiskerLeft (intoNerve C) (asIso (transform e))).isIso_hom

/-- Triangles of coherent functors give commuting triangles of ordinary functors. -/
theorem diagramMap_comp {e : Edge ((ihomObj₀Equiv _ _).symm p) ((ihomObj₀Equiv _ _).symm q)}
    {f : Edge ((ihomObj₀Equiv _ _).symm q) ((ihomObj₀Equiv _ _).symm r)}
    {g : Edge ((ihomObj₀Equiv _ _).symm p) ((ihomObj₀Equiv _ _).symm r)} (h : e.CompStruct f g) :
    diagramMap e ≫ diagramMap f = diagramMap g :=
  congrArg (Functor.whiskerLeft (intoNerve C)) (transform_comp h)

/-- Postcomposition of a diagram, with identity components. -/
def postIso (p : nerve C ⟶ X) (f : X ⟶ Y) : diagram (p ≫ f) ≅ diagram p ⋙ mapHomotopyCategory f :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by
    erw [Category.id_comp, Category.comp_id]
    rfl

theorem postIso_hom_app (p : nerve C ⟶ X) (f : X ⟶ Y) (c : C) :
    (postIso p f).hom.app c = 𝟙 ((diagram (p ≫ f)).obj c) := by rfl

/-- Compatibility of a triangle of coherent functors with a postcomposition. -/
theorem diagramMap_triangle (f : X ⟶ Y) {p' r' : nerve C ⟶ Y} (hp : p' = p ≫ f)
    (e : Edge ((ihomObj₀Equiv _ _).symm p) ((ihomObj₀Equiv _ _).symm q))
    {E : Edge ((ihomObj₀Equiv _ _).symm p') ((ihomObj₀Equiv _ _).symm r')}
    {L : Edge ((ihomObj₀Equiv _ _).symm r') ((ihomObj₀Equiv _ _).symm (q ≫ f))}
    {g : Edge ((ihomObj₀Equiv _ _).symm p') ((ihomObj₀Equiv _ _).symm (q ≫ f))}
    (hg : g.edge = ((ihom (nerve C)).map f).app _ e.edge) (t : E.CompStruct L g) :
    ((postIso p f).inv ≫ eqToHom (congrArg diagram hp.symm) ≫ diagramMap E) ≫
      diagramMap L ≫ (postIso q f).hom = Functor.whiskerRight (diagramMap e) _ := by
  subst hp
  rw [eqToHom_refl, Category.id_comp, Category.assoc, Iso.inv_comp_eq, ← Category.assoc,
    diagramMap_comp t]
  ext c
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  rw [diagramMap_app]
  refine Eq.trans ?_ (congrArg (mapHomotopyCategory f).map (diagramMap_app e c)).symm
  exact congrArg homMk (Edge.ext (component_map f e g hg _)).symm

end Ordinary

end Masullo.Complete.EInfinity.CAlgEndpoint
