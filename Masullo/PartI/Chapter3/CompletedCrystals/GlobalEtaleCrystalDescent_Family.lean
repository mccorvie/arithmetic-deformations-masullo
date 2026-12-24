module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_InverseImage

/-! # Extending a partially defined family of morphisms to all tests -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.EtaleDescent
open CategoryTheory Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Lifting
  Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open Masullo.ADII.Site (finiteCartesian)
open TestPull Presented ListDescent
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => SimplexCategory × J × J
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

namespace Rows
open scoped CategoryTheory.Prod
variable {Y : SmSch} {X Z : Cart (rings Y)} {U V W : Test Y}
local notation "HomAt" U:arg => (Functor.obj (row U) X ⟶ Functor.obj (row U) Z)

namespace Family
variable (F : Family X Z)

/-- A morphism on an arbitrary test together with a cover witnessing
that it comes from the specified family. -/
@[expose] def Represents (U : Test Y) (l : HomAt U) : Prop :=
  ∃ s : Finset U.pres.ring.obj, Ideal.span (s : Set U.pres.ring.obj) = ⊤ ∧
    ∀ r : s, ∃ (V : Test Y) (f : U ⟶ V), IsPrincipal r.val f ∧ F.accepts V (send f l)

theorem exists_map (U : Test Y) : ∃ l, F.Represents U l := by
  obtain ⟨s,hs,h⟩ := F.cover U
  choose V f l hf hl using h
  let d := levelThickening U.pres.ring U.pres.list
  let P := fun r : s => present (hf r) (l r)
  have hp (r t : s) : ∃ Q : d.LocalMap ((row U).obj X) ((row U).obj Z) (r.val*t.val),
      (P r).Refines Q ∧ (P t).Refines Q := by
    obtain ⟨W,p,q,e,k⟩ := double_open (hf r) (hf t)
    have he := F.unique _ _ (F.post p _ (hl r)) (F.post q _ (hl t))
    exact ⟨present k (send p (l r)),refine_map (hf r) k p rfl _ _ rfl,
      refine_map (hf t) k q e.symm _ _ he.symm⟩
  obtain ⟨m,hm,_⟩ := d.descend_presented _ _ s hs P hp
  exact ⟨m,s,hs,fun r => ⟨V r,f r,hf r,(send_eq (f r) m (l r) (hm r)).symm ▸ hl r⟩⟩

theorem post_rep {l : HomAt U} (h : F.Represents U l) (g : U ⟶ W) :
    F.Represents W (send g l) := by
  classical
  obtain ⟨s,hs,h⟩ := h
  let p := g.val.base.hom.hom
  refine ⟨s.image p,?_,?_⟩
  · rw [Finset.coe_image,← Ideal.map_span,hs,Ideal.map_top]
  · rintro ⟨t,ht⟩
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨V,f,hf,hl⟩ := h ⟨r,hr⟩
    obtain ⟨T,a,b,w,hb⟩ := inverse_image hf g
    refine ⟨T,b,hb,?_⟩
    rw [← send_comp,← w,send_comp]
    exact F.post a _ hl

theorem agrees {l : HomAt U} (h : F.Represents U l) {m : HomAt U} (hm : F.accepts U m) :
    l = m := by
  obtain ⟨s,hs,h⟩ := h
  refine detect_send _ _ s hs fun r hr => ?_
  obtain ⟨V,f,hf,hl⟩ := h ⟨r,hr⟩
  exact ⟨V,f,hf,F.unique _ _ hl (F.post f _ hm)⟩

theorem unique_rep {l m : HomAt U} (h : F.Represents U l) (k : F.Represents U m) : l = m := by
  obtain ⟨s,hs,h⟩ := h
  refine detect_send _ _ s hs fun r hr => ?_
  obtain ⟨V,f,hf,hl⟩ := h ⟨r,hr⟩
  exact ⟨V,f,hf,(F.agrees (F.post_rep k f) hl).symm⟩

private theorem joint (X : Cart (rings Y)) (f : U ⟶ V) {i j : Shape} (g : i ⟶ j)
    (x : X.obj.obj (op (op (U,i)))) :
    X.obj.map (f ×ₘ g).op.op x =
      ((row V).obj X).obj.map g.op.op ((transition X f).app (op (op i)) x) := by
  have he : f ×ₘ g = (f ×ₘ 𝟙 i) ≫ (𝟙 V ×ₘ g) :=
    CategoryTheory.Prod.hom_ext (Category.comp_id _).symm (Category.id_comp _).symm
  refine Eq.trans ?_ (PresheafOfModules.map_comp_apply X.obj
    (f ×ₘ 𝟙 i).op.op (𝟙 V ×ₘ g).op.op x)
  exact congrArg (fun p : (U,i) ⟶ (V,j) => (X.obj.map p.op.op x :
    X.obj.obj (op (op (V,j))))) he

private theorem along_pair {i j : Shape} (f : U ⟶ V) (g : i ⟶ j) (l : HomAt U) (m : HomAt V)
    (he : Move.Square (transition X f) (transition Z f) l m)
    (x : X.obj.obj (op (op (U,i)))) :
    m.hom.app (op (op j)) (X.obj.map (f ×ₘ g).op.op x) =
      Z.obj.map (f ×ₘ g).op.op (l.hom.app (op (op i)) x) := by
  refine (congrArg (m.hom.app (op (op j))) (joint X f g x)).trans ?_
  exact (PresheafOfModules.naturality_apply m.hom g.op.op _).trans
    ((congrArg (fun y => (Z.obj.map (𝟙 V ×ₘ g).op.op y : Z.obj.obj (op (op (V,j)))))
      (he (op (op i)) x)).trans (joint Z f g _).symm)

private def join (l : ∀ U : Test Y, HomAt U)
    (hl : ∀ {U V : Test Y} (f : U ⟶ V),
      Move.Square (transition X f) (transition Z f) (l U) (l V)) : X ⟶ Z :=
  ObjectProperty.homMk {
    app t := (l t.unop.unop.1).hom.app (op (op t.unop.unop.2))
    naturality := fun v => ModuleCat.hom_ext (LinearMap.ext
      (along_pair v.unop.unop.1 v.unop.unop.2 _ _ (hl _))) }

/-- The extension respects every test arrow, even if its two tests
were originally evaluated using unrelated affine covers. -/
theorem extend : ∃ m : X ⟶ Z, ∀ U, F.Represents U ((row U).map m) := by
  choose l hl using F.exists_map
  have he {U V : Test Y} (f : U ⟶ V) : send f (l U) = l V :=
    F.unique_rep (F.post_rep (hl U) f) (hl V)
  have hs {U V : Test Y} (f : U ⟶ V) :
      Move.Square (transition X f) (transition Z f) (l U) (l V) := by
    rw [← he f]
    exact sends f (l U)
  refine ⟨join l hs,fun U => ?_⟩
  have hu : (row U).map (join l hs) = l U :=
    ObjectProperty.hom_ext _ (PresheafOfModules.hom_ext (fun _ => rfl))
  rw [hu]
  exact hl U

end Family
end Rows
end Masullo.Complete.Crystals.EtaleDescent
