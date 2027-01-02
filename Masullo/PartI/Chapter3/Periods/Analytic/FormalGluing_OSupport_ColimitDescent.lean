module
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcHigherCech
public import Mathlib.Algebra.Category.Ring.Colimits
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_TotalColimit
import Mathlib.CategoryTheory.Filtered.Connected

/-!
# Čech descent for a directed colimit of ring maps

Paper: Complete Theorem I.3.5.3.2, p. 103. An auxiliary fact used for the invariance of
cohomology with support under completion. Let a map of rings out of `R` be the directed
colimit of maps out of `R`. If a functor of cochain complexes has cohomology compatible with
directed colimits and satisfies Čech descent for every map in the system, then it satisfies
Čech descent for the colimit.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.Support
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Masullo.ADIV.Interpolation.NearbyCycles.Descent Generic ArcHigher
open scoped Simplicial
attribute [local instance] AffineCris.cochainSigns
universe u

section
private theorem constant_colimit {I C E : Type*} [Category* I] [CategoryTheory.IsConnected I]
    [Category* C] [Category* E] (H : C ⥤ E) (X : C) :
    Nonempty (IsColimit (H.mapCocone (⟨X, 𝟙 _⟩ : Cocone ((Functor.const I).obj X)))) := by
  let i₀ : I := Classical.arbitrary I
  have e (t : Cocone ((Functor.const I).obj X ⋙ H)) (i : I) : t.ι.app i₀ = t.ι.app i :=
    constant_of_preserves_morphisms (α := H.obj X ⟶ t.pt) (fun i ↦ t.ι.app i) (fun i j g ↦ by
      refine (t.w g).symm.trans ?_
      exact (congrArg (· ≫ t.ι.app j) (H.map_id X)).trans (Category.id_comp _)) i₀ i
  exact ⟨{ desc := fun t ↦ t.ι.app i₀
           fac := fun t i ↦ (congrArg (· ≫ t.ι.app i₀) (H.map_id X)).trans
            ((Category.id_comp _).trans (e t i))
           uniq := fun t m hm ↦ ((congrArg (· ≫ m) (H.map_id X)).trans
            (Category.id_comp _)).symm.trans (hm i₀) }⟩

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
    {R : CommRingCat.{u}} {G : I ⥤ CommRingCat.{u}} (a : (Functor.const I).obj R ⟶ G)
    (c : Cocone G) (f : R ⟶ c.pt)

private def arrows : I ⥤ Arrow CommRingCat.{u} where
  obj i := Arrow.mk (a.app i)
  map g := Arrow.homMk (𝟙 R) (G.map g) (a.naturality g)
  map_id i := by ext <;> simp
  map_comp g h := by ext <;> simp

private def leg (hf : ∀ i, a.app i ≫ c.ι.app i = f) (i : I) : (arrows a).obj i ⟶ Arrow.mk f :=
  Arrow.homMk (𝟙 R) (c.ι.app i) ((Category.id_comp f).trans (hf i).symm)

private theorem leg_map (hf : ∀ i, a.app i ≫ c.ι.app i = f)
    {i j : I} (g : i ⟶ j) :
    (arrows a).map g ≫ leg a c f hf j = leg a c f hf i := by
  apply Arrow.hom_ext
  · exact Category.id_comp (𝟙 R)
  · exact c.w g

private def nerveCocone (hf : ∀ i, a.app i ≫ c.ι.app i = f) (s : SimplexCategory) :
    Cocone (arrows a ⋙ CosimplicialObject.cechConerve ⋙ (evaluation _ _).obj s) where
  pt := (Arrow.mk f).cechConerve.obj s
  ι :=
    { app := fun i ↦ (CosimplicialObject.cechConerve.map (leg a c f hf i)).app s
      naturality := fun i j g ↦ by
        refine Eq.trans ?_ (Category.comp_id _).symm
        refine Eq.trans ?_ (congrArg (fun h ↦ (CosimplicialObject.cechConerve.map h).app s)
          (leg_map a c f hf g))
        exact congrArg (fun h : (_ : CosimplicialObject CommRingCat.{u}) ⟶ _ ↦ h.app s)
          (CosimplicialObject.cechConerve.map_comp ((arrows a).map g) (leg a c f hf j)).symm }

private theorem nerve_colimit (hf : ∀ i, a.app i ≫ c.ι.app i = f)
    (hc : IsColimit c) (s : SimplexCategory) :
    Nonempty (IsColimit (nerveCocone a c f hf s)) := by
  have hi : CategoryTheory.IsConnected I := IsFiltered.isConnected I
  let q (i : I) (_ : Fin (s.len+1)) : R ⟶ G.obj i := a.app i
  let q' := fun _ : Fin (s.len+1) ↦ f
  let P (i : I) : CommRingCat.{u} := widePushout R (fun _ : Fin (s.len+1) ↦ G.obj i) (q i)
  let P' : CommRingCat.{u} := widePushout R (fun _ : Fin (s.len+1) ↦ c.pt) q'
  let hd (i : I) : R ⟶ P i := WidePushout.head (q i)
  let inj (i : I) (k : Fin (s.len+1)) : G.obj i ⟶ P i := WidePushout.ι (q i) k
  let hd' : R ⟶ P' := WidePushout.head q'
  let inj' (k : Fin (s.len+1)) : c.pt ⟶ P' := WidePushout.ι q' k
  let tr {i j : I} (g : i ⟶ j) : P i ⟶ P j :=
    (CosimplicialObject.cechConerve.map ((arrows a).map g)).app s
  let l (i : I) : P i ⟶ P' := (nerveCocone a c f hf s).ι.app i
  have map_head {i j : I} (g : i ⟶ j) : hd i ≫ tr g = hd j :=
    (WidePushout.head_desc _ _ _ _).trans (Category.id_comp _)
  have map_ι {i j : I} (g : i ⟶ j) (k) : inj i k ≫ tr g = G.map g ≫ inj j k :=
    WidePushout.ι_desc _ _ _ _ _
  have leg_head (i : I) : hd i ≫ l i = hd' :=
    (WidePushout.head_desc _ _ _ _).trans (Category.id_comp _)
  have leg_ι (i : I) (k) : inj i k ≫ l i = c.ι.app i ≫ inj' k := WidePushout.ι_desc _ _ _ _ _
  have glue (i : I) (k) : a.app i ≫ inj i k = hd i := WidePushout.arrow_ι (q i) k
  have ext_i (i : I) {Z : CommRingCat.{u}} {x y : P i ⟶ Z} (h : ∀ k, inj i k ≫ x = inj i k ≫ y)
      (h' : hd i ≫ x = hd i ≫ y) : x = y := WidePushout.hom_ext (q i) _ _ h h'
  let T := Cocone (arrows a ⋙ CosimplicialObject.cechConerve ⋙ (evaluation _ _).obj s)
  let tl (t : T) (i : I) : P i ⟶ t.pt := t.ι.app i
  have tw (t : T) {i j : I} (g : i ⟶ j) : tr g ≫ tl t j = tl t i := t.w g
  have base (t : T) (i j : I) : hd i ≫ tl t i = hd j ≫ tl t j :=
    constant_of_preserves_morphisms (fun i ↦ hd i ≫ tl t i)
      (fun i j g ↦ by
        rw [← map_head g, Category.assoc, tw]) i j
  let r (t : T) (k : Fin (s.len+1)) : Cocone G :=
    { pt := t.pt
      ι := { app := fun i ↦ inj i k ≫ tl t i
             naturality := fun i j g ↦ by
              refine Eq.trans ?_ (Category.comp_id _).symm
              rw [← Category.assoc, ← map_ι g k, Category.assoc, tw] } }
  let i₀ : I := Classical.arbitrary I
  have rfac (t : T) (k) (i) : c.ι.app i ≫ hc.desc (r t k) = inj i k ≫ tl t i := hc.fac (r t k) i
  have compat (t : T) (k) : f ≫ hc.desc (r t k) = hd i₀ ≫ tl t i₀ := by
    rw [← hf i₀, Category.assoc, rfac, ← Category.assoc, glue]
  let dsc (t : T) : P' ⟶ t.pt := WidePushout.desc (arrows := q') (hd i₀ ≫ tl t i₀)
    (fun k ↦ hc.desc (r t k)) (compat t)
  have dsc_ι (t : T) (k) : inj' k ≫ dsc t = hc.desc (r t k) := WidePushout.ι_desc _ _ _ _ _
  have dsc_head (t : T) : hd' ≫ dsc t = hd i₀ ≫ tl t i₀ := WidePushout.head_desc _ _ _ _
  have fac (t : T) (i : I) : l i ≫ dsc t = tl t i := by
    refine ext_i i (fun k ↦ ?_) ?_
    · rw [← Category.assoc, leg_ι, Category.assoc, dsc_ι, rfac]
    · rw [← Category.assoc, leg_head, dsc_head, base t i₀ i]
  have uniq (t : T) (m : P' ⟶ t.pt) (hm : ∀ i, l i ≫ m = tl t i) : m = dsc t := by
    refine WidePushout.hom_ext q' _ _ (fun k ↦ ?_) ?_
    · change inj' k ≫ m = inj' k ≫ dsc t
      rw [dsc_ι]
      refine hc.hom_ext fun i ↦ ?_
      rw [rfac, ← hm i, ← Category.assoc, ← Category.assoc, leg_ι]
    · change hd' ≫ m = hd' ≫ dsc t
      rw [dsc_head, ← hm i₀, ← Category.assoc, leg_head]
  exact ⟨{ desc := dsc, fac := fac, uniq := uniq }⟩

private def baseAug (F : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ) :
    (Functor.const I).obj (F.obj R) ⋙ Functor.const SimplexCategory ⟶
      arrows a ⋙ CosimplicialObject.cechConerve ⋙ (Functor.whiskeringRight _ _ _).obj F where
  app i := aug F ((arrows a).obj i)
  naturality i j g := by
    refine NatTrans.ext (funext fun s ↦ ?_)
    have e := NatTrans.congr_app (Arrow.mapAugmentedCechConerve ((arrows a).map g)).w s
    refine (Category.id_comp _).trans (Eq.trans ?_ (F.map_comp _ _))
    refine congrArg F.map (Eq.trans ?_ e)
    exact (Category.id_comp _).symm

private def diagramCocone (hf : ∀ i, a.app i ≫ c.ι.app i = f)
    (F : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ) :
    Cocone (arrows a ⋙ CosimplicialObject.cechConerve ⋙
      (Functor.whiskeringRight _ _ _).obj F) where
  pt := (Arrow.mk f).cechConerve ⋙ F
  ι :=
    { app := fun i ↦ Functor.whiskerRight (CosimplicialObject.cechConerve.map (leg a c f hf i)) F
      naturality := fun _ _ g ↦ NatTrans.ext (funext fun s ↦
        (F.map_comp _ _).symm.trans ((congrArg F.map
          (((nerveCocone a c f hf s).w g).trans (Category.comp_id _).symm)).trans
            ((congrArg F.map (Category.comp_id _)).trans (Category.comp_id _).symm))) }

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Čech descent for a directed colimit of maps
out of a fixed ring follows from Čech descent for the maps in the system, if the cohomology
of the functor is compatible with directed colimits of rings. -/
public theorem descends_colimit (hf : ∀ i, a.app i ≫ c.ι.app i = f)
    (hc : IsColimit c)
    (F : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ)
    (hF : ∀ {G' : I ⥤ CommRingCat.{u}} (c' : Cocone G') (_ : IsColimit c') (n : ℕ),
      Nonempty (IsColimit ((F ⋙ homologyFunctor _ (.up ℕ) n).mapCocone c')))
    (hd : ∀ i, Descends F (Arrow.mk (a.app i))) : Descends F (Arrow.mk f) := by
  have hi : CategoryTheory.IsConnected I := IsFiltered.isConnected I
  refine total_colimit (baseAug a F) hd ⟨F.obj R, 𝟙 _⟩ (diagramCocone a c f hf F) (aug F (Arrow.mk f))
    (fun i s ↦ ?_) (fun n ↦ ?_) (fun s n ↦ ?_)
  · have e := NatTrans.congr_app (Arrow.mapAugmentedCechConerve (leg a c f hf i)).w s
    refine (F.map_comp _ _).symm.trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact congrArg F.map (e.symm.trans (Category.id_comp _))
  · exact constant_colimit _ _
  · obtain ⟨h⟩ := nerve_colimit a c f hf hc s
    exact hF _ h n

end

end Masullo.Complete.BettiLattices.FormalGluing.Support
