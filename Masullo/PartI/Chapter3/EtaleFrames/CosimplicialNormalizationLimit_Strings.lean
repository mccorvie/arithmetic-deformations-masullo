module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Universal
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Lift

/-!
# Strings of complexes and their total complexes

The first complex of a string of cochain maps maps to the total complex of its K-injective
replacement by a natural quasi-isomorphism.

Paper: Complete, I.1.6.4.3, p. 46.
-/

public section
noncomputable section

open CategoryTheory Finset TauCeti TauCeti.DGNerve Opposite Simplicial
open CochainComplex CochainComplex.HomComplex

namespace Masullo.Complete.EInfinity.Holim

variable (R : Type) [CommRing R]

/-- Strings of closed morphisms as simplices of the differential graded nerve. -/
@[expose] def closedNerve :
    nerve (ForgetEnrichment (CochainComplex (ModuleCat.{0} R) ℤ) (KInj R)) ⟶
      dgNerve R (KInj R) where
  app _ := ↾fun F ↦ Simplex.ofComposableArrows F
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun F ↦
    (Simplex.map_ofComposableArrows F f.unop.toOrderHom).symm

theorem closedNerve_eq : closedNerve R = dgNerve.fromNerve R (KInj R) :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun F ↦
    (dgNerve.fromNerve_app_apply R (KInj R) F).symm)

/-- The K-injective replacement of strings of complexes. -/
@[expose] def replaced : nerve (CochainComplex (ModuleCat.{0} R) ℤ) ⟶ dgNerve R (KInj R) :=
  nerveMap (replacementFunctor R) ≫ closedNerve R

variable {R}

theorem ev_ofHom {X Y : KInj R} (f : X.obj ⟶ Y.obj) (p : ℤ) (x : X.obj.X p) :
    ev R x 0 p (add_zero p) (Cochain.ofHom f : DGHom R 0 X Y) = (f.f p).hom x := by
  rw [ev_apply]
  exact congrArg (fun z ↦ z.hom x) (Cochain.ofHom_v f p)

section Strings

variable {n : ℕ} (y : ComposableArrows (CochainComplex (ModuleCat.{0} R) ℤ) n)

/-- The replacement of a string. -/
abbrev replaceString : Simplex R (KInj R) n :=
  Simplex.ofComposableArrows
    (y ⋙ replacementFunctor R)

/-- The maps from the first complex of a string to the replacements. -/
@[expose] def fromFirst (j : Fin (n + 1)) :
    y.obj 0 ⟶ (Diagram.ofSimplex (replaceString y)).system.A j :=
  y.map (homOfLE (Fin.zero_le j)) ≫ (ιInjectiveReplacement (ModuleCat.{0} R)).app (y.obj j)

theorem coh_replaceString {k : ℕ} (κ : ComposableArrows (Fin (n + 1)) k) (i j : Fin (k + 1))
    (h : i ≤ j) : (Diagram.ofSimplex (replaceString y)).coh κ i j ∅ 0 h (empty_subset _) (by simp) =
      (Cochain.ofHom ((injectiveReplacement (ModuleCat.{0} R)).map (y.map (κ.map (homOfLE h)))) :
        DGHom R 0 (replacement (y.obj (κ.obj i)))
          (replacement (y.obj (κ.obj j)))) := by
  refine ((replaceString y).mapCoh_eq_coh (Diagram.vertices κ) (i := i) (j := j) (S := ∅)
    ⟨by rw [image_empty, card_empty, card_empty],
      by rw [image_empty]; exact empty_subset _⟩).trans ?_
  exact (Coherences.congr _ (image_empty _)).trans ((Simplex.ofComposableArrows_coh_empty
    (y ⋙ replacementFunctor R)
      (κ.monotone h)).trans (dgClosedHom_replacementFunctor_map _))

theorem coh_replaceString_nonempty {k : ℕ} (κ : ComposableArrows (Fin (n + 1)) k)
    (i j : Fin (k + 1)) (S : Finset (Fin (k + 1))) (d : ℤ) (h : i ≤ j) (hS : S ⊆ Ioo i j)
    (hd : d + #S = 0) (hne : S.Nonempty) :
    (Diagram.ofSimplex (replaceString y)).coh κ i j S d h hS hd = 0 := by
  by_cases hk : Keeps (Diagram.vertices κ) i j S
  · exact ((replaceString y).mapCoh_eq_coh (Diagram.vertices κ) hk).trans
      (Simplex.ofComposableArrows_coh_of_ne_empty _ (hne.image _).ne_empty)
  · exact (replaceString y).mapCoh_eq_zero (Diagram.vertices κ) hk

theorem fromFirst_strict : (Diagram.ofSimplex (replaceString y)).system.Strict (fromFirst y) where
  act_empty κ i j h p x := by
    refine ((Diagram.ofSimplex (replaceString y)).act_ev κ i j ∅ p p 0 _ h (empty_subset _)
      (by simp) (hd := by simp)).trans ?_
    refine (congrArg (ev R _ 0 p _) (coh_replaceString y κ i j h)).trans
      ((ev_ofHom (X := replacement (y.obj (κ.obj i)))
        (Y := replacement (y.obj (κ.obj j))) _ p _).trans ?_)
    have e : fromFirst y (κ.obj i) ≫ (injectiveReplacement (ModuleCat.{0} R)).map
        (y.map (κ.map (homOfLE h))) = fromFirst y (κ.obj j) := by
      have h₁ := (ιInjectiveReplacement (ModuleCat.{0} R)).naturality (y.map (κ.map (homOfLE h)))
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁.symm).trans ?_)
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
      exact (y.map_comp _ _).symm
    exact congrArg (fun z ↦ (z.f p).hom x) e
  act_of_nonempty κ i j S hS hne p q hq x := by
    have h : i ≤ j := by
      obtain ⟨s, hs⟩ := hne
      exact ((mem_Ioo.1 (hS hs)).1.trans (mem_Ioo.1 (hS hs)).2).le
    refine ((Diagram.ofSimplex (replaceString y)).act_ev κ i j S p q (-#S) _ h hS hq
      (hd := neg_add_cancel _)).trans ?_
    rw [coh_replaceString_nonempty y κ i j S _ h hS _ hne]
    exact map_zero (ev R _ _ q _)

/-- The map from the first complex of a string to the total complex of its replacement. -/
@[expose] def firstToTotal : y.obj 0 ⟶ (Diagram.ofSimplex (replaceString y)).system.lim :=
  System.lift (fromFirst_strict y)

theorem quasiIso_firstToTotal : QuasiIso (firstToTotal y) := by
  have h := System.lift_evalAt (fromFirst_strict y) 0
  have h₁ := Diagram.quasiIso_evalAt_zero (replaceString y)
  have h₂ : QuasiIso (firstToTotal y ≫
      (Diagram.ofSimplex (replaceString y)).system.evalAt 0) := by
    rw [firstToTotal, h]
    have e : fromFirst y 0 = (ιInjectiveReplacement (ModuleCat.{0} R)).app (y.obj 0) :=
      (congrArg (· ≫ _) (y.map_id 0)).trans (Category.id_comp _)
    rw [e]
    exact inferInstanceAs (QuasiIso ((ιInjectiveReplacement (ModuleCat.{0} R)).app (y.obj 0)))
  exact quasiIso_of_comp_right _ ((Diagram.ofSimplex (replaceString y)).system.evalAt 0)

end Strings

/-- Naturality for a face or degeneracy of a string. -/
theorem firstToTotal_natural (p : (nerve (CochainComplex (ModuleCat.{0} R) ℤ)).Elements)
    (o : SimplexCategoryᵒᵖ) (f : p.obj ⟶ o)
    (v : (nerve (CochainComplex (ModuleCat.{0} R) ℤ)).obj o)
    (hv : (nerve (CochainComplex (ModuleCat.{0} R) ℤ)).map f p.val = v) :
    (SectionLimit.firstObject (CochainComplex (ModuleCat.{0} R) ℤ)).map
        (Y := .mk v) ⟨f, hv⟩ ≫ firstToTotal (n := o.unop.len) v =
      firstToTotal (n := p.obj.unop.len) p.val ≫
        Cell.path.map ((NatTrans.mapElements (replaced R)).map (Y := .mk v) ⟨f, hv⟩) := by
  subst hv
  ext m x
  refine System.total_ext _ fun k κ j S d hS hd ↦ ?_
  refine Eq.trans ?_ (Cell.pathMap_val ((NatTrans.mapElements (replaced R)).map
    (Y := .mk ((nerve (CochainComplex (ModuleCat.{0} R) ℤ)).map f p.val)) ⟨f, rfl⟩) m
      (((firstToTotal (n := p.obj.unop.len) p.val).f m).hom x) κ j S d).symm
  rcases S.eq_empty_or_nonempty with rfl | hne
  · obtain rfl : d = m := by simpa using hd
    refine (System.liftFamily_empty _ _ _ κ j).trans ?_
    refine Eq.trans ?_ (congrArg (carry _ d) (System.liftFamily_empty (fromFirst (n :=
      p.obj.unop.len) p.val) d x (κ ⋙ f.unop.toOrderHom.monotone.functor) j).symm)
    refine Eq.trans ?_ (carry_rfl _ d _).symm
    let y : ComposableArrows (CochainComplex (ModuleCat.{0} R) ℤ) p.obj.unop.len := p.val
    let a := f.unop.toOrderHom
    have e : (y.map (homOfLE (Fin.zero_le (a 0))) ≫ 𝟙 _) ≫
        y.map (homOfLE (a.monotone (Fin.zero_le (κ.obj j)))) ≫
          (ιInjectiveReplacement (ModuleCat.{0} R)).app (y.obj (a (κ.obj j))) =
        fromFirst y (a (κ.obj j)) := by
      rw [Category.comp_id, ← Category.assoc, ← y.map_comp]
      rfl
    exact congrArg (fun z ↦ (z.f d).hom x) e
  · refine (System.liftFamily_nonempty _ _ _ κ j hne d).trans ?_
    exact ((congrArg (carry _ d) (System.liftFamily_nonempty (fromFirst (n :=
      p.obj.unop.len) p.val) m x (κ ⋙ f.unop.toOrderHom.monotone.functor) j hne d)).trans
        (map_zero _)).symm

/-- The natural map from the first complex to the total complex. -/
@[expose] def fromFirstObject : SectionLimit.firstObject (CochainComplex (ModuleCat.{0} R) ℤ) ⟶
    NatTrans.mapElements (replaced R) ⋙ Cell.path where
  app p := firstToTotal (n := p.obj.unop.len) p.val
  naturality p p' φ := firstToTotal_natural p p'.obj φ.hom p'.val φ.map_val

end Masullo.Complete.EInfinity.Holim
