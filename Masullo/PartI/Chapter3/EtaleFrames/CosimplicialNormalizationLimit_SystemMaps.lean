module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Initial

/-!
# The systems of K-injective replacements are functorial

Paper: Complete I.1.6.3.1 and I.1.6.4.3, pp. 43 and 46.
A transformation between strict diagrams induces a map of the
replaced systems, compatible with the replacement unit on each diagram.
-/

public section
noncomputable section

open CategoryTheory Finset

namespace Masullo.Complete.EInfinity.Holim

variable {R : Type} [CommRing R] {J : Type} [Category.{0} J]

open TauCeti

private theorem copied {n : ℕ} (z : DGNerve.Simplex R (KInj R) n)
    (Y : Fin (n + 1) → KInj R) (hY : z.obj = Y) (i j : Fin (n + 1))
    (S : Finset (Fin (n + 1))) (d : ℤ) (hij : i ≤ j) (hS : S ⊆ Ioo i j) (hd : d + #S = 0) :
    (z.copy Y hY).coh i j S d hij hS hd ≍ z.coh i j S d hij hS hd := by
  subst hY
  rw [DGNerve.Simplex.copy_eq]

variable (F : J ⥤ CochainComplex (ModuleCat.{0} R) ℤ)

theorem Diagram.replaced_act {k : ℕ} (κ : ComposableArrows J k) (i j : Fin (k + 1))
    (S : Finset (Fin (k + 1))) (hij : i ≤ j) (hS : S ⊆ Ioo i j)
    (p q : ℤ) (h : q + #S = p) (x : ((replacement (F.obj (κ.obj i))).obj.X p)) :
    (Diagram.ofFunctor F).system.act κ i j S p q x =
      strictAct (F ⋙ injectiveReplacement (ModuleCat.{0} R)) κ i j S p q x := by
  have e (d : ℤ) (hd : d + #S = 0) := eq_of_heq (copied
    (DGNerve.Simplex.ofComposableArrows (κ ⋙ F ⋙ replacementFunctor R))
    (fun i ↦ replacement (F.obj (κ.obj i))) rfl i j S d hij hS hd)
  rcases S.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
  · obtain rfl : q = p := by simpa using h
    rw [strictAct_empty _ κ hij]
    refine ((Diagram.ofFunctor F).act_ev κ i j ∅ q q 0 _ hij hS h
      (hd := by simp)).trans ?_
    refine (congrArg (ev R _ 0 q (add_zero q)) (((e 0 (by simp)).trans
      (DGNerve.Simplex.ofComposableArrows_coh_empty _ hij)).trans
        (dgClosedHom_replacementFunctor_map (F.map (κ.map (homOfLE hij)))))).trans ?_
    refine (ev_apply R (X := replacement (F.obj (κ.obj i)))
      (Y := replacement (F.obj (κ.obj j))) _ 0 q (add_zero q) _).trans ?_
    exact congrArg (fun z ↦ ModuleCat.Hom.hom z x)
      (CochainComplex.HomComplex.Cochain.ofHom_v _ _)
  · rw [strictAct_of_ne _ κ i j (ne_empty_of_mem ht)]
    refine ((Diagram.ofFunctor F).act_ev κ i j S p q (-#S) _ hij hS h
      (hd := neg_add_cancel _)).trans ?_
    exact (congrArg (ev R _ (-#S) q (by omega))
      ((e (-#S) (neg_add_cancel _)).trans
        (DGNerve.Simplex.ofComposableArrows_coh_of_ne_empty _ (ne_empty_of_mem ht)))).trans
      (map_zero _)

variable {F} {G : J ⥤ CochainComplex (ModuleCat.{0} R) ℤ} (φ : F ⟶ G)

/-- Replace a transformation of diagrams levelwise. -/
@[expose] def System.replacedArrow :
    System.Hom (Diagram.ofFunctor F).system (Diagram.ofFunctor G).system where
  app j := (injectiveReplacement (ModuleCat.{0} R)).map (φ.app j)
  act κ i j S hij hS p q h x := by
    erw [Diagram.replaced_act F κ i j S hij hS p q h, Diagram.replaced_act G κ i j S hij hS p q h]
    exact (System.homOfNatTrans
      (Functor.whiskerRight φ (injectiveReplacement (ModuleCat.{0} R)))).act κ i j S hij hS p q h x

theorem System.limMap_toReplacement_natural :
    System.limMap (System.homOfNatTrans φ) ≫ System.limMap (System.toReplacement G) =
      System.limMap (System.toReplacement F) ≫ System.limMap (System.replacedArrow φ) := by
  apply HomologicalComplex.hom_ext
  intro m
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  refine (Diagram.ofFunctor G).system.total_ext fun k κ j S q _ _ ↦ ?_
  exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
    ((ιInjectiveReplacement (ModuleCat.{0} R)).naturality (φ.app (κ.obj j))) q)
      ((show (System.ofFunctor F).total m from c).val k κ j S q)

end Masullo.Complete.EInfinity.Holim
