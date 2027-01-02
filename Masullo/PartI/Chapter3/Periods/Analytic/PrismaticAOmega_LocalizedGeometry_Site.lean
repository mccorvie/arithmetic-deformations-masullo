module

public import Masullo.PartI.Chapter3.Periods.Analytic.AnalyticEtaleSite
import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Adic

/-!
# Recognizing base change on the analytic étale site

Paper: Complete Theorem I.3.5.3.1, p. 102. A cartesian square of adic spaces with an étale side
identifies the base change functor of the small étale sites with a given object. The identification is
determined by its two projections, so it is compatible with morphisms.

* `isPullback_of_toAdic`: cartesian squares of underlying adic spaces are cartesian on the site.
* `changeIso`, `changeIso_natural`: comparison of `baseChange` with a given cartesian square.
* `emptyIsInitial`: an étale space without points is an initial object.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AnalyticSite.AnalyticEtale

open CategoryTheory CategoryTheory.Limits TauCeti TauCeti.AdicSpace

universe u

variable {X Y : AdicSpace.{u}}

section Ambient

variable {U V W T : AnalyticEtale X}

/-- A square of étale spaces over `X` which is cartesian on adic spaces is cartesian on the site. -/
theorem isPullback_of_toAdic {p : T ⟶ U} {q : T ⟶ V} {f : U ⟶ W} {g : V ⟶ W}
    (h : IsPullback ((toAdic X).map p) ((toAdic X).map q) ((toAdic X).map f) ((toAdic X).map g)) :
    IsPullback p q f g := by
  have comm : p ≫ f = q ≫ g := (toAdic X).map_injective (by rw [Functor.map_comp,
    Functor.map_comp, h.w])
  refine IsPullback.of_isLimit (c := PullbackCone.mk p q comm) ?_
  refine PullbackCone.isLimitAux' _ fun s => ?_
  have e : (toAdic X).map s.fst ≫ (toAdic X).map f =
      (toAdic X).map s.snd ≫ (toAdic X).map g := by
    rw [← Functor.map_comp, ← Functor.map_comp, s.condition]
  let l := h.lift _ _ e
  have hl : l ≫ T.π = s.pt.π := by
    rw [← w p, ← Category.assoc, h.lift_fst, w]
  refine ⟨homMk l hl, ?_, ?_, fun {m} hm hn => ?_⟩
  · apply (toAdic X).map_injective
    rw [Functor.map_comp, map_homMk]
    exact h.lift_fst _ _ _
  · apply (toAdic X).map_injective
    rw [Functor.map_comp, map_homMk]
    exact h.lift_snd _ _ _
  · apply (toAdic X).map_injective
    rw [map_homMk]
    rw [PullbackCone.mk_fst] at hm
    rw [PullbackCone.mk_snd] at hn
    apply h.hom_ext
    · rw [h.lift_fst, ← Functor.map_comp, hm]
    · rw [h.lift_snd, ← Functor.map_comp, hn]

end Ambient

section Change

variable (j : Y ⟶ X) {U U' : AnalyticEtale X}
  {L L' : AnalyticEtale Y} {k : (toAdic Y).obj L ⟶ (toAdic X).obj U}
  {k' : (toAdic Y).obj L' ⟶ (toAdic X).obj U'}

private def toChange (hY : Y.IsLocallyNoetherianAnalytic) (h : IsPullback L.π k j U.π) :
    L ⟶ changeObj j hY U :=
  homMk ((changeSquare j hY U).lift L.π k h.w) ((changeSquare j hY U).lift_fst _ _ _)

private theorem toChange_proj (hY : Y.IsLocallyNoetherianAnalytic) (h : IsPullback L.π k j U.π) :
    (toAdic Y).map (toChange j hY h) ≫ proj j hY U = k := (changeSquare j hY U).lift_snd _ _ _

private def fromChange (hY : Y.IsLocallyNoetherianAnalytic) (h : IsPullback L.π k j U.π) :
    changeObj j hY U ⟶ L :=
  homMk (h.lift (changeObj j hY U).π (proj j hY U) (changeSquare j hY U).w) (h.lift_fst _ _ _)

private theorem fromChange_proj (hY : Y.IsLocallyNoetherianAnalytic) (h : IsPullback L.π k j U.π) :
    (toAdic Y).map (fromChange j hY h) ≫ k = proj j hY U := h.lift_snd _ _ _

private theorem from_to (hY : Y.IsLocallyNoetherianAnalytic) (h : IsPullback L.π k j U.π) :
    fromChange j hY h ≫ toChange j hY h = 𝟙 _ := by
  apply (toAdic Y).map_injective
  apply (changeSquare j hY U).hom_ext
  · exact (w _).trans (w _).symm
  · rw [Functor.map_comp, Category.assoc, toChange_proj, fromChange_proj,
      CategoryTheory.Functor.map_id, Category.id_comp]

private theorem to_from (hY : Y.IsLocallyNoetherianAnalytic) (h : IsPullback L.π k j U.π) :
    toChange j hY h ≫ fromChange j hY h = 𝟙 _ := by
  apply (toAdic Y).map_injective
  apply h.hom_ext
  · exact (w _).trans (w _).symm
  · rw [Functor.map_comp, Category.assoc, fromChange_proj, toChange_proj,
      CategoryTheory.Functor.map_id, Category.id_comp]

/-- An étale space over `Y` fitting in a cartesian square is the base change on the étale site. -/
def changeIso (hY : Y.IsLocallyNoetherianAnalytic) (h : IsPullback L.π k j U.π) :
    (baseChange j hY).obj U ≅ L where
  hom := fromChange j hY h
  inv := toChange j hY h
  hom_inv_id := from_to j hY h
  inv_hom_id := to_from j hY h

/-- The comparison is compatible with the projections to the original étale space. -/
theorem changeIso_proj (hY : Y.IsLocallyNoetherianAnalytic) (h : IsPullback L.π k j U.π) :
    (toAdic Y).map (changeIso j hY h).hom ≫ k = proj j hY U :=
  fromChange_proj j hY h

/-- The comparison is compatible with morphisms of étale spaces. -/
theorem changeIso_natural (hY : Y.IsLocallyNoetherianAnalytic) (h : IsPullback L.π k j U.π)
    (h' : IsPullback L'.π k' j U'.π)
    (a : U ⟶ U') (b : L ⟶ L') (e : (toAdic Y).map b ≫ k' = k ≫ (toAdic X).map a) :
    (baseChange j hY).map a ≫ (changeIso j hY h').hom = (changeIso j hY h).hom ≫ b := by
  apply (toAdic Y).map_injective
  apply h'.hom_ext
  · exact (w _).trans (w _).symm
  · rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, changeIso_proj, e,
      baseChange_proj, ← Category.assoc, changeIso_proj]
    rfl

/-- An open subspace and its étale spaces as objects over the ambient space: the cartesian square on
the étale site of `X`. -/
theorem isPullback_over (hX : X.IsLocallyNoetherianAnalytic) (h : IsPullback L.π k j U.π)
    (hj : IsEtaleLocalDescription j) (hL : IsEtaleLocalDescription (L.π ≫ j)) :
    IsPullback (homMk (U := mk (L.π ≫ j) hL) (V := mk j hj) L.π rfl)
      (homMk (U := mk (L.π ≫ j) hL) (V := U) k h.w.symm)
      ((baseIsTerminal hX).from (mk j hj)) ((baseIsTerminal hX).from U) := by
  apply isPullback_of_toAdic
  have e (A : AnalyticEtale X) : (toAdic X).map ((baseIsTerminal hX).from A) = A.π :=
    (Category.comp_id _).symm.trans (w ((baseIsTerminal hX).from A))
  rw [e, e]
  exact h

end Change

section Empty

private theorem lift_empty {U P : AnalyticEtale X} (r : P ⟶ U)
    (hU : IsEmpty ((toAdic X).obj U).obj) : ∃ s : U ⟶ P, s ≫ r = 𝟙 U := by
  have hP : IsEmpty ((toAdic X).obj P).obj := ⟨fun x => hU.false (((toAdic X).map r).hom.base x)⟩
  have hr : Set.range (𝟙 ((toAdic X).obj U) : (toAdic X).obj U ⟶ (toAdic X).obj U).hom.base ⊆
      Set.range ((toAdic X).map r).hom.base := by
    rintro x -
    exact (hU.false x).elim
  let l := AdicSpace.liftOfIsOpenImmersion ((toAdic X).map r) (𝟙 _) hr
  have hl : l ≫ (toAdic X).map r = 𝟙 _ := AdicSpace.liftOfIsOpenImmersion_fac _ _ _
  refine ⟨homMk l ?_, (toAdic X).map_injective ?_⟩
  · rw [← w r, reassoc_of% hl]
  · rw [Functor.map_comp, map_homMk, hl, CategoryTheory.Functor.map_id]

/-- An étale space without points is an initial object of the étale site. -/
theorem emptyIsInitial (hX : X.IsLocallyNoetherianAnalytic) (U : AnalyticEtale X)
    (hU : IsEmpty ((toAdic X).obj U).obj) : Nonempty (IsInitial U) := by
  have := finiteLimits hX
  have hs (V : AnalyticEtale X) : Nonempty (Unique (U ⟶ V)) := by
    obtain ⟨s, hs⟩ := lift_empty (pullback.fst ((baseIsTerminal hX).from U)
      ((baseIsTerminal hX).from V)) hU
    have key (f g : U ⟶ V) : g = f := by
      obtain ⟨t, ht⟩ := lift_empty (equalizer.ι g f) hU
      rw [← Category.id_comp g, ← ht, Category.assoc, equalizer.condition, ← Category.assoc, ht,
        Category.id_comp]
    exact ⟨⟨⟨s ≫ pullback.snd _ _⟩, key _⟩⟩
  exact ⟨IsInitial.ofUniqueHom (fun V => (hs V).some.default) fun V g => (hs V).some.uniq g⟩

end Empty

end Masullo.Foundations.PrismaticSite.AnalyticSite.AnalyticEtale
