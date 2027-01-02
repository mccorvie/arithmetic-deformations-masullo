module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Descent

/-!
# The first vertex map is a localization

For every simplicial set `X` the first vertex map from the nerve of its category of elements to `X`
is a localization at the arrows which preserve the first vertex. Maps to a quasicategory which
invert these arrows descend along the first vertex map by relative descent, in families, and the
descended map is unique up to an invertible homotopy.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial
open Limits

universe u

namespace Masullo.Complete.EInfinity.SectionLimit

open SSet

variable {K L X Y W : SSet.{u}}

/-- An invertible homotopy is an equivalence in the functor quasicategory. -/
theorem Invertible.exists_edge [Quasicategory W] {H : Δ[1] ⊗ K ⟶ W} (h : Invertible H) :
    ∃ e : Edge ((ihomObj₀Equiv K W).symm (atEnd 0 K ≫ H))
      ((ihomObj₀Equiv K W).symm (atEnd 1 K ≫ H)), e.IsEquivalence := by
  let m : Δ[1] ⟶ (ihom K).obj W := ihomSwapEquiv Δ[1] K W (curry H)
  have hm : ihomSwapEquiv K Δ[1] W m = curry H := by
    rw [← ihomSwapEquiv_symm]; exact Equiv.symm_apply_apply _ _
  have hv (j : Fin 2) : m.app _ (stdSimplex.obj₀Equiv.symm j) =
      (ihomObj₀Equiv K W).symm (atEnd j K ≫ H) := by
    rw [Equiv.eq_symm_apply, ← ihomSwapEquiv_evalAt, hm]
    exact SSet.curry_evalAt _ _
  have hd (i j : Fin 2) (h : (Δ[1] : SSet.{u}).δ i (SSet.yonedaEquiv (𝟙 Δ[1])) =
      stdSimplex.obj₀Equiv.symm j) :
      ((ihom K).obj W).δ i (SSet.yonedaEquiv m) = (ihomObj₀Equiv K W).symm (atEnd j K ≫ H) := by
    rw [← hv j, ← h, ← Category.id_comp m, SSet.yonedaEquiv_comp, Category.id_comp]
    exact (NatTrans.naturality_apply m (SimplexCategory.δ i).op _).symm
  have hs := hd 1 0 (SSet.stdSimplex.ext _ _ fun k ↦ by fin_cases k; rfl)
  have ht := hd 0 1 (SSet.stdSimplex.ext _ _ fun k ↦ by fin_cases k; rfl)
  refine ⟨Edge.mk (SSet.yonedaEquiv m) hs ht, ?_⟩
  have h' := (range_ihomSwapEquiv_le_isom_iff m).1 (by
    rw [hm]; exact (invertible_iff_range H).1 h)
  exact (Edge.isEquivalence_mk'_edge_iff (Edge.mk (SSet.yonedaEquiv m) hs ht)).1 h'

/-- Exchange of the source and of the exponent for a homotopy. -/
@[expose] noncomputable def swapHomotopy (H : Δ[1] ⊗ L ⟶ (ihom K).obj W) :
    Δ[1] ⊗ K ⟶ (ihom L).obj W :=
  curry (exchange L Δ[1] K ≫ Δ[1] ◁ (β_ L K).hom ≫ exchange Δ[1] K L ≫ uncurry H)

theorem Invertible.swap [Quasicategory W] {H : Δ[1] ⊗ L ⟶ (ihom K).obj W} (h : Invertible H) :
    Invertible (swapHomotopy H) := (h.uncurried.whisker _).curried

theorem atEnd_swapHomotopy (H : Δ[1] ⊗ L ⟶ (ihom K).obj W) (j : Fin 2) :
    atEnd j K ≫ swapHomotopy H = ihomSwapEquiv K L W (atEnd j L ≫ H) := by
  rw [swapHomotopy, ← curry_natural_left, whisker_atEnd_exchange_assoc,
    reassoc_of% (atEnd_natural j (β_ L K).hom), atEnd_exchange_assoc, ← uncurry_natural_left,
    ihomSwapEquiv_apply]

/-- The first vertex map sends the marked arrows to degenerate arrows. -/
theorem firstVertex_marked (w : (nerve X.Elements) _⦋1⦌) (hw : w ∈ firstMarking X) :
    IsIso (HomotopyCategory.homMk ((Edge.mk' w).map (firstVertex X))) := by
  have e : w.map (homOfLE (Fin.zero_le (0 : Fin 2))) = 𝟙 (w.obj 0) := w.map_id 0
  have h₀ : (firstPath (show ComposableArrows X.Elements 1 from w)).toOrderHom 0 = 0 := by
    change (w.map (homOfLE (Fin.zero_le (0 : Fin 2)))).hom.unop.toOrderHom 0 = 0
    rw [e]
    rfl
  refine Edge.IsEquivalence.isIso_homotopyCategoryHomMk ?_
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1
    (Edge.isEquivalence_mk'_map_of_eq (w.obj 0).val (firstPath w) (h₀.trans hw.symm))
  exact (firstVertex_app w).symm

/-- A map which inverts the marked arrows in a family is marked. -/
private theorem marked_swap [Quasicategory Y] :
    Marked (X := X) (ihomSwapEquiv (cells X) _ Y (functorsInverting (firstMarking X) Y).ι) := by
  intro w hw
  refine (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2 fun x ↦ ?_
  have he := (ihomObj₀Equiv_symm_mem_functorsInverting_iff (firstMarking X)
    (ihomObj₀Equiv _ _ x.val)).1 (by rw [Equiv.symm_apply_apply]; exact x.property) w hw
  have hv : ihomObj₀Equiv _ _ x.val =
      ihomSwapEquiv (cells X) _ Y (functorsInverting (firstMarking X) Y).ι ≫ evalAt x Y :=
    (ihomSwapEquiv_evalAt (functorsInverting (firstMarking X) Y).ι x).symm
  rw [hv] at he
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 he
  rfl

/-- A map of quasicategories with an inverse up to invertible homotopies is a categorical
equivalence. -/
theorem isCategoricalEquivalence_of [Quasicategory K] [Quasicategory L] {f : K ⟶ L} {g : L ⟶ K}
    (h : ∃ H : Δ[1] ⊗ K ⟶ K, atEnd 0 K ≫ H = f ≫ g ∧ atEnd 1 K ≫ H = 𝟙 K ∧ Invertible H)
    (h' : ∃ H : Δ[1] ⊗ L ⟶ L, atEnd 0 L ≫ H = 𝟙 L ∧ atEnd 1 L ≫ H = g ≫ f ∧ Invertible H) :
    QCat.IsCategoricalEquivalence (X := ⟨K, inferInstance⟩) (Y := ⟨L, inferInstance⟩)
      (ObjectProperty.homMk f) := by
  obtain ⟨H, h₀, h₁, h₂⟩ := h
  obtain ⟨H', h₀', h₁', h₂'⟩ := h'
  obtain ⟨e, he⟩ := h₂.exists_edge
  obtain ⟨e', he'⟩ := h₂'.exists_edge
  let k : (⟨K, inferInstance⟩ : QCat.{u}) ⟶ ⟨L, inferInstance⟩ := ObjectProperty.homMk f
  let k' : (⟨L, inferInstance⟩ : QCat.{u}) ⟶ ⟨K, inferInstance⟩ := ObjectProperty.homMk g
  obtain ⟨η⟩ := QCat.nonempty_iso_of_isEquivalence (f := k ≫ k') (g := 𝟙 _)
    (α := e.ofEq (by rw [h₀]; rfl) (by rw [h₁]; rfl)) ((Edge.isEquivalence_ofEq_iff _ _).2 he)
  obtain ⟨ε⟩ := QCat.nonempty_iso_of_isEquivalence (f := 𝟙 _) (g := k' ≫ k)
    (α := e'.ofEq (by rw [h₀']; rfl) (by rw [h₁']; rfl)) ((Edge.isEquivalence_ofEq_iff _ _).2 he')
  exact (QCat.isCategoricalEquivalence_iff_exists_equivalence k).2
    ⟨.mkOfAdjointifyCounit η.symm ε.symm, rfl⟩

private theorem functorsInverting_eq {C : SSet.{u}} (V : Set (C _⦋1⦌)) (Y : SSet.{u}) :
    functorsInverting V Y = ((ihom C).obj Y).fullEnhancedSubcategory fun v ↦
      ∀ w ∈ V, ((Edge.mk' w).map (ihomObj₀Equiv _ _ v)).IsEquivalence := by
  refine Subfunctor.ext (funext fun n ↦ Set.ext fun x ↦ ?_)
  rw [mem_functorsInverting_obj_iff, mem_fullEnhancedSubcategory_obj_iff]

private theorem exists_lift_fullEnhanced (G : W _⦋0⦌ → Prop)
    {H : Δ[1] ⊗ K ⟶ W} (h : Invertible H) (k : Fin 2 → (K ⟶ (W.fullEnhancedSubcategory G : SSet)))
    (hk : ∀ j, atEnd j K ≫ H = k j ≫ (W.fullEnhancedSubcategory G).ι) :
    ∃ H' : Δ[1] ⊗ K ⟶ (W.fullEnhancedSubcategory G : SSet),
      (∀ j, atEnd j K ≫ H' = k j) ∧ Invertible H' := by
  have hrange : Subcomplex.range H ≤ W.fullEnhancedSubcategory G := by
    refine (range_le_fullEnhancedSubcategory_iff _ _).2 ?_
    rintro ⟨t, z⟩
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    have h' : H.app _ ((atEnd j K).app _ z) = ((k j).app _ z).val :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (hk j) _) z
    have h'' := (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 ((k j).app _ z).property
    rw [← h', atEnd_app] at h''
    exact h''
  refine ⟨Subcomplex.lift _ hrange, fun j ↦ ?_, fun v ↦ ?_⟩
  · rw [← cancel_mono (W.fullEnhancedSubcategory G).ι, Category.assoc, Subcomplex.lift_ι, hk]
  · refine (Edge.isEquivalence_map_fullEnhancedSubcategory_ι_iff _ _).1 ?_
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 (h v)
    refine Eq.trans ?_ (track_comp (Subcomplex.lift _ hrange) (W.fullEnhancedSubcategory G).ι v)
    rw [Subcomplex.lift_ι]
    rfl

private theorem exists_lift_inverting {C : SSet.{u}} (V : Set (C _⦋1⦌)) (Y : SSet.{u})
    {H : Δ[1] ⊗ K ⟶ (ihom C).obj Y} (h : Invertible H)
    (k : Fin 2 → (K ⟶ (functorsInverting V Y : SSet)))
    (hk : ∀ j, atEnd j K ≫ H = k j ≫ (functorsInverting V Y).ι) :
    ∃ H' : Δ[1] ⊗ K ⟶ (functorsInverting V Y : SSet),
      (∀ j, atEnd j K ≫ H' = k j) ∧ Invertible H' := by
  have e := functorsInverting_eq V Y
  generalize functorsInverting V Y = A at k hk e ⊢
  subst e
  exact exists_lift_fullEnhanced _ h k hk

private theorem swap_swap (g : L ⟶ (ihom K).obj W) :
    ihomSwapEquiv L K W (ihomSwapEquiv K L W g) = g := by
  rw [← ihomSwapEquiv_symm]
  exact Equiv.symm_apply_apply _ _

/-- Precomposition is a categorical equivalence when the tautological family descends, uniquely
after restriction to the maps defined on the target. -/
private theorem isCategoricalEquivalence_precomp {C : SSet.{u}} (f : C ⟶ X) (V : Set (C _⦋1⦌))
    (hf : ∀ w ∈ V, IsIso (HomotopyCategory.homMk ((Edge.mk' w).map f))) [Quasicategory Y]
    (h : X ⟶ (ihom (functorsInverting V Y : SSet)).obj Y)
    (H : Δ[1] ⊗ C ⟶ (ihom (functorsInverting V Y : SSet)).obj Y)
    (hH₀ : atEnd 0 C ≫ H = ihomSwapEquiv C _ Y (functorsInverting V Y).ι)
    (hH₁ : atEnd 1 C ≫ H = f ≫ h) (hH₂ : Invertible H)
    (hu : ∃ θ : Δ[1] ⊗ X ⟶ (ihom ((ihom X).obj Y)).obj Y,
      atEnd 0 X ≫ θ = h ≫ (pre (functorsInverting.precomp f hf Y)).app Y ∧
        atEnd 1 X ≫ θ = ihomSwapEquiv X _ Y (𝟙 _) ∧ Invertible θ) :
    QCat.IsCategoricalEquivalence (X := ⟨(ihom X).obj Y, inferInstance⟩)
      (Y := ⟨functorsInverting V Y, inferInstance⟩)
      (ObjectProperty.homMk (functorsInverting.precomp f hf Y)) := by
  let g : (functorsInverting V Y : SSet) ⟶ (ihom X).obj Y := ihomSwapEquiv _ X Y h
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := hu
  obtain ⟨H', h', hH'⟩ := exists_lift_inverting V Y hH₂.swap
    ![𝟙 _, g ≫ functorsInverting.precomp f hf Y] (fun j ↦ by
      rw [atEnd_swapHomotopy]
      fin_cases j
      · refine (congrArg _ hH₀).trans ((swap_swap _).trans ?_)
        exact (Category.id_comp _).symm
      · refine (congrArg _ hH₁).trans ?_
        change _ = (g ≫ functorsInverting.precomp f hf Y) ≫ _
        rw [Category.assoc, functorsInverting.precomp_ι, ihomSwapEquiv_comp])
  refine isCategoricalEquivalence_of (g := g) ⟨swapHomotopy θ, ?_, ?_, hθ.swap⟩
    ⟨H', h' 0, h' 1, hH'⟩
  · rw [atEnd_swapHomotopy, hθ₀, ihomSwapEquiv_comp_pre_app]
  · rw [atEnd_swapHomotopy, hθ₁, swap_swap]

private theorem swap_restrict {C : SSet.{u}} (f : C ⟶ X) (V : Set (C _⦋1⦌))
    (hf : ∀ w ∈ V, IsIso (HomotopyCategory.homMk ((Edge.mk' w).map f))) [Quasicategory Y] :
    ihomSwapEquiv C _ Y (functorsInverting V Y).ι ≫
        (pre (functorsInverting.precomp f hf Y)).app Y =
      f ≫ ihomSwapEquiv X _ Y (𝟙 ((ihom X).obj Y)) := by
  rw [← ihomSwapEquiv_comp, functorsInverting.precomp_ι, ← ihomSwapEquiv_comp_pre_app,
    Category.id_comp]

/-- **The first vertex map is a localization** at the arrows which preserve the first vertex. -/
theorem firstVertex_isLocalization (X : SSet.{u}) :
    IsLocalization (firstVertex X) (firstMarking X) where
  isIso_homotopyCategoryHomMk_map := firstVertex_marked
  isCategoricalEquivalence Y _ := by
    let P : SSet.{u} := functorsInverting (firstMarking X) Y
    let a : cells X ⟶ (ihom P).obj Y := ihomSwapEquiv (cells X) _ Y (functorsInverting _ Y).ι
    have ha : Marked a := marked_swap
    have hT : IsTerminal (𝟙_ SSet.{u}) := isTerminalTensorUnit
    obtain ⟨h, H, -, -, hH₀, hH₁, hH₂⟩ := solvable
      (extends_of_isTerminal (toUnit ((ihom P).obj Y)) hT) X a (toUnit _) (toUnit _) ha
      (hT.hom_ext _ _) (hT.hom_ext _ _) (by
        rw [hT.hom_ext (toUnit _) ((snd Δ[1] _ ≫ a) ≫ toUnit _)]
        exact (invertible_snd a).liftable _)
    refine isCategoricalEquivalence_precomp _ _ _ h H hH₀ hH₁ hH₂ ?_
    let Q := (ihom X).obj Y
    let R : (ihom P).obj Y ⟶ (ihom Q).obj Y :=
      (pre (functorsInverting.precomp (firstVertex X) firstVertex_marked Y)).app Y
    let h₂ : X ⟶ (ihom Q).obj Y := ihomSwapEquiv X Q Y (𝟙 Q)
    have hb : a ≫ R = first X ≫ h₂ := swap_restrict (firstVertex X) _ firstVertex_marked
    have hR : Extends (toUnit ((ihom Q).obj Y)) := extends_of_isTerminal _ hT
    obtain ⟨θ, -, hθ, -, hθ', -⟩ := Descends.unique hR (solvable hR.pathMap X)
      (a := a ≫ R) (fun w hw ↦ by
        refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 ((ha w hw).map R)
        rfl)
      (t := toUnit _) (S := toUnit _)
      (h := ![h ≫ R, h₂]) (H := ![H ≫ R, snd _ _ ≫ a ≫ R]) (fun j ↦ by
        refine ⟨hT.hom_ext _ _, hT.hom_ext _ _, ?_⟩
        fin_cases j
        · refine ⟨?_, ?_, hH₂.comp R⟩
          · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ R) hH₀)
          · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ R) hH₁).trans
              (Category.assoc _ _ _))
        · refine ⟨atEnd_snd_assoc _ _, ?_, invertible_snd _⟩
          exact (atEnd_snd_assoc _ _).trans hb)
    exact ⟨θ, hθ 0, hθ 1, hθ'⟩

end Masullo.Complete.EInfinity.SectionLimit
