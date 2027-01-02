module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Strings
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Alike
public import Masullo.PartI.Chapter3.EtaleFrames.DerivedQuasicategoryPilot

/-!
# K-injective replacement is a localization

The map from the nerve of the category of unbounded complexes of modules to the differential
graded nerve of the K-injective complexes is a localization of quasicategories at the
quasi-isomorphisms.

Paper: Complete, I.1.6.4.3, p. 46. Compare J. Lurie, *Higher Algebra*, Proposition 1.3.5.15.
-/

public section
noncomputable section

open CategoryTheory Finset TauCeti TauCeti.DGNerve Opposite Simplicial SSet MonoidalCategory
open CochainComplex CochainComplex.HomComplex
open Masullo.ADII.Affine.DerivedPilot (marking)

namespace Masullo.Complete.EInfinity.Holim

open SectionLimit

variable {R : Type} [CommRing R]

/-- The strict maps of total complexes which preserve the first vertex are quasi-isomorphisms. -/
theorem quasiIso_pathMap {p q : Cell R} (f : p ⟶ q) (h : Cell.vert f 0 = 0) :
    QuasiIso (Cell.pathMap f) := by
  let u := (Cell.vert f).monotone.functor
  let r : p.diagram.system.lim ⟶ (p.diagram.comap u).system.lim := p.diagram.system.restrict u
  let e := (p.diagram.comap u).system.evalAt 0
  have h₁ : QuasiIso e := by
    have key : ∀ D, D = q.diagram → QuasiIso (D.system.evalAt 0) := by
      rintro _ rfl
      exact Diagram.quasiIso_evalAt_zero q.simplex
    exact key _ (Cell.diagram_eq f)
  have h₀ : ∀ i, i = 0 → QuasiIso (p.diagram.system.evalAt i) := by
    rintro _ rfl
    exact Diagram.quasiIso_evalAt_zero p.simplex
  have h₂ : QuasiIso (r ≫ e) :=
    (congrArg (fun z ↦ QuasiIso z) (System.restrict_evalAt p.diagram.system u 0)).mpr (h₀ _ h)
  have h₃ : QuasiIso r := quasiIso_of_comp_right r e
  have h₄ : ∀ {K L : CochainComplex (ModuleCat.{0} R) ℤ} (h : K = L), QuasiIso (eqToHom h) := by
    rintro K _ rfl
    exact inferInstanceAs (QuasiIso (𝟙 K))
  have hl : (p.diagram.comap u).system.lim = q.diagram.system.lim :=
    congrArg (fun D : Diagram R _ ↦ D.system.lim) (Cell.diagram_eq f)
  have h₅ := h₄ hl
  have h₆ : QuasiIso (r ≫ eqToHom hl) := inferInstance
  exact h₆

/-- The mixed coherence of a chain of two cells whose arrow preserves the first vertex. -/
theorem mixed_edge (κ : ComposableArrows (Cell R) 1) (t : Fin 2 →o Fin 2)
    (h : Cell.vert (κ.map (homOfLE (Fin.zero_le 1))) 0 = 0) :
    Cell.mixed κ t 0 1 ∅ 0 ≍ (Cochain.ofHom ((κ.obj 0).diagram.system.evalAt 0) :
      DGHom R 0 (κ.obj 0).total ((κ.obj 0).simplex.obj 0)) := by
  let a : Fin 2 →o Fin 1 := ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩
  let c : ComposableArrows (Fin ((κ.obj 0).obj.unop.len + 1)) 0 := ComposableArrows.mk₀ 0
  let b : Fin 2 →o Fin ((κ.obj 0).obj.unop.len + 1) := ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩
  have hb : Cell.hits κ 0 = b := OrderHom.ext _ _ (funext fun v ↦ by
    fin_cases v
    · refine (Cell.hits_apply κ (le_refl 0)).trans ?_
      exact congrArg (fun φ ↦ Cell.vert φ 0) (κ.map_id 0)
    · exact (Cell.hits_apply κ (Fin.zero_le 1)).trans h)
  have hs : Cell.string b = pull c a := rfl
  rw [Cell.mixed_eq κ t (Fin.zero_le 1) (by simp)]
  refine (post_heq _ _ _).trans ((Cell.proj_string_congr (κ.obj 0).diagram _ hb 1 ∅ 0).trans ?_)
  rw [hs, Diagram.proj_pull _ _ c a 1 ∅ 0 (empty_subset _), ite_eq_left ⟨by simp, by simp⟩,
    image_empty]
  refine heq_of_eq (ev_ext fun p q hq x ↦ ?_)
  obtain rfl : p = q := by omega
  exact (Diagram.ev_proj _ _ c 0 ∅ 0 p p hq x).trans
    (ev_ofHom (X := (κ.obj 0).total) (Y := (κ.obj 0).simplex.obj 0)
      ((κ.obj 0).diagram.system.evalAt 0) p x).symm

/-- The cellwise total complexes are alike to the first vertex, as maps to the nerve. -/
theorem alike_first : Alike (nerveMap Cell.strictPath ≫ closedNerve R)
    (firstVertex (dgNerve R (KInj R))) := by
  rw [closedNerve_eq, ← Cell.atEnd_universal_zero, ← Cell.atEnd_universal_one]
  refine Invertible.alike ?_
  intro (κ : ComposableArrows (Cell R) 0)
  let κ' : ComposableArrows (Cell R) 1 := (SSet.const (X := Δ[1]) (Y := nerve (Cell R)) κ).app
    (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 _))
  have h : Cell.vert (κ'.map (homOfLE (Fin.zero_le 1))) 0 = 0 :=
    congrArg (fun φ ↦ Cell.vert φ 0) (κ.map_id 0)
  refine isEquivalence_of_quasiIso (track Cell.universal κ) (X := (κ.obj 0).total)
    (Y := (κ.obj 0).simplex.obj 0) rfl (congrArg (κ.obj 0).simplex.obj h)
      ((κ.obj 0).diagram.system.evalAt 0) (Diagram.quasiIso_evalAt_zero _) ?_
  exact mixed_edge κ' (Cell.cut (n := op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 _))) h

/-- The cellwise total complexes and their replacements. -/
theorem alike_replaced : Alike (nerveMap Cell.strictPath ≫ closedNerve R)
    (nerveMap (Cell.path (R := R)) ≫ replaced R) := by
  have h : nerveMap (Cell.path (R := R)) ≫ replaced R =
      nerveMap (Cell.path ⋙ replacementFunctor R) ≫ closedNerve R := rfl
  refine alike_of_transformation (strictToReplacement (Cell.path (R := R))
    fun p ↦ p.diagram.isKInjective_lim) (closedNerve R) fun p ↦ ?_
  refine isEquivalence_of_quasiIso _ (X := p.total) (Y := replacement (Cell.path.obj p)) rfl rfl
    ((ιInjectiveReplacement (ModuleCat.{0} R)).app (Cell.path.obj p))
      (inferInstanceAs (QuasiIso ((ιInjectiveReplacement (ModuleCat.{0} R)).app
        (Cell.path.obj p)))) ?_
  exact heq_of_eq ((Simplex.ofComposableArrows_coh_empty _ _).trans
    ((congrArg (dgClosedHom R) (strictToReplacement_app Cell.path
      (fun p ↦ p.diagram.isKInjective_lim) p)).trans
        (dgClosedHom_closedOf p.total (replacement (Cell.path.obj p)) _)))

/-- The marking of the quasi-isomorphisms of complexes of modules. -/
abbrev quasiIsos (R : Type) [CommRing R] :
    Set ((nerve (CochainComplex (ModuleCat.{0} R) ℤ)) _⦋1⦌) :=
  marking (HomologicalComplex.quasiIso (ModuleCat.{0} R) (ComplexShape.up ℤ))

/-- The first complexes of strings and the total complexes agree in every localization. -/
theorem alike_firstObject {B : SSet.{1}} [Quasicategory B]
    (q : nerve (CochainComplex (ModuleCat.{0} R) ℤ) ⟶ B)
    (hq : ∀ w ∈ quasiIsos R, ((Edge.mk' w).map q).IsEquivalence) :
    Alike (firstVertex (nerve (CochainComplex (ModuleCat.{0} R) ℤ)) ≫ q)
      (nerveMap (NatTrans.mapElements (replaced R)) ≫ nerveMap Cell.path ≫ q) := by
  rw [firstVertex_nerve]
  refine alike_of_transformation (fromFirstObject (R := R)) q fun p ↦ ?_
  refine (isEquivalence_map_iff _).1 (hq (ComposableArrows.mk₁ (fromFirstObject.app p))
    ⟨_, _, fromFirstObject.app p, ?_, rfl⟩)
  exact (HomologicalComplex.mem_quasiIso_iff _).2 (quasiIso_firstToTotal _)

/-- **K-injective replacement is a localization** of quasicategories at the quasi-isomorphisms. -/
theorem replaced_isLocalization : IsLocalization (replaced R) (quasiIsos R) := by
  obtain ⟨L, q, hL, hq⟩ := exists_isLocalization (nerve (CochainComplex (ModuleCat.{0} R) ℤ))
    (quasiIsos R)
  have hD := firstVertex_isLocalization (dgNerve R (KInj R))
  have hC := firstVertex_isLocalization (nerve (CochainComplex (ModuleCat.{0} R) ℤ))
  obtain ⟨g, hg⟩ := exists_descent hq (replaced R) (by
    rintro _ ⟨X, Y, f, hf, rfl⟩
    refine (isEquivalence_map_iff _).2 ?_
    refine isEquivalence_of_quasiIso ((replaced R).app _ (ComposableArrows.mk₁ f))
      (X := replacement X) (Y := replacement Y) rfl rfl
      ((injectiveReplacement (ModuleCat.{0} R)).map f) ?_ ?_
    · exact (quasiIso_injectiveReplacement_map_iff f).2 ((HomologicalComplex.mem_quasiIso_iff _).1
          hf)
    · exact heq_of_eq ((Simplex.ofComposableArrows_coh_empty _ _).trans
        (dgClosedHom_replacementFunctor_map f)))
  obtain ⟨h, hh⟩ := exists_descent hD (nerveMap Cell.path ≫ q) (by
    intro (w : ComposableArrows (Cell R) 1) hw
    refine (isEquivalence_map_iff (A := nerve (Cell R)) w).2 ?_
    refine (isEquivalence_map_iff ((nerveMap Cell.path).app (op ⦋1⦌) w)).1 (hq.isEquivalence_map
      ((nerveMap Cell.path).app (op ⦋1⦌) w) ⟨_, _, Cell.path.map (w.map (homOfLE (Fin.zero_le 1))),
        (HomologicalComplex.mem_quasiIso_iff _).2 (quasiIso_pathMap _ hw), ?_⟩)
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have h₁ : Alike (replaced R ≫ h) q := by
    refine alike_of_localization hC ?_
    rw [← Category.assoc, ← firstVertex_natural, Category.assoc]
    exact (hh.pre _).trans (alike_firstObject q hq.isEquivalence_map).symm
  have h₂ : Alike (g ≫ h) (𝟙 L) := by
    refine alike_of_localization hq ?_
    rw [← Category.assoc, Category.comp_id]
    exact (hg.post h).trans h₁
  have h₃ : Alike (h ≫ g) (𝟙 (dgNerve R (KInj R))) := by
    refine alike_of_localization hD ?_
    rw [← Category.assoc, Category.comp_id]
    refine (hh.post g).trans ?_
    rw [Category.assoc]
    exact (hg.pre _).trans (alike_replaced.symm.trans alike_first)
  obtain ⟨e, he⟩ := alike_iff_exists.1 hg
  exact ((IsLocalization.comp_iff (isCategoricalEquivalence_of_alike h₂ h₃)).2 hq).of_isEquivalence
    e he

end Masullo.Complete.EInfinity.Holim
