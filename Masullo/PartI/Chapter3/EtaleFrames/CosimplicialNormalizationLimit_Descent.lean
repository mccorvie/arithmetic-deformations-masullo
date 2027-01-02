module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Cells

/-!
# Relative descent along the first vertex map

A solution of a relative descent problem over a simplicial set is a section of the simplicial set
of its local solutions. Such a section is built one nondegenerate simplex at a time. The boundary of
a simplex has only simplices of smaller dimension, so that an induction over the dimension, for
all path objects at the same time, solves every descent problem.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial
open Limits

universe u

namespace Masullo.Complete.EInfinity.SectionLimit

open SSet

variable {A X Y Z T W : SSet.{u}}

/-- A map with the right lifting property for the boundaries of the dimensions in which the base
has nondegenerate simplices has a section. -/
theorem exists_section (q : Y ⟶ X)
    (h : ∀ (d : ℕ), (X.nonDegenerate d).Nonempty →
      HasLiftingProperty (∂Δ[d] : Δ[d].Subcomplex).ι q) :
    ∃ s : X ⟶ Y, s ≫ q = 𝟙 X := by
  let P : MorphismProperty SSet.{u} := (MorphismProperty.ofHoms fun _ : Unit ↦ q).llp
  have hP : P ((⊥ : X.Subcomplex).ι) := by
    have h₁ := (relativeCellComplex X).transfiniteCompositionOfShape' (I := P) (fun γ ↦ by
      rintro _ _ _ ⟨⟩
      exact h _ ⟨_, γ.k.nonDegenerate⟩)
    have h₂ : (MorphismProperty.coproducts.{u} P).pushouts ≤ P := by
      refine (MorphismProperty.pushouts_monotone ?_).trans MorphismProperty.pushouts_le
      exact MorphismProperty.coproducts_le _
    exact MorphismProperty.transfiniteCompositionsOfShape_le _ _ _
      (MorphismProperty.transfiniteCompositionsOfShape_monotone _ h₂ _ h₁.mem)
  have : HasLiftingProperty ((⊥ : X.Subcomplex).ι) q := hP _ ⟨()⟩
  have hbot {n} (x : ((⊥ : X.Subcomplex) : SSet).obj n) : False := x.property
  let o : ((⊥ : X.Subcomplex) : SSet) ⟶ Y :=
    { app := fun _ ↦ ↾fun x ↦ (hbot x).elim
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (hbot x).elim }
  have sq : CommSq o ((⊥ : X.Subcomplex).ι) q (𝟙 X) :=
    ⟨NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ (hbot x).elim)⟩
  exact ⟨sq.lift, sq.fac_right⟩

theorem Descends.pre {p : Z ⟶ T} {a : cells X ⟶ Z} {t : X ⟶ T} {S : Δ[1] ⊗ cells X ⟶ T}
    {h : X ⟶ Z} {H : Δ[1] ⊗ cells X ⟶ Z} (d : Descends p a t S h H) (f : Y ⟶ X) :
    Descends p (cellsMap f ≫ a) (f ≫ t) (Δ[1] ◁ cellsMap f ≫ S) (f ≫ h) (Δ[1] ◁ cellsMap f ≫ H) :=
  ⟨by rw [Category.assoc, d.1], by rw [Category.assoc, d.2.1],
    by rw [reassoc_of% (atEnd_natural 0 (cellsMap f)), d.2.2.1],
    by rw [reassoc_of% (atEnd_natural 1 (cellsMap f)), d.2.2.2.1, cellsMap_first_assoc],
    d.2.2.2.2.whisker _⟩

private theorem hom_ext_simplex {f g : X ⟶ Y} (h : ∀ (n : ℕ) (x : Δ[n] ⟶ X), x ≫ f = x ≫ g) :
    f = g := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  have h' := congrArg yonedaEquiv (h n.unop.len (yonedaEquiv.symm x))
  rwa [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply] at h'

/-- Being a solution is a local condition on the base. -/
theorem descends_of_local {p : Z ⟶ T} {a : cells X ⟶ Z} {t : X ⟶ T} {S : Δ[1] ⊗ cells X ⟶ T}
    {h : X ⟶ Z} {H : Δ[1] ⊗ cells X ⟶ Z}
    (d : ∀ (n : ℕ) (x : Δ[n] ⟶ X), Descends p (cellsMap x ≫ a) (x ≫ t) (Δ[1] ◁ cellsMap x ≫ S)
      (x ≫ h) (Δ[1] ◁ cellsMap x ≫ H)) : Descends p a t S h H := by
  refine ⟨hom_ext_simplex fun n x ↦ ?_, ?_, cells_hom_ext fun n x ↦ ?_, cells_hom_ext fun n x ↦ ?_,
    fun v ↦ ?_⟩
  · rw [← Category.assoc, (d n x).1]
  · apply curry_injective
    refine cells_hom_ext fun n x ↦ ?_
    rw [← curry_natural_left, ← curry_natural_left, ← Category.assoc, (d n x).2.1]
  · rw [← reassoc_of% (atEnd_natural 0 (cellsMap x)), (d n x).2.2.1]
  · rw [← reassoc_of% (atEnd_natural 1 (cellsMap x)), (d n x).2.2.2.1, cellsMap_first_assoc]
  · obtain ⟨n, x, c, rfl⟩ := cells_surjective 0 v
    rw [← track_whisker]
    exact (d n x).2.2.2.2 c

section Solutions

variable (p : Z ⟶ T) (a : cells X ⟶ Z) (t : X ⟶ T) (S : Δ[1] ⊗ cells X ⟶ T)

/-- A triple of a map to the base, a map to the total space and a homotopy on the simplices is a
solution. -/
@[expose] def IsSolution (e : A ⟶ X ⊗ (Z ⊗ pieces ((ihom Δ[1]).obj Z))) : Prop :=
  Descends p (cellsMap (e ≫ fst _ _) ≫ a) ((e ≫ fst _ _) ≫ t) (Δ[1] ◁ cellsMap (e ≫ fst _ _) ≫ S)
    (e ≫ snd _ _ ≫ fst _ _) (uncurry (gluePieces (e ≫ snd _ _ ≫ snd _ _)))

theorem gluePieces_natural (f : X ⟶ Y) (l : Y ⟶ pieces W) :
    gluePieces (f ≫ l) = cellsMap f ≫ gluePieces l := by
  rw [← glue_restrict (cellsMap f ≫ gluePieces l), restrictPieces_natural, restrict_glue]

variable {p a t S} in
theorem IsSolution.pre {e : A ⟶ X ⊗ (Z ⊗ pieces ((ihom Δ[1]).obj Z))} (h : IsSolution p a t S e)
    (f : Y ⟶ A) : IsSolution p a t S (f ≫ e) := by
  have h' := Descends.pre h f
  rw [IsSolution]
  simp only [Category.assoc, cellsMap_comp, gluePieces_natural, uncurry_natural_left,
    whiskerLeft_comp] at h' ⊢
  exact h'

variable {p a t S} in
theorem isSolution_of_local {e : A ⟶ X ⊗ (Z ⊗ pieces ((ihom Δ[1]).obj Z))}
    (h : ∀ (n : ℕ) (x : Δ[n] ⟶ A), IsSolution p a t S (x ≫ e)) : IsSolution p a t S e := by
  refine descends_of_local fun n x ↦ ?_
  have h' := h n x
  rw [IsSolution] at h'
  simp only [Category.assoc, cellsMap_comp, gluePieces_natural, uncurry_natural_left,
    whiskerLeft_comp] at h' ⊢
  exact h'

/-- The simplicial set of local solutions of a descent problem. -/
@[expose] def solutions : (X ⊗ (Z ⊗ pieces ((ihom Δ[1]).obj Z))).Subcomplex where
  obj n := {x | IsSolution p a t S (yonedaEquiv (n := n.unop).symm x)}
  map {n m} f x hx := by
    change IsSolution p a t S (yonedaEquiv.symm _)
    have h := IsSolution.pre hx (SSet.stdSimplex.map f.unop)
    rwa [← yonedaEquiv_symm_map] at h

theorem range_le_solutions_iff (e : A ⟶ X ⊗ (Z ⊗ pieces ((ihom Δ[1]).obj Z))) :
    Subcomplex.range e ≤ solutions p a t S ↔ IsSolution p a t S e := by
  constructor
  · intro h
    refine isSolution_of_local fun n x ↦ ?_
    have h' : IsSolution p a t S (yonedaEquiv.symm (e.app (op ⦋n⦌) (yonedaEquiv x))) :=
      h _ ⟨yonedaEquiv x, rfl⟩
    rwa [← yonedaEquiv_symm_comp, Equiv.symm_apply_apply] at h'
  · rintro h n _ ⟨x, rfl⟩
    change IsSolution p a t S (yonedaEquiv.symm (e.app (op ⦋n.unop.len⦌) x))
    rw [← yonedaEquiv_symm_comp]
    exact h.pre _

end Solutions

/-- Relative descent over a simplicial set follows from relative descent for its nondegenerate
simplices. -/
theorem solvable_of_cells (p : Z ⟶ T)
    (hc : ∀ d, (X.nonDegenerate d).Nonempty → SolvableCell p d) : Solvable p X := by
  intro a t S ha h₀ h₁ hS
  let E := solutions p a t S
  obtain ⟨s, hs⟩ := exists_section (E.ι ≫ fst _ _) fun d hd ↦ ⟨fun {f x} sq ↦ by
    let i := (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι
    have w : f ≫ E.ι ≫ fst _ _ = i ≫ x := sq.w
    have hf : IsSolution p a t S (f ≫ E.ι) := (range_le_solutions_iff p a t S _).1 (by
      rintro n _ ⟨y, rfl⟩
      exact (f.app n y).property)
    rw [IsSolution, Category.assoc, w] at hf
    simp only [cellsMap_comp, Category.assoc, whiskerLeft_comp] at hf
    obtain ⟨h, H, hH, hh, hH'⟩ := hc d hd (cellsMap x ≫ a) (x ≫ t) (Δ[1] ◁ cellsMap x ≫ S)
      (ha.pre x) (by rw [reassoc_of% (atEnd_natural 0 (cellsMap x)), h₀, Category.assoc])
      (by rw [reassoc_of% (atEnd_natural 1 (cellsMap x)), h₁, cellsMap_first_assoc])
      (hS.whisker _) _ _ hf
    let e : Δ[d] ⟶ X ⊗ (Z ⊗ pieces ((ihom Δ[1]).obj Z)) :=
      lift x (lift h (restrictPieces (curry H)))
    have he : IsSolution p a t S e := by
      rw [IsSolution]
      simp only [e, lift_fst, lift_snd_assoc, lift_snd, glue_restrict, uncurry_curry]
      exact hH
    refine ⟨⟨⟨Subcomplex.lift e ((range_le_solutions_iff p a t S _).2 he), ?_, ?_⟩⟩⟩
    · rw [← cancel_mono E.ι, Category.assoc, Subcomplex.lift_ι]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_
        (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · rw [Category.assoc, lift_fst, Category.assoc, w]
      · simp only [e, Category.assoc, lift_snd_assoc, lift_fst]
        exact hh
      · simp only [e, Category.assoc, lift_snd]
        rw [← restrictPieces_natural, ← curry_natural_left]
        refine (congrArg (fun k ↦ restrictPieces (curry k)) hH').trans ?_
        rw [curry_uncurry, restrict_glue]
    · rw [Subcomplex.lift_ι_assoc, lift_fst]⟩
  have key : IsSolution p a t S (s ≫ E.ι) := (range_le_solutions_iff p a t S _).1 (by
    rintro n _ ⟨y, rfl⟩
    exact (s.app n y).property)
  rw [IsSolution, Category.assoc, hs, cellsMap_id, Category.id_comp, Category.id_comp,
    MonoidalCategory.whiskerLeft_id, Category.id_comp] at key
  exact ⟨_, _, key⟩

theorem solvableCell (n : ℕ) : ∀ {Z T : SSet.{u}} [Quasicategory Z] (p : Z ⟶ T), Extends p →
    SolvableCell p n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Z T _ p hp
    refine solvableCell_of_boundary hp n (solvable_of_cells _ fun d hd ↦ ?_)
    obtain ⟨x, hx⟩ := hd
    exact ih d (dim_lt_of_nonDegenerate (X := (∂Δ[n] : SSet)) ⟨x, hx⟩ n) _ hp.pathMap

/-- Relative descent along the first vertex map. -/
theorem solvable [Quasicategory Z] {p : Z ⟶ T} (hp : Extends p) (X : SSet.{u}) : Solvable p X :=
  solvable_of_cells p fun d _ ↦ solvableCell d p hp

end Masullo.Complete.EInfinity.SectionLimit
