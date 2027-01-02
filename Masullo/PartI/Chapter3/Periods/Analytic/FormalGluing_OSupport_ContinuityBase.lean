module
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_ContinuityDescent
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ValuativeUnder
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_ContinuityBase_Imports

/-!
# Base change along a directed system of rings

Paper: Complete Theorem I.3.5.3.2, p. 103. Auxiliary algebra for the continuity of étale
cohomology: base change of algebras over a fixed ring along a directed system, and descent
of étale covers of a directed colimit of rings to a finite stage.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.Support
open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open Masullo.ADIV.Interpolation.NearbyCycles.Descent Generic ArcHigher
universe u

section Squares
variable {A : CommRingCat.{u}} (X Y : Under A)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Coproducts of algebras are pushouts of rings. -/
public theorem coprod_square : IsPushout X.hom Y.hom
    (coprod.inl : X ⟶ X ⨿ Y).right (coprod.inr : Y ⟶ X ⨿ Y).right := by
  refine ⟨⟨(Under.w _).trans (Under.w _).symm⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s ↦ (coprod.desc (Under.homMk s.inl rfl : X ⟶ Under.mk (X.hom ≫ s.inl))
      (Under.homMk s.inr s.condition.symm)).right) ?_ ?_ ?_⟩⟩
  · intro s
    rw [← Under.comp_right, coprod.inl_desc]
    rfl
  · intro s
    rw [← Under.comp_right, coprod.inr_desc]
    rfl
  · intro s m h₁ h₂
    let n : X ⨿ Y ⟶ Under.mk (X.hom ≫ s.inl) := Under.homMk m (by
      rw [← Under.w (coprod.inl : X ⟶ X ⨿ Y), Category.assoc, h₁]
      rfl)
    have e : n = coprod.desc (Under.homMk s.inl rfl) (Under.homMk s.inr s.condition.symm) := by
      ext1
      · rw [coprod.inl_desc]
        exact Under.UnderMorphism.ext h₁
      · rw [coprod.inr_desc]
        exact Under.UnderMorphism.ext h₂
    exact congrArg (fun k ↦ k.right) e

variable {X Y} {X' Y' : Under A}

private theorem left_square (a : X ⟶ X') (Y : Under A) :
    IsPushout (coprod.inl : X ⟶ X ⨿ Y).right a.right
      (coprod.map a (𝟙 Y)).right (coprod.inl : X' ⟶ X' ⨿ Y).right := by
  have t := coprod_square X Y
  have s : IsPushout (X.hom ≫ a.right) Y.hom (coprod.inl : X' ⟶ X' ⨿ Y).right
      ((coprod.inr : Y ⟶ X ⨿ Y).right ≫ (coprod.map a (𝟙 Y)).right) := by
    rw [Under.w, ← Under.comp_right, coprod.inr_map, Category.id_comp]
    exact coprod_square X' Y
  refine (IsPushout.of_left s ?_ t).flip
  rw [← Under.comp_right, ← Under.comp_right, coprod.inl_map]

private theorem right_square (X : Under A) (b : Y ⟶ Y') :
    IsPushout (coprod.inr : Y ⟶ X ⨿ Y).right b.right
      (coprod.map (𝟙 X) b).right (coprod.inr : Y' ⟶ X ⨿ Y').right := by
  have t := (coprod_square X Y).flip
  have s : IsPushout (Y.hom ≫ b.right) X.hom (coprod.inr : Y' ⟶ X ⨿ Y').right
      ((coprod.inl : X ⟶ X ⨿ Y).right ≫ (coprod.map (𝟙 X) b).right) := by
    rw [Under.w, ← Under.comp_right, coprod.inl_map, Category.id_comp]
    exact (coprod_square X Y').flip
  refine (IsPushout.of_left s ?_ t).flip
  rw [← Under.comp_right, ← Under.comp_right, coprod.inr_map]

private def leftUnit (Y : Under A) : 𝟭 (Under A) ⟶ coprod.functor.flip.obj Y where
  app _ := coprod.inl
  naturality _ _ a := (coprod.inl_map a (𝟙 Y)).symm

private def rightUnit (X : Under A) : 𝟭 (Under A) ⟶ coprod.functor.obj X where
  app _ := coprod.inr
  naturality _ _ b := (coprod.inr_map (𝟙 X) b).symm

private theorem left_preserves (Y : Under A) (J : Type*) [Category* J] [CategoryTheory.IsConnected J] :
    PreservesColimitsOfShape J (coprod.functor.flip.obj Y : Under A ⥤ Under A) := by
  refine ValuativeUnder.preserves_connected _ (leftUnit Y) (fun {X X'} a ↦ ?_) J
  exact IsPushout.of_map (Under.forget A) ((leftUnit Y).naturality a).symm (left_square a Y)

private theorem right_preserves (X : Under A) (J : Type*) [Category* J] [CategoryTheory.IsConnected J] :
    PreservesColimitsOfShape J (coprod.functor.obj X : Under A ⥤ Under A) := by
  refine ValuativeUnder.preserves_connected _ (rightUnit X) (fun {Y Y'} b ↦ ?_) J
  exact IsPushout.of_map (Under.forget A) ((rightUnit X).naturality b).symm (right_square X b)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Faithfully flat étale maps are stable under
pushouts of rings. -/
public theorem etale_cover_pushout {R S R' S' : CommRingCat.{u}} {f : R ⟶ S} {g : R ⟶ R'}
    {g' : S ⟶ S'} {f' : R' ⟶ S'} (h : IsPushout f g g' f')
    (h₁ : f.hom.Etale) (h₂ : f.hom.FaithfullyFlat) :
    f'.hom.Etale ∧ f'.hom.FaithfullyFlat :=
  ⟨(RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
      RingHom.Etale.isStableUnderBaseChange).of_isPushout h.flip h₁,
    (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
      RingHom.FaithfullyFlat.isStableUnderBaseChange).of_isPushout h.flip h₂⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Integral étale cochains after base change to a
fixed algebra. -/
@[expose] public def baseChanged (Y : Under A) :
    Under A ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ :=
  coprod.functor.flip.obj Y ⋙ Under.forget A ⋙ RigidValue.integral

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Base-changed integral étale cochains satisfy
Čech descent for faithfully flat étale maps. -/
public theorem baseChanged_descends (Y : Under A) (a : X ⟶ X') (h₁ : a.right.hom.Etale)
    (h₂ : a.right.hom.FaithfullyFlat) : Descends (baseChanged Y) (Arrow.mk a) := by
  have hU (n : ℕ) : PreservesColimitsOfShape (WidePushoutShape (Fin n))
      (coprod.functor.flip.obj Y : Under A ⥤ Under A) := left_preserves Y _
  obtain ⟨h₁', h₂'⟩ := etale_cover_pushout (left_square a Y).flip h₁ h₂
  exact ValuativeUnder.of_preserves (coprod.functor.flip.obj Y) (Arrow.mk a)
    (ValuativeUnder.of_preserves (Under.forget A) (Arrow.mk (coprod.map a (𝟙 Y)))
      (integral_etale_descends _ h₁' h₂'))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Base change of a connected system of algebras
commutes with its colimit. -/
public theorem system_colimit {J : Type u} [SmallCategory J] [CategoryTheory.IsConnected J]
    {Q : J ⥤ Under A} {k : Cocone Q} (hk : IsColimit k) (X : Under A) :
    Nonempty (IsColimit ((coprod.functor.obj X ⋙ Under.forget A).mapCocone k)) := by
  have := right_preserves X J
  exact ⟨isColimitOfPreserves _ hk⟩

end Squares

section Stage
variable {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
  (F : I ⥤ CommRingCat.{u}) (c : Cocone F) (i : I)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The part of a directed system above one stage,
as algebras over that stage. -/
@[expose] public def above : Set.Ici i ⥤ Under (F.obj i) where
  obj j := Under.mk (F.map (homOfLE j.property))
  map {j k} f := Under.homMk (F.map (homOfLE (leOfHom f))) (by
    dsimp only [Under.mk_hom]
    rw [← F.map_comp]
    rfl)
  map_id j := Under.UnderMorphism.ext (F.map_id _)
  map_comp f g := Under.UnderMorphism.ext (by
    dsimp only [Under.homMk_right, Under.comp_right]
    rw [← F.map_comp]
    rfl)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The given cocone over one stage. -/
@[expose] public def aboveCocone : Cocone (above F i) where
  pt := Under.mk (c.ι.app i)
  ι := { app := fun j ↦ Under.homMk (c.ι.app j) (c.w _)
         naturality := fun j k f ↦ Under.UnderMorphism.ext
          ((c.w (homOfLE (leOfHom f) : j.val ⟶ k.val)).trans (Category.comp_id _).symm) }

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The terms above one stage are directed. -/
public theorem above_directed : IsDirected (Set.Ici i) (· ≤ ·) where
  directed j k := by
    obtain ⟨l, hj, hk⟩ := exists_ge_ge j.val k.val
    exact ⟨⟨l, j.property.trans hj⟩, hj, hk⟩

variable {F c}

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The colimit may be computed above one stage. -/
public theorem above_colimit (hc : IsColimit c) : Nonempty (IsColimit (aboveCocone F c i)) := by
  have := above_directed i
  have : Nonempty I := ⟨i⟩
  have : Nonempty (Set.Ici i) := ⟨⟨i, le_rfl⟩⟩
  have : IsFiltered I := inferInstance
  have : CategoryTheory.IsConnected (Set.Ici i) := IsFiltered.isConnected _
  let E : Set.Ici i ⥤ I :=
    Monotone.functor (f := fun j : Set.Ici i ↦ (j : I)) fun _ _ h ↦ h
  have : E.Full := ⟨fun {j k} f ↦ ⟨homOfLE (leOfHom f), Subsingleton.elim _ _⟩⟩
  have : E.Faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
  have : E.Final := Functor.final_of_exists_of_isFiltered_of_fullyFaithful E fun d ↦ by
    obtain ⟨l, h, h'⟩ := exists_ge_ge d i
    exact ⟨⟨l, h'⟩, ⟨homOfLE h⟩⟩
  have h : IsColimit ((Under.forget (F.obj i)).mapCocone (aboveCocone F c i)) :=
    (Functor.Final.isColimitWhiskerEquiv E c).symm hc
  exact ⟨isColimitOfReflects (Under.forget (F.obj i)) h⟩

end Stage

section Model
variable {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)] [Nonempty I]
  {F : I ⥤ CommRingCat.{u}} {c : Cocone F}

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. A faithfully flat étale algebra over a directed
colimit of rings comes from one over a finite stage. -/
public theorem etale_cover_stage (hc : IsColimit c) {B : CommRingCat.{u}} (g : c.pt ⟶ B)
    (h₁ : g.hom.Etale) (h₂ : g.hom.FaithfullyFlat) :
    ∃ (i : I) (S : CommRingCat.{u}) (h : F.obj i ⟶ S) (m : S ⟶ B),
      h.hom.Etale ∧ h.hom.FaithfullyFlat ∧ IsPushout (c.ι.app i) h g m := by
  let _ : Algebra c.pt B := g.hom.toAlgebra
  have : Algebra.Etale c.pt B := h₁
  have : Module.FaithfullyFlat c.pt B := h₂
  have : DirectedSystem (fun i ↦ (F.obj i : Type u))
      (fun i j h ↦ (F.map (homOfLE h)).hom) := by
    refine ⟨fun i x ↦ ?_, fun i j k h h' x ↦ ?_⟩
    · exact ConcreteCategory.congr_hom (F.map_id i) x
    · exact (ConcreteCategory.congr_hom (F.map_comp (homOfLE h) (homOfLE h')) x).symm
  obtain ⟨i, S, _, _, hS, hS', ⟨e⟩⟩ := Algebra.Etale.exists_model_of_directed
    (G := fun i ↦ (F.obj i : Type u)) (f := fun i j h ↦ (F.map (homOfLE h)).hom) (A := c.pt)
    (φ := fun i ↦ (c.ι.app i).hom)
    (fun i j h x ↦ ConcreteCategory.congr_hom (c.w (homOfLE h)) x)
    (fun a ↦ Concrete.isColimit_exists_rep F hc a)
    (fun i x hx ↦ by
      obtain ⟨k, a, b, h⟩ := Concrete.isColimit_exists_of_rep_eq.{u} F hc (i := i) (j := i) x 0
        (hx.trans (map_zero (c.ι.app i).hom).symm)
      exact ⟨k, leOfHom a, h.trans (map_zero (F.map b).hom)⟩) B
  let _ : Algebra (F.obj i) c.pt := (c.ι.app i).hom.toAlgebra
  let E := e.toRingEquiv.toCommRingCatIso
  have hp := CommRingCat.isPushout_tensorProduct (F.obj i) c.pt S
  refine ⟨i, CommRingCat.of S, CommRingCat.ofHom (algebraMap (F.obj i) S),
    CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom ≫ E.hom,
    RingHom.etale_algebraMap.mpr hS, (RingHom.faithfullyFlat_algebraMap_iff).mpr hS', ?_⟩
  refine hp.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) E ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
    rfl
  · rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
  · rw [Iso.refl_hom, Category.id_comp]
    exact CommRingCat.hom_ext (RingHom.ext fun x ↦ e.commutes x)
  · rw [Iso.refl_hom, Category.id_comp]

end Model
end Masullo.Complete.BettiLattices.FormalGluing.Support
