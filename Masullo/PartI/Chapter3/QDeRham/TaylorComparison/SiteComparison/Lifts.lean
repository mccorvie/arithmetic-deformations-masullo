module

public import Masullo.PartI.Chapter3.EtaleFrames.Comparison
import Masullo.PartI.Chapter3.EtaleFrames.Transport

/-!
# Naturality of the comparison from a polynomial lift

ADII v1, Lemma 7.1.2, pp. 13–14. Compare Complete, Proposition I.3.2.1.3,
p. 84. A substitution between lift presentations only has to respect the
specified map on special fibres. We pass from both presentations to the
sets of their actual special-fibre labels. Repeated labels are allowed.
-/

public section
noncomputable section
namespace Masullo.ADII.Hab.TaylorNatural

open CategoryTheory Limits _root_.Masullo.ADII.Affine
local notation "S" => Polynomial ℤ
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}
local notation "Sm" => smoothRings.FullSubcategory

section Labels

variable {A B : Sm}

/-- The image of a label in the source stage is represented by the
corresponding target index. Surjectivity is needed only on the source. -/
private theorem stageLabels {k : ℕ} (f : A ⟶ B)
    (V : generatingSets A.obj) (W : generatingSets B.obj)
    (v : Fin k → Fin V.val.card) (w : Fin k → Fin W.val.card) (hv : Function.Surjective v)
    (he : ∀ i, f.hom.hom (V.val.equivFin.symm (v i)).val = (W.val.equivFin.symm (w i)).val) :
    ∃ hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val, ∀ i, labelMap f V W hw (v i) = w i := by
  have hw (x : A.obj) (hx : x ∈ V.val) : f.hom.hom x ∈ W.val := by
    obtain ⟨i, hi⟩ := hv (V.val.equivFin ⟨x, hx⟩)
    have h := he i
    rw [hi, Equiv.symm_apply_apply] at h
    rw [show f.hom.hom x = _ from h]
    exact (W.val.equivFin.symm (w i)).property
  refine ⟨hw, fun i => ?_⟩
  apply W.val.equivFin.symm.injective
  apply Subtype.ext
  rw [labelMap, Equiv.symm_apply_apply]
  exact he i

/-- The lift comparison on the constant presentation is the colimit
inclusion for its original set of labels. -/
theorem liftMap_stage (A : Sm) (V : generatingSets A.obj) :
    liftMap (stage A V) A (fiberEquiv A) = colimit.ι (Affine.stages A) V := by
  obtain ⟨W, w, hw, _, he, _⟩ := exists_liftStage (stage A V) A (fiberEquiv A)
  have eq (i : Fin V.val.card) :
      (V.val.equivFin.symm i).val = (W.val.equivFin.symm (w i)).val := by
    rw [← stage_label, ← stage_label, ← hw]
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.symm_apply_apply]
  obtain ⟨hW, h⟩ := stageLabels (𝟙 A) V W id w Function.surjective_id eq
  have hw' : labelMap (𝟙 A) V W hW = w := funext h
  subst w
  exact he.trans (colimit.w (Affine.stages A) (homOfLE (show V ≤ W from fun {_} hx => hW _ hx)))

end Labels

section Lift

variable {R T : Type} [CommRing R] [Algebra S R] [CommRing T] [Algebra S T]
    {k l : ℕ} {A B : Sm}

/-- Paper: Complete Lemma I.1.6.4.2, p. 45. The maps to the common algebra commute
with any ring map and compatible relabelling of a pair of lift presentations.
The square commutes already in cosimplicial algebras. -/
theorem liftMap_naturality (f : A ⟶ B) (U : ToricPresentation k R) (V : ToricPresentation l T)
    (φ : red(R) ≃+* A.obj) (ψ : red(T) ≃+* B.obj) (s : Fin k → Fin l)
    (hs : ∀ i, (ψ.symm.toRingHom.comp (f.hom.hom.comp φ.toRingHom))
      (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
        Ideal.Quotient.mk _ (V.ε (MvPolynomial.X (s i)))) :
    liftMap U A φ ≫ Affine.commonMap f =
      Affine.substitution U V _ s hs ≫ liftMap V B ψ := by
  obtain ⟨X, v, hv, hv', hx, _⟩ := exists_liftStage U A φ
  obtain ⟨Y, w, hw, _, hy, _⟩ := exists_liftStage V B ψ
  let p := (fiberEquiv B).symm.toRingHom.comp (f.hom.hom.comp φ.toRingHom)
  have hu (i) : p (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ ((stage B Y).ε (MvPolynomial.X ((w ∘ s) i))) := by
    rw [Function.comp_apply, ← hw, ← hs]
    simp only [p, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply]
  have labels (i) : f.hom.hom (X.val.equivFin.symm (v i)).val =
      (Y.val.equivFin.symm ((w ∘ s) i)).val := by
    rw [← stage_label, ← stage_label, ← hv, ← hu]
    simp only [p, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply]
  obtain ⟨hY, h⟩ := stageLabels f X Y v (w ∘ s) hv' labels
  erw [hx, hy, Category.assoc, Affine.ι_commonMap f X Y hY, ← Category.assoc,
    ← Category.assoc]
  exact congrArg (· ≫ colimit.ι (Affine.stages B) Y)
    ((substitution_comp_of_labels U (stage A X) (stage B Y) _ _ p v _ (w ∘ s) hv
      (labelMap_eval f X Y hY) hu h).trans
      (substitution_comp_of_labels U V (stage B Y) _ _ p s w (w ∘ s) hs hw hu
        (fun _ => rfl)).symm)

attribute [local instance] HasDerivedCategory.standard
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q

/-- Paper: Complete Lemma I.1.6.4.2, p. 45. The isomorphism induced by normalizing
the actual map from the lift presentation into the filtered colimit. -/
def liftIso (U : ToricPresentation k R) (A : Sm) (φ : red(R) ≃+* A.obj) :
    (Qh).obj (normalize (finiteCech U)) ≅ (cochains ⋙ Qh).obj A :=
  let i := normalizeMap (liftMap U A φ)
  have hi : IsIso ((Qh).map i) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((HomologicalComplex.quasiIso_extendMap_iff _ _).mpr (quasiIso_lift U A φ))
  @asIso _ _ _ _ _ hi

/-- On a labelled presentation the isomorphism is induced by its
inclusion into the filtered colimit. -/
theorem liftIso_stage_hom (A : Sm) (V : generatingSets A.obj) :
    (liftIso (stage A V) A (fiberEquiv A)).hom =
      (Qh).map (normalizeMap (colimit.ι (Affine.stages A) V)) :=
  congrArg (normalization ⋙ Qh).map (liftMap_stage A V)

/-- After localization, any compatible substitution computes the
pullback on common cochains under the two lift identifications. -/
theorem liftIso_inv_naturality (f : A ⟶ B) (U : ToricPresentation k R) (V : ToricPresentation l T)
    (φ : red(R) ≃+* A.obj) (ψ : red(T) ≃+* B.obj) (s : Fin k → Fin l)
    (hs : ∀ i, (ψ.symm.toRingHom.comp (f.hom.hom.comp φ.toRingHom))
      (Ideal.Quotient.mk _ (U.ε (MvPolynomial.X i))) =
        Ideal.Quotient.mk _ (V.ε (MvPolynomial.X (s i)))) :
    (cochains ⋙ Qh).map f ≫ (liftIso V B ψ).inv =
      (liftIso U A φ).inv ≫ (Qh).map (normalizeMap (Affine.substitution U V _ s hs)) := by
  let F := normalization ⋙ Qh
  apply (liftIso U A φ).eq_inv_comp.mpr
  rw [← Category.assoc]
  apply (liftIso V B ψ).comp_inv_eq.mpr
  exact (F.map_comp _ _).symm.trans
    ((congrArg F.map (liftMap_naturality f U V φ ψ s hs)).trans (F.map_comp _ _))

/-- Defining formula of `liftIso` (additive, task 2486). -/
theorem liftIso_hom (U : ToricPresentation k R) (A : Sm) (φ : red(R) ≃+* A.obj) :
    (liftIso U A φ).hom = (Qh).map (normalizeMap (liftMap U A φ)) := by
  rfl

end Lift

end Masullo.ADII.Hab.TaylorNatural
