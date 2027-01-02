module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaStarredRegularLift
public import Masullo.PartI.Chapter3.QDeRham.FramedSpecialFibre

/-!
# The original four arrows on the stabilized presentation

Paper: Complete, I.3.2.4.1–2, pp. 88–89 and I.3.5.3.1, p. 102.
The stabilized comparison can be evaluated on the original double complex.
No regular sequence on the original presentation is needed.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Stabilized

open CategoryTheory Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Hab.TaylorNatural
open scoped TensorProduct Simplicial
attribute [local instance] HasDerivedCategory.standard

variable {E : smoothZ.FullSubcategory} {F : VerySmallFrame E.obj} (D : Stabilized F)
-- The same density argument as in CechFrobenius.factor_original, on this frame.
private theorem last_factor (F : VerySmallFrame E.obj) :
    lastArrow (presentation F) E (JacksonLog.fibre E) =
      (exists_finiteIdentification (presentation F)).exists.choose.hom ≫ normalizeMap (liftMap (presentation F) E (JacksonLog.fibre E)) := by
  let e := (exists_finiteIdentification (presentation F)).exists.choose
  let a := lastArrow (presentation F) E (JacksonLog.fibre E)
  let b := e.hom ≫ normalizeMap (liftMap (presentation F) E (JacksonLog.fibre E))
  apply HomologicalComplex.hom_ext
  intro n
  have hf : ∀ x : normalizedCoeff (presentation F).cech n,
      let y := AdicCompletion.of (Ideal.span {h}) ((normalizedCochains (presentation F).cech).X n) x
      a.f n y = b.f n y := by
    intro x y
    apply Subtype.ext
    refine (lastArrow_apply_val (presentation F) E (JacksonLog.fibre E) n x).trans ?_
    exact ((normalizeMap_apply_val (liftMap (presentation F) E (JacksonLog.fibre E)) n (e.hom.f n y)).trans
      (congrArg ((liftMap (presentation F) E (JacksonLog.fibre E)).app ⦋n⦌) ((exists_finiteIdentification (presentation F)).exists.choose_spec n x))).symm
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨x, hx⟩ := ((presentation F).termwise_h_complete (normalizedCochains (presentation F).cech) (Or.inl rfl) n).surjective y
  exact (congrArg (a.f n) hx.symm).trans ((hf x).trans (congrArg (b.f n) hx))

local notation "U" => presentation F
local notation "φ" => JacksonLog.fibre E
local notation "H" => ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q

/-- Include the original normalized cochains into the regular model. -/
@[expose] def normalizedInclusion :=
  (exists_finiteIdentification U).exists.choose.hom ≫ normalizeMap D.inclusion

private theorem cancel_middle {C B : Type*} [Category* C] [Category* B]
    (L : C ⥤ B) {X Y Z T : C} (a : X ⟶ Y) (b : Y ⟶ Z) (e : Y ⟶ T)
    (i : L.obj Y ≅ L.obj Z) (hi : i.hom = L.map b) :
    L.map (a ≫ b) ≫ i.inv ≫ L.map e = L.map (a ≫ e) := by
  rw [L.map_comp, Category.assoc, ← hi, Iso.hom_inv_id_assoc, L.map_comp]

theorem last_inv :
    (Qh).map (lastArrow U E φ) ≫ (liftIso D.T E φ).inv =
      (Qh).map D.normalizedInclusion := by
  rw [D.inv_factor, last_factor F]
  exact cancel_middle (Qh) (exists_finiteIdentification U).exists.choose.hom
    (normalizeMap (liftMap U E φ)) (normalizeMap D.inclusion)
    (liftIso U E φ) (liftIso_hom U E φ)

/-- The original framed equivalence followed by restriction to the
regular presentation, specified on both edges of the original total. -/
theorem zigzag :
    ∃ m : (Qh).obj ((H).obj (U).affineTotal) ⟶ (Qh).obj (normalize (finiteCech D.T)),
      (Qh).map ((H).map (U).iota) ≫ m = (Qh).map D.normalizedInclusion ∧
      (frameEquiv (JacksonLog.frame F) E φ).hom ≫ (liftIso D.T E φ).inv =
        (Qh).map ((H).map (framed F).comparison) ≫ (Qh).map ((H).map (U).eta) ≫ m := by
  obtain ⟨m, hm, he⟩ := framedEquiv_spec (framed F) E φ
  have he' := (frameEquiv_presentation (framed F) E φ).symm.trans he
  refine ⟨m ≫ (liftIso D.T E φ).inv, ?_, ?_⟩
  · erw [← Category.assoc]
    exact (congrArg (· ≫ (liftIso D.T E φ).inv) hm).trans D.last_inv
  · exact (congrArg (· ≫ (liftIso D.T E φ).inv) he').trans (by rw [Category.assoc, Category.assoc]; rfl)

end Masullo.Foundations.PrismaticSite.AOmega.DirectComparison.Starred.Frame.Stabilized
