module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedSmoothLift_Charts
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# The scheme `Z_n = X_U ×_{Spec R} Spec D_n`

Complete, Part II, Theorem II.3.5.2.2, proof, p. 189 (TeX 15678–15694).

Let `C = (U, V)` be a base chart with `R = Γ(U)` and `s : R → D_n` a section. We form the scheme
`Z_n = X_U ×_{Spec R} Spec D_n` along `s` (`ambientScheme`).

* `ambientScheme_smooth`, `ambientScheme_proper`: `Z_n` is smooth over `D_n`, and proper if `f` is;
* `ambientClosed`: the closed immersion `X_U → Z_n`, the base change of `Spec R → Spec D_n`
  (`ambientClosed_isPullback`). So `X_U` is cut out by `J_n`;
* `ambientChart`: for an affine étale `W → X_U` the map `Spec (Γ(W) ⊗_R D_n) → Z_n`. It is étale, and it
  is the base change of `W → X_U` (`ambientChart_isPullback`).

The scheme depends on the section. For two sections the schemes `Z_n` need not be isomorphic over `D_n`
with the identity on `X_U`, unless `X_U` is affine.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Crystalline DividedPowers
open Masullo.PartII.Chapter2
open SpecialDiagonal SmoothLift

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} (f : X ⟶ Y) [Smooth g]
variable {C : Chart g} {a : ℕ} {n : ℕ+}

/-- The map `Spec D_n → Spec R` of a section. -/
@[expose] def sectionSpec (s : ChartSection C a n) :
    Spec (CommRingCat.of (truncation (baseEnvelope C a) n)) ⟶ Spec C.U.left.unop :=
  Spec.map (CommRingCat.ofHom (R := C.U.left.unop) s.hom)

variable (C a n) in
/-- The closed immersion `Spec R → Spec D_n` defined by `J_n`. -/
@[expose] def reductionSpec :
    Spec C.U.left.unop ⟶ Spec (CommRingCat.of (truncation (baseEnvelope C a) n)) :=
  Spec.map (CommRingCat.ofHom (S := C.U.left.unop) (truncReduction C a n))

/-- The map `Spec R → Spec D_n` is a section of `Spec D_n → Spec R`. -/
theorem reductionSpec_sectionSpec (s : ChartSection C a n) :
    reductionSpec C a n ≫ sectionSpec s = 𝟙 _ :=
  (Spec.map_comp _ _).symm.trans ((congrArg Spec.map (CommRingCat.hom_ext s.reduce)).trans
    (Spec.map_id _))

/-- The map `Spec R → Spec D_n` is a closed immersion. -/
theorem reductionSpec_closed : IsClosedImmersion (reductionSpec C a n) :=
  IsClosedImmersion.spec_of_surjective _ (chartReduction_surjective C a n)

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "With this choice the scheme
`Z_n = X_U ×_{Spec(R)} Spec(D_n)`". -/
@[expose] def ambientScheme (s : ChartSection C a n) : Scheme.{u} :=
  pullback (pullback.snd f C.U.hom) (sectionSpec s)

/-- The projection `Z_n → X_U`. -/
@[expose] def ambientToSource (s : ChartSection C a n) : ambientScheme f s ⟶ pullback f C.U.hom :=
  pullback.fst (pullback.snd f C.U.hom) (sectionSpec s)

/-- The structure map `Z_n → Spec D_n`. -/
@[expose] def ambientToBase (s : ChartSection C a n) :
    ambientScheme f s ⟶ Spec (CommRingCat.of (truncation (baseEnvelope C a) n)) :=
  pullback.snd (pullback.snd f C.U.hom) (sectionSpec s)

/-- The defining pullback square of `Z_n`. -/
theorem ambientScheme_isPullback (s : ChartSection C a n) :
    IsPullback (ambientToSource f s) (ambientToBase f s) (pullback.snd f C.U.hom) (sectionSpec s) :=
  IsPullback.of_hasPullback _ _

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The scheme `Z_n` "is smooth … over `D_n`". -/
theorem ambientScheme_smooth [Smooth f] (s : ChartSection C a n) : Smooth (ambientToBase f s) :=
  inferInstanceAs (Smooth (pullback.snd (pullback.snd f C.U.hom) (sectionSpec s)))

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The scheme `Z_n` is "proper over `D_n`" for a
proper map `f`. -/
theorem ambientScheme_proper [IsProper f] (s : ChartSection C a n) : IsProper (ambientToBase f s) :=
  inferInstanceAs (IsProper (pullback.snd (pullback.snd f C.U.hom) (sectionSpec s)))

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The map `X_U ↪ Z_n`. -/
@[expose] def ambientClosed (s : ChartSection C a n) : pullback f C.U.hom ⟶ ambientScheme f s :=
  pullback.lift (𝟙 _) (pullback.snd f C.U.hom ≫ reductionSpec C a n)
    ((Category.id_comp _).trans ((Category.comp_id (pullback.snd f C.U.hom)).symm.trans
      ((congrArg (pullback.snd f C.U.hom ≫ ·) (reductionSpec_sectionSpec s).symm).trans
        (Category.assoc _ _ _).symm)))

/-- The map `X_U → Z_n` is a section of the projection. -/
theorem ambientClosed_source (s : ChartSection C a n) :
    ambientClosed f s ≫ ambientToSource f s = 𝟙 _ := pullback.lift_fst _ _ _

/-- The map `X_U → Z_n` lies over `Spec R → Spec D_n`. -/
theorem ambientClosed_base (s : ChartSection C a n) :
    ambientClosed f s ≫ ambientToBase f s = pullback.snd f C.U.hom ≫ reductionSpec C a n :=
  pullback.lift_snd _ _ _

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "`X_U ↪ Z_n` is cut out by `J_n O_{Z_n}`": the
scheme `X_U` is the base change of `Z_n` along the closed immersion `Spec R → Spec D_n` defined by
`J_n`. -/
theorem ambientClosed_isPullback (s : ChartSection C a n) :
    IsPullback (ambientClosed f s) (pullback.snd f C.U.hom) (ambientToBase f s)
      (reductionSpec C a n) := by
  refine IsPullback.of_right (h₁₂ := ambientToSource f s) (h₂₂ := sectionSpec s)
    (v₁₃ := pullback.snd f C.U.hom) ?_ (ambientClosed_base f s) (ambientScheme_isPullback f s)
  rw [ambientClosed_source, reductionSpec_sectionSpec]
  exact IsPullback.of_id_fst

/-- The map `X_U → Z_n` is a closed immersion. -/
theorem ambientClosed_closed (s : ChartSection C a n) : IsClosedImmersion (ambientClosed f s) :=
  MorphismProperty.of_isPullback (P := @IsClosedImmersion) (ambientClosed_isPullback f s).flip
    reductionSpec_closed

/-! ### Étale charts -/

section Charts

variable {f} [Smooth f] (M : MixedChart g f) (s : ChartSection M.base a n)

/-- The projection `W ×_{Spec R} Spec D_n → W`. -/
@[expose] def ambientChartFibre :
    Spec (CommRingCat.of (chartAmbient M a n s)) ⟶ Spec M.fibre.U.left.unop :=
  Spec.map (CommRingCat.ofHom (R := M.fibre.U.left.unop) (chartAmbientFibre M a n s))

/-- The structure map `W ×_{Spec R} Spec D_n → Spec D_n`. -/
@[expose] def ambientChartBase : Spec (CommRingCat.of (chartAmbient M a n s)) ⟶
    Spec (CommRingCat.of (truncation (baseEnvelope M.base a) n)) :=
  Spec.map (CommRingCat.ofHom (chartAmbientStructure M a n s).toRingHom)

/-- The spectrum of `Γ(W) ⊗_R D_n` is the fibre product `W ×_{Spec R} Spec D_n`. -/
theorem ambientChart_square : IsPullback (ambientChartFibre M s) (ambientChartBase M s)
    (M.fibre.U.hom ≫ pullback.snd f M.base.U.hom) (sectionSpec s) := by
  have h := isPullback_SpecMap_of_isPushout _ _ _ _ (ambient_isPushout s.hom (fibreFunctions M))
  rw [← MixedChart.baseFunctions_map]
  exact h.flip

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The map
`W ×_{Spec R} Spec D_n → Z_n` of an affine étale chart. -/
@[expose] def ambientChart : Spec (CommRingCat.of (chartAmbient M a n s)) ⟶ ambientScheme f s :=
  pullback.lift (ambientChartFibre M s ≫ M.fibre.U.hom) (ambientChartBase M s)
    ((Category.assoc _ _ _).trans (ambientChart_square M s).w)

/-- The chart of `Z_n` lies over the chart `W → X_U`. -/
theorem ambientChart_source : ambientChart M s ≫ ambientToSource f s =
    ambientChartFibre M s ≫ M.fibre.U.hom := pullback.lift_fst _ _ _

/-- The chart of `Z_n` is a map over `D_n`. -/
theorem ambientChart_base : ambientChart M s ≫ ambientToBase f s = ambientChartBase M s :=
  pullback.lift_snd _ _ _

/-- The chart of `Z_n` is the base change of `W → X_U`. -/
theorem ambientChart_isPullback : IsPullback (ambientChart M s) (ambientChartFibre M s)
    (ambientToSource f s) M.fibre.U.hom := by
  have h := ambientChart_square M s
  rw [← ambientChart_base M s] at h
  exact (IsPullback.of_bot h (ambientChart_source M s).symm (ambientScheme_isPullback f s)).flip

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The scheme `W ×_{Spec R} Spec D_n` "is étale over
`Z_n`". -/
theorem ambientChart_etale : Etale (ambientChart M s) :=
  MorphismProperty.of_isPullback (P := @Etale) (ambientChart_isPullback M s).flip M.fibre.U.prop

end Charts

end Masullo.PartII.Chapter3.EtaleMixed
