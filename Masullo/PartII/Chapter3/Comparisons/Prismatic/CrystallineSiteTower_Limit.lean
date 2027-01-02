module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CanonicalCrystallineTower_Precision
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import StacksFrontier.Algebra.Homology.DerivedCategory.InverseLimitHelpers
import StacksFrontier.Algebra.Homology.DerivedCategory.Products
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution
import StacksFrontier.Homology.DerivedCategory.InverseSystem.SurjectiveTowerDifference

/-!
# The derived limit of a complex of towers with surjective transitions

Complete, Theorem II.3.8.2.1, pp. 208–209.

Let `W` be a bounded below complex of towers of `V`-modules. Suppose that in every degree all
transitions are surjective. Then the ordinary limit of `W` computes the derived limit
(`surjectiveLimitIso`). The terms of `W` need not be injective towers. This is the case which
occurs for sections of injective sheaves, because restriction of scalars to `V` does not preserve
injective modules.

The isomorphism is the unit of the derived functor `towerLimit`. Hence it is natural in `W`, and
its projections are those of the ordinary limit.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open Opposite
attribute [local instance] HasDerivedCategory.standard

universe u

variable {V : Type u} [CommRing V]

local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

/-- All transitions of the towers in a complex are surjective. -/
@[expose] def SurjectiveSteps (W : CochainComplex (ℕᵒᵖ ⥤ ModuleCat.{u+1} V) ℤ) : Prop :=
  ∀ (q : ℤ) (n : ℕ), Epi ((W.X q).map (stepDown n))

/-- A complex of injective towers has surjective transitions. -/
theorem surjectiveSteps_of_injective (W : CochainComplex (ℕᵒᵖ ⥤ ModuleCat.{u+1} V) ℤ)
    [∀ q, Injective (W.X q)] : SurjectiveSteps W := fun q n => by
  obtain ⟨s, hs⟩ := injective_transition_split (W.X q) (stepDown n)
  exact epi_of_epi_fac hs

section Exact

private theorem tower_epi (T : ℕᵒᵖ ⥤ ModuleCat.{u+1} V) (hT : ∀ n, Epi (T.map (stepDown n))) :
    Epi (milnorMap (fun n => T.obj (op n)) (fun n => T.map (stepDown n))) := by
  let U : ℕ → (ModuleCat.{u+1} V) := fun n => T.obj (op n)
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro b
  let e := ModuleCat.piIsoPi U
  obtain ⟨a, ha⟩ := Stacks.InverseSystem.surjective_pi_sub_shift
    (fun n => (T.map (stepDown n)).hom)
    (fun n => (ModuleCat.epi_iff_surjective _).mp (hT n)) (e.hom b)
  refine ⟨e.inv a, e.toLinearEquiv.injective ?_⟩
  funext n
  change (milnorMap U (fun n => T.map (stepDown n)) ≫ Pi.π U n) (e.inv a) = e.hom b n
  rw [milnorMap_π]
  change (e.hom (e.inv a)) n - (T.map (stepDown n)) ((e.hom (e.inv a)) (n+1)) = _
  have he : e.hom (e.inv a) = a := e.toLinearEquiv.apply_symm_apply _
  rw [he]
  exact congrFun ha n

private theorem tower_shortExact (T : ℕᵒᵖ ⥤ ModuleCat.{u+1} V)
    (hT : ∀ n, Epi (T.map (stepDown n))) :
    (ShortComplex.mk _ _ (tower_zero T)).ShortExact :=
  have e := inverseLimitSequence_exact_and_mono T
  { exact := e.1, mono_f := e.2, epi_g := tower_epi T hT }

variable (W : CochainComplex (ℕᵒᵖ ⥤ ModuleCat.{u+1} V) ℤ)

private theorem complex_zero : Pi.lift (limitLevel W) ≫
    milnorMap (levelComplex W) (levelStep W) = 0 := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, milnorMap_π, Preadditive.comp_sub, Pi.lift_comp_π, Pi.lift_comp_π_assoc,
    limitLevel_step, sub_self, zero_comp]

private theorem complex_shortExact (hW : SurjectiveSteps W) :
    (ShortComplex.mk _ _ (complex_zero W)).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun q => ?_
  let H := HomologicalComplex.eval (ModuleCat.{u+1} V) (ComplexShape.up ℤ) q
  have : PreservesLimitsOfShape (Discrete ℕ) H := inferInstanceAs
    (PreservesLimitsOfShape (Discrete ℕ)
      (HomologicalComplex.eval (ModuleCat.{u+1} V) (ComplexShape.up ℤ) q))
  let e₀ : H.obj (∏ᶜ levelComplex W) ≅ ∏ᶜ fun n : ℕ => H.obj (levelComplex W n) :=
    asIso (piComparison H (levelComplex W))
  let e : H.obj (∏ᶜ levelComplex W) ≅ ∏ᶜ fun n : ℕ => (W.X q).obj (op n) := e₀
  refine ShortComplex.shortExact_of_iso ?_ (tower_shortExact (W.X q) (hW q))
  refine ShortComplex.isoMk (Iso.refl _) e.symm e.symm ?_ ?_
  · have h : H.map (Pi.lift (limitLevel W)) ≫ e.hom =
        Pi.lift (fun n : ℕ => limit.π (W.X q) (op n)) := by
      apply Pi.hom_ext
      intro n
      rw [Category.assoc, Pi.lift_comp_π]
      change _ ≫ piComparison H (levelComplex W) ≫ Pi.π (fun n => H.obj (levelComplex W n)) n = _
      rw [piComparison_comp_π, ← H.map_comp, Pi.lift_comp_π]
      rfl
    change 𝟙 _ ≫ H.map (Pi.lift (limitLevel W)) =
      Pi.lift (fun n : ℕ => limit.π (W.X q) (op n)) ≫ e.inv
    rw [← h, Category.assoc, e.hom_inv_id, Category.comp_id, Category.id_comp]
  · have h : H.map (milnorMap (levelComplex W) (levelStep W)) ≫ e.hom = e.hom ≫
        milnorMap (fun n => (W.X q).obj (op n)) (fun n => (W.X q).map (stepDown n)) :=
      Marked.map_milnor H (levelComplex W) (levelStep W)
    change e.inv ≫ H.map (milnorMap (levelComplex W) (levelStep W)) =
      milnorMap (fun n => (W.X q).obj (op n)) (fun n => (W.X q).map (stepDown n)) ≫ e.inv
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, e.hom_inv_id, Category.comp_id]

end Exact

section QuasiIso

variable {W W' : CochainComplex (ℕᵒᵖ ⥤ ModuleCat.{u+1} V) ℤ}

private theorem exact_products : HasExactLimitsOfShape (Discrete ℕ) (ModuleCat.{u+1} V) :=
  CrystallineTower.exactProducts

private theorem product_quasiIso {U U' : ℕ → CochainComplex (ModuleCat.{u+1} V) ℤ}
    (g : ∀ n, U n ⟶ U' n) (hg : ∀ n, QuasiIso (g n)) : QuasiIso (Limits.Pi.map g) := by
  have := exact_products (V := V)
  have := Stacks.DerivedProducts.quasiIso_isStableUnderProductsOfShape
    (A := ModuleCat.{u+1} V) (I := ℕ)
  have hj (n : ℕ) : HomologicalComplex.quasiIso (ModuleCat.{u+1} V) (ComplexShape.up ℤ) (g n) :=
    inferInstanceAs (QuasiIso (g n))
  have e : Limits.Pi.map g = limMap (Discrete.natTrans fun n => g n.as) := rfl
  rw [e]
  exact MorphismProperty.limMap
    (W := HomologicalComplex.quasiIso (ModuleCat.{u+1} V) (ComplexShape.up ℤ)) _ (fun n => hj n.as)

/-- The ordinary limit carries a quasi-isomorphism between complexes of towers with surjective
transitions to a quasi-isomorphism. -/
theorem surjective_limit_quasiIso (φ : W ⟶ W') [QuasiIso φ] (hW : SurjectiveSteps W)
    (hW' : SurjectiveSteps W') : QuasiIso ((mc (lim : (ℕᵒᵖ ⥤ ModuleCat.{u+1} V) ⥤ _)).map φ) := by
  have h₁ := complex_shortExact W hW
  have h₂ := complex_shortExact W' hW'
  let g (n : ℕ) : levelComplex W n ⟶ levelComplex W' n :=
    (mc ((evaluation ℕᵒᵖ (ModuleCat.{u+1} V)).obj (op n))).map φ
  have hg (n : ℕ) : QuasiIso (g n) :=
    inferInstanceAs (QuasiIso ((mc ((evaluation ℕᵒᵖ (ModuleCat.{u+1} V)).obj (op n))).map φ))
  have hP := product_quasiIso g hg
  let t : ShortComplex.mk _ _ (complex_zero W) ⟶ ShortComplex.mk _ _ (complex_zero W') :=
    { τ₁ := (mc (lim : (ℕᵒᵖ ⥤ ModuleCat.{u+1} V) ⥤ _)).map φ
      τ₂ := Limits.Pi.map g
      τ₃ := Limits.Pi.map g
      comm₁₂ := by
        apply Pi.hom_ext
        intro n
        dsimp only
        rw [Category.assoc, Category.assoc, Pi.lift_comp_π, Pi.map_π, Pi.lift_comp_π_assoc]
        exact (NatTrans.mapHomologicalComplex (limitProjection (A := (ModuleCat.{u+1} V)) (op n))
          (.up ℤ)).naturality φ
      comm₂₃ := by
        apply Pi.hom_ext
        intro n
        have hs : g (n+1) ≫ levelStep W' n = levelStep W n ≫ g n :=
          (NatTrans.mapHomologicalComplex ((evaluation ℕᵒᵖ (ModuleCat.{u+1} V)).map (stepDown n))
            (.up ℤ)).naturality φ
        dsimp only
        rw [Category.assoc, Category.assoc, milnorMap_π, Pi.map_π, ← Category.assoc (milnorMap _ _),
          milnorMap_π, Preadditive.comp_sub, Preadditive.sub_comp, Pi.map_π, Pi.map_π_assoc, hs,
          Category.assoc] }
  have hi : IsIso (Q.map (Limits.Pi.map g)) := inferInstance
  have h := isIso₁_of_isIso₂₃ (triangleOfSES.map h₁ h₂ t) (triangleOfSES_distinguished h₁)
    (triangleOfSES_distinguished h₂) hi hi
  exact (isIso_Q_map_iff_quasiIso _ _).1 h

end QuasiIso

section Derived

/-- A bounded below complex of towers with surjective transitions is acyclic for the limit: its
ordinary limit is its derived limit. -/
theorem towerLimitUnit_isIso_of_surjective (W : CochainComplex.Plus (ℕᵒᵖ ⥤ ModuleCat.{u+1} V))
    (hW : SurjectiveSteps W.obj) : IsIso ((towerLimitUnit (ModuleCat.{u+1} V)).app W) := by
  obtain ⟨b, hb⟩ := W.property
  obtain ⟨R, _, hR⟩ := CochainComplex.exists_injectiveResolution_isStrictlyGE b W.obj
  let W' : CochainComplex.Plus (ℕᵒᵖ ⥤ ModuleCat.{u+1} V) := ⟨R.cocomplex, b, hR⟩
  have (q : ℤ) : Injective (W'.obj.X q) := R.injective q
  let g : W ⟶ W' := ObjectProperty.homMk R.ι
  have := surjective_limit_quasiIso R.ι hW (surjectiveSteps_of_injective W'.obj)
  have h₁ : IsIso (((lim : (ℕᵒᵖ ⥤ ModuleCat.{u+1} V) ⥤ _).mapCochainComplexPlus ⋙
      Plus.Q).map g) := by
    have : IsIso (Plus.ι.map (((lim : (ℕᵒᵖ ⥤ ModuleCat.{u+1} V) ⥤ _).mapCochainComplexPlus ⋙
        Plus.Q).map g)) :=
      inferInstanceAs (IsIso (Q.map ((mc (lim : (ℕᵒᵖ ⥤ ModuleCat.{u+1} V) ⥤ _)).map R.ι)))
    exact isIso_of_reflects_iso _ Plus.ι
  have h₂ : IsIso (Plus.Q.map g) := by
    have : IsIso (Plus.ι.map (Plus.Q.map g)) := inferInstanceAs (IsIso (Q.map R.ι))
    exact isIso_of_reflects_iso _ Plus.ι
  have h₃ := towerLimitUnit_isIso W'
  have h₄ : IsIso ((Plus.Q ⋙ towerLimit (ModuleCat.{u+1} V)).map g) :=
    inferInstanceAs (IsIso ((towerLimit (ModuleCat.{u+1} V)).map (Plus.Q.map g)))
  have n := (towerLimitUnit (ModuleCat.{u+1} V)).naturality g
  have : IsIso ((towerLimitUnit (ModuleCat.{u+1} V)).app W ≫
      (Plus.Q ⋙ towerLimit (ModuleCat.{u+1} V)).map g) := by
    rw [← n]
    exact IsIso.comp_isIso' h₁ h₃
  exact IsIso.of_isIso_comp_right _ ((Plus.Q ⋙ towerLimit (ModuleCat.{u+1} V)).map g)

/-- The derived limit of a bounded below complex of towers with surjective transitions is its
ordinary limit. -/
@[expose] def surjectiveLimitIso (W : CochainComplex.Plus (ℕᵒᵖ ⥤ ModuleCat.{u+1} V))
    (hW : SurjectiveSteps W.obj) :
    Q.obj (((lim : (ℕᵒᵖ ⥤ ModuleCat.{u+1} V) ⥤ _).mapHomologicalComplex (.up ℤ)).obj W.obj) ≅
      Plus.ι.obj ((towerLimit (ModuleCat.{u+1} V)).obj (Plus.Q.obj W)) :=
  letI := towerLimitUnit_isIso_of_surjective W hW
  Plus.ι.mapIso (asIso ((towerLimitUnit (ModuleCat.{u+1} V)).app W))

/-- The computation is natural for maps of complexes of towers. -/
theorem surjectiveLimitIso_naturality {W W' : CochainComplex.Plus (ℕᵒᵖ ⥤ ModuleCat.{u+1} V)}
    (hW : SurjectiveSteps W.obj) (hW' : SurjectiveSteps W'.obj) (g : W ⟶ W') :
    Q.map (((lim : (ℕᵒᵖ ⥤ ModuleCat.{u+1} V) ⥤ _).mapHomologicalComplex (.up ℤ)).map g.hom) ≫
        (surjectiveLimitIso W' hW').hom =
      (surjectiveLimitIso W hW).hom ≫
        Plus.ι.map ((towerLimit (ModuleCat.{u+1} V)).map (Plus.Q.map g)) :=
  congrArg (fun t => Plus.ι.map t) ((towerLimitUnit (ModuleCat.{u+1} V)).naturality g)

/-- The projection of the derived limit to the level `n` is the projection of the
ordinary limit. -/
theorem surjectiveLimitIso_leg (W : CochainComplex.Plus (ℕᵒᵖ ⥤ ModuleCat.{u+1} V))
    (hW : SurjectiveSteps W.obj) (n : ℕ) :
    (surjectiveLimitIso W hW).hom ≫ towerLimitLeg (op n) (Plus.Q.obj W) ≫
        ((evaluation ℕᵒᵖ (ModuleCat.{u+1} V)).obj (op n)).mapDerivedCategoryFactors.hom.app W.obj =
      Q.map (limitLevel W.obj n) :=
  towerLimitLeg_unit (op n) W

end Derived

end Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent
