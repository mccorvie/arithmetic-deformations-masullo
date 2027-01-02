module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedFiniteRoof_Double
public import Masullo.PartII.Chapter3.Relative.EtaleMixedFiniteRoof_Exact
import Masullo.PartI.Chapter3.EtaleDescent.Affine.RowRefinement

/-!
# Quasi-isomorphism of the product resolution
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof

open CategoryTheory Limits DerivedCategory
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite

universe u

attribute [local instance 2000] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram

variable {J : Type u} [PartialOrder J] {R S : Type u} [CommRing R] [CommRing S]

open HomologicalComplex HomologicalComplex₂

local notation "upN" => ComplexShape.up ℕ
local notation "cx" => CochainComplex
local notation "st(" n ")" => stage J R n
local notation "inc" => includeAll J R
local notation "quo" => quotient J R

variable (K : CochainComplex (J ⥤ ModuleCat.{u} R) ℕ)

local notation "row(" q ")" => HomologicalComplex.X (HomologicalComplex₂.flip (double K)) q

theorem row_d (p q : ℕ) :
    (row(q)).d p (p+1) = (quo).app ((st(p)).obj (K.X q)) ≫
      (inc).app ((st(p+1)).obj (K.X q)) :=
  congrArg (fun t ↦ HomologicalComplex.Hom.f t q) (double_d K p)

/-- All the positive degrees of the augmented row are exact. -/
theorem row_exact (q p : ℕ) : (row(q)).ExactAt (p+1) := by
  rw [exactAt_iff' _ p (p+1) (p+2) (by simp) (by simp)]
  let X := (st(p)).obj (K.X q)
  let Y := (st(p+1)).obj (K.X q)
  let Z := (st(p+2)).obj (K.X q)
  have e (a : (cofree J R).obj X ⟶ (cofree J R).obj Y)
      (b : (cofree J R).obj Y ⟶ (cofree J R).obj Z)
      (w : a ≫ b = 0) (ha : a = (quo).app X ≫ (inc).app Y)
      (hb : b = (quo).app Y ≫ (inc).app Z) : (ShortComplex.mk a b w).Exact := by
    subst a b
    exact @exact_pair _ _ _ _ _ _ _ _ ((quo).app X) ((inc).app Y) ((quo).app Y) ((inc).app Z)
      (epi_quotient X) (mono_includeAll Z)
      (include_quotient Y) (step_exact Y).exact w
  exact e _ _ ((row(q)).d_comp_d _ _ _) (row_d K p q) (row_d K (p+1) q)

theorem row_quasi (q : ℕ) :
    QuasiIso (((flipFunctor _ upN upN).map (augmented K)).f q) := by
  let f := ((flipFunctor _ upN upN).map (augmented K)).f q
  have h : f.f 0 = (inc).app (K.X q) :=
    congrArg (fun t ↦ HomologicalComplex.Hom.f t q) (augmented_zero K)
  have e (a : K.X q ⟶ (cofree J R).obj (K.X q))
      (b : (cofree J R).obj (K.X q) ⟶ (cofree J R).obj ((next J R).obj (K.X q)))
      (ha : a = (inc).app (K.X q))
      (hb : b = (quo).app (K.X q) ≫ (inc).app ((next J R).obj (K.X q))) :
      ∃ w : a ≫ b = 0, (ShortComplex.mk a b w).Exact := by
    subst a b
    refine ⟨by rw [← Category.assoc, include_quotient, zero_comp], ?_⟩
    have hh := exact_pair (𝟙 (K.X q)) _ _ ((inc).app ((next J R).obj (K.X q)))
      (include_quotient (K.X q)) (step_exact (K.X q)).exact
      (by rw [Category.id_comp, ← Category.assoc, include_quotient, zero_comp])
    simpa only [Category.id_comp] using hh
  obtain ⟨w, he⟩ := e (f.f 0) ((row(q)).d 0 1) h (row_d K 0 q)
  refine resolution_quasi f ?_ w he (by rw [h]; exact mono_includeAll _) (row_exact K q)
  intro n
  apply (HomologicalComplex.eval _ upN q).map_isZero
  exact HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)

attribute [local instance] AffineCris.cochainSigns

/-- The augmentation of total complexes is a quasi-isomorphism. -/
theorem augmented_quasi : QuasiIso (total.map (augmented K) upN) :=
  Masullo.ADII.Descent.quasiIso_totalMap_of_rows _ (row_quasi K)

end Masullo.PartII.Chapter3.EtaleMixed.FiniteRoof
