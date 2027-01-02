module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateBockstein_Cochains
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateBockstein_Prism
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartClasses

/-!
# The first-order thickening on induced charts

Complete, Theorem II.3.8.3.1, pp. 209–210. The generator `d_p²` of `J²` is a nonzerodivisor and is
injective on the terms of the Adams diagonal. So the derived sections of `thickenedSheaf X 2` over
an induced chart are the cochains of the quotients modulo `J²` of the Adams diagonal, and the
transition to the Hodge–Tate complex is the quotient map of cochains.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateBockstein

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti Opposite Simplicial
open Masullo.Foundations.PrismaticSite Prismatic HodgeTateCup
open Masullo.Foundations.PrismaticSite.HodgeTate Masullo.Foundations.PrismaticSite.ContinuousForms
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.HodgeTateChart
open SiteSquare CechCochains ProjectionBC DerivedCriterion
open Masullo.Foundations.PrismaticSite.SectionModels
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

universe u
attribute [local instance] HasDerivedCategory.standard

section Powers

variable {B : Type u} [CommRing B] (I : Ideal B) (D : CosimplicialObject (CommAlgCat.{u} B))

/-- Powers of a regular generator give termwise derived reductions modulo powers of the ideal. -/
theorem reduceTranspose_pow_isIso (d : B) (hI : I = Ideal.span {d}) (hd : d ∈ nonZeroDivisors B)
    (hD : ∀ a, IsSMulRegular (D.obj a) d) (n : ℕ) : IsIso (reduceTranspose (I ^ n) D) :=
  reduceTranspose_isIso (I ^ n) D (d ^ n) (by rw [hI, Ideal.span_singleton_pow])
    (isRegular_iff_mem_nonZeroDivisors.mpr (pow_mem hd n)) fun a => (hD a).pow n

/-- The quotient map from the cochains modulo `I²` to the cochains modulo `I`. -/
@[expose] def quotientCochains : cech (D ⋙ cartierFibre (I ^ 2)) ⟶
    ((CechCochains.res (Ideal.Quotient.factor (Ideal.pow_le_self (I := I)
      two_ne_zero))).mapHomologicalComplex (.up ℕ)).obj (cech (D ⋙ cartierFibre I)) :=
  cechMap (L := D ⋙ cartierFibre (I ^ 2)) (M := D ⋙ cartierFibre I)
    (Ideal.Quotient.factor (Ideal.pow_le_self (I := I) two_ne_zero))
    (fun a => Ideal.Quotient.factor (Ideal.map_mono (Ideal.pow_le_self (I := I) two_ne_zero)))
    (fun a t => by obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t; rfl)
    (fun θ x => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl)

theorem quotientCochains_f (n : ℕ) (x : D.obj ⦋n⦌) :
    ((quotientCochains I D).f n).hom (ULift.up (Ideal.Quotient.mk ((I ^ 2).map
      (algebraMap B (D.obj ⦋n⦌))) x)) =
        ULift.up (Ideal.Quotient.mk (I.map (algebraMap B (D.obj ⦋n⦌))) x) := by rfl

/-- The transition `B/I² ⊗ᴸ − ⟶ B/I ⊗ᴸ −` on cochains is the quotient map. -/
theorem reduceTranspose_transition :
    moduleTransition (Ideal.Quotient.mk (I ^ 2)) (Ideal.Quotient.factor (Ideal.pow_le_self (I := I)
        two_ne_zero)) (Ideal.Quotient.mk I) (Ideal.Quotient.factor_comp_mk _).symm (real (cech D)) ≫
        (ModuleCat.restrictScalars.{u + 1} (Ideal.Quotient.factor (Ideal.pow_le_self (I := I)
          two_ne_zero))).mapDerivedCategory.map (reduceTranspose I D) =
      reduceTranspose (I ^ 2) D ≫ act (CechCochains.res (Ideal.Quotient.factor (Ideal.pow_le_self
        (I := I) two_ne_zero))) (quotientCochains I D) := by
  let τ := Ideal.Quotient.factor (Ideal.pow_le_self (I := I) two_ne_zero)
  have hτ : Ideal.Quotient.mk I = τ.comp (Ideal.Quotient.mk (I ^ 2)) :=
    (Ideal.Quotient.factor_comp_mk _).symm
  let F := ModuleCat.restrictScalars.{u + 1} τ
  let φ₁ := extendAfter (CechCochains.res (Ideal.Quotient.mk I)) (reduceMap I D)
  let φ₂ := extendAfter (CechCochains.res (Ideal.Quotient.mk (I ^ 2))) (reduceMap (I ^ 2) D)
  have h := formalTransition_model (ModuleCat.restrictScalarsComp' (Ideal.Quotient.mk (I ^ 2)) τ
      (Ideal.Quotient.mk I) hτ).symm
    (totalDerivedExtensionScalars.{u,u,u+1} (Ideal.Quotient.mk (I ^ 2))).adjunction
    (totalDerivedExtensionScalars.{u,u,u+1} (Ideal.Quotient.mk I)).adjunction φ₂ φ₁
    (reduceTranspose (I ^ 2) D) (reduceTranspose I D) (Equiv.apply_symm_apply _ _)
    (Equiv.apply_symm_apply _ _) (extendAfter F (quotientCochains I D)) ?_
  · rw [← cancel_mono (F.mapDerivedCategoryFactors.hom.app _)]
    refine (Category.assoc _ _ _).trans (h.trans ?_)
    refine (congrArg (reduceTranspose (I ^ 2) D ≫ ·) ?_).trans (Category.assoc _ _ _).symm
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (F.mapDerivedCategoryFactors.inv_hom_id_app _)).trans (Category.comp_id _))).symm
  · refine ext_nat fun n => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    let e := ((cech (D ⋙ cartierFibre I)).extendXIso ComplexShape.embeddingUpNat (i := n) rfl)
    refine (ModuleCat.mono_iff_injective e.hom).mp inferInstance ?_
    have h₁ := ConcreteCategory.congr_hom
      (extendAfter_f (CechCochains.res (Ideal.Quotient.mk I)) (reduceMap I D) n) x
    have h₂ := ConcreteCategory.congr_hom
      (extendAfter_f (CechCochains.res (Ideal.Quotient.mk (I ^ 2))) (reduceMap (I ^ 2) D) n) x
    have h₃ := ConcreteCategory.congr_hom (extendAfter_f F (quotientCochains I D) n)
      (φ₂.f (n : ℤ) x)
    refine h₃.trans (Eq.trans ?_ h₁.symm)
    exact (congrArg ((quotientCochains I D).f n) h₂).trans (quotientCochains_f I D n _)

end Powers

section Charts

variable {A : Type u} [CommRing A] {G : GlobalPrism A} (p : Nat.Primes) [Fact p.val.Prime]
  (N : Normalization G) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

local notation "J" => Ideal.map (algebraMap A (CompletedBase G p)) (G.J p)

variable {U : X.AffineEtale} (M : Presentation N p (chartRing f U))

/-- The derived reduction modulo `Jⁿ` of the Adams diagonal is the termwise quotient. -/
theorem diagonal_reduce_pow_isIso (n : ℕ) : IsIso (reduceTranspose (J ^ n) M.D.algebras) :=
  reduceTranspose_pow_isIso J M.D.algebras (toCompletedBase G p (N.d p)) (completedBP_ideal p N)
    (completedBP_regular p N) (markedGenerator_regular M.D) n

/-- Paper: Theorem II.3.8.3.1, pp. 209–210. The derived sections over the induced chart `U_p^(1)` of
the reduction modulo `Jⁿ`, computed by the quotient cochains of the Adams diagonal. For `n = 2` this
is the thickening in the conormal triangle. -/
@[expose] def thickenedChartComplex [Smooth f] (n : ℕ) :
    (chartSections (adamsOver p N f) _ ((adamsCharts p N f).obj U)).obj
      (thickenedSheaf (adamsOver p N f) n) ≅
        real (cech (M.D.algebras ⋙ cartierFibre (J ^ n))) :=
  (adamsThickenedEval p N f n ((adamsCharts p N f).obj U)).symm ≪≫
    (totalDerivedExtensionScalars.{u, u, u + 1} (Ideal.Quotient.mk (J ^ n))).functor.mapIso
      (diagonalSections M (chartRing_spec f U)) ≪≫
    @asIso _ _ _ _ (reduceTranspose (J ^ n) M.D.algebras) (diagonal_reduce_pow_isIso p N f M n)

theorem thickenedChartComplex_comparison [Smooth f] (n : ℕ) :
    reducedComparison (adamsOver p N f)
        (Ideal.Quotient.mk ((completedBP p N).obj.prism.ideal ^ n)) ((adamsCharts p N f).obj U) ≫
          (thickenedChartComplex p N f M n).hom =
      (totalDerivedExtensionScalars.{u, u, u + 1} (Ideal.Quotient.mk (J ^ n))).functor.map
        (diagonalSections M (chartRing_spec f U)).hom ≫ reduceTranspose (J ^ n) M.D.algebras :=
  (adamsThickenedEval p N f n ((adamsCharts p N f).obj U)).hom_inv_id_assoc _

private theorem paste_transition {E E' : Type*} [Category* E] [Category* E'] (F : E' ⥤ E)
    {a b d k m : E} {x y z w : E'} {c₂ : a ⟶ b} {t : b ⟶ m} {T : b ⟶ k} {n : a ⟶ F.obj x}
    {c₁ : x ⟶ y} {s : F.obj y ⟶ m} {δ : a ⟶ d} {r₂ : d ⟶ k} {n' : d ⟶ F.obj w} {δ' : x ⟶ w}
    {r₁ : w ⟶ z} {q : k ⟶ F.obj z} (i : y ≅ z) (hc : IsIso c₂)
    (h₁ : c₂ ≫ t = n ≫ F.map c₁ ≫ s) (h₂ : c₂ ≫ T = δ ≫ r₂) (h₃ : n' ≫ F.map r₁ = r₂ ≫ q)
    (h₄ : δ ≫ n' = n ≫ F.map δ') (h₅ : c₁ ≫ i.hom = δ' ≫ r₁) :
    t = T ≫ q ≫ F.map i.inv ≫ s := by
  rw [← cancel_epi c₂, h₁, reassoc_of% h₂, ← reassoc_of% h₃, reassoc_of% h₄, ← F.map_comp_assoc,
    ← F.map_comp_assoc, ← h₅, Category.assoc, i.hom_inv_id, Category.comp_id]

/-- Paper: Theorem II.3.8.3.1, pp. 209–210. On the induced chart `U_p^(1)`, the transition from the
thickening to the Hodge–Tate complex is the quotient map from the cochains modulo `J²` to the
cochains modulo `J` of the Adams diagonal. -/
theorem thickenedChartComplex_transition [Smooth f] :
    (chartSections (adamsOver p N f) _ ((adamsCharts p N f).obj U)).map
          (thickenedSheafToHodgeTate (adamsOver p N f) two_ne_zero) =
      (thickenedChartComplex p N f M 2).hom ≫
        act (CechCochains.res (Ideal.Quotient.factor (Ideal.pow_le_self (I := J) two_ne_zero)))
          (quotientCochains J M.D.algebras) ≫
        (ModuleCat.restrictScalars.{u + 1} (Ideal.Quotient.factor (Ideal.pow_le_self (I := J)
          two_ne_zero))).mapDerivedCategory.map (chartComplex p N f M).inv ≫
        (chartScalars (adamsOver p N f) (Ideal.Quotient.factor (Ideal.pow_le_self
          (I := (completedBP p N).obj.prism.ideal) two_ne_zero)) ((adamsCharts p N f).obj U)).app
            (hodgeTateSheaf (adamsOver p N f)) := by
  let V := (adamsCharts p N f).obj U
  let τ := Ideal.Quotient.factor (Ideal.pow_le_self (I := J) two_ne_zero)
  exact paste_transition (ModuleCat.restrictScalars.{u + 1} τ).mapDerivedCategory
    (chartComplex p N f M) (adamsThickenedEval p N f 2 V).isIso_hom
    (thickenedSheafToHodgeTate_at (adamsOver p N f) two_ne_zero V)
    (thickenedChartComplex_comparison p N f M 2)
    (reduceTranspose_transition J M.D.algebras)
    (formalTransition_natural _ _ _ (diagonalSections M (chartRing_spec f U)).hom)
    (chartComplex_comparison p N f M)

end Charts

end Masullo.ADIV.PrimeComparison.HodgeTateBockstein
