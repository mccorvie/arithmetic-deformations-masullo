module

public import Masullo.PartI.Chapter3.Periods.PeriodRing.ToricNerve.ComparisonDerived
public import Masullo.PartI.Chapter3.Periods.PeriodRing.ToricNerve.PadicBridge
public import Masullo.PartI.Chapter3.Periods.PeriodRing.ToricNerve.Adjunction
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.SiteComparison.Lifts
import StacksFrontier.Homology.Tor.DerivedExtensionScalarsAdjunctionComp

/-! Complete I.3.5.3.1, p. 102. Derived completed extension from the
common Taylor complex over Ŝ to the finite period q-PD nerve. -/

public section
noncomputable section
namespace Masullo.ADII.Scholze.ToricNerve
open _root_.Masullo.ADII.Affine Hab Hab.TaylorNatural
open CategoryTheory Limits ModuleCat Hab.PeriodNormalization Hab.TaylorBaseChange
open CochainComplex.DerivedExtensionScalars DerivedCompletion
attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}
local notation "Q(" A ")" => Functor.comp
  (ComplexShape.Embedding.extendFunctor ComplexShape.embeddingUpNat (ModuleCat A)) DerivedCategory.Q

variable (p : Nat.Primes)
local instance factCommon : Fact p.val.Prime := ⟨p.property⟩
local notation "Dp" => PowerSeries ℤ_[p.val]
variable (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C]
  [CompleteSpace C] [IsAlgClosed C] [NormedAlgebra ℚ_[p.val] C]
  [Fact ¬IsUnit (p.val : valuationRing C)]
  [IsAdicComplete (Ideal.span {(p.val : valuationRing C)}) (valuationRing C)]
  (ε : PreTilt (valuationRing C) p.val)
local notation "Ainf" => WittVector p.val (PreTilt (valuationRing C) p.val)
local notation "ξ(" e ")" => xi p.val C ε e
local notation "β(" e ")" => periodPadicBase p.val C ε e
local notation "I(" e ")" => Ideal.span {(p.val : Ainf), ξ(e)}
local notation "J(" e ")" => ![(p.val : Ainf), ξ(e)]
local notation "b" => toPadicTaylor p.val
local notation "B(" e ")" => periodBase p.val C ε e

variable {R : Type} [CommRing R] [Algebra S R] {l : ℕ}
  {V : ToricPresentation l R} (q : Equations V)

/-- This particular scalar extension sends the joint completion map
of the Taylor complex to an isomorphism after derived completion. -/
theorem toPrime_isIso (hε : IsRootSystem p.val C ε) :
    IsIso ((derivedCompletionFunctor Ainf J(hε)).map
      ((totalDerivedExtensionScalars.{0,0,0} β(hε)).functor.map ((Q(Dp)).map (toPrime p q)))) := by
  refine isIso_extended_pair β(hε) PowerSeries.X (p.val : Dp) J(hε) ?_ _ (toPrime_pair p q)
  rw [Ideal.map_span, Set.image_pair, map_natCast, periodPadicBase_X, Ideal.span_le, Set.pair_subset_iff]
  have hx : ξ(hε) ∈ Ideal.span (Set.range J(hε)) := Ideal.subset_span ⟨1, rfl⟩
  exact ⟨(xi_spec p.val C ε hε) ▸ Ideal.mul_mem_right _ _ hx, Ideal.subset_span ⟨0, rfl⟩⟩

private def iterated (hε : IsRootSystem p.val C ε) :
    (totalDerivedExtensionScalars.{0,0,0} B(hε)).functor ≅
      (totalDerivedExtensionScalars.{0,0,0} b).functor ⋙
        (totalDerivedExtensionScalars.{0,0,0} β(hε)).functor := by
  rw [← periodPadicBase_comp_toPadicTaylor]
  exact (totalDerivedExtensionScalarsComp.{0,0} b β(hε)).symm

/-- Paper: Complete I.3.5.3.1, p. 102, lines 7921–7950. Derived completed
extension along the actual Taylor period map identifies the finite
Taylor complex with the normalized q-PD envelopes on the same blocks. -/
def finitePeriodComparison (hε : IsRootSystem p.val C ε) :
    (((Q(Sh)) ⋙ (totalDerivedExtensionScalars.{0,0,0} B(hε)).functor) ⋙
      derivedCompletionFunctor Ainf J(hε)).obj (Affine.normalize (Affine.finiteCech V)) ≅
      (periodCochains p C ε hε ⋙ Q(Ainf)).obj (cech q) := by
  let X := Affine.normalize (Affine.finiteCech V)
  let G := (totalDerivedExtensionScalars.{0,0,0} β(hε)).functor
  let H := derivedCompletionFunctor Ainf J(hε)
  have := toPrime_isIso p C ε q hε
  exact H.mapIso ((iterated p C ε hε).app ((Q(Sh)).obj X)) ≪≫
    H.mapIso (G.mapIso ((nonnegativeExtensionIso b (padic_flat p)).app X)) ≪≫
    asIso (H.map (G.map ((Q(Dp)).map (toPrime p q)))) ≪≫
    (derivedComparison p C ε hε).app (cech q)

/-- Paper: Complete I.3.5.3.1, p. 102. A regular presentation of a
smooth lift computes the derived (p,ξ)-completed extension of the
common Taylor complex qΩ by the period q-PD Čech–Alexander nerve.
This is the comparison before invoking the BMS identification. -/
def commonPeriodComparison (hε : IsRootSystem p.val C ε)
    (A : smoothRings.FullSubcategory) (φ : red(R) ≃+* A.obj) :
    ((taylorCochains ⋙ (totalDerivedExtensionScalars.{0,0,0} B(hε)).functor) ⋙
      derivedCompletionFunctor Ainf J(hε)).obj A ≅
      (periodCochains p C ε hε ⋙ Q(Ainf)).obj (cech q) :=
  ((totalDerivedExtensionScalars.{0,0,0} B(hε)).functor ⋙ derivedCompletionFunctor Ainf J(hε)).mapIso
      (liftIso V A φ).symm ≪≫
    finitePeriodComparison p C ε q hε

variable {T : Type} [CommRing T] [Algebra S T] {k : ℕ}
  {W : ToricPresentation k T} (s : Equations W)

/-- The finite comparison respects the maps on the actual Taylor
cochains induced by compatible substitutions. -/
theorem finitePeriodComparison_natural (hε : IsRootSystem p.val C ε)
    (f : red(R) →+* red(T)) (v : Fin l → Fin k)
    (hv : ∀ i, f (Ideal.Quotient.mk _ (V.ε (MvPolynomial.X i))) =
      Ideal.Quotient.mk _ (W.ε (MvPolynomial.X (v i)))) :
    (((Q(Sh)) ⋙ (totalDerivedExtensionScalars.{0,0,0} B(hε)).functor) ⋙
      derivedCompletionFunctor Ainf J(hε)).map
        (normalizeMap (Affine.substitution V W f v hv)) ≫
          (finitePeriodComparison p C ε s hε).hom =
      (finitePeriodComparison p C ε q hε).hom ≫
        (periodCochains p C ε hε ⋙ Q(Ainf)).map (substitution q s f v hv) := by
  let u := normalizeMap (Affine.substitution V W f v hv)
  let G := (totalDerivedExtensionScalars.{0,0,0} β(hε)).functor
  let H := derivedCompletionFunctor Ainf J(hε)
  have h₁ := H.map_commSq (CommSq.mk ((iterated p C ε hε).hom.naturality ((Q(Sh)).map u)))
  have h₂ := (G ⋙ H).map_commSq
    (CommSq.mk ((nonnegativeExtensionIso b (padic_flat p)).hom.naturality u))
  have h₃ := ((Q(Dp)) ⋙ G ⋙ H).map_commSq (CommSq.mk (toPrime_natural p q s f v hv))
  have h₄ := CommSq.mk ((derivedComparison p C ε hε).hom.naturality (substitution q s f v hv))
  exact (h₁.vert_comp (h₂.vert_comp (h₃.vert_comp h₄))).w

variable {A A' : smoothRings.FullSubcategory} (g : A ⟶ A')
    (φ : red(R) ≃+* A.obj) (ψ : red(T) ≃+* A'.obj) (v : Fin l → Fin k)

/-- The common Taylor comparison is natural in the smooth algebra.
Only compatibility of the labels on special fibres is needed. -/
theorem commonPeriodComparison_natural (hε : IsRootSystem p.val C ε)
    (hv : ∀ i, (ψ.symm.toRingHom.comp (g.hom.hom.comp φ.toRingHom))
      (Ideal.Quotient.mk _ (V.ε (MvPolynomial.X i))) =
        Ideal.Quotient.mk _ (W.ε (MvPolynomial.X (v i)))) :
    ((taylorCochains ⋙ (totalDerivedExtensionScalars.{0,0,0} B(hε)).functor) ⋙
      derivedCompletionFunctor Ainf J(hε)).map g ≫ (commonPeriodComparison p C ε s hε A' ψ).hom =
      (commonPeriodComparison p C ε q hε A φ).hom ≫
        (periodCochains p C ε hε ⋙ Q(Ainf)).map (substitution q s _ v hv) := by
  let F := (totalDerivedExtensionScalars.{0,0,0} B(hε)).functor ⋙ derivedCompletionFunctor Ainf J(hε)
  have h₁ := F.map_commSq (CommSq.mk (liftIso_inv_naturality g V W φ ψ v hv))
  exact (h₁.vert_comp (CommSq.mk (finitePeriodComparison_natural p C ε q s hε _ v hv))).w

/-- Paper: Complete I.3.5.3.1, p. 102, (I.3.5.3.2). Composing the
first arrow with the Taylor comparison gives the derived completed
extension of Habiro cohomology in the period q-PD model. -/
def habiroPeriodComparison (hε : IsRootSystem p.val C ε)
    (A : smoothRings.FullSubcategory) (φ : red(R) ≃+* A.obj) :
    ((habiroCohomology ⋙ (totalDerivedExtensionScalars.{0,0,0}
      ((B(hε)).comp taylor)).functor) ⋙ derivedCompletionFunctor Ainf J(hε)).obj A ≅ (periodCochains p C ε hε ⋙ Q(Ainf)).obj (cech q) :=
  (periodComparison p.val C ε hε).app A ≪≫ commonPeriodComparison p C ε q hε A φ

section Exposed

/-- Transport of an isomorphism of functors along an equality of its source. -/
private theorem cast_iso_hom_app {D E : Type*} [Category* D] [Category* E] {F F' G : D ⥤ E}
    (h : F = F') (e : F' ≅ G) (hT : (F' ≅ G) = (F ≅ G)) (Y : D) :
    (cast hT e).hom.app Y = eqToHom (by rw [h]) ≫ e.hom.app Y := by
  subst h
  rw [cast_eq, eqToHom_refl, Category.id_comp]

private theorem iterated_hom_app (hε : IsRootSystem p.val C ε)
    (Y : DerivedCategory (ModuleCat.{0} Sh)) :
    (iterated p C ε hε).hom.app Y =
      eqToHom (congrArg (fun g => (totalDerivedExtensionScalars.{0,0,0} g).functor.obj Y)
        (periodPadicBase_comp_toPadicTaylor p.val C ε hε).symm) ≫
        (totalDerivedExtensionScalarsComp.{0,0} b β(hε)).inv.app Y := by
  unfold iterated
  rw [eq_mpr_eq_cast]
  exact cast_iso_hom_app (congrArg (fun g => (totalDerivedExtensionScalars.{0,0,0} g).functor)
    (periodPadicBase_comp_toPadicTaylor p.val C ε hε).symm) _ _ Y

/-- Defining formula of `finitePeriodComparison` (additive, task 2486). -/
theorem finitePeriodComparison_hom (hε : IsRootSystem p.val C ε) :
    (finitePeriodComparison p C ε q hε).hom =
      (derivedCompletionFunctor Ainf J(hε)).map
          (eqToHom (congrArg (fun g => (totalDerivedExtensionScalars.{0,0,0} g).functor.obj
              ((Q(Sh)).obj (Affine.normalize (Affine.finiteCech V))))
            (periodPadicBase_comp_toPadicTaylor p.val C ε hε).symm) ≫
            (totalDerivedExtensionScalarsComp.{0,0} b β(hε)).inv.app
              ((Q(Sh)).obj (Affine.normalize (Affine.finiteCech V)))) ≫
        (derivedCompletionFunctor Ainf J(hε)).map
          ((totalDerivedExtensionScalars.{0,0,0} β(hε)).functor.map
            ((nonnegativeExtensionIso b (padic_flat p)).hom.app
              (Affine.normalize (Affine.finiteCech V)))) ≫
        (derivedCompletionFunctor Ainf J(hε)).map
          ((totalDerivedExtensionScalars.{0,0,0} β(hε)).functor.map ((Q(Dp)).map (toPrime p q))) ≫
        (derivedComparison p C ε hε).hom.app (cech q) := by
  rw [← iterated_hom_app]
  rfl

/-- Defining formula of `commonPeriodComparison` (additive, task 2486). -/
theorem commonPeriodComparison_hom (hε : IsRootSystem p.val C ε)
    (A : smoothRings.FullSubcategory) (φ : red(R) ≃+* A.obj) :
    (commonPeriodComparison p C ε q hε A φ).hom =
      ((totalDerivedExtensionScalars.{0,0,0} B(hε)).functor ⋙
          derivedCompletionFunctor Ainf J(hε)).map (liftIso V A φ).inv ≫
        (finitePeriodComparison p C ε q hε).hom := by
  rfl

end Exposed

/-- The Habiro comparison is compatible with labelled substitutions. -/
theorem habiroPeriodComparison_natural (hε : IsRootSystem p.val C ε)
    (hv : ∀ i, (ψ.symm.toRingHom.comp (g.hom.hom.comp φ.toRingHom))
      (Ideal.Quotient.mk _ (V.ε (MvPolynomial.X i))) =
        Ideal.Quotient.mk _ (W.ε (MvPolynomial.X (v i)))) :
    ((habiroCohomology ⋙ (totalDerivedExtensionScalars.{0,0,0}
      ((B(hε)).comp taylor)).functor) ⋙ derivedCompletionFunctor Ainf J(hε)).map g ≫ (habiroPeriodComparison p C ε s hε A' ψ).hom =
      (habiroPeriodComparison p C ε q hε A φ).hom ≫
        (periodCochains p C ε hε ⋙ Q(Ainf)).map (substitution q s _ v hv) := by
  have h₁ := CommSq.mk ((periodComparison p.val C ε hε).hom.naturality g)
  exact (h₁.vert_comp (CommSq.mk (commonPeriodComparison_natural p C ε q s g φ ψ v hε hv))).w

end Masullo.ADII.Scholze.ToricNerve
