module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ProperAnalyticCech_Geometry
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_ProperAnalyticCech_Sections
import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaFiniteComparison_Geometry
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalFormalOpens_Site
import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Adic

/-!
# Analytic Čech augmentation for the finite comparison
Paper: Complete I.3.5.3.2, pp. 103–104. All analytic terms use one resolution.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.ProperAnalytic
open CategoryTheory Limits Opposite HomologicalComplex AlgebraicGeometry TauCeti
open Masullo.Foundations.PrismaticSite Analytification AnalyticSite AnalyticEtale
open AOmega.InvertMu ProperBetaBMS57 ProperBeta IntegralEtale AnalyticModel
open Masullo.ADIV.Interpolation.NearbyCycles.Descent Generic
open scoped NormedField Valued TensorProduct Simplicial
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard complexProducts
local notation "Ab" => (AddCommGrpCat : Type 2)
local notation "J(" X ")" => AnalyticEtale.topology X
local notation "P(" I ")" => Support.sect (InjectiveResolution.cocomplex I)

section
variable {X Y Z : AdicSpace.{0}} {A : Ab} {V W : AnalyticEtale X}
  (I : InjectiveResolution ((constantSheaf J(X) Ab).obj A))

/-- Read sections of a complex over any presentation of an open. -/
def sectionsEquiv (hX : X.IsLocallyNoetherianAnalytic)
    (q : Y ⟶ X) [PreAdicSpace.IsOpenImmersion q.hom] (e : V ≅ obj hX q) (n : ℕ) :
    ((P(I)).obj (op V)).homology n ≃+ Sheaf.H.{2} ((constantSheaf J(Y) Ab).obj A) n :=
  (homologyMapIso ((P(I)).mapIso e.symm.op) n).addCommGroupIsoToAddEquiv.trans
    ((sliceEquiv I (obj hX q) n).trans (openEquiv hX q n A))

/-- Under the chart identifications the cochain map is analytic restriction. -/
theorem sectionsEquiv_map (hX : X.IsLocallyNoetherianAnalytic) (hY : Y.IsLocallyNoetherianAnalytic)
    (hZ : Z.IsLocallyNoetherianAnalytic) (q : Y ⟶ X) (r : Z ⟶ X)
    [PreAdicSpace.IsOpenImmersion q.hom] [PreAdicSpace.IsOpenImmersion r.hom]
    (e : V ≅ obj hX q) (b : W ≅ obj hX r) (a : W ⟶ V)
    (f : Z ⟶ Y) [PreAdicSpace.IsOpenImmersion f.hom] (hf : f ≫ q = r)
    (n : ℕ) (x : ((P(I)).obj (op V)).homology n) :
    sectionsEquiv I hX r b n (homologyMap ((P(I)).map a.op) n x) =
      (analyticRestriction hY hZ f n).app A (sectionsEquiv I hX q e n x) := by
  let l : obj hX r ⟶ obj hX q := AnalyticEtale.homMk f hf
  have h : b.inv ≫ a = l ≫ e.inv := by
    rw [← cancel_mono e.hom, Category.assoc l, e.inv_hom_id, Category.comp_id]
    exact AOmega.PrincipalOpens.immersionUnique (W := obj hX q) (by exact inferInstanceAs
      (PreAdicSpace.IsOpenImmersion q.hom)) _ _
  have w := congrArg (fun k => homologyMap ((P(I)).map k.op) n) h
  simp only [op_comp, Functor.map_comp, homologyMap_comp] at w
  let y := homologyMap ((P(I)).map e.inv.op) n x
  refine Eq.trans ?_ (openEquiv_map hX hY hZ q r f hf n A
    (sliceEquiv I (obj hX q) n y))
  refine congrArg (openEquiv hX r n A) (Eq.trans ?_ (sliceEquiv_map I _ l n y))
  exact congrArg (sliceEquiv I (obj hX r) n) (ConcreteCategory.congr_hom w x)

end


/-- A finite analytic cover equipped with open presentations of all ordered
intersections. The presentations need not be the chosen categorical products. -/
structure Cover (X : AdicSpace.{0}) where
  analytic : X.IsLocallyNoetherianAnalytic
  E : PreZeroHypercover.{0} (AnalyticEtale.base analytic)
  finite : Finite E.I₀
  covers : E.sieve₀ ∈ J(X) (AnalyticEtale.base analytic)
  space : ∀ {n : ℕ}, (Fin (n+1) → E.I₀) → AdicSpace.{0}
  incl : ∀ {n : ℕ} (x : Fin (n+1) → E.I₀), space x ⟶ X
  opened : ∀ {n : ℕ} (x : Fin (n+1) → E.I₀), PreAdicSpace.IsOpenImmersion (incl x).hom
  iso : ∀ {n : ℕ} (x : Fin (n+1) → E.I₀),
    (@overlap _ _ (finiteLimits analytic) _ E n x).left ≅ @obj _ _ analytic (incl x) (opened x)

namespace Atlas
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic chart_open
local notation "Base(" N ")" => Spec (CommRingCat.of (Localization.Away ((N : ℕ+) : ℤ)))
variable {N : ℕ+} {Z : Scheme.{0}} {g : Z ⟶ Base(N)} [IsProper g]
  {p : Nat.Primes} [Fact p.val.Prime] {d : PeriodData N p} (M : Atlas g d)
local notation "D" => ModelCover.genericCover (model d g M.smooth)

/-- Paper: Complete I.3.5.3.2, p. 103. Specialize the Čech calculation to the
actual bounded charts of the proper model. -/
@[expose] def completed : Cover (SchemeCover.space D) where
  analytic := locallyNoetherian D
  E := M.cover
  finite := M.W.finite
  covers := M.covering
  space x := affineGeneric (cyclo d) (integralRing g M.smooth (M.W.affine_meet (M.labels x)))
  incl x := M.chart (M.W.affine_meet (M.labels x))
  opened x := M.chart_open (M.W.affine_meet (M.labels x))
  iso x := M.orderedIso x
end Atlas

namespace Cover
variable {X : AdicSpace.{0}} (D : Cover X)
local notation "B" => AnalyticEtale.base D.analytic
local notation "T(" x ")" => (fun t : Over B => t.left)
  (@overlap _ _ (finiteLimits D.analytic) B D.E _ x)
variable {A : Ab} (I : InjectiveResolution ((constantSheaf J(X) Ab).obj A))
local notation "G" => Functor.obj P(I) (op B)
attribute [local instance] opened

/-- Choose the resolution just once, before evaluating at any tuple. -/
def resolution (X : AdicSpace.{0}) (A : Ab) :
    InjectiveResolution ((constantSheaf J(X) Ab).obj A) :=
  have := KummerCircle.sheaves_enoughInjectives J(X)
  InjectiveResolution.of _

/-- Finite-coefficient cochains over the ordered intersections. -/
@[expose] def nerve : CosimplicialObject (CochainComplex Ab ℕ) :=
  @diagram _ _ (finiteLimits D.analytic) B D.E _ _ complexProducts P(I)

/-- The coaugmentation from the proper target. -/
@[expose] def restrict : (Functor.const SimplexCategory).obj G ⟶ D.nerve I :=
  @augmentation _ _ (finiteLimits D.analytic) B D.E _ _ complexProducts P(I)

/-- Paper: Complete I.3.5.3.2, p. 103. Analytic étale cochains are computed by
the alternating total on this finite cover. -/
theorem quasi : QuasiIso (totalAugmentation (D.restrict I)) :=
  @augmentation_quasi _ _ (finiteLimits D.analytic) B D.E J(X) _ D.covers I.cocomplex I.injective

/-- Analytic cohomology of the proper target, without a shift. -/
def globalEquiv (n : ℕ) :
    (G).homology n ≃+ Sheaf.H.{2} ((constantSheaf J(X) Ab).obj A) n :=
  sectionsEquiv I D.analytic (𝟙 X) (V := B) (Iso.refl _) n

/-- A single ordered tuple computes the cohomology of its completed open. -/
def termEquiv {m : ℕ} (x : Fin (m+1) → D.E.I₀) (n : ℕ) :
    ((P(I)).obj (op T(x))).homology n ≃+
      Sheaf.H.{2} ((constantSheaf J(D.space x) Ab).obj A) n :=
  sectionsEquiv I D.analytic (D.incl x) (D.iso x) n

/-- The projection in Čech degree m. -/
@[expose] def project (m : SimplexCategory) (x : Fin (m.len+1) → D.E.I₀) :
    (D.nerve I).obj m ⟶ (P(I)).obj (op T(x)) :=
  @component _ _ (finiteLimits D.analytic) B D.E _ _ complexProducts P(I) m x

theorem project_restrict (m : SimplexCategory) (x : Fin (m.len+1) → D.E.I₀) (n : ℕ)
    (z : (G).homology n) :
    D.termEquiv I x n (homologyMap ((D.restrict I).app m ≫ D.project I m x) n z) =
      (analyticRestriction D.analytic (D.analytic.of_isOpenImmersion (D.incl x))
        (D.incl x) n).app A (D.globalEquiv I n z) := by
  have a := @augmentation_component _ _ (finiteLimits D.analytic) B D.E _ _ complexProducts P(I) m x
  refine Eq.trans (congrArg (fun f : G ⟶ (P(I)).obj (op T(x)) => D.termEquiv I x n (homologyMap f n z)) a) ?_
  exact sectionsEquiv_map I D.analytic D.analytic (D.analytic.of_isOpenImmersion (D.incl x))
    (𝟙 X) (D.incl x) (Iso.refl B) (D.iso x) _ (D.incl x) (Category.comp_id _) n z


theorem globalEquiv_eq (n : ℕ) (x : (G).homology n) :
    D.globalEquiv I n x = terminalEquiv I (baseIsTerminal D.analytic) n x := by
  let t := baseIsTerminal D.analytic
  let c : FiniteStage.Chart X := ⟨D.analytic,J(X),rfl,B,t⟩
  have h : analyticRestriction D.analytic D.analytic (𝟙 X) n = 𝟙 _ := by
    rw [analyticRestriction_def]
    exact c.identity n
  have e := openEquiv_restrict D.analytic D.analytic (𝟙 X) n A (terminalEquiv I t n x)
  rw [h] at e
  have u := terminalEquiv_restrict I t n x
  change openEquiv D.analytic (𝟙 X) n A
    (restrictH.{2} ((J(X)).over B) J(X) (Over.forget B) n A (terminalEquiv I t n x)) = _ at e
  rw [u] at e
  change openEquiv D.analytic (𝟙 X) n A
    (sliceEquiv I B n (homologyMap ((P(I)).map (𝟙 (op B))) n x)) = _
  rw [CategoryTheory.Functor.map_id, homologyMap_id]
  exact e

/-- The arrow between intersections from any simplicial operator. -/
@[expose] def arrow {l m : SimplexCategory} (a : l ⟶ m) (x : Fin (m.len+1) → D.E.I₀) :
    T(x) ⟶ T(x ∘ a.toOrderHom) :=
  (@face _ _ (finiteLimits D.analytic) B D.E l m a x).left

theorem project_map {l m : SimplexCategory} (a : l ⟶ m) (x : Fin (m.len+1) → D.E.I₀) :
    (D.nerve I).map a ≫ D.project I m x =
      D.project I l (x ∘ a.toOrderHom) ≫ (P(I)).map (D.arrow a x).op :=
  @map_component _ _ (finiteLimits D.analytic) B D.E _ _ complexProducts P(I) l m a x

/-- Inclusion of the corresponding opens, obtained from the actual product map. -/
@[expose] def inclusion {l m : SimplexCategory} (a : l ⟶ m) (x : Fin (m.len+1) → D.E.I₀) :
    D.space x ⟶ D.space (x ∘ a.toOrderHom) :=
  (toAdic X).map ((D.iso x).inv ≫ D.arrow a x ≫ (D.iso (x ∘ a.toOrderHom)).hom)

theorem inclusion_fac {l m : SimplexCategory} (a : l ⟶ m) (x : Fin (m.len+1) → D.E.I₀) :
    D.inclusion a x ≫ D.incl (x ∘ a.toOrderHom) = D.incl x :=
  AnalyticEtale.w ((D.iso x).inv ≫ D.arrow a x ≫ (D.iso (x ∘ a.toOrderHom)).hom)

private theorem open_factor {Y Z : AdicSpace.{0}} (q : Y ⟶ X) (r : Z ⟶ X)
    [PreAdicSpace.IsOpenImmersion q.hom] [PreAdicSpace.IsOpenImmersion r.hom]
    (f : Z ⟶ Y) (h : f ≫ q = r) : PreAdicSpace.IsOpenImmersion f.hom := by
  have u := (AdicSpace.exists_comp_eq_iff_of_isOpenImmersion q r).mp ⟨f,h⟩
  have e : f = AdicSpace.liftOfIsOpenImmersion q r u :=
    (cancel_mono q).mp (h.trans (AdicSpace.liftOfIsOpenImmersion_fac _ _ _).symm)
  rw [e, AdicSpace.liftOfIsOpenImmersion_hom]
  infer_instance

/-- Every simplicial operator, including repetitions, induces analytic pullback. -/
theorem termEquiv_map {l m : SimplexCategory} (a : l ⟶ m) (x : Fin (m.len+1) → D.E.I₀)
    (n : ℕ) (z : ((P(I)).obj (op T(x ∘ a.toOrderHom))).homology n) :
    D.termEquiv I x n (homologyMap ((P(I)).map (D.arrow a x).op) n z) =
      (analyticRestriction (D.analytic.of_isOpenImmersion (D.incl (x ∘ a.toOrderHom)))
        (D.analytic.of_isOpenImmersion (D.incl x)) (D.inclusion a x) n).app A
          (D.termEquiv I (x ∘ a.toOrderHom) n z) := by
  have := open_factor _ _ _ (D.inclusion_fac a x)
  exact sectionsEquiv_map I D.analytic _ _ _ _ _ _ _ _ (D.inclusion_fac a x) n z

end Cover
end Masullo.Complete.BettiLattices.FormalGluing.ProperAnalytic
