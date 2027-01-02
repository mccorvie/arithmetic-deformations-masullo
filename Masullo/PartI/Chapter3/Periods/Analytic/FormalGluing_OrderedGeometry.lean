module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OrderedGeometry_Cover
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OrderedGeometry_Pull

/-!
# Simplicial compatibility in tensor coordinates

Paper: Complete I.3.5.3.2–3, pp. 103–104. The augmentation identifies
the restriction between any two ordered intersections as a map over
the integral model. Punctured completion therefore gives the analytic
inclusion, including for degeneracies.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.OrderedCochains
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open Generic ArcSupport ProperPunctured ProperPuncturedModel ProperAnalytic
open Masullo.Foundations.PrismaticSite Analytification AnalyticSite
open AOmega.InvertMu AOmega.PrincipalOpens ProperBetaBMS57 ProperBeta IntegralEtale AnalyticModel
open scoped NormedField Valued TensorProduct
attribute [local instance 2000] NormedField.toValued
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section
variable {X : Scheme.{0}} (U : Scheme.OpenCover.{0} X)

private theorem restrict_tuple {l n : SimplexCategory} (a : l ⟶ n)
    (t : Fin (n.len + 1) → U.I₀) (h : TupleFormula U)
    {A B : CommRingCat.{0}}
    (e : Γ((intersection U (t ∘ a.toOrderHom)).toScheme, ⊤) ≅ A)
    (f : Γ((intersection U t).toScheme, ⊤) ≅ B) :
    ∃ r : A ⟶ B, (chartRings U).map a ≫ tupleRingMap U t ≫ f.hom =
        (tupleRingMap U (t ∘ a.toOrderHom) ≫ e.hom) ≫ r := by
  have le : intersection U t ≤ intersection U (t ∘ a.toOrderHom) :=
    le_iInf fun i => iInf_le _ (a.toOrderHom i)
  let m := X.homOfLE le
  have hm : m ≫ (intersection U (t ∘ a.toOrderHom)).ι = (intersection U t).ι :=
    X.homOfLE_ι le
  refine ⟨e.inv ≫ m.appTop ≫ f.hom, ?_⟩
  rw [← Category.assoc, tupleRingMap_natural U a t h m hm, Category.assoc,
    Category.assoc, Iso.hom_inv_id_assoc]

private theorem over_model {D : SimplexCategory ⥤ CommRingCat.{0}}
    (b : (Functor.const SimplexCategory).obj (op X) ⟶ spectra D)
    {l n : SimplexCategory} (a : l ⟶ n) {A B : CommRingCat.{0}}
    {i : D.obj l ⟶ A} {j : D.obj n ⟶ B} {r : A ⟶ B} (h : D.map a ≫ j = i ≫ r) :
    Spec.map r ≫ Spec.map i ≫ (b.app l).unop = Spec.map j ≫ (b.app n).unop := by
  have e : b.app n = b.app l ≫ (spectra D).map a :=
    (Category.id_comp _).symm.trans (b.naturality a)
  have he : Spec.map (D.map a) ≫ (b.app l).unop = (b.app n).unop :=
    congrArg Quiver.Hom.unop e.symm
  erw [← Category.assoc, ← Spec.map_comp, ← h, Spec.map_comp, Category.assoc, he]

end

variable {N : ℕ+} {Z : Scheme.{0}}
  {g : Z ⟶ Spec (CommRingCat.of (Localization.Away (N : ℤ)))} [IsProper g]
  {p : Nat.Primes} [Fact p.val.Prime] {d : PeriodData N p} (M : Atlas g d)

local notation "q" => p.val

local notation "U" => modelCover g d M.smooth M.W
local notation "H(" x ")" => M.W.affine_meet (M.labels x)
local notation "T(" m "," x ")" => tupleProjection g d M.smooth M.W (n := m) x
local notation "P" => ProperPuncturedModel.punctured q

/-- Paper: Complete I.3.5.3.2–3, pp. 103–104. Compatibility of the
ordered comparison with every simplicial operator. -/
theorem compatible (h : TupleFormula U) : Compatible M := by
  intro l n a x
  let y := x ∘ a.toOrderHom
  obtain ⟨r, hr⟩ := restrict_tuple U a x h
    (tupleRingIso g d M.smooth M.W (n := l) y)
    (tupleRingIso g d M.smooth M.W (n := n) x)
  have e : (chartRings U).map a ≫ T(n,x) = T(l,y) ≫ r := hr
  have he := over_model (chartAug U (structureMap d g)) a e
  rw [tupleProjection_over g d M.smooth M.W (n := l) y, tupleProjection_over g d M.smooth M.W (n := n) x] at he
  have hp := chart_pull M H(y) H(x) r he (M.completed.inclusion a x) (M.completed.inclusion_fac a x)
  exact ((P).map_comp ((chartRings U).map a) T(n,x)).symm.trans (((congrArg (P).map e).trans
    ((P).map_comp T(l,y) r)).trans (congrArg ((P).map T(l,y) ≫ ·) hp))

end Masullo.Complete.BettiLattices.FormalGluing.OrderedCochains
