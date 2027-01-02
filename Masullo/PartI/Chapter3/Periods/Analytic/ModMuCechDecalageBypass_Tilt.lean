module

public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Forget
public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Quotient
public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Witt

/-!
# Witt evaluation from positive cohomology of the first coordinate

We use the short exact sequence of module sheaves and compare the
quotient, with its scalar action, to the underlying abelian sheaf.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FixedCech

open CategoryTheory CategoryTheory.Limits Opposite

attribute [local instance 2000] frameSheafify frameGrothendieck

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
  (p : ℕ) [Fact p.Prime] (F : Sheaf J CommRingCat.{1})
  {R : Type 1} [CommRing R]
  (b : (Functor.const Cᵒᵖ).obj (CommRingCat.of R) ⟶ (wittSheaf p F).obj)
  {A : Type} [CommRing A]
  (u : (Functor.const Cᵒᵖ).obj (CommRingCat.of (ULift.{1} A)) ⟶ F.obj)

local notation "M" => (ModuleCat R : Type 2)
local notation "Ab" => (AddCommGrpCat : Type 2)
local notation "W" => sheafCompose J (forget₂ M Ab)
local notation "T" => scalarModule (coeffBase p F b)

private def coeffForget : (W).obj T ≅ additiveSheaf F := Iso.refl _

private theorem coeff_smul (r : R) (s : A)
    (h : ∀ V, ((coeffBase p F b).app V).hom r = (u.app V).hom (ULift.up s)) :
    (W).map (r • 𝟙 T) ≫ (coeffForget p F b).hom =
      (coeffForget p F b).hom ≫ scalarAction (F := F) u s := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  apply ConcreteCategory.hom_ext
  intro x
  change F.obj.obj V at x
  change ((coeffBase p F b).app V).hom r * (x : F.obj.obj V) =
    (u.app V).hom (ULift.up s) * x
  rw [h]

/-- Paper: BMS Definition 5.4(vi). The ordinary Witt augmentation test
over an object follows from positive cohomology annihilation on its tilted
sheaf, with the specified reduction of the scalar action. -/
theorem almostAt_witt [Module.Flat ℤ R] (Y : C) (a : ℕ → R) (l : ℕ → A)
    (hrec : ∀ n, ∃ d, a n = ((p : R) + d * a (n+1)) * a (n+1))
    (hF : ∀ V, PerfectRing (F.obj.obj V) p) (hz : ∀ V, (p : F.obj.obj V) = 0)
    (ha : ∀ n V, ((coeffBase p F b).app V).hom (a n) = (u.app V).hom (ULift.up (l n)))
    (h : ∀ i : ℕ, 0 < i → ∀ n, (objectCohomology J Y i).map
      (scalarAction (F := F) u (l n)) = 0) :
    AlmostAt p a J (scalarModule b) (op Y) := by
  obtain ⟨w,hs⟩ := wittCoeff_shortExact p F b hF hz
  let U := sheafToPresheaf J M ⋙ (evaluation Cᵒᵖ M).obj (op Y)
  refine almostOnResolution_of_quotient p a U hrec (wittCoeff p F b)
    (wittCoeff_epi p F b (op Y)) w hs ?_
  intro i hi n
  exact eval_killed_of_additive J Y T (additiveSheaf F)
    (scalarAction (F := F) u (l n)) (coeffForget p F b) (a n)
    (coeff_smul p F b u (a n) (l n) (ha n)) i (h i hi n)
