module

public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Action
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Columns
public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Exact

/-!
# Total comparison on the Kummer nerve

Paper: Complete I.3.5.3.1, p. 102, via BMS §9. The object in simplicial
degree k is the actual (k+1)-fold power, with all face and degeneracy maps.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.TiltedCech

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

open scoped Simplicial
open AlgebraicTopology HomologicalComplex

section

/-- A simultaneous family of powers is simplicial by the projection identities. -/
@[expose] def powerDiagram {C : Type 1} [Category.{0} C] [HasFiniteLimits C]
    {S : Data C} {X : C} {Y : (objects S).FullSubcategory} {f : Y ⟶ (ν S).obj X}
    {V : Stages Y.obj ℕᵒᵖ} {a : V.F ⟶ (baseStages X).F}
    (P : ∀ k, PowerPresentation S f V a k) :
    SimplexCategory ⥤ (objects S).FullSubcategoryᵒᵖ where
  obj i := op (P i.len).Z
  map {i j} g := ((P i.len).select (P j.len) g.toOrderHom).op
  map_id i := by
    apply Quiver.Hom.unop_inj
    apply (P i.len).power.ext
    intro t
    exact ((P i.len).select_proj (P i.len) _ t).trans (Category.id_comp _).symm
  map_comp {i j k} g h := by
    apply Quiver.Hom.unop_inj
    apply (P i.len).power.ext
    intro t
    refine ((P i.len).select_proj (P k.len) (g ≫ h).toOrderHom t).trans (Eq.symm ?_)
    exact (Category.assoc ((P j.len).select (P k.len) h.toOrderHom)
      ((P i.len).select (P j.len) g.toOrderHom) ((P i.len).proj t)).trans
      ((congrArg (fun z => (P j.len).select (P k.len) h.toOrderHom ≫ z)
        ((P i.len).select_proj (P j.len) g.toOrderHom t)).trans
        ((P j.len).select_proj (P k.len) h.toOrderHom (g.toOrderHom t)))

private theorem sum_apply {X Y : AddCommGrpCat.{1}} {ι : Type} [Fintype ι]
    (f : ι → (X ⟶ Y)) (x : X) :
    (∑ i, f i).hom x = ∑ i, (f i).hom x := by
  let e : (X ⟶ Y) →+ Y :=
    { toFun := fun g => g.hom x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact map_sum e _ _

end

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)
  (s : Set.Ici (F.completedUnits (.period c)))

local notation "q" => (p : ℕ)
local notation "X" => affineGeneric c E
local notation "hn" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "b" => coeff c F
local notation "U" => periodUnits c F s
local notation "B" => Completed c b U
local notation "Z" k:max => periodFibrePowers c F s k
local notation "G" => gamma q s.val.card 𝒪[Cyclo.C c]
local notation "H" k:max => (Fin k → G)
local notation "Cₖ" k:max => analyticPlusRing hn q (PowerPresentation.Z (Z k))
local notation "T" k:max => PreTilt (Cₖ k : CommRingCat) q
local notation "Y" k:max => op (PowerPresentation.Z (Z k))
local notation "A" => analyticTilted hn q
local notation "J" => ProEtale.analyticTopology X hn
local notation "u" => affineGenericBase c E
local notation "β" => analyticTiltScalars c (geometricScalars c u) hn

local instance simplicialLimits : HasFiniteLimits (AnalyticEtale X) :=
  AnalyticEtale.finiteLimits hn

local instance simplicialGrothendieck {D : Type*} [Category* D] [EssentiallySmall.{1} D]
    (K : GrothendieckTopology D) [HasSheafify K AddCommGrpCat.{1}] :
    IsGrothendieckAbelian.{1} (Sheaf K AddCommGrpCat.{1}) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} K AddCommGrpCat.{1}

/-- The opposite of the actual Čech nerve of the Kummer cover. -/
@[expose] def periodDiagram : SimplexCategory ⥤ (AnalyticProEtale X hn)ᵒᵖ :=
  powerDiagram (periodFibrePowers c F s)

/-- The row of tilted sections on the nerve. -/
@[expose] def tiltedRow : CochainComplex AddCommGrpCat.{1} ℕ :=
  (alternatingCofaceMapComplex _).obj (periodDiagram c F s ⋙ (additiveSheaf A).obj)

/-- The abstract alternating coface complex has precisely the boundary used
in the continuous-cochain comparison. -/
theorem tiltedRow_d (k : ℕ) (x : (A).obj.obj (Y k)) :
    ((tiltedRow c F s).d k (k+1)).hom x = boundary c F s k x := by
  let V := periodDiagram c F s ⋙ (additiveSheaf A).obj
  change ((AlternatingCofaceMapComplex.obj V).d k (k+1)).hom x = _
  dsimp only [AlternatingCofaceMapComplex.obj]
  erw [CochainComplex.of_d, AlternatingCofaceMapComplex.objD, sum_apply]
  rfl

/-- The comparison on total complexes. The source is the Čech complex
placed in vertical degree zero. -/
@[expose] def totalComparison (I : InjectiveResolution (additiveSheaf A)) :=
  totalize.map (augmentation J (periodDiagram c F s) I)

/-- The actual quotient is a cone model of the comparison. -/
theorem totalComparison_exact (I : InjectiveResolution (additiveSheaf A)) :
    ∃ h : totalComparison c F s I ≫
        totalize.map (cokernel.π (augmentation J (periodDiagram c F s) I)) = 0,
      (ShortComplex.mk _ _ h).ShortExact :=
  total_augmentation_exact J (periodDiagram c F s) I

/-- Paper: BMS §9. For each degree and each nonunit of the tilted base,
there is a compatible lift of the scalar killing that degree of the total quotient. -/
theorem totalComparison_almost (h : AdmissibleTiltedAcyclicity c hn u)
    (I : InjectiveResolution (additiveSheaf A)) (x : PreTilt 𝒪[c.C] q) (hx : ¬ IsUnit x)
    (n : ℤ) : KillsTotal (F := A) (periodDiagram c F s) β I x n :=
  killsTotal_of_higher (F := A) (periodDiagram c F s) β I q
    (fun k i hi y hy => h.higher _ (periodFibrePowers_admissible c F s k) i hi y hy) x hx n

/-- The same total comparison for the original acyclicity hypothesis with
its specified base action. -/
theorem totalComparison_almost_of_acyclicTilt (h : AcyclicTilt c hn)
    (I : InjectiveResolution (additiveSheaf A)) (x : PreTilt 𝒪[c.C] q) (hx : ¬ IsUnit x)
    (n : ℤ) : KillsTotal (F := A) (periodDiagram c F s) (analyticTiltScalars c h.base hn) I x n :=
  killsTotal_of_higher (F := A) (periodDiagram c F s) (analyticTiltScalars c h.base hn) I q
    (fun k i hi y hy => h.acyclic.higher _ (periodFibrePowers_affinoidPerfectoid c F s k) i hi y hy)
    x hx n

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]
local notation "W" => WittVector q (PreTilt B q)
local instance rowWeak : TopologicalSpace W := weakTopology c b U
local instance rowRing : IsTopologicalRing W := topologicalWitt c b U
local instance rowScalars : TopologicalSpace (WittVector q (PreTilt 𝒪[Cyclo.C c] q)) := ⊥
local notation "L" k:max => C(H k, W)
local notation "π₀" k:max => Ideal.Quotient.mk (span {(q : L k)})

/-- The row differential on representatives is the literal continuous differential. -/
theorem admissibleModP_d (h : AdmissibleTiltedAcyclicity c hn u) (k : ℕ) (y : L k) :
    admissibleModP c F s h (k+1) ((π₀ (k+1))
      (show L (k+1) from ((continuousCochains c b U).d k (k+1)).hom y)) =
    ((tiltedRow c F s).d k (k+1)).hom (admissibleModP c F s h k ((π₀ k) y)) :=
  (reductionMap_boundary c F s k y).trans (tiltedRow_d c F s k _).symm

end Masullo.Foundations.PrismaticSite.AOmega.TiltedCech
