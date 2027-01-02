module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorAtlas_Alternating

/-!
# Composition on the actual Kummer power nerves

Paper: Complete I.3.5.3.1, pp. 102–103. The analytic chart changes compose strictly on cosimplicial rings. The alternating comparison detects the maps term by term.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.Perfectoid TauCeti.Huber
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite PeriodChart
open scoped NormedField Valued nonZeroDivisors Classical

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

open Masullo.Foundations.ChartSite

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E E' E'' : smoothZ.FullSubcategory} (f : E ⟶ E') (g : E' ⟶ E'')
  (F : VerySmallFrame E.obj) (G : VerySmallFrame E'.obj) (H : VerySmallFrame E''.obj)
  (s : Set.Ici (F.completedUnits (.period c))) (t : Set.Ici (G.completedUnits (.period c)))
  (v : Set.Ici (H.completedUnits (.period c)))


private theorem cancel_diagram {C : Type*} [Category* C]
    {T U V P R S : C} {a : T ⟶ U} {b : U ⟶ V} {e : T ⟶ V}
    {x : T ⟶ P} {y : U ⟶ R} {z : V ⟶ S} [IsIso z]
    {f : P ⟶ R} {g : R ⟶ S} {h : P ⟶ S}
    (s : x ≫ f = a ≫ y) (t : y ≫ g = b ≫ z) (u : x ≫ h = e ≫ z)
    (w : f ≫ g = h) : a ≫ b = e := by
  apply (cancel_mono z).mp
  rw [Category.assoc, ← t, ← Category.assoc, ← s, Category.assoc, w, u]

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "Qb" => QBase.period c
local notation "R" => qTarget Qb
local notation "A₀" => Stage(q, c, VerySmallFrame.d F, VerySmallFrame.torus F, 0)
local notation "B₀" => Stage(q, c, VerySmallFrame.d G, VerySmallFrame.torus G, 0)
local notation "C₀" => Stage(q, c, VerySmallFrame.d H, VerySmallFrame.torus H, 0)
local notation "b" => EnlargedKummer.coeff c F
local notation "b'" => EnlargedKummer.coeff c G
local notation "b''" => EnlargedKummer.coeff c H
local notation "U" => periodUnits c F s
local notation "V" => periodUnits c G t
local notation "W" => periodUnits c H v


variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]
  [Fact ¬IsUnit (p.val : Completed c (coeff c G) (periodUnits c G t))]


variable [Fact ¬IsUnit (p.val : Completed c (coeff c H) (periodUnits c H v))]

open AlgebraicTopology NormalizedLimit
open scoped Simplicial
local notation "W₀" => WittVector q (PreTilt O q)
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat W₀ : Type 1)


theorem nerveChange_id :
    nerveChange c (𝟙 E) F F s s (Carries.refl c F s) = 𝟙 _ := by
  apply equal_of_alternating (A := W₀)
  have := powerComplex_isIso c F s
  apply (cancel_mono (powerComplex c F s)).mp
  erw [← cochain_square, chartCochains_id, modules_id, CategoryTheory.Functor.map_id,
    Category.comp_id]

theorem nerveChange_comp (h : Carries c f F G s t) (k : Carries c g G H t v) :
    nerveChange c f F G s t h ≫ nerveChange c g G H t v k =
      nerveChange c (f ≫ g) F H s v (Carries.trans c f g F G H s t v h k) := by
  apply equal_of_alternating (A := W₀)
  have := powerComplex_isIso c H v
  erw [modules_comp, CategoryTheory.Functor.map_comp]
  exact @cancel_diagram _ _ _ _ _ _ _ _ _ _ _ _ _ _ this _ _ _
    (cochain_square c f F G s t h) (cochain_square c g G H t v k)
    (cochain_square c (f ≫ g) F H s v (Carries.trans c f g F G H s t v h k))
    (chartCochains_comp c f g F G H s t v h k)

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod
