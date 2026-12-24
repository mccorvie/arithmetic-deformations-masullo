module

public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameJacksonLogarithmic_Actions
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameJacksonLogarithmic_Square
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameJacksonLogarithmic_Tower
public import Masullo.PartI.Chapter3.Periods.Analytic.FixedFrameJacksonLogarithmic_Zero

/-!
# Fixed-frame logarithmic Jackson comparison

Paper: Complete §§I.3.2.3, I.3.3.2.1 and Theorem I.3.5.3.1, pp. 85, 90 and
102, with BMS §9, Theorem 9.4(iii). The chain of identifications starts at
`common_completion` and `completionIso`. The strict period comparison is
`jacksonIso`, with formula `jacksonIso_apply` and operators `period_difference`.
The completed algebra is identified by `coefficientEquiv` and `identifyModel`.
`modelIso` moves the comparison to another lift. `zeroTerms` covers a
zero formal model before any tower assumptions are introduced.

The tower part assumes a nonzero special fibre on the towers. The comparison
here is local and coefficientwise on the homogeneous nerve. It identifies
the map used by `rawMap` on each exterior coefficient with the extension of
the pointed q-envelope evaluation. The passage to continuous cohomology
and derived décalage is given by `continuous_square`, `derived_square` and `decalage_square`.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.JacksonLog

open CategoryTheory TauCeti TauCeti.Perfectoid Masullo.ADII Masullo.ADI.Primewise
open KummerTorus EtaleKummerTower EnlargedKummer PeriodChart
open scoped NormedField Valued TensorProduct

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "W₀" => WittVector q (PreTilt O q)
local notation "μ" => WittVector.teichmuller q (Cyclo.ε c) - 1

variable {R : smoothZ.FullSubcategory} (F : VerySmallFrame R.obj)
  (s : Set.Ici (F.completedUnits (.period c)))
local notation "B" => QBase.period c
local notation "b" => coeff c F
local notation "U" => frameUnits c F
local notation "V" => periodUnits c F s
local notation "T" => Completed c b V
local notation "Y" => WittVector q (PreTilt T q)
local notation "G" => KummerTorus.gamma q (Finset.card (Subtype.val s)) O

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s))]
  {m : SimplexCategory} (D : SmallEnvelope (.period c) R (framePolynomial (.period c) F) m)
  (g : Fin (m.len+1) → KummerTorus.gamma p.val s.val.card 𝒪[c.C]) (k : Fin (m.len+1))

local instance enlargedScalars : Algebra W₀ Y := (towerScalars c b V).toAlgebra

local instance completeTarget : IsAdicComplete (periodIdeal c) Y := by
  have := bs_17_2_enlargedKummer_perfectoid_proved c F s
  apply (IsAdicComplete.map_algebraMap_iff (periodIdeal c) Y (S := Y)).mp
  change IsAdicComplete ((periodIdeal c).map (towerScalars c b V)) Y
  rw [towerScalars_eq]
  exact period_complete c (towerBase c b V)

/-- Extension of the q-envelope route at the k-th vertex of a homogeneous tuple. -/
def fromEnvelope : coefficients p (periodScalars c) (periodIdeal c) R.obj →ₗ[W₀] Y :=
  (originalHomEquiv p (periodScalars c) (periodIdeal c) (periodIdeal_fg c)
    (periodScalars_le c) Y).symm
    ((envelopePoint c F s D g).comp (vertex B F D k)).toIntAlgHom.toLinearMap

theorem fromEnvelope_original (a : R.obj) :
    fromEnvelope c F s D g k (original p (periodScalars c) (periodIdeal c) a) =
      envelopePoint c F s D g (vertex B F D k a) := by
  rw [← originalHomEquiv_apply p _ _ (periodIdeal_fg c) (periodScalars_le c),
    fromEnvelope, Equiv.apply_symm_apply]
  rfl

variable [Fact ¬IsUnit (p.val : Completed c (coeff c F) (frameUnits c F))]
local notation "W" => WittVector q (PreTilt (Completed c b U) q)
local notation "j" => frameSlots c F s
local instance frameScalars : Algebra W₀ W := (towerScalars c b U).toAlgebra

theorem reindexWitt_scalars (z : W₀) :
    reindexWitt c F s (towerScalars c b U z) = towerScalars c b V z := by
  let f := reindex c b U V j (periodUnits_frame c F s)
  have he : f.completed.comp (towerBase c b U) = towerBase c b V := by
    apply RingHom.ext
    intro x
    rw [RingHom.comp_apply, towerBase_eq c b U 0, towerBase_eq c b V 0,
      TowerMap.completed_stage, f.over]
  have e := congrArg (periodMap q) he
  rw [periodMap_comp, ← towerScalars_eq, ← towerScalars_eq] at e
  exact DFunLike.congr_fun e z

/-- Reindexing after evaluation at one group element. -/
def changeTower (v : G) : W →ₐ[W₀] Y :=
  { (reindexWitt c F s).comp (wittAction c b U (project c j v)) with
    commutes' := fun z =>
      (congrArg (reindexWitt c F s) (towerScalars_fixed c b U _ z)).trans
        (reindexWitt_scalars c F s z) }

theorem changeTower_apply (v : G) (x : W) :
    changeTower c F s v x =
      reindexWitt c F s (wittAction c b U (project c j v) x) := by rfl

/-- Paper: Complete I.3.5.3.1, p. 102. The comparison square on all completed
coefficients for the specified vertex, with arbitrary extra generators. -/
theorem coefficient_square :
    fromEnvelope c F s D g k = (changeTower c F s (g k)).toLinearMap.comp (toWitt c F) := by
  apply original_ext p _ _ (periodIdeal_fg c) (periodScalars_le c)
  intro a
  rw [fromEnvelope_original, LinearMap.comp_apply, toWitt_original]
  exact vertex_square c F s D g k a

/-- The square with the actual Koszul map in every exterior degree. -/
theorem koszul_square (n : ℕ) (x : (Fin n ↪o Fin F.d) →
    coefficients p (periodScalars c) (periodIdeal c) R.obj) (K : Fin n ↪o Fin F.d) :
    fromEnvelope c F s D g k (x K) =
      changeTower c F s (g k) ((rawMap c F).f n x K) := by
  rw [coefficient_square, rawMap_apply]
  rfl

/-- The same square before undoing the Jackson basis change. The degree
factor μⁿ accounts for the map from the divided complex to the raw tower. -/
theorem jackson_square (n : ℕ) (x : (periodJackson c F).X n) (K : Fin n ↪o Fin F.d) :
    changeTower c F s (g k) ((jacksonToTower c F).f n x K) =
      (μ) ^ n • fromEnvelope c F s D g k ((jacksonIso c F).hom.f n x K) := by
  rw [jacksonToTower_fac]
  let hD := divided_commute p (periodScalars c) (periodIdeal c) (frame F)
  let z := (jacksonIso c F).hom.f n x
  refine (koszul_square c F s D g k n ((scaleMap (μ) hD).f n z) K).symm.trans ?_
  refine (congrArg (fromEnvelope c F s D g k) (scaleMap_apply (μ) hD n z K)).trans ?_
  exact map_smul (fromEnvelope c F s D g k) _ _

end Masullo.Foundations.PrismaticSite.AOmega.JacksonLog
