module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_Range

/-!
# Terms on the affine charts over one test

Retain the extra scalar action of the ring of the fixed test W on each
restriction. All functoriality uses the actual maps of the ambient lifts.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.ChartCech

open DividedPowers Crystalline
open CategoryTheory Limits AlgebraicGeometry ChartIntersection SpecialDiagonal SmoothLift
open Masullo.PartII.Chapter2 (Chart)

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
  {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))} {f : X ⟶ Y} {C : Chart g}
  [Smooth g] [Smooth f] {n : ℕ+}
  {W V P Q : Chart (fibreStructure f C)}

variable {b : ℕ} (s : ChartSection C b n) (k : ℕ)

local notation "Charts" => Chart (fibreStructure f C)
local notation "Dn" => truncation (baseEnvelope C b) n
local notation "B(" Z ")" => chartAmbient (MixedChart.mk C Z) b n s
local notation "res(" t ")" => DPMorphism.toRingHom (chartAmbientLocal C b n s t)
local notation "str(" Z ")" => DPMorphism.toRingHom (chartAmbientStructure (MixedChart.mk C Z) b n s)

/-- The local ring map is over the chosen finite base. -/
theorem local_base (i : W ⟶ V) : (res(i)).comp str(W) = str(V) :=
  ambientLocal_base s.hom (fibrePull C i) (fibrePull_functions C i)

/-- The local ring maps compose through an indicated triangle of charts. -/
theorem local_triangle (i : W ⟶ V) (j : W ⟶ P) (t : V ⟶ P) (w : i ≫ t = j) :
    (res(t)).comp res(i) = res(j) := by
  subst j
  exact congrArg DPMorphism.toRingHom (chartAmbientLocal_comp C b n s i t)

/-- A single term on a chart over W. -/
@[expose] def testTerm (i : W ⟶ V) : ModuleCat.{u} B(W) :=
  letI := (str(V)).toAlgebra
  overTerm Dn res(i) k

/-- Restriction in the category over W. -/
@[expose] def testMap (i : W ⟶ V) (j : W ⟶ P) (t : V ⟶ P) (w : i ≫ t = j) :
    testTerm s k i ⟶ testTerm s k j :=
  letI := (str(V)).toAlgebra
  letI := (str(P)).toAlgebra
  overMap Dn res(i) res(j) res(t) (local_base s t) (local_triangle s i j t w) k

/-- Identity law over the test. -/
theorem testMap_id (i : W ⟶ V) (t : V ⟶ V) (w : i ≫ t = i) (ht : t = 𝟙 V) :
    testMap s k i i t w = 𝟙 _ := by
  subst t
  let := (str(V)).toAlgebra
  exact overMap_id Dn res(i) res(𝟙 V) (local_base s _) (local_triangle s _ _ _ w)
    (congrArg DPMorphism.toRingHom (chartAmbientLocal_id C b n s)) k

/-- Composition law over the test. -/
theorem testMap_comp (i : W ⟶ V) (j : W ⟶ P) (l : W ⟶ Q)
    (t : V ⟶ P) (u : P ⟶ Q) (v : V ⟶ Q)
    (w : i ≫ t = j) (w₁ : j ≫ u = l) (w₂ : i ≫ v = l) (hv : t ≫ u = v) :
    testMap s k i l v w₂ = testMap s k i j t w ≫ testMap s k j l u w₁ := by
  let := (str(V)).toAlgebra
  let := (str(P)).toAlgebra
  let := (str(Q)).toAlgebra
  exact overMap_comp Dn res(i) res(j) res(l) res(t) res(u) res(v) (local_base s t)
    (local_triangle s _ _ _ w) (local_base s u) (local_triangle s _ _ _ w₁)
    (local_base s v) (local_triangle s _ _ _ w₂) (local_triangle s _ _ _ hv).symm k

/-- A restriction between two opens agreeing near a point is invertible
on localized terms. -/
theorem testMap_at_point (i : W ⟶ V) (j : W ⟶ P) (t : V ⟶ P) (w : i ≫ t = j)
    [IsOpenImmersion (restriction s i)] [IsOpenImmersion (restriction s j)]
    (m : Ideal B(W)) [m.IsPrime] (U : Set (PrimeSpectrum B(W))) (hU : IsOpen U)
    (hm : ⟨m, inferInstance⟩ ∈ U)
    (hs : Set.range (restriction s i) ∩ U ⊆ Set.range (restriction s j)) :
    IsIso ((ModuleCat.localizedModuleFunctor m.primeCompl).map (testMap s k i j t w)) := by
  let := (str(V)).toAlgebra
  let := (str(P)).toAlgebra
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom res(i))) :=
    ‹IsOpenImmersion (restriction s i)›
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom res(j))) :=
    ‹IsOpenImmersion (restriction s j)›
  exact overMap_at_point Dn res(i) res(j) res(t) (local_base s t) (local_triangle s _ _ _ w)
    m U hU hm hs k

end Masullo.PartII.Chapter3.EtaleMixed.ChartCech
