module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedChartCech_TestTerms
public import Masullo.PartII.Chapter3.Relative.EtaleMixedAmbientChange

/-!
# Identifying the restrictions with the maps on the ordinary complex

Under the termwise identification the square commutes with the precise
map used in the mixed diagram. This includes the prescribed identity
map on the base of the finite lift.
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

variable (a : SimplexCategory) (s : ChartSection C a.len n) (k : ℕ)

local notation "Charts" => Chart (fibreStructure f C)
local notation "Dn" => truncation (baseEnvelope C (SimplexCategory.len a)) n
local notation "B(" Z ")" => chartAmbient (MixedChart.mk C Z) (SimplexCategory.len a) n s
local notation "res(" t ")" => DPMorphism.toRingHom (chartAmbientLocal C (SimplexCategory.len a) n s t)
local notation "str(" Z ")" => DPMorphism.toRingHom (chartAmbientStructure (MixedChart.mk C Z) (SimplexCategory.len a) n s)
local notation "ord(" Z ")" => AmbientChange.ordinary (MixedChart.mk C Z) a n s

/-- The extra scalar action restricts to the one on the actual complex. -/
@[expose] def testIso (i : W ⟶ V) :
    (ModuleCat.restrictScalars str(W)).obj (testTerm s k i) ≅ (ord(V)).X k :=
  letI := (str(W)).toAlgebra
  letI := (str(V)).toAlgebra
  overIso Dn res(i) (local_base s i) k

section

open KaehlerDifferential AmbientForms
attribute [local instance] CrisNerve.finiteType ambientSmooth

/-- The ordinary restriction acts by the map of ambient rings. -/
theorem fibre_word (t : V ⟶ P) (m : B(V)) (w : Fin k → B(V)) :
    letI := (str(V)).toAlgebra
    letI := (str(P)).toAlgebra
    (AmbientChange.fibreMap f C a n s t).f k
      (m • exteriorPower.ιMulti B(V) k (fun j ↦ D Dn B(V) (w j))) =
        (res(t)) m • exteriorPower.ιMulti B(P) k (fun j ↦ D Dn B(P) ((res(t)) (w j))) := by
  let := (str(V)).toAlgebra
  let := (str(P)).toAlgebra
  let e := (fibreInclusion f C).map t
  let i := le_refl n
  let h := fixed_section a s
  refine (AmbientChange.fibreMap_apply f C a n s t _).trans ?_
  refine (pull_apply (B := B(V)) (C := B(P)) (R := Dn) (S := Dn)
    (baseTruncationMap (𝟙 C) (𝟙 a) i).toRingHom
    (chartAmbientMap e (𝟙 a) i s s h).toRingHom
    (chartAmbientMap_structure e (𝟙 a) i s s h) m w).trans ?_
  rw [show (chartAmbientMap e (𝟙 a) i s s h).toRingHom = res(t) from map_local a s t]

end

/-- Restricting scalars recovers the original square on the given morphism. -/
theorem testIso_natural (i : W ⟶ V) (j : W ⟶ P) (t : V ⟶ P) (w : i ≫ t = j) :
    (ModuleCat.restrictScalars str(W)).map (testMap s k i j t w) ≫ (testIso a s k j).hom =
      (testIso a s k i).hom ≫ (AmbientChange.fibreMap f C a n s t).f k := by
  let := (str(W)).toAlgebra
  let := (str(V)).toAlgebra
  let := (str(P)).toAlgebra
  exact overIso_natural Dn res(i) res(j) res(t) (local_base s t) (local_triangle s _ _ _ w)
    (local_base s i) (local_base s j) k _ (fibre_word a s k t)

end Masullo.PartII.Chapter3.EtaleMixed.ChartCech
