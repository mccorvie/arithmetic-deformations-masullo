module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesUniform_ChartLifting
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.HuberPair
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.Basic

/-!
# Descent of maps through a rational open
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open TauCeti TauCeti.Huber

universe u
open ValuationSpectrum

variable {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
    {B : Type u} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
    {S : Huber.Pair A} {T : Huber.Pair B}

/-- A rational localization specified by the image condition on points
and the geometric extension property for complete Huber pairs. -/
@[expose] def RationalLeg (a : S.Hom T) : Prop :=
  ∃ (t : Finset A) (s : A),
    (∀ v : spa T.plus, (a.spaComap v).val ∈ rationalSubset S.plus t s) ∧
    ∀ {D : Type u} [CommRing D] [UniformSpace D] [IsUniformAddGroup D] [IsTopologicalRing D] [IsHuberRing D]
    [CompleteSpace D] [T0Space D] {E : Huber.Pair D}
      (d : S.Hom E), (∀ v : spa E.plus, (d.spaComap v).val ∈ rationalSubset S.plus t s) →
        ∃! k : T.Hom E, k.comp a = d

variable {R : Type u} [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R] [IsHuberRing R]
    [CompleteSpace R] [T0Space R]
    {U : Type u} [CommRing U] [UniformSpace U] [IsUniformAddGroup U] [IsTopologicalRing U] [IsHuberRing U]
    [CompleteSpace U] [T0Space U]
    {P : Huber.Pair R} {Q : Huber.Pair U}

/-- Surjectivity on points suffices to descend a map through a rational
open. In particular the descended map has the specified base change. -/
theorem RationalLeg.lifts {j : P.Hom Q} (hs : Function.Surjective j.spaComap)
    {a : S.Hom T} (ha : RationalLeg a) : LiftsAgainst j a := by
  obtain ⟨t, s, h, hu⟩ := ha
  intro f g e
  have hc (w : spa Q.plus) : ((j.comp f).spaComap w).val ∈ rationalSubset S.plus t s := by
    rw [← e, Huber.Pair.Hom.spaComap_comp]
    exact h (g.spaComap w)
  have hf (v : spa P.plus) : (f.spaComap v).val ∈ rationalSubset S.plus t s := by
    obtain ⟨w, rfl⟩ := hs v
    simpa only [Huber.Pair.Hom.spaComap_comp, Function.comp_apply] using hc w
  obtain ⟨k, hk, hku⟩ := hu f hf
  refine ⟨k, ⟨hk, (hu _ hc).unique ?_ e⟩, fun l hl => hku l hl.1⟩
  rw [Huber.Pair.Hom.comp_assoc, hk]

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
