module

public import TauCeti.RingTheory.Huber.Pair

/-!
# Unique diagonal fillers for maps of Huber pairs
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart

open TauCeti TauCeti.Huber

universe u
variable {R : Type u} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [IsHuberRing R]
    {U : Type u} [CommRing U] [TopologicalSpace U] [IsTopologicalRing U] [IsHuberRing U]
    {A : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
    {B : Type u} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
    {C : Type u} [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]
    {P : Huber.Pair R} {Q : Huber.Pair U} {S : Huber.Pair A} {T : Huber.Pair B} {W : Huber.Pair C}

/-- A homomorphism from the target chart into the new source pair
descends uniquely to its old source pair over the base. -/
@[expose] def LiftsAgainst (j : P.Hom Q) (a : S.Hom T) : Prop :=
  ∀ (f : S.Hom P) (g : T.Hom Q), g.comp a = j.comp f →
    ∃! k : T.Hom P, k.comp a = f ∧ j.comp k = g

/-- Compose the two unique extensions over their specified base maps. -/
theorem LiftsAgainst.comp {j : P.Hom Q} {a : S.Hom T} {b : T.Hom W}
    (hb : LiftsAgainst j b) (ha : LiftsAgainst j a) : LiftsAgainst j (b.comp a) := by
  intro f g h
  obtain ⟨k, ⟨hka, hjk⟩, hku⟩ := ha f (g.comp b) (by rw [Huber.Pair.Hom.comp_assoc, h])
  obtain ⟨l, ⟨hlb, hjl⟩, hlu⟩ := hb k g hjk.symm
  refine ⟨l, ⟨?_, hjl⟩, ?_⟩
  · rw [← Huber.Pair.Hom.comp_assoc, hlb, hka]
  · rintro m ⟨hm, hjm⟩
    refine hlu m ⟨hku (m.comp b) ⟨?_, ?_⟩, hjm⟩
    · rw [Huber.Pair.Hom.comp_assoc, hm]
    · rw [← Huber.Pair.Hom.comp_assoc, hjm]

end Masullo.Foundations.PrismaticSite.NearbyAssembly.Analytic.UniformChart
