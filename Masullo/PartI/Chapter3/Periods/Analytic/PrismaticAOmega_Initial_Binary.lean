module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Initial_Piece
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Initial_Descent

/-!
# Descent of strong Noetherianness along a Laurent cover

Paper: Complete I.3.5.3.1, pp. 102–103.
Apply descent of ideals after adjoining any finite number of restricted
variables. The restriction from the outer domain to the overlap has dense
image because it adjoins a power-bounded element.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Initial

open TauCeti.Huber Filter Topology

local notation "T[" k "," A "]" =>
  (weightedRestrictedSubring (fun _ : Fin k => ({1} : Set A)) isWeightFamily_one_weight)

section

variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [UniformSpace A] [UniformSpace B] [UniformSpace C] [UniformSpace D]
  [IsUniformAddGroup A] [IsUniformAddGroup B] [IsUniformAddGroup C] [IsUniformAddGroup D]
  [IsTopologicalRing A] [IsTopologicalRing B] [IsTopologicalRing C] [IsTopologicalRing D]
  [IsTateRing A] [IsTateRing B] [IsTateRing C] [IsTateRing D]
  [CompleteSpace A] [CompleteSpace B] [CompleteSpace C] [CompleteSpace D]
  [T2Space A] [T2Space B] [T2Space C] [T2Space D]
variable {a : A} {i : A →+* B} {j : A →+* C} {d : A →+* D}

private theorem noetherian [IsStronglyNoetherian B] [IsStronglyNoetherian C]
    (hi : Piece {true} a i) (hj : Piece {false} a j)
    (h : Piece Set.univ a d) (f : B →+* D) (g : C →+* D)
    (hf : Continuous f) (hg : Continuous g) (ef : f.comp i = d) (eg : g.comp j = d)
    (inj : Function.Injective (i.prod j))
    (glue : ∀ b c, f b = g c → ∃ a, i a = b ∧ j a = c) :
    IsNoetherianRing A := by
  have hf₁ : Piece {false} (i a) f := hi.restrict h hf ef
  have hg₁ : Piece {true} (j a) g := hj.restrict h hg eg
  have := hg₁.strong
  have : IsNoetherianRing B := isNoetherianRing_of_isStronglyNoetherian
    (by rwa [IsUniformAddGroup.rightUniformSpace_eq])
  have : IsNoetherianRing C := isNoetherianRing_of_isStronglyNoetherian
    (by rwa [IsUniformAddGroup.rightUniformSpace_eq])
  have : IsNoetherianRing D := isNoetherianRing_of_isStronglyNoetherian
    (by rwa [IsUniformAddGroup.rightUniformSpace_eq])
  obtain ⟨s, hs⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  have comm (x : A) : f (i x) = g (j x) := DFunLike.congr_fun (ef.trans eg.symm) x
  exact descend i j f g comm inj glue hf hg (sumOpen hi hj h f g hf hg ef eg) hg₁.dense
    hf₁.flat hg₁.flat (hs.map hi.cont) (hs.map hj.cont) (comm s)

/-- Strong Noetherianness on both Laurent pieces implies it on the whole
complete Tate ring, provided the given square is a sheaf equalizer. -/
theorem binary [IsStronglyNoetherian B] [IsStronglyNoetherian C]
    (hi : Piece {true} a i) (hj : Piece {false} a j)
    (h : Piece Set.univ a d) (f : B →+* D) (g : C →+* D)
    (hf : Continuous f) (hg : Continuous g) (ef : f.comp i = d) (eg : g.comp j = d)
    (inj : Function.Injective (i.prod j))
    (glue : ∀ b c, f b = g c → ∃ a, i a = b ∧ j a = c) :
    IsStronglyNoetherian A := by
  have comm (x : A) : f (i x) = g (j x) := DFunLike.congr_fun (ef.trans eg.symm) x
  have ht := equalizerInducing hi.cont hj.cont hf hg comm inj glue
  constructor
  intro k
  have := IsStronglyNoetherian.weightedRestrictedSubring_one_weight B k
  have := IsStronglyNoetherian.weightedRestrictedSubring_one_weight C k
  have e₁ : (seriesMap k f hf).comp (seriesMap k i hi.cont) = seriesMap k d h.cont := by
    subst d
    simp only [seriesMap, ← weightedMap_comp]
  have e₂ : (seriesMap k g hg).comp (seriesMap k j hj.cont) = seriesMap k d h.cont := by
    rw [← e₁]
    exact RingHom.ext fun x => (seriesComm k hi.cont hj.cont hf hg comm x).symm
  have : IsNoetherianRing T[k,A] := noetherian (hi.series k) (hj.series k) (h.series k)
    _ _ (seriesCont k hf) (seriesCont k hg) e₁ e₂ (seriesInj k hi.cont hj.cont inj)
    (seriesGlue k hi.cont hj.cont hf hg ht glue)
  exact isNoetherianRing_of_ringEquiv _ (restrictedMvPowerSeriesCompletionEquiv k A).symm

end

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech.Initial
