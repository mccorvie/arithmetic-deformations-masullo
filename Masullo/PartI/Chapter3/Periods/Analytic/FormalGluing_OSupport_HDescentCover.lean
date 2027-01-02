module
public import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.HSitePrecoverage
public import TauCeti.RingTheory.RingHom.VCover
import StacksFrontier.AlgebraicGeometry.Topologies.V.PhVFlatteningModification

/-! Paper: Complete Theorem I.3.5.3.2, p. 103. Finitely presented ring maps lifting valuation
rings are coverings for the h topology. -/

namespace Masullo.Complete.BettiLattices.FormalGluing.Support
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
universe u w

private theorem standard {R S : CommRingCat.{u}} (f : R ⟶ S) (hv : f.hom.IsVCover) :
    IsStandardVCovering (fun _ : PUnit.{u+1} ↦ Spec S) (fun _ ↦ Spec.map f) := by
  refine (isStandardVCovering_iff _ _).mpr fun V _ _ _ g ↦ ?_
  obtain ⟨φ, rfl⟩ := Spec.map_surjective g
  obtain ⟨W, _, _, _, e, ψ, hi, hl, h⟩ := (RingHom.isVCover_iff _).mp hv V φ.hom
  refine ⟨W, inferInstance, inferInstance, inferInstance, e, ⟨hi, hl⟩, ⟨⟩,
    Spec.map (CommRingCat.ofHom ψ), ?_⟩
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext h.symm)

private theorem covering {R S : CommRingCat.{u}} (f : R ⟶ S) (hv : f.hom.IsVCover) :
    IsVCovering (fun _ : PUnit.{w+1} ↦ Spec S) (fun _ ↦ Spec.map f) := by
  refine (isVCovering_iff _ _).mpr fun U hU ↦ ?_
  have : IsAffine U.toScheme := hU
  refine ⟨{ I₀ := PUnit.{u+1}, X := fun _ ↦ pullback (Spec.map f) U.ι,
            f := fun _ ↦ pullback.snd (Spec.map f) U.ι },
    inferInstanceAs (Finite PUnit), fun _ ↦ inferInstanceAs (IsAffine (pullback (Spec.map f) U.ι)),
    isStandardVCovering_pullback _ _ U.ι (standard f hv), ⟨?_⟩⟩
  exact { s₀ := fun _ ↦ ⟨⟩, h₀ := fun _ ↦ 𝟙 _, w₀ := fun _ ↦ Category.id_comp _ }

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. A finitely presented ring map with the valuation
lifting property gives a covering sieve for the h topology. -/
public theorem vcover_mem (B : BigHSite.{u}) {X Y : B.Schemes} {R S : CommRingCat.{u}}
    (f : R ⟶ S) (hv : f.hom.IsVCover) (hf : f.hom.FinitePresentation)
    (i : X.obj = Spec R) (j : Y.obj = Spec S) (g : Y ⟶ X)
    (hg : B.inclusion.map g = eqToHom j ≫ Spec.map f ≫ eqToHom i.symm) :
    Sieve.generate (Presieve.singleton g) ∈ B.precoverage.toGrothendieck X := by
  obtain ⟨X, hX⟩ := X
  obtain ⟨Y, hY⟩ := Y
  obtain rfl : X = _ := i
  obtain rfl : Y = _ := j
  have h : (PreZeroHypercover.singleton.{u+1} g).presieve₀ ∈ B.precoverage ⟨Spec R, hX⟩ := by
    refine (BigHSite.mem_precoverage_iff_isHCovering B _).mpr
      ((isHCovering_iff_isVCovering _ _).mpr ?_)
    have e : B.inclusion.map g = Spec.map f := by simpa using hg
    constructor
    · intro _
      change LocallyOfFinitePresentation (B.inclusion.map g)
      rw [e]
      exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr hf
    · change IsVCovering (fun _ : PUnit.{u+2} ↦ Spec S) (fun _ ↦ B.inclusion.map g)
      rw [e]
      exact covering f hv
  have := Precoverage.generate_mem_toGrothendieck h
  rwa [PreZeroHypercover.presieve₀_singleton] at this

end Masullo.Complete.BettiLattices.FormalGluing.Support
