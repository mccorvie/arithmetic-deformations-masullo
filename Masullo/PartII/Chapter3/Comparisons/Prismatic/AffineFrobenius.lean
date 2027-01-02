module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineBridge
public import Masullo.PartII.Chapter3.Comparisons.Classical.HodgeTateCupUncompleted
public import Masullo.Foundations.PrismaticSite.FlatDescent.Pushout
import Masullo.Foundations.PrismaticSite.SchemeTargets
import Masullo.Foundations.PrismaticSite.TestCompleteness
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.CanonicalRawBC

/-!
# Affine Frobenius base change on the crystalline base (F4 / II.3.8.2.1 c7)

Complete, Theorem II.3.8.2.1, p. 208, equation (II.3.8.2.4) (TeX 17233–17239, 17256–17261).
BS, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, Theorem 1.8(5), p. 4.

Detaches the affine Frobenius formula
`(complete Q₀).obj ((ext φ).obj (RGammaDelta Q₀ Z)) ≅ RGammaDelta Q₀ Z₁`
from the crystalline site comparison `h5`, tower bundling, and `bs_4_12`, combining:
- `CanonicalRawBC.rawBC_crysEnd_isIso` (`CrystallineBaseChange/CanonicalRawBC.lean`, O2), and
- `delta_unit_iso` (`TestCompleteness.lean`, F2).
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.Prismatic

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.PrismaticSite
open Masullo.ADIV.PrimeComparison.Uncompleted (jointOfBridge)

attribute [local instance] HasDerivedCategory.standard

universe u

section GeneralCrystalline

variable (p : Nat.Primes) [Fact p.val.Prime]
  {S : Type u} [CommRing S] [DeltaRing p.val S]
  (P : Prism p.val S)
  {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))

/-- Paper: Complete Theorem II.3.8.2.1 (clause 7), p. 208, equation (II.3.8.2.4)
(TeX 17233–17239, 17256–17261); BS Theorem 1.8(5), p. 4.
For any smooth affine scheme `g : Z ⟶ Spec (S / p)` over a crystalline bounded prism `(S, (p))`,
the `p`-completed pullback of `RΓ_Δ(Z / S)` along crystalline Frobenius `φ_S` is canonically
isomorphic to `RΓ_Δ(Z^(1) / S)`. Proved outright from `CanonicalRawBC.rawBC_crysEnd_isIso`
and `delta_unit_iso`, without `bs_4_12`, crystalline-site comparison `h5`, or tower hypotheses. -/
def affinePhi (hc : P.IsCrystalline) [Smooth g] [IsAffine Z] :
    let hc₀ : (cbase P hc).obj.prism.IsCrystalline := (cbase P hc).obj.prism.isCrystalline_iff.mpr rfl
    (complete (cbase P hc)).obj
        ((ext (crysEnd (cbase P hc) hc₀)).obj
          (RGammaDelta (cbase P hc) (PadicFormalTarget.ofScheme (cbase P hc) g))) ≅
      RGammaDelta (cbase P hc) (twistedOver P hc g) :=
  let Q₀ := cbase P hc
  let hc₀ : Q₀.obj.prism.IsCrystalline := Q₀.obj.prism.isCrystalline_iff.mpr rfl
  let φ := crysEnd Q₀ hc₀
  let Zt := PadicFormalTarget.ofScheme Q₀ g
  letI := instCocontinuous_of_bs_3_12 φ
  have _haff := @crystallineAffine p.val _ Q₀ hc₀ Z g (inferInstance : Smooth g)
    (inferInstance : IsAffine Z)
  have hbc : IsIso ((complete Q₀).map (rawBC φ Zt)) :=
    @CanonicalRawBC.rawBC_crysEnd_isIso p _ Q₀ hc₀ Z g (inferInstance : Smooth g) (inferInstance : IsAffine Z)
  have hunit : IsIso ((completeUnit Q₀).app (RGammaDelta Q₀ (twistedOver P hc g))) :=
    delta_unit_iso Q₀ hc₀ (twistedOver P hc g)
  @asIso _ _ _ _ ((complete Q₀).map (rawBC φ Zt)) hbc ≪≫
    (@asIso _ _ _ _ ((completeUnit Q₀).app (RGammaDelta Q₀ (twistedOver P hc g))) hunit).symm

/-- Paper: Complete Theorem II.3.8.2.1 (clause 7), p. 208, equation (II.3.8.2.4)
(TeX 17233–17239, 17256–17261). The canonical affine Frobenius isomorphism `affinePhi`
is pinned by the completed base-change morphism `rawBC` and the derived completion unit. -/
theorem affinePhi_eq (hc : P.IsCrystalline) [Smooth g] [IsAffine Z] :
    let hc₀ : (cbase P hc).obj.prism.IsCrystalline := (cbase P hc).obj.prism.isCrystalline_iff.mpr rfl
    letI := instCocontinuous_of_bs_3_12 (crysEnd (cbase P hc) hc₀)
    (affinePhi p P g hc).hom ≫
        (completeUnit (cbase P hc)).app (RGammaDelta (cbase P hc) (twistedOver P hc g)) =
      (complete (cbase P hc)).map
        (rawBC (crysEnd (cbase P hc) hc₀)
          (PadicFormalTarget.ofScheme (cbase P hc) g)) := by
  let Q₀ := cbase P hc
  let hc₀ : Q₀.obj.prism.IsCrystalline := Q₀.obj.prism.isCrystalline_iff.mpr rfl
  have hunit : IsIso ((completeUnit Q₀).app (RGammaDelta Q₀ (twistedOver P hc g))) :=
    delta_unit_iso Q₀ hc₀ (twistedOver P hc g)
  unfold affinePhi
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (@IsIso.inv_hom_id _ _ _ _ _ hunit)).trans
    (Category.comp_id _))

end GeneralCrystalline

section GlobalUncompleted

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A}
  (N : AllOrders.Normalized G) (p : Nat.Primes) [Fact p.val.Prime]
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

/-- Paper: Complete Theorem II.3.8.2.1 (clause 7), p. 208, equation (II.3.8.2.4)
(TeX 17233–17239, 17256–17261). Uncompleted-base specialization: for a smooth affine
`A₀`-scheme `X`, the ordinary reduction `X_k` over `S / p` is smooth and affine, and
`(complete Q₀).obj ((ext φ_S).obj (RGammaDelta Q₀ X_k)) ≅ RGammaDelta Q₀ X_k^(1)`
by the same construction as `affinePhi`. -/
def affinePhiGlobal [Smooth f] [IsAffine X] :
    let L := jointOfBridge N
    let N' := L.normalization
    let f' := L.structureMap f
    let Q₀ := crystallineBP p N'
    let g := pullback.snd f' (Spec.map (CommRingCat.ofHom (ordinaryResidue p L.prism)))
    (complete Q₀).obj
        ((ext (crysEnd Q₀ (crystallineBP_isCrystalline p N'))).obj
          (RGammaDelta Q₀ (PadicFormalTarget.ofScheme Q₀ g))) ≅
      RGammaDelta Q₀ (twistedOver Q₀.obj.prism (crystallineBP_isCrystalline p N') g) := by
  let L := jointOfBridge N
  let N' := L.normalization
  let f' := L.structureMap f
  let Q₀ := crystallineBP p N'
  let hc := crystallineBP_isCrystalline p N'
  let g := pullback.snd f' (Spec.map (CommRingCat.ofHom (ordinaryResidue p L.prism)))
  haveI : Smooth f' := (L.smooth_structureMap_iff f).mpr inferInstance
  haveI hgS : Smooth g := inferInstance
  haveI hgA : IsAffine (pullback f' (Spec.map (CommRingCat.ofHom (ordinaryResidue p L.prism)))) :=
    inferInstance
  let φ := crysEnd Q₀ hc
  let Zt := PadicFormalTarget.ofScheme Q₀ g
  letI := instCocontinuous_of_bs_3_12 φ
  have _haff := @crystallineAffine p.val _ Q₀ hc _ g hgS hgA
  have hbc : IsIso ((complete Q₀).map (rawBC φ Zt)) :=
    @CanonicalRawBC.rawBC_crysEnd_isIso p _ Q₀ hc _ g hgS hgA
  have hunit : IsIso ((completeUnit Q₀).app (RGammaDelta Q₀ (twistedOver Q₀.obj.prism hc g))) :=
    delta_unit_iso Q₀ hc (twistedOver Q₀.obj.prism hc g)
  exact @asIso _ _ _ _ ((complete Q₀).map (rawBC φ Zt)) hbc ≪≫
    (@asIso _ _ _ _ ((completeUnit Q₀).app (RGammaDelta Q₀ (twistedOver Q₀.obj.prism hc g))) hunit).symm

/-- Paper: Complete Theorem II.3.8.2.1 (clause 7), p. 208, equation (II.3.8.2.4)
(TeX 17233–17239, 17256–17261). Characterization of `affinePhiGlobal` via the completed
base-change morphism `rawBC` and `completeUnit`. -/
theorem affinePhiGlobal_eq [Smooth f] [IsAffine X] :
    let L := jointOfBridge N
    let N' := L.normalization
    let f' := L.structureMap f
    let Q₀ := crystallineBP p N'
    let hc := crystallineBP_isCrystalline p N'
    let g := pullback.snd f' (Spec.map (CommRingCat.ofHom (ordinaryResidue p L.prism)))
    letI := instCocontinuous_of_bs_3_12 (crysEnd Q₀ hc)
    (affinePhiGlobal N p f).hom ≫
        (completeUnit Q₀).app (RGammaDelta Q₀ (twistedOver Q₀.obj.prism hc g)) =
      (complete Q₀).map (rawBC (crysEnd Q₀ hc) (PadicFormalTarget.ofScheme Q₀ g)) := by
  let L := jointOfBridge N
  let N' := L.normalization
  let f' := L.structureMap f
  let Q₀ := crystallineBP p N'
  let hc := crystallineBP_isCrystalline p N'
  let g := pullback.snd f' (Spec.map (CommRingCat.ofHom (ordinaryResidue p L.prism)))
  have hunit : IsIso ((completeUnit Q₀).app (RGammaDelta Q₀ (twistedOver Q₀.obj.prism hc g))) :=
    delta_unit_iso Q₀ hc (twistedOver Q₀.obj.prism hc g)
  unfold affinePhiGlobal
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (@IsIso.inv_hom_id _ _ _ _ _ hunit)).trans
    (Category.comp_id _))

end GlobalUncompleted

end Masullo.ADIV.PrimeComparison.Prismatic

end
end
