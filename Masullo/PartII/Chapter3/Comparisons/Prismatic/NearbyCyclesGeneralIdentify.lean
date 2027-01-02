module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralSoluble
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralSeparated

/-!
# Identifying the normalized comparison on a test with exact residue sequence
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.ClosedFibre

open CategoryTheory Category Limits Opposite TauCeti
open Masullo.ADIV.Interpolation.NearbyCycles Descent Generic LiftConstants ArcTopology

attribute [local instance] HasDerivedCategory.standard

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    (P : Prism p.val T) {R : CommAlgCat.{u} (T ⧸ P.ideal)} {e : T}
local notation "𝒫" => ObjectProperty.FullSubcategory (Reflection.tests p R)
local notation "F" => perfectResidue p R
local notation "D" => Coherent.coefficients p R e
local notation "φ" => Coherent.operation p R e


private theorem sharp_constant (he : P.ideal = Ideal.span {e}) (X : 𝒫)
    {m : ℕ} (z : ULift.{u+1} (ZMod m)) :
    Sharp.atTest he (ULift.{u+1} (ZMod m)) X (LocallyConstant.const _ z) =
      LocallyConstant.const _ z := by
  let L := ULift.{u+1} (ZMod m)
  obtain ⟨n, hn⟩ := ZMod.intCast_surjective z.down
  have hz : (n : L) = z := ULift.ext
    ((map_intCast (ULift.ringEquiv : L ≃+* ZMod m) n).trans hn)
  rw [← hz]
  exact ((congrArg (Sharp.atTest he L X) (map_intCast (LocallyConstant.constRingHom
    (X := PrimeSpectrum ((Sharp.tilt p R e).obj X)) (Y := L)) n)).trans
    (map_intCast (Sharp.atTest he L X) n)).trans (map_intCast
      (LocallyConstant.constRingHom (X := PrimeSpectrum ((Sharp.untilt p R).obj X)) (Y := L)) n).symm

private theorem pushed (he : P.ideal = Ideal.span {e}) {X Y : 𝒫}
    (f : X ⟶ Y) (t : (sections p).obj ((D).obj X.obj)) (z : ULift.{u+1} ℤ)
    (ht : (sections p).map ((D).map f.hom) t = constant p ((D).obj Y.obj) z)
    {m : ℕ} (k : ULift.{u+1} ℤ → ULift.{u+1} (ZMod m)) :
    (PerfectChart.functions p.val m).map ((F).map f).op.op
        (Sharp.atTest he (ULift.{u+1} (ZMod m)) X (LocallyConstant.map k t)) =
      LocallyConstant.const _ (k z) := by
  let L := ULift.{u+1} (ZMod m)
  have h := ConcreteCategory.congr_hom ((Sharp.onTests he L).hom.naturality f)
    (LocallyConstant.map k t)
  refine h.symm.trans ?_
  exact (congrArg (Sharp.atTest he L Y)
    (congrArg (LocallyConstant.map k) ht)).trans (sharp_constant P he Y (k z))

local notation:max "m₀" r:arg => (Subtype.val p) ^ (r : ℕ)
local notation:max "U₀" X:arg => Functor.obj (D) (ObjectProperty.FullSubcategory.obj X)
local notation:max "a₀" X:arg => NatTrans.app (φ) (ObjectProperty.FullSubcategory.obj X)

private theorem regular_on (e : T) (X : 𝒫) : IsLeftRegular (p.val : (Coherent.coefficients p R e).obj X.obj) := by
  let := X.obj.point.delta
  exact Reflection.local_regular (p := p) (Completed.orbit p e X.obj.ring) X.property

/-- If, whenever a fixed class restricts to a scalar, its proposed
image also restricts to that scalar, the map is bijective. -/
theorem normalized_bijective (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (X : 𝒫)
    (hX : (residueSequence p (U₀ X)).ShortExact) (r : ℕ)
    (i : (cohom 0).obj ((red (m₀ r)).obj (AddCommGrpCat.of (ULift.{u+1} ℤ))) ≅
      AddCommGrpCat.of (ULift.{u+1} (ZMod (m₀ r))))
    (g : (cohom 0).obj (raw (U₀ X) (a₀ X) (m₀ r)) ⟶
      (PerfectChart.functions p.val (m₀ r)).obj (op (op ((F).obj X))))
    (hg : ∀ (Y : 𝒫) (f : X ⟶ Y) w z,
      let b := (cohom 0).map (rawMap ((D).map f.hom) ((φ).naturality f.hom).symm (m₀ r))
      b w = b ((cohom 0).map (rawUnit (U₀ X) (a₀ X) (m₀ r)) z) →
        (PerfectChart.functions p.val (m₀ r)).map ((F).map f).op.op (g w) =
          LocallyConstant.const _ (i.hom z)) :
    Function.Bijective g := by
  let L := ULift.{u+1} (ZMod (m₀ r))
  let j := Sharp.atTest he L X
  let u := solubleIso (a₀ X) (test_power p R e X) (regular_on P e X) hX r 0
  let k := fun z : ULift.{u+1} ℤ => i.hom (scalarClass (m₀ r) _ z)
  have h : Function.Bijective (j.symm ∘ g ∘ u.hom) := by
    refine functions_bijective (m₀ r) (PrimeSpectrum ((Sharp.tilt p R e).obj X)) i _ ?_
    intro t
    obtain ⟨ι, hι, Y, f, hf, h⟩ := split_sections P he hp X t
    apply j.injective
    refine (j.apply_symm_apply _).trans ?_
    refine PerfectChart.joint_ext p.val (m₀ r) (fun q => (F).map (f q)) hf _ _ fun q => ?_
    obtain ⟨z, hz⟩ := h q
    refine Eq.trans ?_ (pushed P he (f q) t z hz k).symm
    exact hg (Y q) (f q) _ _ (soluble_constant (test_power p R e X)
      (regular_on P e X) hX _ ((φ).naturality (f q).hom).symm
      (test_power p R e (Y q)) (regular_on P e (Y q)) r t z hz)
  have h₁ := j.bijective.comp h
  have h₂ := h₁.comp (ConcreteCategory.bijective_of_isIso u.inv)
  have eq : j ∘ (j.symm ∘ g ∘ u.hom) ∘ u.inv = ⇑g := by
    funext w
    exact (j.apply_symm_apply _).trans (congrArg g (ConcreteCategory.congr_hom u.inv_hom_id w))
  exact eq ▸ h₂

end Masullo.Foundations.PrismaticSite.NearbyAssembly.ClosedFibre
