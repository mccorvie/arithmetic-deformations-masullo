module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.CechCriterion
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.SiteNerve
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.FlatChange
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.FlatTerms
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.SmoothFlat
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.SmoothCokernels
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Flat.Stability

/-! Complete II.3.8.2.5, p. 208. For a map of crystalline prisms and a smooth
algebra R over the residue ring of the source, Čech–Alexander diagrams of R and
of its base change, and a map between them which computes derived base change
after p-completion. -/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CechPair

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Simplicial TauCeti
open Masullo.ADIV.Interpolation.CrystallinePullback EtaleModel FlatCokernels DerivedCriterion
open Masullo.Foundations.PrismaticSite PrismaticPoints CechCochains SectionModels
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

local notation "emb" => ComplexShape.embeddingUpNat

section Algebra

variable {p : Nat.Primes} [Fact p.val.Prime] {T S : Type u} [CommRing T] [CommRing S]
    [DeltaRing p.val T] [DeltaRing p.val S] {H : Ideal T} {K : Ideal S}

private theorem tensor_regular (hH : H = Ideal.span {(p.val : T)}) (b : T →+* S)
    (hS : IsRegular (p.val : S)) (C : CommAlgCat.{u} T) (hC : IsRegular (p.val : C))
    (hF : Module.Flat (T ⧸ H) (Fibre H C)) :
    letI := b.toAlgebra; IsRegular (p.val : S ⊗[T] C) := by
  let := b.toAlgebra
  subst hH
  let H := Ideal.span {(p.val : T)}
  let := ((algebraMap (T ⧸ H) (Fibre H C)).comp (Ideal.Quotient.mk H)).toAlgebra
  have : IsScalarTower T (T ⧸ H) (Fibre H C) := .of_algebraMap_eq' rfl
  obtain ⟨g, _, hg⟩ := scalar_baseChange (k := T) (k' := T ⧸ H) (proj H C)
    (TensorModel.quotient_pushout (algebraMap T C) H _ rfl).flip
  have : Module.Flat (T ⧸ H) ((T ⧸ H) ⊗[T] C) := Module.Flat.of_linearEquiv hg.equiv
  have hz (A : Type u) [CommRing A] [Algebra T A] (z : A) : (p.val : T) • z = (p.val : A) * z := by
    rw [Algebra.smul_def, map_natCast]
  have hS' : IsSMulRegular S (p.val : T) := fun x y h =>
    hS.left ((hz S x).symm.trans (h.trans (hz S y)))
  have hC' : IsSMulRegular C (p.val : T) := fun x y h =>
    hC.left ((hz C x).symm.trans (h.trans (hz C y)))
  have h := FlatTerms.regular_tensor (r := (p.val : T)) hS' hC'
  have hl : IsLeftRegular (p.val : S ⊗[T] C) := fun x y hxy =>
    h ((hz _ x).trans (Eq.trans hxy (hz _ y).symm))
  exact ⟨hl, fun x y hxy => hl (by simpa only [mul_comm] using hxy)⟩

end Algebra

variable {p : Nat.Primes} [Fact p.val.Prime] {P Q : BP.{u} p.val} (f : P ⟶ Q)

/-- Paper: Complete Theorem II.3.8.2.1, display (II.3.8.2.4), p. 208. A pair of
Čech–Alexander diagrams for a smooth algebra and its base change along a map of
crystalline prisms, with a map between them over the change of coefficients
whose transpose is orthogonal to the derived p-complete objects. -/
theorem exists_pair (hP : P.obj.prism.IsCrystalline) (hQ : Q.obj.prism.IsCrystalline)
    (R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal))
    [Algebra.Smooth (P.obj.carrier ⧸ P.obj.prism.ideal) R] :
    ∃ (Y : CommAlgCat.{u} (Q.obj.carrier ⧸ Q.obj.prism.ideal)) (u : R →+* Y) (_ : IsTwist f u)
      (E : RelativeCech p R) (E' : RelativeCech p Y) (j : Lift f u E E'),
      ∀ Z : DerivedCategory (ModuleCat.{u + 1} Q.obj.carrier),
        IsDerivedCompleteAt Z (p.val : Q.obj.carrier) →
        Function.Bijective (fun k : DerivedCategory.Q.obj ((cech E'.rings).extend emb) ⟶ Z =>
          derivedTranspose f.hom.toRingHom (extendAfter (res f.hom.toRingHom)
            (cechMap f.hom.toRingHom j.map j.base j.natural)) ≫ k) := by
  let T := P.obj.carrier
  let S := Q.obj.carrier
  let H := P.obj.prism.ideal
  let K := Q.obj.prism.ideal
  let b : T →+* S := f.hom.toRingHom
  have hH : H = Ideal.span {(p.val : T)} := P.obj.prism.isCrystalline_iff.mp hP
  have hK : K = Ideal.span {(p.val : S)} := Q.obj.prism.isCrystalline_iff.mp hQ
  let ρ : T ⧸ H →+* S ⧸ K := residueMap f
  let := ρ.toAlgebra
  let Y := CommAlgCat.of (S ⧸ K) ((S ⧸ K) ⊗[T ⧸ H] R)
  have : Algebra.Smooth (S ⧸ K) Y := inferInstanceAs (Algebra.Smooth (S ⧸ K) ((S ⧸ K) ⊗[T ⧸ H] R))
  obtain ⟨F⟩ := Change.of_tensor (p := p) f.hom.isDeltaMap f.hom.map_ideal_eq ρ (fun _ => rfl) R Y
    AlgEquiv.refl
  obtain ⟨s, D, hs, hD⟩ := SmoothFlat.flat_family p hP R
  obtain ⟨s', D', hs', hD'⟩ := SmoothFlat.flat_family p hQ Y
  have hr (a) : IsRegular (p.val : (D.atDeg a).ring) := EtaleModel.regular hH (D.atDeg a).point
  obtain ⟨E₁, i, hi, hn, hE⟩ := TensorModel.exists_family F hK D fun a =>
    tensor_regular hH b hQ.isRegular_natCast _ (hr a) (hD a)
  obtain ⟨θ, hθ, hq⟩ := E₁.comparison_map D' (fibre K)
  let E := D.toCech hs
  let E' := D'.toCech hs'
  let j : Lift f F.u E E' :=
    { map := fun a => (θ.app a).hom.toRingHom.comp (i a)
      base := fun a => ((hi a).post (hθ a)).1
      delta := fun a => ((hi a).post (hθ a)).2.1
      mark := fun a => ((hi a).post (hθ a)).2.2
      natural := fun {a c} φ x => by
        refine (congrArg (θ.app c).hom (RingHom.congr_fun (hn φ) x)).trans ?_
        exact congrArg (fun g => g.hom (i a x)) (θ.naturality φ) }
  refine ⟨Y, F.u, ?_, E, E', j, fun Z hZ => ?_⟩
  · exact (TensorModel.residue_pushout F).op.map Scheme.Spec
  refine cech_bijective F hH hK hP.isRegular_natCast.mem_nonZeroDivisors
    hQ.isRegular_natCast.mem_nonZeroDivisors hr
    (fun a => EtaleModel.regular hK (D'.atDeg a).point) (flat_smooth hP R D hD) i
    (fun a => (hi a).1) (fun φ x => RingHom.congr_fun (hn φ) x)
    (fun a => fibre_isPushout F _ _ (i a) (hi a) (hE a)) θ hq _ ?_ hZ
  ext n x
  rfl

end Masullo.ADIV.PrimeComparison.CechPair
