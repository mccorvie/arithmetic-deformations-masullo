module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralClasses
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesArcTopology_Constants
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.SharpSections
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.MarkedUniversal

/-!
# Splitting fixed sections on finite families

We pass from locally constant functions on the Laurent closed fibre to
locally constant functions on the punctured completed prism residue.
The finite covering family is then refined by perfect marked prisms.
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

private theorem refine (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (X : 𝒫)
    {S : CommRingCat.{u}} (g : (F).obj X ⟶ S) :
    ∃ (Y : 𝒫) (f : X ⟶ Y) (b : S ⟶ (F).obj Y), IsArcAt p.val b.hom ∧
      (F).map f = g ≫ b := by
  obtain ⟨Y, b, hb, hw, hy⟩ := MarkedCover.refine_under P hp ((perfectMarking p R).app X ≫ g)
  obtain ⟨f, hf, _⟩ := MarkedCover.lift hp hy (g ≫ b) ((Category.assoc _ _ _).symm.trans hw)
  exact ⟨Y, f, b, hb, hf⟩

private theorem atTest_constant (he : P.ideal = Ideal.span {e}) (X : 𝒫)
    (z : ULift.{u+1} (ZMod 0)) :
    Sharp.atTest he (ULift.{u+1} (ZMod 0)) X (LocallyConstant.const _ z) =
      LocallyConstant.const _ z := by
  let L := ULift.{u+1} (ZMod 0)
  let n : ℤ := z.down
  have hn : (n : L) = z := by
    apply ULift.ext
    exact (map_intCast (ULift.ringEquiv : L ≃+* ZMod 0) n).trans Int.cast_id
  rw [← hn]
  exact ((congrArg (Sharp.atTest he L X) (map_intCast (LocallyConstant.constRingHom
    (X := PrimeSpectrum ((Sharp.tilt p R e).obj X)) (Y := L)) n)).trans
    (map_intCast (Sharp.atTest he L X) n)).trans (map_intCast
      (LocallyConstant.constRingHom (X := PrimeSpectrum ((Sharp.untilt p R).obj X)) (Y := L)) n).symm

private theorem restrict_constant (he : P.ideal = Ideal.span {e})
    (X Y : 𝒫) (f : X ⟶ Y) (t : (sections p).obj ((D).obj X.obj))
    (z : ULift.{u+1} (ZMod 0))
    (ht : ∀ y, Sharp.atTest he (ULift.{u+1} (ZMod 0)) X t
      (PrimeSpectrum.comap ((Sharp.untilt p R).map f).hom y) = z) :
    (sections p).map ((D).map f.hom) t = constant p ((D).obj Y.obj) z := by
  let L := ULift.{u+1} (ZMod 0)
  apply (Sharp.atTest he L Y).injective
  refine (ConcreteCategory.congr_hom ((Sharp.onTests he L).hom.naturality f) t).trans ?_
  exact (LocallyConstant.ext ht).trans (atTest_constant P he Y z).symm

/-- Paper: Complete II.3.8.4.1, p. 211. Split an integer-valued section
of the Laurent closed fibre over a finite family of actual perfect tests.
With empty generic locus the family can be empty. -/
theorem split_sections (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (X : 𝒫)
    (t : (sections p).obj ((D).obj X.obj)) :
    ∃ (ι : Type) (_ : Finite ι) (Y : ι → 𝒫) (f : ∀ i, X ⟶ Y i),
      JointArc p.val (fun i => ((F).map (f i)).hom) ∧
      ∀ i, ∃ z, (sections p).map ((D).map (f i).hom) t =
        constant p ((D).obj (Y i).obj) z := by
  let L := ULift.{u+1} (ZMod 0)
  let s := Sharp.atTest he L X t
  obtain ⟨ι, hι, S, g, y, hg, h⟩ :=
    exists_constant_family (p := p.val) (R := (F).obj X) s
  choose Y f b hb hf using fun i => refine P hp X (g i)
  refine ⟨ι, hι, Y, f, ?_, fun i => ⟨s (y i), ?_⟩⟩
  · refine (hg.bind (κ := fun _ => Unit) (g := fun i _ => (b i).hom)
      fun i => (jointArc_single _).mpr (hb i)).of_factor fun i => ?_
    refine ⟨i.1, RingHom.id _, ?_⟩
    rw [hf]
    rfl
  · apply restrict_constant P he X (Y i) (f i) t
    intro z
    change s (PrimeSpectrum.comap ((Big.punctured p.val).map ((F).map (f i))).hom z) = _
    rw [hf, Functor.map_comp]
    exact h i (PrimeSpectrum.comap ((Big.punctured p.val).map (b i)).hom z)

/-- Either the scalar inclusion splits or the residue is covered by the empty family. -/
theorem split_constant (he : P.ideal = Ideal.span {e}) (X : 𝒫) :
    (∃ s, constant p ((D).obj X.obj) ≫ s = 𝟙 _) ∨
      JointArc p.val (fun _ : Empty => RingHom.id ((F).obj X)) := by
  let L := ULift.{u+1} (ZMod 0)
  cases isEmpty_or_nonempty (PrimeSpectrum ((Sharp.untilt p R).obj X)) with
  | inl h =>
    obtain ⟨ι, _, S, g, y, hg, _⟩ := exists_constant_family (p := p.val) (R := (F).obj X)
      (LocallyConstant.const _ (0 : L))
    exact Or.inr (hg.of_factor fun i => False.elim (h.false (y i)))
  | inr h =>
    obtain ⟨x⟩ := h
    let s : (sections p).obj ((D).obj X.obj) ⟶ AddCommGrpCat.of (ULift.{u+1} ℤ) :=
      AddCommGrpCat.ofHom (((LocallyConstant.evalRingHom (Y := L) x).comp
        (Sharp.atTest he L X).toRingHom).toAddMonoidHom)
    exact Or.inl ⟨s, AddCommGrpCat.ext fun z =>
      DFunLike.congr_fun (atTest_constant P he X z) x⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.ClosedFibre
