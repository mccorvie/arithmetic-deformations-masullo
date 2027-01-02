module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralRefine

/-!
# Local bijectivity for the one-test formula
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

section Groups

variable {A B C D₀ : AddCommGrpCat.{u}}

private theorem square_apply (f : A ⟶ B) (g : B ⟶ D₀) (a : A ⟶ C) (b : C ⟶ D₀)
    (h : f ≫ g = a ≫ b) (x : A) : g (f x) = b (a x) :=
  ConcreteCategory.congr_hom h x

theorem cohom_bijective {K L : CochainComplex AddCommGrpCat.{u} ℤ} (g : K ⟶ L)
    (hg : QuasiIso g) (n : ℤ) : Function.Bijective ((cohom n).map g) := by
  have := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hg
  exact (ConcreteCategory.bijective_of_isIso ((DerivedCategory.homologyFunctor _ n).map
    (DerivedCategory.Q.map g)))

private theorem chase {U V W : AddCommGrpCat.{u}} (a : A ⟶ B) (b : C ⟶ B) (f : A ⟶ U)
    (g : B ⟶ V) (h : C ⟶ W) (i : U ⟶ V) (j : W ⟶ V) (k : D₀ ⟶ U) (l : D₀ ⟶ W)
    (e₁ : f ≫ i = a ≫ g) (e₂ : b ≫ g = h ≫ j) (e₃ : k ≫ i = l ≫ j)
    (hi : Function.Injective i) (x : A) (y : C) (z : D₀)
    (hx : b y = a x) (hy : h y = l z) : k z = f x := by
  apply hi
  exact (square_apply _ _ _ _ e₃ z).trans ((congrArg j hy.symm).trans
    ((square_apply _ _ _ _ e₂ y).symm.trans ((congrArg g hx).trans
      (square_apply _ _ _ _ e₁ x).symm)))

end Groups

section Rings

variable {A B : CommRingCat.{u}} {a : A ⟶ A} {b : B ⟶ B}

private theorem lift_on (g : A ⟶ B) (h : a ≫ g = g ≫ b)
    (ha : ∀ x, Sharp.modMap p.val a.hom x = x ^ p.val)
    (hb : ∀ x, Sharp.modMap p.val b.hom x = x ^ p.val)
    (hr : IsLeftRegular (p.val : B)) (r : ℕ) (n : ℤ)
    (x : (cohom n).obj (raw A a (p.val ^ r))) (y : (cohom n).obj (functions p A (p.val ^ r)))
    (hy : (cohom n).map (fromFunctions p A a ha (p.val ^ r)) y =
      (cohom n).map (toComplete p A a (p.val ^ r)) x)
    (z : (cohom n).obj ((red (p.val ^ r)).obj (AddCommGrpCat.of (ULift.{u+1} ℤ))))
    (hz : (cohom n).map ((red (p.val ^ r)).map ((sections p).map g)) y =
      (cohom n).map ((red (p.val ^ r)).map (constant p B)) z) :
    (cohom n).map (rawUnit B b (p.val ^ r)) z =
      (cohom n).map (rawMap g h (p.val ^ r)) x := by
  let H := cohom.{u+1} n
  let m := p.val ^ r
  have square {K L M N : CochainComplex AddCommGrpCat.{u+1} ℤ} {f : K ⟶ L} {g : L ⟶ N}
      {a : K ⟶ M} {b : M ⟶ N} (e : f ≫ g = a ≫ b) :
      H.map f ≫ H.map g = H.map a ≫ H.map b :=
    (H.map_comp _ _).symm.trans ((congrArg H.map e).trans (H.map_comp _ _))
  exact chase _ _ _ _ _ _ _ _ _ (square (complete_natural p g h m))
    (square (functions_natural p g h ha hb m)) (square (rawUnit_square p B b hb m))
    (cohom_bijective _ (toComplete_quasi p B b hr r) n).1 x y z hy hz

end Rings

private theorem regular (d : T) (X : 𝒫) : IsLeftRegular (p.val : (Coherent.coefficients p R d).obj X.obj) := by
  let := X.obj.point.delta
  exact Reflection.local_regular (p := p) (Completed.orbit p d X.obj.ring) X.property

/-- Paper: Complete II.3.8.4.1, p. 211. A class on a perfect test
with exact residue sequence comes from the scalar unit after restriction
along a finite punctured arc family of maps of perfect marked prisms. -/
theorem local_surjective (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (X : 𝒫)
    (hX : (residueSequence p ((D).obj X.obj)).ShortExact)
    (r : ℕ) (n : ℤ) (x : (cohom n).obj (raw ((D).obj X.obj) ((φ).app X.obj) (p.val ^ r))) :
    ∃ (ι : Type) (_ : Finite ι) (Y : ι → 𝒫) (f : ∀ i, X ⟶ Y i),
      JointArc p.val (fun i => ((F).map (f i)).hom) ∧
      ∀ i, ∃ z, (cohom n).map (rawUnit ((D).obj (Y i).obj) ((φ).app (Y i).obj) (p.val ^ r)) z =
        (cohom n).map (rawMap ((D).map (f i).hom) ((φ).naturality (f i).hom).symm (p.val ^ r)) x := by
  let U := (D).obj X.obj
  let a := (φ).app X.obj
  obtain ⟨y, hy⟩ := (cohom_bijective _
    (fromFunctions_quasi p U a (test_power p R e X) (regular P e X) hX r) n).2
      ((cohom n).map (toComplete p U a (p.val ^ r)) x)
  have hm : Mono ((p.val ^ r) • 𝟙 ((sections p).obj U)) :=
    (AddCommGrpCat.mono_iff_injective _).mpr
      (section_regular (p.val ^ r) (PrimeSpectrum (ModP U p.val)) (pow_ne_zero r p.property.ne_zero))
  obtain ⟨t, ht⟩ := represent _ _ hm n y
  obtain ⟨ι, hι, Y, f, hf, h⟩ := split_sections P he hp X t
  refine ⟨ι, hι, Y, f, hf, fun i => ?_⟩
  obtain ⟨z, hz⟩ := h i
  obtain ⟨w, hw⟩ := ht _ _ _ hz
  exact ⟨w, lift_on _ ((φ).naturality (f i).hom).symm (test_power p R e X)
    (test_power p R e (Y i)) (regular P e (Y i)) r n x y hy w hw⟩

/-- On a nonempty punctured residue locus constants inject into the
fixed classes. Otherwise the empty family covers. -/
theorem local_injective (he : P.ideal = Ideal.span {e}) (X : 𝒫)
    (hX : (residueSequence p ((D).obj X.obj)).ShortExact) (r : ℕ) (n : ℤ) :
    Function.Injective ((cohom n).map
      (rawUnit ((D).obj X.obj) ((φ).app X.obj) (p.val ^ r))) ∨
    JointArc p.val (fun _ : Empty => RingHom.id ((F).obj X)) := by
  refine (split_constant P he X).imp_left ?_
  rintro ⟨s, hs⟩
  let U := (D).obj X.obj
  let a := (φ).app X.obj
  let m := p.val ^ r
  let H := cohom.{u+1} n
  have h₁ := cohom_bijective _
    (fromFunctions_quasi p U a (test_power p R e X) (regular P e X) hX r) n
  have h₂ := (red m ⋙ H).map_comp (constant p U) s
  rw [hs, CategoryTheory.Functor.map_id] at h₂
  have h₃ : Function.Injective ((red m ⋙ H).map (constant p U)) :=
    Function.LeftInverse.injective (g := (red m ⋙ H).map s)
      (fun x => ConcreteCategory.congr_hom h₂.symm x)
  have h₄ := congrArg H.map (rawUnit_square p U a (test_power p R e X) m)
  erw [H.map_comp, H.map_comp] at h₄
  intro x y hxy
  apply h₃
  apply h₁.1
  exact (square_apply _ _ _ _ h₄ x).symm.trans ((congrArg (H.map (toComplete p U a m)) hxy).trans
    (square_apply _ _ _ _ h₄ y))

end Masullo.Foundations.PrismaticSite.NearbyAssembly.ClosedFibre
