module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsPrimitive_ModP
public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Reduce

/-!
# An almost isomorphism test on the reduced comparison

Paper: Complete I.3.5.3.2, p. 103. BMS Theorem 5.7, p. 47.
Use the cone exchange for the actual reduction functor. The theorem tests
kernel and cokernel on cohomology, without choices of comparison cones.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly

open CategoryTheory CategoryTheory.Pretriangulated DerivedCategory
open TauCeti ModMuBypass
open scoped Pointwise
attribute [local instance] HasDerivedCategory.standard

open CochainComplex Masullo.ADIV.PrimeComparison.FiniteFixed

section
universe u
variable {A : Type u} [CommRing A]

/-- An element kills the kernel and cokernel of a map of modules. -/
@[expose] def killsDefect {M N : ModuleCat.{u} A} (x : A) (f : M ⟶ N) : Prop :=
  (∀ m : M, f m = 0 → x • m = 0) ∧ (∀ n : N, ∃ m : M, f m = x • n)

/-- Transport annihilation of kernel and cokernel across a commuting square. -/
theorem killsDefect.of_square {M N M' N' : ModuleCat.{u} A} {x : A}
    {f : M ⟶ N} {g : M' ⟶ N'} (h : killsDefect x f)
    (a : M ≅ M') (b : N ≅ N') (w : f ≫ b.hom = a.hom ≫ g) :
    killsDefect x g := by
  have ea (m : M) : b.hom (f m) = g (a.hom m) := ConcreteCategory.congr_hom w m
  constructor
  · intro m hm
    apply (ModuleCat.mono_iff_injective a.inv).mp inferInstance
    rw [map_smul, map_zero]
    apply h.1
    apply (ModuleCat.mono_iff_injective b.hom).mp inferInstance
    rw [ea, Iso.inv_hom_id_apply, hm, map_zero]
  · intro n
    obtain ⟨m,hm⟩ := h.2 (b.inv n)
    refine ⟨a.hom m, ?_⟩
    rw [← ea, hm, map_smul, Iso.inv_hom_id_apply]

private theorem cone_smul_zero (T : Triangle (DerivedCategory (ModuleCat.{u} A)))
    (ht : T ∈ distTriang _) (i : ℤ) (x y : A)
    (hi : killsDefect x ((homologyFunctor (ModuleCat.{u} A) (i)).map T.mor₁))
    (hj : killsDefect y ((homologyFunctor (ModuleCat.{u} A) (i+1)).map T.mor₁))
    (m : (homologyFunctor (ModuleCat.{u} A) (i)).obj T.obj₃) :
    (x * y) • m = 0 := by
  let δ := HomologySequence.δ T i (i+1)
  have hz : (homologyFunctor (ModuleCat.{u} A) (i+1)).map T.mor₁ (δ m) = 0 :=
    ConcreteCategory.congr_hom (HomologySequence.δ_comp T ht i (i+1)) m
  obtain ⟨v,hv⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (HomologySequence.exact₃ T ht i (i+1)) (y • m)
      ((map_smul δ.hom _ m).trans (hj.1 _ hz))
  obtain ⟨u,hu⟩ := hi.2 v
  change (homologyFunctor (ModuleCat.{u} A) (i)).map T.mor₂ v = y • m at hv
  rw [mul_smul, ← hv, ← map_smul, ← hu]
  have hw : (homologyFunctor (ModuleCat.{u} A) i).map T.mor₁ ≫
      (homologyFunctor (ModuleCat.{u} A) i).map T.mor₂ = 0 := by
    rw [← Functor.map_comp, comp_distTriang_mor_zero₁₂ _ ht, Functor.map_zero]
  exact ConcreteCategory.congr_hom hw u

/-- Koszul reduction and reduction by the natural-number differential
compute isomorphic objects. -/
private def koszulIsoReduction (q : ℕ) (Z : DerivedCategory (ModuleCat.{u} A)) :
    (koszulMod (q : A)).obj Z ≅ (derivedReduction q).obj Z := by
  have e := koszulMod_triangle (q : A) Z
  rw [Nat.cast_smul_eq_nsmul A] at e
  exact thirdReductionIso q e.choose e.choose_spec.choose e.choose_spec.choose_spec

/-- The product of two annihilators in adjacent degrees kills the cohomology
of the derived reduction of the cone. -/
theorem koszul_cone_smul_zero (q : ℕ) (T : Triangle (DerivedCategory (ModuleCat.{u} A)))
    (ht : T ∈ distTriang _) (i : ℤ) (x y : A)
    (hi : killsDefect x ((homologyFunctor (ModuleCat.{u} A) (i)).map ((derivedReduction q).map T.mor₁)))
    (hj : killsDefect y ((homologyFunctor (ModuleCat.{u} A) (i+1)).map ((derivedReduction q).map T.mor₁)))
    (m : (homologyFunctor (ModuleCat.{u} A) (i)).obj ((koszulMod (q : A)).obj T.obj₃)) :
    (x * y) • m = 0 := by
  obtain ⟨Z,b,d,hk⟩ := distinguished_cocone_triangle ((derivedReduction q).map T.mor₁)
  obtain ⟨e⟩ := reducedConeIso q T ht b d hk
  let v := (homologyFunctor (ModuleCat.{u} A) (i)).mapIso (koszulIsoReduction q T.obj₃ ≪≫ e)
  apply (ModuleCat.mono_iff_injective v.hom).mp inferInstance
  rw [map_smul, map_zero]
  exact cone_smul_zero _ hk i x y hi hj _

end

end Masullo.Foundations.PrismaticSite.AOmega.ConstantsAssembly
