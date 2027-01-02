module

public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Cone

/-!
# The positive cohomology test

When a map from a degree-zero complex induces an isomorphism in
nonpositive degrees, two tests on the higher cohomology of the target
suffice. The fractional scalars have to annihilate both its quotient
modulo p and its p-torsion.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass.Coefficient

open CategoryTheory CategoryTheory.Limits Pretriangulated DerivedCategory CochainComplex

attribute [local instance] HasDerivedCategory.standard
universe v
variable {R : Type v} [CommRing R] (p : ℕ) (a : ℕ → R)

local notation "H" i:max => DerivedCategory.homologyFunctor (ModuleCat R) i

/-- The two cohomological conditions needed for reduction modulo p. -/
@[expose] def AlmostGroup (G : (ModuleCat.{v} R)) : Prop :=
  (∀ n (x : G), ∃ y : G, a n • x = p • y) ∧
    (∀ n (x : G), p • x = 0 → a n • x = 0)

/-- The two conditions are invariant under linear isomorphism. -/
theorem AlmostGroup.of_iso {G L : (ModuleCat.{v} R)} (e : G ≅ L) (h : AlmostGroup p a L) :
    AlmostGroup p a G := by
  constructor
  · intro n x
    obtain ⟨y, hy⟩ := h.1 n (e.hom x)
    refine ⟨e.inv y, ?_⟩
    apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
    rw [map_smul, map_nsmul, hy, ← ConcreteCategory.comp_apply, e.inv_hom_id]
    rfl
  · intro n x hx
    apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
    rw [map_smul, map_zero]
    exact h.2 n _ (by rw [← map_nsmul, hx, map_zero])

private theorem positive_triangle (T : Triangle (DerivedCategory (ModuleCat.{v} R))) (ht : T ∈ distTriang _)
    (hq : ∀ i : ℤ, i ≤ 0 → IsIso ((H i).map T.mor₁))
    (hz : ∀ i : ℤ, 0 < i → IsZero ((H i).obj T.obj₁))
    (hg : ∀ i : ℤ, 0 < i → AlmostGroup p a ((H i).obj T.obj₂))
    (i : ℤ) : AlmostGroup p a ((H i).obj T.obj₃) := by
  have hm : Mono ((H (i+1)).map T.mor₁) := by
    rcases le_or_gt (i+1) 0 with h|h
    · have := hq _ h
      infer_instance
    · exact (hz _ h).mono _
  have he : Epi ((H i).map T.mor₂) :=
    (HomologySequence.epi_homologyMap_mor₂_iff T ht i (i+1)).mpr
      ((HomologySequence.mono_homologyMap_mor₁_iff T ht i (i+1)).mp hm)
  rcases le_or_gt i 0 with hi|hi
  · have := hq _ hi
    have h0 := (HomologySequence.epi_homologyMap_mor₁_iff T ht i).mp inferInstance
    have hz' : IsZero ((H i).obj T.obj₃) := by
      rw [IsZero.iff_id_eq_zero, ← cancel_epi ((H i).map T.mor₂), h0, zero_comp, zero_comp]
    have := ModuleCat.isZero_iff_subsingleton.mp hz'
    exact ⟨fun _ _ => ⟨0, Subsingleton.elim _ _⟩, fun _ _ _ => Subsingleton.elim _ _⟩
  · have hi' : Mono ((H i).map T.mor₂) :=
      (HomologySequence.mono_homologyMap_mor₂_iff T ht i).mpr ((hz _ hi).eq_of_src _ _)
    have : IsIso ((H i).map T.mor₂) := isIso_of_mono_of_epi _
    exact AlmostGroup.of_iso p a (asIso ((H i).map T.mor₂)).symm (hg _ hi)

private theorem reduced_killed (C B : DerivedCategory (ModuleCat.{v} R)) (u : C ⟶ B)
    (w : B ⟶ C⟦(1 : ℤ)⟧)
    (ht : Triangle.mk (p • 𝟙 C) u w ∈ distTriang _)
    (hg : ∀ i, AlmostGroup p a ((H i).obj C)) (i : ℤ) (n : ℕ) (x : (H i).obj B) :
    a n ^ 2 • x = 0 := by
  let T := Triangle.mk (p • 𝟙 C) u w
  let d := HomologySequence.δ T i (i+1)
  have hδ : p • d x = 0 := by
    have he := HomologySequence.δ_comp T ht i (i+1)
    change d ≫ (H (i+1)).map (p • 𝟙 C) = 0 at he
    rw [show (H (i+1)).map (p • 𝟙 C) = p • 𝟙 ((H (i+1)).obj C) by
      rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]] at he
    exact ConcreteCategory.congr_hom he x
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (HomologySequence.exact₃ T ht i (i+1)) (a n • x)
      ((map_smul d.hom _ x).trans ((hg _).2 n _ hδ))
  change (H i).map u y = a n • x at hy
  obtain ⟨z,hz⟩ := (hg i).1 n y
  rw [sq, mul_smul, ← hy, ← map_smul, hz]
  have hc := congrArg (H i).map (comp_distTriang_mor_zero₁₂ T ht)
  rw [Functor.map_comp, Functor.map_zero] at hc
  change (H i).map (p • 𝟙 C) ≫ (H i).map u = 0 at hc
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id] at hc
  exact ConcreteCategory.congr_hom hc z

/-- Reduction of the comparison for a resolution to higher cohomology. -/
theorem almost_map_of_positive
    (hrec : ∀ n, ∃ b, a n = ((p : R) + b * a (n+1)) * a (n+1))
    {K L : CochainComplex (ModuleCat.{v} R) ℤ} (f : K ⟶ L)
    (hq : ∀ i : ℤ, i ≤ 0 → QuasiIsoAt f i)
    (hz : ∀ i : ℤ, 0 < i → IsZero (K.homology i))
    (hg : ∀ i : ℤ, 0 < i → AlmostGroup p a (L.homology i)) :
    Almost p a (Q.map f) := by
  let T := Q.mapTriangle.obj (mappingCone.triangle f)
  let C := mappingCone f
  have hC : ∀ i, AlmostGroup p a ((H i).obj (Q.obj C)) := by
    refine positive_triangle p a T (mappingCone_triangle_distinguished f) ?_ ?_ ?_
    · intro i hi
      exact (NatIso.isIso_map_iff (homologyFunctorFactors (ModuleCat.{v} R) i) f).mpr
        ((quasiIsoAt_iff_isIso_homologyMap f i).mp (hq i hi))
    · exact fun i hi => (hz i hi).of_iso ((homologyFunctorFactors (ModuleCat.{v} R) i).app K)
    · exact fun i hi => AlmostGroup.of_iso p a ((homologyFunctorFactors (ModuleCat.{v} R) i).app L) (hg i hi)
  refine almost_map_of_powers p a hrec f fun i => ⟨2, fun n x => ?_⟩
  let S := Q.mapTriangle.obj (mappingCone.triangle (p • 𝟙 C))
  have hS : Triangle.mk (p • 𝟙 (Q.obj C)) S.mor₂ S.mor₃ ∈ distTriang _ := by
    rw [← Q.map_id, ← Q.map_nsmul]
    exact mappingCone_triangle_distinguished _
  let e := (homologyFunctorFactors (ModuleCat.{v} R) i).app (reducedCone p f)
  apply (ModuleCat.mono_iff_injective e.inv).mp inferInstance
  rw [map_smul, map_zero]
  exact reduced_killed p a _ _ _ _ hS hC i n _
