module

public import Masullo.PartI.Chapter3.EtaleFrames.PeriodImage_Boundary

/-!
# Divisibility under projective tests

Paper: Complete I.3.5.3.1, pp. 102–103. Pointwise divisibility in a diagram lifts to a divisible map from any projective diagram. No cancellation hypothesis is needed.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.BEDecalage.Residue

open CategoryTheory Limits HomologicalComplex

variable {R : Type} [CommRing R]

variable {A B D L : SimplexCategory ⥤ ModuleCat.{0} R}

/-- A transformation from a projective object lifts through any termwise
surjective transformation. -/
theorem hom_lift [Projective L] (π : A ⟶ D)
    (hπ : ∀ s, Function.Surjective (π.app s).hom) (x : L ⟶ D) :
    ∃ y : L ⟶ A, y ≫ π = x := by
  have : Epi π := (NatTrans.epi_iff_epi_app _).mpr fun i =>
    (ModuleCat.epi_iff_surjective _).mpr (hπ i)
  exact Projective.factors x π

/-- Pointwise divisibility of an arrow out of a projective. -/
theorem hom_divide [Projective L] (r : R) (g : L ⟶ B)
    (hg : ∀ s (x : L.obj s), ∃ y : B.obj s, r • y = (g.app s).hom x) :
    ∃ y : L ⟶ B, r • y = g := by
  let t := r • 𝟙 B
  let u := pullback.fst t g
  let v := pullback.snd t g
  have hc : u ≫ t = v ≫ g := pullback.condition
  have hv : ∀ s, Function.Surjective (v.app s).hom := by
    intro s x
    obtain ⟨y,hy⟩ := hg s x
    let E := (evaluation _ _).obj s ⋙ forget (ModuleCat.{0} R)
    have sq := (IsPullback.of_hasPullback t g).map E
    obtain ⟨z, -, hz⟩ := Types.exists_of_isPullback sq y x hy
    exact ⟨z,hz⟩
  obtain ⟨i,hi⟩ := hom_lift v hv (𝟙 L)
  refine ⟨i ≫ u, ?_⟩
  have h : (i ≫ u) ≫ t = g := by
    rw [Category.assoc, hc, ← Category.assoc, hi, Category.id_comp]
  change (i ≫ u) ≫ (r • 𝟙 B) = g at h
  rw [Linear.comp_smul, Category.comp_id] at h
  exact h

theorem hom_detect [Projective L] {r : R} {f : A ⟶ B} {π : A ⟶ D}
    (h : ∀ s, Detect r (f.app s) (π.app s)) (x : L ⟶ A) :
    x ≫ π = 0 ↔ ∃ y : L ⟶ B, r • y = x ≫ f := by
  constructor
  · intro hx
    apply hom_divide
    intro s z
    exact (h s ((x.app s).hom z)).mp (ConcreteCategory.congr_hom (NatTrans.congr_app hx s) z)
  · rintro ⟨y,hy⟩
    apply NatTrans.ext
    funext s
    apply ConcreteCategory.hom_ext
    intro z
    exact (h s ((x.app s).hom z)).mpr
      ⟨(y.app s).hom z,ConcreteCategory.congr_hom (NatTrans.congr_app hy s) z⟩
end Masullo.Complete.EInfinity.BEDecalage.Residue
