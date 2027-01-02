module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.Simplex
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFiniteComparison.SimplexEdges

/-!
# Resolution coordinates for the simplex comparison

Paper: Complete, II.3.8.2.1, pp. 208–209. The common degreewise coproduct
identifies the two totalizations, including the horizontal sign and both
augmentations. Keep these additional imports local to the comparison.
-/

noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Finite

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂ Preadditive
attribute [local instance] AffineCris.cochainSigns

universe u
variable {C : Type u} [SmallCategory C] {R : Type u} [CommRing R]

local notation "p₁" => CategoryTheory.Prod.fst C SimplexCategory
local notation "upN" => ComplexShape.up ℕ
local notation "ranC" => Functor.mapHomologicalComplex (Functor.ran p₁) upN

/-- Coordinates of both resolution edges in the common first-quadrant total. -/
public theorem simplexResolution_edges {D : C × SimplexCategory ⥤ ModuleCat.{u} R}
    (J : InjectiveResolution D) :
    ∃ w : (simplexResolution J).1 ≅ SimplexEdges.L.obj J.cocomplex,
      (simplexResolution J).2.1.val ≫ w.hom =
        SimplexEdges.a (X := (ranC).obj J.cocomplex)
          ((NatTrans.mapHomologicalComplex (p₁).ranCounit upN).app J.cocomplex) ∧
      (simplexResolution J).2.2.val ≫ w.hom = SimplexEdges.j J.ι := by
  let B := SimplexEdges.bicomplex J.cocomplex
  let T := (simplexResolution J).1
  obtain ⟨ι, uni, diff, left, right⟩ := simplexResolution_summands J
  let a (n : ℕ) : (B.total upN).X n ⟶ T.X n :=
    B.totalDesc (fun p q h => ι p q n h)
  have ha (p q n : ℕ) (h : p + q = n) :
      B.ιTotal upN p q n h ≫ a n = ι p q n h :=
    B.ι_totalDesc (c₁₂ := upN) (i₁₂ := n) (fun p q h => ι p q n h) p q h
  have ia (n : ℕ) : IsIso (a n) := by
    obtain ⟨b, hb, _⟩ := uni n ((B.total upN).X n) (fun p q h => B.ιTotal upN p q n h)
    refine ⟨b, ?_, ?_⟩
    · apply HomologicalComplex₂.total.hom_ext
      intro p q h
      erw [← Category.assoc, ha, Category.comp_id]
      exact hb p q h
    · apply (uni n (T.X n) (fun p q h => ι p q n h)).unique
      · intro p q h
        erw [← Category.assoc, hb]
        exact ha p q n h
      · intro p q h
        exact Category.comp_id _
  have chain (n : ℕ) : a n ≫ T.d n (n+1) = (B.total upN).d n (n+1) ≫ a (n+1) := by
    apply HomologicalComplex₂.total.hom_ext
    intro p q h
    have h₀ : p + q = n := h
    have h₁ : p + 1 + q = n + 1 := by omega
    have h₂ : p + (q + 1) = n + 1 := by omega
    erw [← Category.assoc, ha, diff p q n h₀ h₁ h₂, ← Category.assoc,
      SimplexEdges.summand_d B p q n h₀ h₁ h₂, add_comp,
      Linear.units_smul_comp, Category.assoc, Category.assoc, ha, ha]
    rfl
  let w : B.total upN ≅ T :=
    HomologicalComplex.Hom.isoOfComponents (fun n => asIso (a n)) (fun n m (h : n + 1 = m) => by
      subst m
      exact chain n)
  refine ⟨w.symm, ?_, ?_⟩
  · apply (cancel_mono w.hom).mp
    erw [Category.assoc, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id]
    ext n : 1
    erw [left, comp_f, SimplexEdges.a_f]
    exact (congrArg (_ ≫ ·) (ha n 0 n rfl).symm).trans (Category.assoc _ _ _).symm
  · apply (cancel_mono w.hom).mp
    erw [Category.assoc, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id]
    ext n : 1
    erw [right, comp_f, SimplexEdges.j_f]
    exact (congrArg (_ ≫ ·) (ha 0 n n (Nat.zero_add _)).symm).trans (Category.assoc _ _ _).symm

end Masullo.ADIV.PrimeComparison.CrystallineTower.Finite
