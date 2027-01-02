module

public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Rows

/-!
# Almost comparison of totals from a columnwise comparison

Filter the map itself. Splitting of the total filtration in each degree
allows us to take its cone and the cone of multiplication by p. This
avoids placing either of the two negative shifts in a first quadrant
hypothesis. For a fixed total degree only finitely many columns contribute.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass.Coefficient

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open DerivedCategory (Q)
open StacksDraft.TotalComplexQuasiIso

attribute [local instance] HasDerivedCategory.standard

universe v
variable {R : Type v} [CommRing R] (p : ℕ) (a : ℕ → R)
local notation "cc" => ComplexShape.up ℤ
local notation "B" => HomologicalComplex₂ (ModuleCat R) cc cc
local notation "tot(" f ")" => HomologicalComplex₂.total.map f cc

private theorem trunc_almost {Z Z' : B} (f : Z ⟶ Z') (j : ℤ)
    (h : IsZero (Z.X (j-1))) (h' : IsZero (Z'.X (j-1)))
    (hf : ∀ i, j ≤ i → Almost p a (Q.map (f.f i))) (i : ℤ) (hi : j + 1 ≤ i) :
    Almost p a (Q.map ((bottomTruncMap f j h h').f i)) := by
  have hu := isIso_kernel_ι_bottomProj_f Z j h i (by omega)
  have hv := isIso_kernel_ι_bottomProj_f Z' j h' i (by omega)
  have eq : (bottomTruncMap f j h h').f i ≫ (kernel.ι (bottomProj Z' j h')).f i =
      (kernel.ι (bottomProj Z j h)).f i ≫ f.f i := by
    rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f, bottomTruncMap_ι]
  have left := almost_pre p a (Q.map ((kernel.ι (bottomProj Z j h)).f i))
    _ (Functor.map_isIso _ _) (hf i (by omega))
  have right := almost_post p a _ (Q.map (inv ((kernel.ι (bottomProj Z' j h')).f i)))
    left (Functor.map_isIso _ _)
  rw [← Q.map_comp, ← eq, Q.map_comp, Category.assoc, ← Q.map_comp, IsIso.hom_inv_id,
    Q.map_id, Category.comp_id] at right
  exact right

private theorem far_zero {Z Z' : B} (f : Z ⟶ Z') (j i : ℤ)
    (h : ∀ u v, v < 0 → IsZero ((Z.X u).X v)) (k : ∀ u, u < j → IsZero (Z.X u))
    (h' : ∀ u v, v < 0 → IsZero ((Z'.X u).X v)) (k' : ∀ u, u < j → IsZero (Z'.X u))
    [Z.HasTotal cc] [Z'.HasTotal cc] (hi : i+2 < j) :
    IsZero ((reducedCone p tot(f)).homology i) := by
  apply isZero_homology_of_isZero_X
  simp only [reducedCone, CochainComplex.mappingCone.isZero_X_iff]
  exact ⟨⟨isZero_total_X Z j h k _ (by omega), isZero_total_X Z' j h' k' _ (by omega)⟩,
    ⟨isZero_total_X Z j h k _ (by omega), isZero_total_X Z' j h' k' _ (by omega)⟩⟩

private theorem total_power (d : ℕ) :
    ∀ {Z Z' : B} (f : Z ⟶ Z') (j i : ℤ),
      (∀ u v, v < 0 → IsZero ((Z.X u).X v)) → (∀ u, u < j → IsZero (Z.X u)) →
      (∀ u v, v < 0 → IsZero ((Z'.X u).X v)) → (∀ u, u < j → IsZero (Z'.X u)) →
      ∀ [Z.HasTotal cc] [Z'.HasTotal cc],
      (∀ u, j ≤ u → Almost p a (Q.map (f.f u))) → (i-j+3).toNat ≤ d →
      ∀ n (x : (reducedCone p tot(f)).homology i), a n ^ d • x = 0 := by
  induction d with
  | zero =>
    intro Z Z' f j i h k h' k' _ _ _ hi n x
    exact ModuleCat.isZero_iff_subsingleton.mp
      (far_zero p f j i h k h' k' (by omega)) |>.elim _ _
  | succ d ih =>
    intro Z Z' f j i h k h' k' _ _ hf hi n
    have hz := k (j-1) (by omega)
    have hz' := k' (j-1) (by omega)
    have := hasTotal_kernel_bottomProj Z j hz h k
    have := hasTotal_kernel_bottomProj Z' j hz' h' k'
    have := hasTotal_singleColumn (Z.X j) j
    have := hasTotal_singleColumn (Z'.X j) j
    refine power_step p (totalBottomSESMap f j hz hz') (totalBottomSplitting Z j hz)
      (totalBottomSplitting Z' j hz') i (a n) d ?_ ?_
    · exact ih (bottomTruncMap f j hz hz') (j+1) i (isZero_bottomTrunc_X_X j hz h)
        (isZero_bottomTrunc_X j hz k) (isZero_bottomTrunc_X_X j hz' h')
        (isZero_bottomTrunc_X j hz' k') (trunc_almost p a f j hz hz' hf) (by omega) n
    · exact (almost_map_iff p a _).mp (almost_single p a (f.f j) j (hf j le_rfl)) i n

/-- A morphism of first quadrant double complexes that is an almost
comparison modulo p on every column is one on its total complex. -/
theorem almost_total (hrec : ∀ n, ∃ b, a n = ((p : R) + b * a (n+1)) * a (n+1))
    {Z Z' : B} (f : Z ⟶ Z')
    (h : ∀ u v, v < 0 → IsZero ((Z.X u).X v)) (k : ∀ u, u < 0 → IsZero (Z.X u))
    (h' : ∀ u v, v < 0 → IsZero ((Z'.X u).X v)) (k' : ∀ u, u < 0 → IsZero (Z'.X u))
    [Z.HasTotal cc] [Z'.HasTotal cc] (hf : ∀ u, 0 ≤ u → Almost p a (Q.map (f.f u))) :
    Almost p a (Q.map tot(f)) :=
  almost_map_of_powers p a hrec _ fun i =>
    ⟨(i-0+3).toNat, total_power p a _ f 0 i h k h' k' hf le_rfl⟩

end Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass.Coefficient
