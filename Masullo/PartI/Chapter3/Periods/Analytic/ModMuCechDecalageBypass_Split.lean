module

public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Degreewise split sequences of mapping cones

Given a morphism between two degreewise split short exact sequences,
take its mapping cone at the three vertices. The resulting sequence
is again split in each degree. The splittings need not commute with
the differentials or with the morphism.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass.SplitCone

open CategoryTheory CategoryTheory.Limits CochainComplex
open HomologicalComplex

variable {A : Type*} [Category* A] [Abelian A]
local notation "K" => CochainComplex A ℤ

private def diag {X Y X' Y' : K} (f : X ⟶ Y) (g : X' ⟶ Y')
    (i : ℤ) (a : X.X (i+1) ⟶ X'.X (i+1)) (b : Y.X i ⟶ Y'.X i) :
    (mappingCone f).X i ⟶ (mappingCone g).X i :=
  (mappingCone.fst f).val.v i (i+1) rfl ≫ a ≫
      (mappingCone.inl g).v (i+1) i (by omega) +
    (mappingCone.snd f).v i i (add_zero i) ≫ b ≫ (mappingCone.inr g).f i

private theorem diag_eq {X Y X' Y' : K} (f : X ⟶ Y) (g : X' ⟶ Y')
    (a : X ⟶ X') (b : Y ⟶ Y') (comm : f ≫ b = a ≫ g) (i : ℤ) :
    (mappingCone.map f g a b comm).f i = diag f g i (a.f (i+1)) (b.f i) := by
  simp [mappingCone.ext_from_iff _ (i+1) i rfl, mappingCone.map, diag]

private theorem diag_comp {X Y X' Y' X'' Y'' : K}
    (f : X ⟶ Y) (g : X' ⟶ Y') (h : X'' ⟶ Y'')
    (i : ℤ) (a : X.X (i+1) ⟶ X'.X (i+1)) (b : Y.X i ⟶ Y'.X i)
    (a' : X'.X (i+1) ⟶ X''.X (i+1)) (b' : Y'.X i ⟶ Y''.X i) :
    diag f g i a b ≫ diag g h i a' b' = diag f h i (a ≫ a') (b ≫ b') := by
  simp [diag, Preadditive.add_comp, Preadditive.comp_add]

private theorem diag_id {X Y : K} (f : X ⟶ Y) (i : ℤ) :
    diag f f i (𝟙 _) (𝟙 _) = 𝟙 _ := by
  simp only [diag, Category.id_comp, mappingCone.id_X]

private theorem diag_add {X Y X' Y' : K} (f : X ⟶ Y) (g : X' ⟶ Y')
    (i : ℤ) (a a' : X.X (i+1) ⟶ X'.X (i+1)) (b b' : Y.X i ⟶ Y'.X i) :
    diag f g i a b + diag f g i a' b' = diag f g i (a+a') (b+b') := by
  simp only [diag, Preadditive.add_comp, Preadditive.comp_add]
  abel

variable {S T : ShortComplex (CochainComplex A ℤ)} (f : S ⟶ T)

/-- Apply the mapping cone to all three vertical maps. -/
@[expose] def sequence : ShortComplex K :=
  ShortComplex.mk (mappingCone.map f.τ₁ f.τ₂ S.f T.f f.comm₁₂)
    (mappingCone.map f.τ₂ f.τ₃ S.g T.g f.comm₂₃) (by
      ext i
      rw [HomologicalComplex.comp_f, diag_eq, diag_eq, diag_comp, ← HomologicalComplex.comp_f,
        ← HomologicalComplex.comp_f, S.zero, T.zero]
      simp [diag])

local notation "E(" i ")" => HomologicalComplex.eval A (ComplexShape.up ℤ) i

/-- The two splittings give a splitting degree by degree, regardless of
whether the given map preserves the splittings. -/
def splitting (a : ∀ i : ℤ, (S.map E(i)).Splitting)
    (b : ∀ i : ℤ, (T.map E(i)).Splitting) (i : ℤ) :
    ((sequence f).map E(i)).Splitting where
  r := diag f.τ₂ f.τ₁ i (a (i+1)).r (b i).r
  s := diag f.τ₃ f.τ₂ i (a (i+1)).s (b i).s
  f_r := by
    dsimp only [ShortComplex.map_f, ShortComplex.map_g, sequence, HomologicalComplex.eval_map]
    rw [diag_eq, diag_comp]
    exact (congrArg₂ (diag f.τ₁ f.τ₁ i) (a (i+1)).f_r (b i).f_r).trans (diag_id _ _)
  s_g := by
    dsimp only [ShortComplex.map_f, ShortComplex.map_g, sequence, HomologicalComplex.eval_map]
    rw [diag_eq, diag_comp]
    exact (congrArg₂ (diag f.τ₃ f.τ₃ i) (a (i+1)).s_g (b i).s_g).trans (diag_id _ _)
  id := by
    dsimp only [ShortComplex.map_f, ShortComplex.map_g, sequence, HomologicalComplex.eval_map]
    rw [diag_eq, diag_eq, diag_comp, diag_comp]
    erw [diag_add f.τ₂ f.τ₂ i]
    exact (congrArg₂ (diag f.τ₂ f.τ₂ i) (a (i+1)).id (b i).id).trans (diag_id _ _)

/-- Multiplication written at each of the three terms, for computation
of the successive cones. -/
@[expose] def scale (p : ℕ) (V : ShortComplex K) : V ⟶ V where
  τ₁ := p • 𝟙 _
  τ₂ := p • 𝟙 _
  τ₃ := p • 𝟙 _
  comm₁₂ := by simp
  comm₂₃ := by simp

/-- The sequence of double cones, first on the arrow, then on the
integer p. -/
@[expose] def reducedSequence (p : ℕ) : ShortComplex K :=
  sequence (scale p (sequence f))

/-- The reduced cones form a short exact sequence if both source and
target sequences are split in each degree. -/
theorem reducedSequence_shortExact (p : ℕ)
    (a : ∀ i : ℤ, (S.map E(i)).Splitting) (b : ∀ i : ℤ, (T.map E(i)).Splitting) :
    (reducedSequence f p).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  exact (splitting (scale p (sequence f)) (splitting f a b) (splitting f a b) i).shortExact

end Masullo.Foundations.PrismaticSite.AOmega.ModMuBypass.SplitCone
