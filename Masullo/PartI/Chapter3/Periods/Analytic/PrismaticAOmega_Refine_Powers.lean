module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_Refine_Projection
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# Fibre products of towers within the site

Paper: Complete I.3.5.3.1, pp. 102–103. The ambient pro-category has finite limits. Repeatedly form the actual pullback, using stability and closure to stay in the site and keep the property of the projection.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech

open CategoryTheory CategoryTheory.Limits Opposite Stacks.CechSite

open ProEtale MorphismProperty

variable {C : Type 1} [Category.{0} C] (S : Data C)
local notation "Sites" => ObjectProperty.FullSubcategory (objects S)

variable [HasFiniteLimits C]
private theorem binary (G : FibreProducts S)
    (P : MorphismProperty (Pro C)) [P.IsStableUnderBaseChange] [P.IsStableUnderComposition]
    (hP : P ≤ IsProEtale S)
    {U : Sites} (A B : Over U)
    (ha : P A.hom.hom) (hb : P B.hom.hom) :
    ∃ c : BinaryFan A B, Nonempty (IsLimit c) ∧ P c.pt.hom.hom := by
  let f := A.hom
  let g := B.hom
  have he := P.pullback_snd _ g.hom ha
  let W : Sites := ⟨_, G.closure.mem S _ (hP _ he) B.left.property⟩
  let r : W ⟶ A.left := ObjectProperty.homMk (pullback.fst f.hom g.hom)
  let s : W ⟶ B.left := ObjectProperty.homMk (pullback.snd f.hom g.hom)
  have h : IsPullback ((objects S).ι.map r) ((objects S).ι.map s)
      ((objects S).ι.map f) ((objects S).ι.map g) :=
    IsPullback.of_hasPullback f.hom g.hom
  have sq : IsPullback r s f g := IsPullback.of_map (objects S).ι ((objects S).hom_ext h.w) h
  exact ⟨pullbackConeEquivBinaryFan.functor.obj sq.cone,
    ⟨sq.isLimit.pullbackConeEquivBinaryFanFunctor⟩,
    P.comp_mem _ _ (P.pullback_fst _ _ hb) ha⟩

theorem product_in_site (G : FibreProducts S)
    (P : MorphismProperty (Pro C)) [P.IsStableUnderBaseChange] [P.IsStableUnderComposition]
    (hP : P ≤ IsProEtale S)
    {U : Sites} (n : ℕ)
    (A : Fin (n+1) → Over U) (h : ∀ i, P (A i).hom.hom) :
    ∃ c : Fan A, Nonempty (IsLimit c) ∧ P c.pt.hom.hom := by
  induction n with
  | zero =>
    have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
    exact ⟨_, ⟨(limitConeOfUnique A).isLimit⟩, h _⟩
  | succ n ih =>
    obtain ⟨t, ⟨ht⟩, h₁⟩ := ih (fun i => A i.succ) (fun i => h i.succ)
    obtain ⟨c, ⟨hc⟩, h₂⟩ := binary S G P hP (A 0) t.pt (h 0) h₁
    exact ⟨_, ⟨extendFanIsLimit A ht hc⟩, h₂⟩


/-- The assertion applies to the actual chosen product. -/
theorem product_hom (G : FibreProducts S)
    (P : MorphismProperty (Pro C)) [P.IsStableUnderBaseChange] [P.IsStableUnderComposition]
    (hP : P ≤ IsProEtale S)
    {U : Sites} (hI : isomorphisms _ ≤ P) (n : ℕ)
    (A : Fin (n+1) → Over U) (h : ∀ i, P (A i).hom.hom) [HasProduct A] :
    P (∏ᶜ A).hom.hom := by
  obtain ⟨c, ⟨hc⟩, h₁⟩ := product_in_site S G P hP n A h
  let e : ∏ᶜ A ≅ c.pt := (productIsProduct A).conePointUniqueUpToIso hc
  have he : IsIso e.hom.left.hom :=
    inferInstanceAs (IsIso ((Over.forget U ⋙ (objects S).ι).map e.hom))
  rw [← Over.w e.hom]
  exact P.comp_mem _ _ (hI _ he) h₁


end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
