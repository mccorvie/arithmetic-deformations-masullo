module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofGerms

/-!
# Locally constant functions as sections

Use the local description of sections to realize an arbitrary locally
constant function, and to test a difference of sections on the common
domain of three charts.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits Abelian Opposite EtaleToClassicalSite TopologicalSpace
open Stacks.Cohomology.FreeYonedaUnivLE

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "Loc(" X ")" => localHomeo.Over ⊤ X
attribute [local instance] HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance high] GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

variable {T : TopCat.{0}} {U V W : Loc(T)} (A : Ab₁)
local notation "K" => localTopology T
local notation "F" => Functor.obj (constantSheaf (K) Ab₁) A
local notation "p" => toSheafify (K) (Functor.obj (Functor.const (Loc(T))ᵒᵖ) A)

private theorem sheaf_const (T : TopCat.{0}) :
    Presieve.IsSheaf (localTopology T)
      (((constantSheaf (localTopology T) Ab₁).obj A).obj ⋙ forget Ab₁) := by
  rw [← isSheaf_iff_isSheaf_of_type]
  exact ((sheafCompose (localTopology T) (forget Ab₁)).obj
    ((constantSheaf (localTopology T) Ab₁).obj A)).property

private theorem same_value (x y : A) (h : ∀ _ : U.left, x = y) :
    (p).app (op U) x = (p).app (op U) y := by
  by_cases hu : Nonempty U.left
  · exact congrArg ((p).app (op U)) (h hu.some)
  have h₀ : (⊥ : Sieve U) ∈ (K) U := fun z => (hu ⟨z⟩).elim
  exact ((sheaf_const A T).isSeparated _ h₀).ext fun _ _ hf => False.elim hf

/-- A section realizing any prescribed locally constant function. -/
theorem section_of_values (f : LocallyConstant U.left A) :
    ∃ s : (F).obj.obj (op U), ∀ {V : Loc(T)} (i : V ⟶ U) (a : A),
      (∀ v : V.left, f (i.left v) = a) → (p).app (op V) a = (F).obj.map i.op s := by
  let S : Sieve U := {
    arrows V i := ∃ a, ∀ v : V.left, f (i.left v) = a
    downward_closed := by
      rintro V W i ⟨a, ha⟩ j
      exact ⟨a, fun w => ha (j.left w)⟩ }
  have hs : S ∈ (K) U := by
    intro x
    let O : Opens U.left := ⟨{z | f z = f x}, f.isLocallyConstant.isOpen_fiber (f x)⟩
    exact ⟨_, inc U O, ⟨f x, fun z => z.property⟩, (⟨x, rfl⟩ : O), rfl⟩
  have val {V : Loc(T)} (i : V ⟶ U) (hi : S i) : ∃ a, ∀ v : V.left, f (i.left v) = a := hi
  let z : Presieve.FamilyOfElements ((F).obj ⋙ forget Ab₁) S.arrows :=
    fun {V} i hi => (p).app (op V) (val i hi).choose
  have hz : z.Compatible := by
    intro V W D k l i j hi hj e
    change (F).obj.map k.op ((p).app (op V) (val i hi).choose) =
      (F).obj.map l.op ((p).app (op W) (val j hj).choose)
    refine (ConcreteCategory.congr_hom ((p).naturality k.op) _).symm.trans
      (Eq.trans ?_ (ConcreteCategory.congr_hom ((p).naturality l.op) _))
    apply same_value
    intro w
    exact ((val i hi).choose_spec (k.left w)).symm.trans
      ((congrArg (fun t : D ⟶ U => f (t.left w)) e).trans ((val j hj).choose_spec (l.left w)))
  refine ⟨(sheaf_const A T S hs).amalgamate z hz, ?_⟩
  intro V i a ha
  have hi : S i := ⟨a, ha⟩
  exact (same_value A a (val i hi).choose (U := V)
    (fun w => (ha w).symm.trans ((val i hi).choose_spec w))).trans
      ((sheaf_const A T S hs).valid_glue hz i hi).symm

section
variable {D : Loc(T)} (u : D ⟶ U) (v : D ⟶ V) (w : D ⟶ W)

/-- A difference of functions realizes a difference of morphisms
out of the free sheaf. No choice of coordinates is needed outside
the relevant open part. -/
theorem difference_sections (s : (freeYoneda.{1} (K)).obj U ⟶ (F))
    (h : ∀ f : LocallyConstant U.left A, ∃ (g : LocallyConstant V.left A)
      (k : LocallyConstant W.left A), ∀ x : D.left, f (u.left x) = g (v.left x) - k (w.left x)) :
    ∃ (a : (freeYoneda.{1} (K)).obj V ⟶ (F)) (b : (freeYoneda.{1} (K)).obj W ⟶ (F)),
      (freeYoneda.{1} (K)).map u ≫ s =
        (freeYoneda.{1} (K)).map v ≫ a - (freeYoneda.{1} (K)).map w ≫ b := by
  obtain ⟨f, hf⟩ := section_values A (U := U) (sectionsEquiv.{1} U (F) s)
  obtain ⟨g, k, he⟩ := h f
  obtain ⟨x, hx⟩ := section_of_values A (U := V) g
  obtain ⟨y, hy⟩ := section_of_values A (U := W) k
  obtain ⟨a, rfl⟩ := (sectionsEquiv.{1} V (F)).surjective x
  obtain ⟨b, rfl⟩ := (sectionsEquiv.{1} W (F)).surjective y
  refine ⟨a, b, ?_⟩
  apply (sectionsAddEquiv.{1} D (F)).injective
  rw [map_sub, sectionsAddEquiv_apply, sectionsAddEquiv_apply, sectionsAddEquiv_apply]
  let S : Sieve D := {
    arrows E i := ∃ c d : A, ∀ z, g (v.left (i.left z)) = c ∧ k (w.left (i.left z)) = d
    downward_closed := by
      rintro E Z i ⟨c, d, ha⟩ j
      exact ⟨c, d, fun z => ha (j.left z)⟩ }
  have hs : S ∈ (K) D := by
    intro z
    have hg := g.isLocallyConstant.comp_continuous v.left.hom.continuous
    have hk := k.isLocallyConstant.comp_continuous w.left.hom.continuous
    let O : Opens D.left := ⟨_, (hg.isOpen_fiber (g (v.left z))).inter
      (hk.isOpen_fiber (k (w.left z)))⟩
    exact ⟨_, inc D O, ⟨_, _, fun t => t.property⟩, (⟨z, rfl, rfl⟩ : O), rfl⟩
  apply ((sheaf_const A T).isSeparated S hs).ext
  rintro E i ⟨c, d, ha⟩
  change (F).obj.map i.op (sectionsEquiv.{1} D (F) _) =
    (F).obj.map i.op (sectionsEquiv.{1} D (F) _ - sectionsEquiv.{1} D (F) _)
  rw [map_sub, ← sectionsEquiv_naturality_left, ← sectionsEquiv_naturality_left,
    ← sectionsEquiv_naturality_left, ← Category.assoc, ← Category.assoc, ← Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, sectionsEquiv_naturality_left,
    sectionsEquiv_naturality_left, sectionsEquiv_naturality_left]
  have hf₁ (z : E.left) : f ((i ≫ u).left z) = c - d :=
    (he (i.left z)).trans (congrArg₂ (· - ·) (ha z).1 (ha z).2)
  rw [← hf (i ≫ u) _ hf₁, ← hx (i ≫ v) c (fun z => (ha z).1),
    ← hy (i ≫ w) d (fun z => (ha z).2), map_sub]

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
