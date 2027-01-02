module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofRepresent
import TauCeti.AlgebraicGeometry.Sites.Etale.Covering

/-!
# Locally constant labels on the scheme of an étale object
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits Abelian Opposite AlgebraicGeometry TopologicalSpace
open Masullo.ADI.Scholze EtaleToClassicalSite Stacks.EtaleCohomology

local notation "pt" => Spec (CommRingCat.of ℂ)
local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "C(" s ")" => complexPointSpace s
attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance high] GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

variable {X : Scheme.{0}} {U : X.Etale} (A : Ab₁)
local notation "K" => Scheme.smallEtaleTopology X
local notation "F" => Functor.obj (constantSheaf K Ab₁) A
local notation "p" => toSheafify K (Functor.obj (Functor.const (Scheme.Etale X)ᵒᵖ) A)

private theorem sheaf_const (T : Scheme.{0}) :
    Presieve.IsSheaf (Scheme.smallEtaleTopology T)
      (((constantSheaf (Scheme.smallEtaleTopology T) Ab₁).obj A).obj ⋙ forget Ab₁) := by
  rw [← isSheaf_iff_isSheaf_of_type]
  exact ((sheafCompose (Scheme.smallEtaleTopology T) (forget Ab₁)).obj
    ((constantSheaf (Scheme.smallEtaleTopology T) Ab₁).obj A)).property

private theorem same_value (x y : A) (h : ∀ _ : U.left, x = y) :
    (p).app (op U) x = (p).app (op U) y := by
  by_cases hu : Nonempty U.left
  · exact congrArg ((p).app (op U)) (h hu.some)
  have h₀ : (⊥ : Sieve U) ∈ (K) U :=
    (Scheme.mem_smallEtaleTopology_iff _).mpr fun z => (hu ⟨z⟩).elim
  exact ((sheaf_const A X).isSeparated _ h₀).ext fun _ _ hf => False.elim hf

/-- A section realizing any prescribed locally constant function. -/
private theorem scheme_values (f : LocallyConstant U.left A) :
    ∃ s : (F).obj.obj (op U), ∀ {V : X.Etale} (i : V ⟶ U) (a : A),
      (∀ v : V.left, f (i.left v) = a) → (p).app (op V) a = (F).obj.map i.op s := by
  let S : Sieve U := {
    arrows V i := ∃ a, ∀ v : V.left, f (i.left v) = a
    downward_closed := by
      rintro V W i ⟨a, ha⟩ j
      exact ⟨a, fun w => ha (j.left w)⟩ }
  have hs : S ∈ (K) U := by
    apply (Scheme.mem_smallEtaleTopology_iff _).mpr
    intro x
    let O : U.left.Opens := ⟨{z | f z = f x}, f.isLocallyConstant.isOpen_fiber (f x)⟩
    let V := Scheme.Etale.mk (O.ι ≫ U.hom)
    let i : V ⟶ U := MorphismProperty.Over.homMk O.ι rfl trivial
    exact ⟨V, i, ⟨x, rfl⟩, ⟨f x, fun z => z.property⟩, rfl⟩
  have val {V : X.Etale} (i : V ⟶ U) (hi : S i) : ∃ a, ∀ v : V.left, f (i.left v) = a := hi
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
  refine ⟨(sheaf_const A X S hs).amalgamate z hz, ?_⟩
  intro V i a ha
  have hi : S i := ⟨a, ha⟩
  exact (same_value A a (val i hi).choose (U := V)
    (fun w => (ha w).symm.trans ((val i hi).choose_spec w))).trans
      ((sheaf_const A X S hs).valid_glue hz i hi).symm

/-- Equivariance of a locally constant label gives the same law
in the constant sheaf for the étale topology. -/
theorem scheme_label {D : Type*} (σ : D → (U ⟶ U)) (χ : D → A)
    (g : LocallyConstant U.left A) (h : ∀ d y, g ((σ d).left y) = χ d + g y) :
    ∃ b : (F).obj.obj (op U), ∀ d,
      (F).obj.map (σ d).op b = HAdd.hAdd (α := (F).obj.obj (op U)) (β := (F).obj.obj (op U))
        (γ := (F).obj.obj (op U)) ((p).app (op U) (χ d)) b := by
  obtain ⟨s, hs⟩ := scheme_values A g
  refine ⟨s, fun d => ?_⟩
  let R : Sieve U := {
    arrows V i := ∃ a, ∀ v : V.left, g (i.left v) = a
    downward_closed := by
      rintro V W i ⟨a, ha⟩ j
      exact ⟨a, fun w => ha (j.left w)⟩ }
  have hr : R ∈ (K) U := by
    apply (Scheme.mem_smallEtaleTopology_iff _).mpr
    intro x
    let O : U.left.Opens := ⟨{z | g z = g x}, g.isLocallyConstant.isOpen_fiber (g x)⟩
    let V := Scheme.Etale.mk (O.ι ≫ U.hom)
    let i : V ⟶ U := MorphismProperty.Over.homMk O.ι rfl trivial
    exact ⟨V, i, ⟨x, rfl⟩, ⟨g x, fun z => z.property⟩, rfl⟩
  apply ((sheaf_const A X).isSeparated R hr).ext
  rintro V i ⟨a, ha⟩
  change (F).obj.map i.op ((F).obj.map (σ d).op s) =
    (F).obj.map i.op (HAdd.hAdd (α := (F).obj.obj (op U)) (β := (F).obj.obj (op U))
        (γ := (F).obj.obj (op U)) ((p).app (op U) (χ d)) s)
  have ht := hs (i ≫ σ d) (χ d + a) (fun z =>
    (h d (i.left z)).trans (congrArg (χ d + ·) (ha z)))
  rw [op_comp, (F).obj.map_comp, ConcreteCategory.comp_apply, map_add] at ht
  rw [map_add, ← hs i a ha, ← ht]
  exact congrArg (· + _) (ConcreteCategory.congr_hom ((p).naturality i.op) (χ d))

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
