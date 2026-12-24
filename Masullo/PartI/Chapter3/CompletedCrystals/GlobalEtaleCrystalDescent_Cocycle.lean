module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Scalars

/-! # Module comparisons over common affine refinements -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.EtaleDescent
open CategoryTheory Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Lifting
  Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open Masullo.ADII.Site (finiteCartesian)
open TestPull Presented ListDescent
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => SimplexCategory × J × J
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

namespace Rows
open scoped CategoryTheory.Prod
variable {Y : SmSch} {U V : Test Y} {L K N : Label (etaleRings Y)}
local notation "overLabels" Y:arg => Equivalence.functor (opOpEquivalence _) ⋙ labelLevels Y

theorem asTest_injective {a b : L ⟶ K} (w : asTest a = asTest b) : a = b := by
  have : (chartScheme Y).IsEquivalence :=
    (equivSmallModel.{0} (Y.obj.AffineEtaleᵒᵖ)).isEquivalence_inverse
  apply Masullo.ADII.Site.ChartLabels.Arrow.ext
  apply (chartScheme Y).map_injective
  apply Quiver.Hom.unop_inj
  apply MorphismProperty.CostructuredArrow.Hom.ext
  apply Quiver.Hom.unop_inj
  exact congrArg (fun f => f.val.base.hom) w

theorem label_unique (h : IsOpenImmersion (chartTest L).into) (a b : L ⟶ K) : a = b :=
  asTest_injective (unique_from_open h _ _)

/-- A local evaluation remembers the generators of the extension,
so that its comparison with another evaluation is determined. -/
structure Evaluation (M : Cart (overLabels Y)) (f : chartTest L ⟶ V) where
  obj : Cart (levelsAt V)
  map : Move (leg f) ((atRow (labelLevels Y) L).obj M) obj

namespace Evaluation
variable {M M' : Cart (overLabels Y)} {f : chartTest L ⟶ V}
  {g : chartTest K ⟶ V} {k : chartTest N ⟶ V}

/-- An evaluation exists at every test mapping into the chosen chart
by an arrow respecting its generators. -/
def atTest (M : Cart (overLabels Y)) (f : chartTest L ⟶ V) : Evaluation M f :=
  ⟨_,Move.unit (exists_extension (leg f)).some _⟩

/-- Further substitution along a test arrow. -/
def extend (A : Evaluation M f) (u : V ⟶ U) : Evaluation M (f ≫ u) :=
  ⟨_,A.map.comp (Move.unit (exists_extension (applyTest u)).some A.obj) (leg_post f u)⟩

private theorem through (A : Evaluation M f) (B : Evaluation M g)
    (a : L ⟶ K) (w : asTest a ≫ g = f) :
    ∃ e : A.obj ≅ B.obj, ∀ i x,
      e.hom.hom.app i (A.map.app i x) = B.map.app i ((step M a).app i x) := by
  refine A.map.compare ((step M a).comp B.map ?_)
  exact (leg_comp a g).trans (congrArg leg w)

/-- Comparison to a refinement of the target chart. -/
def toRefinement (A : Evaluation M f) (B : Evaluation M g)
    (a : L ⟶ K) (w : asTest a ≫ g = f) : A.obj ≅ B.obj :=
  (A.through B a w).choose

theorem on_generators (A : Evaluation M f) (B : Evaluation M g)
    (a : L ⟶ K) (w : asTest a ≫ g = f) (i x) :
    (A.toRefinement B a w).hom.hom.app i (A.map.app i x) =
      B.map.app i ((step M a).app i x) :=
  (A.through B a w).choose_spec i x

theorem steps (a : L ⟶ K) (b : K ⟶ N) (i x) :
    (step M (a ≫ b)).app i x = (step M b).app i ((step M a).app i x) := by
  let t := i.unop.unop
  have he : (a ≫ b) ×ₘ 𝟙 t = (a ×ₘ 𝟙 t) ≫ (b ×ₘ 𝟙 t) :=
    CategoryTheory.Prod.hom_ext rfl (Category.id_comp _).symm
  refine Eq.trans ?_ (PresheafOfModules.map_comp_apply M.obj
    (a ×ₘ 𝟙 t).op.op (b ×ₘ 𝟙 t).op.op x)
  exact congrArg (fun p : (L,t) ⟶ (N,t) => (M.obj.map p.op.op x :
    M.obj.obj (op (op (N,t))))) he

/-- Comparison via two nested refinements is the direct comparison.
The proof uses all the maps on the input crystal. -/
theorem transitivity (A : Evaluation M f) (B : Evaluation M g) (C : Evaluation M k)
    (a : L ⟶ K) (b : K ⟶ N) (w : asTest a ≫ g = f) (v : asTest b ≫ k = g)
    (u : asTest (a ≫ b) ≫ k = f) :
    A.toRefinement B a w ≪≫ B.toRefinement C b v = A.toRefinement C (a ≫ b) u := by
  apply Iso.ext
  apply A.map.ext
  intro i x
  exact (congrArg ((B.toRefinement C b v).hom.hom.app i) (A.on_generators B a w i x)).trans
    ((B.on_generators C b v i _).trans ((congrArg (C.map.app i) (steps a b i x).symm).trans
      (A.on_generators C (a ≫ b) u i x).symm))

/-- Transport of a morphism to the chosen local evaluations. -/
def push (A : Evaluation M f) (A' : Evaluation M' f) (l : M ⟶ M') : A.obj ⟶ A'.obj :=
  (A.map.push A'.map ((atRow (labelLevels Y) L).map l)).choose

theorem push_apply (A : Evaluation M f) (A' : Evaluation M' f) (l : M ⟶ M') (i x) :
    (A.push A' l).hom.app i (A.map.app i x) =
      A'.map.app i (((atRow (labelLevels Y) L).map l).hom.app i x) :=
  (A.map.push A'.map ((atRow (labelLevels Y) L).map l)).choose_spec i x

theorem naturality (A : Evaluation M f) (A' : Evaluation M' f)
    (B : Evaluation M g) (B' : Evaluation M' g)
    (l : M ⟶ M') (a : L ⟶ K) (w : asTest a ≫ g = f) :
    A.push A' l ≫ (A'.toRefinement B' a w).hom =
      (A.toRefinement B a w).hom ≫ B.push B' l := by
  apply A.map.ext
  intro i x
  refine (congrArg ((A'.toRefinement B' a w).hom.hom.app i) (A.push_apply A' l i x)).trans ?_
  refine (A'.on_generators B' a w i _).trans ?_
  exact (congrArg (B'.map.app i) (step_nat l a i x).symm).trans
    ((B.push_apply B' l i _).symm.trans
      (congrArg ((B.push B' l).hom.app i) (A.on_generators B a w i x).symm))

section
variable {P T : Label (etaleRings Y)} {p : chartTest P ⟶ V} {t : chartTest T ⟶ V}

/-- Compare two local descriptions by transporting both to a common
affine open. On an open chart the factorization equality is automatic. -/
def via (A : Evaluation M f) (B : Evaluation M g) (C : Evaluation M k)
    (a : L ⟶ N) (b : K ⟶ N) (hL : IsOpenImmersion (chartTest L).into)
    (hK : IsOpenImmersion (chartTest K).into) : A.obj ≅ B.obj :=
  A.toRefinement C a (unique_from_open hL _ _) ≪≫
    (B.toRefinement C b (unique_from_open hK _ _)).symm

/-- Paper: Complete Proposition I.3.4.3.1, pp. 97–98. The three module
comparisons on a common affine refinement satisfy the triple relation. -/
theorem cocycle (A : Evaluation M f) (B : Evaluation M g) (C : Evaluation M k)
    (D : Evaluation M p) (a : L ⟶ P) (b : K ⟶ P) (c : N ⟶ P)
    (hL : IsOpenImmersion (chartTest L).into) (hK : IsOpenImmersion (chartTest K).into)
    (hN : IsOpenImmersion (chartTest N).into) :
    A.via B D a b hL hK ≪≫ B.via C D b c hK hN = A.via C D a c hL hN := by
  apply Iso.ext
  simp only [via, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]

/-- Independence of the chosen comparison after a further refinement. -/
theorem via_refine (A : Evaluation M f) (B : Evaluation M g) (C : Evaluation M k)
    (D : Evaluation M p) (a : L ⟶ N) (b : K ⟶ N) (c : N ⟶ P) (d : L ⟶ P) (e : K ⟶ P)
    (hL : IsOpenImmersion (chartTest L).into) (hK : IsOpenImmersion (chartTest K).into)
    (hc : asTest c ≫ p = k) :
    A.via B C a b hL hK = A.via B D d e hL hK := by
  rw [label_unique hL d (a ≫ c), label_unique hK e (b ≫ c)]
  unfold via
  rw [← A.transitivity C D a c (unique_from_open hL _ _) hc,
    ← B.transitivity C D b c (unique_from_open hK _ _) hc]
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Category.assoc, Iso.hom_inv_id_assoc]

/-- Comparisons from different refinements coincide on every common
subrefinement, including when the two intermediate charts are unrelated. -/
theorem via_common (A : Evaluation M f) (B : Evaluation M g) (C : Evaluation M k)
    (D : Evaluation M p) (E : Evaluation M t) (a : L ⟶ N) (b : K ⟶ N) (c : L ⟶ P)
    (d : K ⟶ P) (e : N ⟶ T) (q : P ⟶ T)
    (hL : IsOpenImmersion (chartTest L).into) (hK : IsOpenImmersion (chartTest K).into)
    (he : asTest e ≫ t = k) (hq : asTest q ≫ t = p) :
    A.via B C a b hL hK = A.via B D c d hL hK :=
  (A.via_refine B C E a b e (a ≫ e) (b ≫ e) hL hK he).trans
    (A.via_refine B D E c d q (a ≫ e) (b ≫ e) hL hK hq).symm

theorem via_natural (A : Evaluation M f) (B : Evaluation M g) (C : Evaluation M k)
    (A' : Evaluation M' f) (B' : Evaluation M' g) (C' : Evaluation M' k)
    (a : L ⟶ N) (b : K ⟶ N) (hL : IsOpenImmersion (chartTest L).into)
    (hK : IsOpenImmersion (chartTest K).into) (l : M ⟶ M') :
    A.push A' l ≫ (A'.via B' C' a b hL hK).hom =
      (A.via B C a b hL hK).hom ≫ B.push B' l := by
  apply (cancel_mono (B'.toRefinement C' b (unique_from_open hK _ _)).hom).mp
  simp only [via, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, B.naturality B' C C' l b, Iso.inv_hom_id_assoc]
  exact A.naturality A' C C' l a _

end

end Evaluation
end Rows
end Masullo.Complete.Crystals.EtaleDescent
