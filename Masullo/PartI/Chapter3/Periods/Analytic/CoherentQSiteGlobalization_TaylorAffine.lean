module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_Affine

/-!
# The global Taylor comparison on smooth affine schemes

For an affine target we compare two computations on a finite cover.
Naturality is checked after projecting to the whole source affine in
its singleton cover. The resulting isomorphism is functorial in the ring.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Limits Opposite AlgebraicGeometry
open Masullo.ADII Hab.TaylorNatural Masullo.Complete.BettiLattices FiniteAffines
open Masullo.Complete.CrystallineSite.PairedSite
attribute [local instance] HasDerivedCategory.standard

local notation "SmoothZ" => Affine.smoothRings.FullSubcategory
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sp(" R ")" => smoothSpec.obj (op R)

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "b" => QBase.period c
local notation "e" => qGlobalAffine b (And.left (period_V_regular_and_complete c))

/-- Pullback of the global period functor, induced by the original
pullback on cohomology of the completed structure sheaf. -/
@[expose] def periodGlobalMap {X Y : SmSch} (f : X ⟶ Y) :
    periodGlobal c Y ⟶ periodGlobal c X :=
  (periodChange c).map (DerivedCategory.Plus.ι.map (completedPullback f))

/-- The global functor with its actual action on scheme morphisms. -/
@[expose] def periodGlobalFunctor : SmSchᵒᵖ ⥤ DerivedCategory (ModuleCat.{1} (b).ring) where
  obj Y := periodGlobal c Y.unop
  map f := periodGlobalMap c f.unop
  map_id Y := by
    unfold periodGlobalMap
    rw [unop_id, completedPullback_id, DerivedCategory.Plus.ι.map_id, (periodChange c).map_id]
    rfl
  map_comp f g := by
    unfold periodGlobalMap
    rw [unop_comp, completedPullback_comp, DerivedCategory.Plus.ι.map_comp,
      (periodChange c).map_comp]
    rfl

section Squares
variable {C : Type*} [Category* C] {A B D E H K L N : C}

private theorem pasted {f : A ⟶ B} {g : D ⟶ E} {j : H ⟶ K} {k : L ⟶ N}
    {a : A ⟶ D} {b' : B ⟶ E} {x : A ⟶ H} {y : B ⟶ K}
    {i : D ⟶ L} {l : E ⟶ N} {u : H ⟶ L} {v : K ⟶ N}
    (h₁ : b' ≫ l = y ≫ v) (h₂ : a ≫ i = x ≫ u) (h₃ : g ≫ l = i ≫ k)
    (h₄ : f ≫ y = x ≫ j) (h₅ : j ≫ v = u ≫ k) :
    (f ≫ b') ≫ l = (a ≫ g) ≫ l := by
  rw [Category.assoc, h₁, ← Category.assoc, h₄, Category.assoc, h₅,
    Category.assoc a, h₃, ← Category.assoc, ← Category.assoc a, h₂]

private theorem across {f : A ⟶ B} {g : D ⟶ E} {h : H ⟶ K} {k : L ⟶ N}
    {u : A ≅ D} {v : B ≅ E} {i : H ≅ D} {j : K ≅ E} {s : L ≅ H} {t : N ≅ K}
    (h₁ : f ≫ v.hom = u.hom ≫ g) (h₂ : h ≫ j.hom = i.hom ≫ g)
    (h₃ : k ≫ t.hom = s.hom ≫ h) :
    f ≫ (v ≪≫ j.symm ≪≫ t.symm).hom = (u ≪≫ i.symm ≪≫ s.symm).hom ≫ k := by
  simp only [Iso.trans_hom, Iso.symm_hom]
  apply (cancel_mono (t.hom ≫ j.hom)).mp
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
    reassoc_of% h₃, h₂, h₁]

end Squares

section Geometry
variable (R : SmoothZ)

/-- The singleton cover by the whole spectrum. -/
@[expose] def spectrumCover : FiniteAffines (Sp(R)).obj where
  separated := inferInstanceAs (Spec R.obj).IsSeparated
  ι := Unit
  opens _ := ⊤
  affine _ := isAffineOpen_top (Spec R.obj)
  covers _ := ⟨(), trivial⟩

private def topIndex : (spectrumCover R).intersections :=
  ⟨Set.univ, ⟨(), trivial⟩⟩

private theorem restriction_iso : IsIso (periodRestriction R (spectrumCover R) (topIndex R)) := by
  let g := (periodRestriction R (spectrumCover R) (topIndex R)).hom
  have h : IsIso (Scheme.Spec.map g.op) := by
    change IsIso (Spec.map (Spec.preimage ((charts Sp(R) (spectrumCover R)).obj
      (topIndex R)).unop.hom))
    erw [Spec.map_preimage]
    have aux (U : (Spec R.obj).Opens) (h : IsAffineOpen U) (ht : U = ⊤) :
        IsIso h.fromSpec := by
      subst U
      rw [IsAffineOpen.fromSpec_top]
      infer_instance
    exact aux _ ((spectrumCover R).affine_meet _) (top_unique
      ((spectrumCover R).le_meet (fun _ _ => le_rfl)))
  have : IsIso g.op := isIso_of_reflects_iso g.op Scheme.Spec
  have : IsIso g := isIso_of_op _
  exact ⟨ObjectProperty.homMk (inv g), ObjectProperty.hom_ext _ (IsIso.hom_inv_id g),
    ObjectProperty.hom_ext _ (IsIso.inv_hom_id g)⟩

private theorem projection_iso :
    IsIso (periodProjection c Sp(R) (spectrumCover R) (topIndex R)) := by
  erw [← isIso_comp_left_iff (qDescent c R (spectrumCover R)).hom, qDescent_restrict]
  exact IsIso.comp_isIso' (@Functor.map_isIso _ _ _ _ _ _ (qSections b) _ (restriction_iso R))
    (Iso.isIso_hom ((qOnCover c Sp(R) (spectrumCover R)).app (topIndex R)))

variable {R} {S : SmoothZ} (f : R ⟶ S)
local notation "a" => smoothSpec.map f.op

private def topRefinement : Refinement (spectrumCover S) (spectrumCover R) (a).hom :=
  ⟨fun _ => (), fun _ _ _ => trivial⟩

private theorem affine_square {U : FiniteAffines (Sp(R)).obj} {V : FiniteAffines (Sp(S)).obj}
    (r : Refinement V U (a).hom) (i : V.intersections) :
    f ≫ periodRestriction S V i =
      periodRestriction R U (r.reindex.obj i) ≫ (r.ringMap a).app i := by
  apply ObjectProperty.hom_ext
  apply Spec.map_injective
  change Spec.map (f.hom ≫ Spec.preimage ((charts Sp(S) V).obj i).unop.hom) =
    Spec.map (Spec.preimage ((charts Sp(R) U).obj (r.reindex.obj i)).unop.hom ≫
      ((r.ringMap a).app i).hom)
  erw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
  exact (r.square a i).symm

private theorem descent_square :
    (qSections b).map f ≫ (qDescent c S (spectrumCover S)).hom =
      (qDescent c R (spectrumCover R)).hom ≫ periodCoverPull c a (topRefinement f) := by
  have := projection_iso c S
  apply (cancel_mono (periodProjection c Sp(S) (spectrumCover S) (topIndex S))).mp
  let r := topRefinement f
  let i := topIndex S
  exact pasted (qDescent_restrict c S _ i) (qDescent_restrict c R _ (r.reindex.obj i))
    (periodProjection_natural c a r i)
    (((qSections b).map_comp _ _).symm.trans ((congrArg (qSections b).map
      (affine_square f r i)).trans ((qSections b).map_comp _ _)))
    (qOnCover_natural c a r i)

end Geometry

/-- Paper: Complete I.3.5.3.1, p. 102. Comparison on affine schemes,
using the completed site on the left and the scheme points of q-tests
on the right. The source is evaluated on the entire scheme. -/
def globalTaylorQAffine (R : SmoothZ) :
    periodGlobal c Sp(R) ≅ (qGlobalSections b).obj (op Sp(R)) :=
  periodDescent c Sp(R) (spectrumCover R) ≪≫ (qDescent c R (spectrumCover R)).symm ≪≫
    (e).symm.app R

/-- Naturality on all morphisms between spectra, without a choice of
compatible presentations. -/
theorem globalTaylorQAffine_natural {R S : SmoothZ} (f : R ⟶ S) :
    periodGlobalMap c (smoothSpec.map f.op) ≫ (globalTaylorQAffine c S).hom =
      (globalTaylorQAffine c R).hom ≫ (qGlobalSections b).map (smoothSpec.map f.op).op := by
  exact across (u := periodDescent c Sp(R) (spectrumCover R))
    (v := periodDescent c Sp(S) (spectrumCover S)) (i := qDescent c R (spectrumCover R))
    (j := qDescent c S (spectrumCover S)) (s := (e).app R) (t := (e).app S)
    (periodDescent_natural c _ (topRefinement f)) (descent_square c f) ((e).hom.naturality f)

/-- Functorial form of the affine comparison. -/
def affineTaylorQ :
    smoothSpec.rightOp ⋙ periodGlobalFunctor c ≅ smoothSpec.rightOp ⋙ qGlobalSections b :=
  NatIso.ofComponents (globalTaylorQAffine c) (fun f => globalTaylorQAffine_natural c f)

end Masullo.Foundations.PrismaticSite
