module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofLiftFirst
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Simultaneous lifting after an étale refinement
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


section
variable {V B W : Scheme.{0}} {f : V ⟶ B} {y : pt ⟶ B} {b : W ⟶ V} {p : W ⟶ pt}
  {A D : Ab₁}
local notation "F(" X "," M ")" => Functor.obj (constantSheaf (Scheme.smallEtaleTopology X) Ab₁) M

private def extends_on_base (hb : IsPullback b p f y) (x : Sheaf.H.{2} F(W,A) 1) : Prop :=
  ∃ (S : Scheme.{0}) (a : S ⟶ B) (z : pt ⟶ S) (_ : Etale a) (hz : z ≫ a = y)
    (u : Sheaf.H.{2} F(pullback f a,A) 1), restrict_first (fibre_inclusion hb hz) u = x

private theorem map_extension (hb : IsPullback b p f y)
    (χ : A ⟶ D) {x : Sheaf.H.{2} F(W,A) 1}
    (h : extends_on_base hb x) :
    extends_on_base hb (Sheaf.H.map.{2} ((constantSheaf W.smallEtaleTopology Ab₁).map χ) 1 x) := by
  obtain ⟨S, a, z, ha, hz, u, rfl⟩ := h
  exact ⟨S, a, z, ha, hz, _, restrict_first_character _ χ u⟩

private theorem refine_extension (hb : IsPullback b p f y)
    {S T : Scheme.{0}} {a : S ⟶ B} {z : pt ⟶ S}
    (hz : z ≫ a = y) {d : T ⟶ B} {w : pt ⟶ T} (hw : w ≫ d = y)
    (i : T ⟶ S) (hi : i ≫ a = d) (he : w ≫ i = z)
    (u : Sheaf.H.{2} F(pullback f a,A) 1) :
    ∃ v : Sheaf.H.{2} F(pullback f d,A) 1, restrict_first (fibre_inclusion hb hw) v =
      restrict_first (fibre_inclusion hb hz) u := by
  let k := pullback.lift (pullback.fst f d) (pullback.snd f d ≫ i)
    (show pullback.fst f d ≫ f = (pullback.snd f d ≫ i) ≫ a by
      rw [Category.assoc, hi, pullback.condition])
  refine ⟨restrict_first k u, restrict_first_comp k _ _ ?_ u⟩
  apply pullback.hom_ext
  · simp only [fibre_inclusion, k, Category.assoc, pullback.lift_fst]
  · simp only [fibre_inclusion, k, Category.assoc, pullback.lift_snd]
    rw [← Category.assoc, pullback.lift_snd, Category.assoc, he]

private theorem add_extension (hb : IsPullback b p f y)
    {x x₂ : Sheaf.H.{2} F(W,A) 1}
    (h : extends_on_base hb x) (h₂ : extends_on_base hb x₂) :
    extends_on_base hb (x+x₂) := by
  obtain ⟨S, a, z, ha, hz, u, rfl⟩ := h
  obtain ⟨T, c, w, hc, hw, v, rfl⟩ := h₂
  let m := pullback.lift z w (hz.trans hw.symm)
  let d := pullback.fst a c ≫ a
  have hm : m ≫ d = y := by dsimp only [d]; rw [← Category.assoc,
    show m ≫ pullback.fst a c = z from pullback.lift_fst _ _ _, hz]
  obtain ⟨r, hr⟩ := refine_extension hb hz hm (pullback.fst a c) rfl (pullback.lift_fst _ _ _) u
  obtain ⟨s, hs⟩ := refine_extension hb hw hm (pullback.snd a c)
    pullback.condition.symm (pullback.lift_snd _ _ _) v
  refine ⟨_, d, m, inferInstanceAs (Etale (pullback.fst a c ≫ a)), hm, r+s, ?_⟩
  rw [← hr, ← hs, restrict_first, restrict_first, restrict_first, map_add, map_add]

private theorem sum_extension (hb : IsPullback b p f y)
    {ι : Type} (s : Finset ι)
    (x : ι → Sheaf.H.{2} F(W,A) 1) (h : ∀ i, extends_on_base hb (x i)) :
    extends_on_base hb (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨B, 𝟙 B, y, inferInstance, Category.comp_id _, 0, ?_⟩
    rw [Finset.sum_empty, restrict_first, map_zero, map_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add_extension hb (h i) ih

private theorem decompose (n : ℕ) (D : Ab₁) :
    ∃ (i : Fin n → (D ⟶ AddCommGrpCat.of (Fin n → D)))
      (j : Fin n → (AddCommGrpCat.of (Fin n → D) ⟶ D)),
      ∑ k, j k ≫ i k = 𝟙 _ := by
  let i (k : Fin n) : D ⟶ AddCommGrpCat.of (Fin n → D) :=
    AddCommGrpCat.ofHom ({
      toFun := fun a => (Pi.single k a : Fin n → D)
      map_zero' := Pi.single_zero _
      map_add' := fun _ _ => Pi.single_add k _ _ } : D →+ (Fin n → D))
  let j (k : Fin n) : AddCommGrpCat.of (Fin n → D) ⟶ D :=
    AddCommGrpCat.ofHom (Pi.evalAddMonoidHom _ k)
  refine ⟨i, j, ?_⟩
  apply ConcreteCategory.hom_ext
  intro z
  let ev : (AddCommGrpCat.of (Fin n → D) ⟶ AddCommGrpCat.of (Fin n → D)) →+ (Fin n → D) :=
    { toFun := fun f => f z, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change ev (∑ k, j k ≫ i k) = z
  rw [map_sum]
  exact Finset.univ_sum_single z

/-- A finite family of scalar lifts combines over a common pointed
étale neighbourhood. The empty product is included. -/
theorem LiftsFirst.power (h : LiftsFirst A) (n : ℕ) :
    LiftsFirst (AddCommGrpCat.of (Fin n → A)) := by
  intro V B f t _ hf y W b p hb x
  obtain ⟨i, j, he⟩ := decompose n A
  let C := constantSheaf W.smallEtaleTopology Ab₁
  have : C.Additive :=
    (constantSheafAdj _ Ab₁ (etaleTerminal W)).left_adjoint_additive
  let G := C ⋙ Sheaf.functorH.{2} W.smallEtaleTopology 1
  have hx : ∑ k, G.map (i k) (G.map (j k) x) = x := by
    have e := congrArg G.map he
    rw [G.map_sum, G.map_id] at e
    let ev : (G.obj (AddCommGrpCat.of (Fin n → A)) ⟶ G.obj (AddCommGrpCat.of (Fin n → A))) →+
        G.obj (AddCommGrpCat.of (Fin n → A)) :=
      { toFun := fun f => f x, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hv := congrArg ev e
    rw [map_sum] at hv
    refine Eq.trans (Finset.sum_congr rfl (fun k _ => ?_)) hv
    rw [G.map_comp]
    rfl
  change extends_on_base hb x
  rw [← hx]
  exact sum_extension hb _ _ fun k => map_extension hb (i k)
    (h f t hf y b p hb (G.map (j k) x))

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
