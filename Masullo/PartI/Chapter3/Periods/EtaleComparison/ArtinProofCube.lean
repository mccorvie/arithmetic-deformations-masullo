module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofPurity
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofCoordinates
import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofPaste
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.BaseChangeEtaleLocal
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Localizing base change in the common smooth coordinates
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


local notation "A(" m ")" => AddCommGrpCat.of (ULift (ZMod m) : Type 1)
local notation "F(" X "," m ")" => Functor.obj (constantSheaf (Scheme.smallEtaleTopology X) Ab₁) A(m)

section
variable {V D E W : Scheme.{0}} (j : V ⟶ D) [IsOpenImmersion j] [QuasiCompact j]
  (a : E ⟶ D) (k : W ⟶ E) [IsOpenImmersion k] [QuasiCompact k] (b : W ⟶ V)
  (m : ℕ) [NeZero m]

private theorem comparison_cube (sq : IsPullback k b a j) (s : D ⟶ pt)
    {C T P Q : Scheme.{0}} (e : C ⟶ D) [Etale e] (l : P ⟶ C) (u : P ⟶ V)
    (hs : IsPullback l u e j) (d : T ⟶ E) [Etale d] (r : Q ⟶ T) (v : Q ⟶ W)
    (ht : IsPullback r v d k) (f : T ⟶ C) (h : d ≫ a = f ≫ e)
    {Y M : Scheme.{0}} (z : M ⟶ Y) [IsOpenImmersion z] [QuasiCompact z]
    (t : Y ⟶ pt) (g : C ⟶ Y) [Smooth g] [Smooth (f ≫ g)]
    (w : P ⟶ M) (hz : IsPullback l w g z) (n : ℕ) :
    IsIso ((smallEtalePullbackAb d).map ((higherBaseChangeMapAb a j k b sq.w n).app F(V,m))) := by
  have : Smooth e := SmoothOfRelativeDimension.smooth 0 e
  have : Smooth d := SmoothOfRelativeDimension.smooth 0 d
  have : QuasiSeparated j := IsSeparated.instQuasiSeparated j
  have : QuasiSeparated k := IsSeparated.instQuasiSeparated k
  have : QuasiSeparated z := IsSeparated.instQuasiSeparated z
  have hh : (r ≫ f) ≫ e = (v ≫ b) ≫ j := by
    rw [Category.assoc, ← h, ← Category.assoc, ht.w, Category.assoc, sq.w, Category.assoc]
  let i := hs.lift (r ≫ f) (v ≫ b) hh
  have h₁ : r ≫ f = i ≫ l := (hs.lift_fst _ _ _).symm
  have h₂ : v ≫ b = i ≫ u := (hs.lift_snd _ _ _).symm
  have hi : IsPullback r i f l := IsPullback.of_bot
    (by rw [← h, ← h₂]; exact ht.paste_vert sq) h₁ hs
  have hc := chart_change l f r i m hi z t g w hz n
  have hd := smooth_constant_change k d r v m (a ≫ s) ht n
  exact isIso_map_higherBaseChangeMapAb_app_of_cube j k l r a b sq.w e u hs.w d v ht.w f i
    h₁ h h₂ n F(V,m) (smooth_constant_change j e l u m s hs n)
    (iso_at _ ((smallEtalePullbackAbConstantIso b).app A(m)).symm hd)
    (iso_at _ ((smallEtalePullbackAbConstantIso u).app A(m)).symm hc)

private theorem model_square {C P Y M : Scheme.{0}} (l : P ⟶ C) [IsOpenImmersion l]
    (z : M ⟶ Y) [IsOpenImmersion z] (g : C ⟶ Y) (he : Set.range l = g ⁻¹' Set.range z) :
    ∃ w : P ⟶ M, IsPullback l w g z := by
  have h : Set.range (l ≫ g).base ⊆ Set.range z.base := by
    rintro _ ⟨x, rfl⟩
    exact show l x ∈ g ⁻¹' Set.range z from he ▸ (show l x ∈ Set.range l from ⟨x, rfl⟩)
  have hr : g ⁻¹ᵁ z.opensRange = l.opensRange := by
    ext x
    exact Set.ext_iff.mp he.symm x
  exact ⟨IsOpenImmersion.lift z (l ≫ g) h,
    (IsOpenImmersion.isPullback _ l z g (IsOpenImmersion.lift_fac _ _ _).symm hr).flip⟩

/-- Change of base for a cyclic constant sheaf on an open immersion
with common smooth models. -/
theorem change_on_charts (sq : IsPullback k b a j) (s : D ⟶ pt) (h : CommonCharts j a) (n : ℕ) :
    IsIso ((higherBaseChangeMapAb a j k b sq.w n).app F(V,m)) := by
  apply isIso_of_forall_exists_isIso_smallEtalePullbackAb
  intro x
  obtain ⟨C, Y, M, e, z, t, g, he, ⟨c, hc⟩, hz, hq, hg, hf, hr⟩ := h (a x)
  have hd := IsPullback.of_hasPullback e a
  obtain ⟨v, -, hv⟩ := Scheme.exists_preimage_of_isPullback hd c x hc
  have hi := (IsPullback.of_hasPullback j e).flip
  obtain ⟨w, hw⟩ := model_square (pullback.snd j e) z g ((range_of_square hi).trans hr)
  let d := pullback.snd e a
  have : Etale d := MorphismProperty.of_isPullback (P := @Etale) hd inferInstance
  exact ⟨_, d, ⟨v, hv⟩, comparison_cube j a k b m sq s e _ _ hi d _ _
    (IsPullback.of_hasPullback k d).flip _ hd.w.symm z t g w hw n⟩

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
