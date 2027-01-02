module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofOpens
public import Mathlib.Algebra.Homology.Square
import Mathlib.Topology.Sheaves.SheafCondition.PairwiseIntersections
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Mayer–Vietoris for open parts of a classical chart

The site is large relative to its homs. We use the free abelian sheaf
in the larger coefficient universe, and check the pushout by applying
the ordinary sheaf condition on the opens of the chart.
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

variable {T : TopCat.{0}} (U : Loc(T))
local notation "K" => localTopology T
local notation "J" => Opens.grothendieckTopology U.left
local notation "P" => MorphismProperty.Over.map ⊤ U.prop

/-- Free abelian sheaves on the open parts of one chart. -/
@[expose] def openFree : Opens U.left ⥤ Sheaf (K) Ab₁ :=
  pieces U ⋙ freeYoneda.{1} (K)

variable (V W : Opens U.left)

private theorem map_mono (j : V ⟶ W) : Mono ((openFree U).map j) := by
  have : Mono ((pieces U).map j) := by
    constructor
    intro Z g h e
    apply cancel_left (i := (pieces U).map j) _ e
    exact fun _ _ h => Subtype.ext (congrArg (fun z : W => z.val) h)
  change Mono ((freeYoneda.{1} (K)).map ((pieces U).map j))
  infer_instance

local notation "a" => (homOfLE inf_le_left : V ⊓ W ⟶ V)
local notation "b" => (homOfLE inf_le_right : V ⊓ W ⟶ W)
local notation "c" => (homOfLE le_sup_left : V ⟶ V ⊔ W)
local notation "d" => (homOfLE le_sup_right : W ⟶ V ⊔ W)
local notation "F" => openFree U

private theorem push (E : Sheaf (K) Ab₁)
    (f : (F).obj V ⟶ E) (g : (F).obj W ⟶ E)
    (h : (F).map a ≫ f = (F).map b ≫ g) :
    ∃! u : (F).obj (V ⊔ W) ⟶ E, (F).map c ≫ u = f ∧ (F).map d ≫ u = g := by
  let Q : TopCat.Sheaf Ab₁ U.left :=
    ((pieces U).sheafPushforwardContinuous Ab₁ (J) (K)).obj E
  have sq := (IsPullback.of_isLimit (TopCat.Sheaf.isLimitPullbackCone Q V W)).map (forget Ab₁)
  let e (O : Opens U.left) := sectionsEquiv.{1} ((pieces U).obj O) E
  have nat {O P₀ : Opens U.left} (i : O ⟶ P₀) (z : (F).obj P₀ ⟶ E) :
      e O ((F).map i ≫ z) = Q.obj.map i.op (e P₀ z) :=
    sectionsEquiv_naturality_left ((pieces U).map i) E z
  have hc : Q.obj.map (a).op (e V f) = Q.obj.map (b).op (e W g) := by
    erw [← nat, ← nat, h]
    rfl
  obtain ⟨y, hy, hz⟩ := Types.exists_of_isPullback sq (e V f) (e W g) hc
  obtain ⟨u, rfl⟩ := (e (V ⊔ W)).surjective y
  refine ⟨u, ⟨(e V).injective ((nat c u).trans hy),
    (e W).injective ((nat d u).trans hz)⟩, ?_⟩
  rintro v ⟨hv, hw⟩
  apply (e (V ⊔ W)).injective
  exact Types.ext_of_isPullback sq
    (((nat c v).symm.trans (congrArg (e V) hv)).trans hy.symm)
    (((nat d v).symm.trans (congrArg (e W) hw)).trans hz.symm)

theorem open_pushout : IsPushout ((F).map a) ((F).map b) ((F).map c) ((F).map d) where
  w := by rw [← Functor.map_comp, ← Functor.map_comp, Subsingleton.elim (a ≫ c) (b ≫ d)]
  isColimit' := ⟨PushoutCocone.isColimitAux' _ (fun s => by
    let ex := push U V W s.pt s.inl s.inr s.condition
    let u := Classical.choose ex
    have hu := Classical.choose_spec ex
    exact ⟨u, hu.1.1, hu.1.2, fun {m} h₁ h₂ => hu.2 m ⟨h₁, h₂⟩⟩)⟩

/-- The two-open cover yields a short complex of free abelian sheaves. -/
@[expose] def unionComplex : ShortComplex (Sheaf (K) Ab₁) :=
  ShortComplex.mk (biprod.lift ((F).map a) (-((F).map b)))
    (biprod.desc ((F).map c) ((F).map d))
    (by rw [biprod.lift_desc, Preadditive.neg_comp, (open_pushout U V W).w, add_neg_cancel])

/-- Exactness holds in the coefficient universe of the comparison. -/
theorem union_exact : (unionComplex U V W).ShortExact := by
  let sq : Square (Sheaf (K) Ab₁) :=
    { f₁₂ := (F).map a
      f₁₃ := (F).map b
      f₂₄ := (F).map c
      f₃₄ := (F).map d
      fac := (open_pushout U V W).w }
  have hp : sq.IsPushout := open_pushout U V W
  have hex := ((unionComplex U V W).exact_and_epi_g_iff_g_is_cokernel).mpr
    ⟨hp.isColimitCokernelCofork⟩
  refine { exact := hex.1, epi_g := hex.2, mono_f := ?_ }
  have hh : Mono ((unionComplex U V W).f ≫ biprod.fst) := by
    dsimp only [unionComplex]
    rw [biprod.lift_fst]
    exact map_mono U _ _ _
  exact mono_of_mono _ biprod.fst

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
