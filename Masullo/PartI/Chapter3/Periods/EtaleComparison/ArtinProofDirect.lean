module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofFamily
public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofConstants
import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofValues
import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofGerms

/-!
# Direct image of a constant sheaf along a family

Local sections and preconnected fibres suffice to descend locally
constant sections, also over nonseparated and empty charts.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
open CategoryTheory Limits Abelian Opposite EtaleToClassicalSite
open Stacks.Cohomology.FreeYonedaUnivLE

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "Loc(" X ")" => localHomeo.Over ⊤ X
attribute [local instance] HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

variable {T S : TopCat.{0}} (U : Loc(T)) (p : U.left ⟶ S)
local notation "K" => localTopology T
local notation "J" => localTopology S
open TopologicalSpace
attribute [local instance high] GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

section
variable {E B D : TopCat.{0}}

/-- Sections over a jointly surjective family of local homeomorphisms. -/
@[expose] def LocalSections (q : E ⟶ B) : Prop :=
  ∀ x : B, ∃ (V : Loc(B)) (v : V.left) (r : V.left ⟶ E),
    V.hom v = x ∧ r ≫ q = V.hom

theorem LocalSections.surjective {q : E ⟶ B} (h : LocalSections q) : Function.Surjective q := by
  intro x
  obtain ⟨V, v, r, hv, hr⟩ := h x
  exact ⟨r v, (ConcreteCategory.congr_hom hr v).trans hv⟩

theorem LocalSections.pull {q : E ⟶ B} (h : LocalSections q) (g : D ⟶ B) :
    LocalSections (pullback.fst g q) := by
  intro x
  obtain ⟨V, v, r, hv, hr⟩ := h (g x)
  obtain ⟨z, _, hz⟩ := Types.exists_of_isPullback
    ((IsPullback.of_hasPullback V.hom g).map (forget TopCat)) v x hv
  exact ⟨(localBaseChange g).obj V, z,
    pullback.lift (pullback.snd V.hom g) (pullback.fst V.hom g ≫ r)
      (by erw [Category.assoc, hr, pullback.condition]; rfl), hz, pullback.lift_fst _ _ _⟩

theorem pullback_preconnected (q : E ⟶ B) (g : D ⟶ B)
    (h : ∀ b, IsPreconnected (q ⁻¹' {b})) (d : D) :
    IsPreconnected (pullback.fst g q ⁻¹' {d}) := by
  let Y := TopCat.of (q ⁻¹' {g d})
  have : PreconnectedSpace Y := isPreconnected_iff_preconnectedSpace.mp (h (g d))
  let a : Y ⟶ D := TopCat.ofHom ⟨fun _ => d, continuous_const⟩
  let b : Y ⟶ E := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩
  let i := pullback.lift a b (show a ≫ g = b ≫ q from TopCat.ext fun y => y.property.symm)
  suffices Set.range i = pullback.fst g q ⁻¹' {d} by
    rw [← this]
    exact isPreconnected_range i.hom.continuous
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    exact ConcreteCategory.congr_hom (pullback.lift_fst _ _ _) y
  · intro hz
    have hd : pullback.fst g q z = d := hz
    have he : q (pullback.snd g q z) = g d :=
      (ConcreteCategory.congr_hom (pullback.condition (f := g) (g := q)) z).symm.trans
        (congrArg g hd)
    let y : Y := ⟨_, he⟩
    refine ⟨y, Types.ext_of_isPullback ((IsPullback.of_hasPullback g q).map (forget TopCat))
      ?_ ?_⟩
    · exact (ConcreteCategory.congr_hom (pullback.lift_fst _ _ _) y).trans hd.symm
    · exact ConcreteCategory.congr_hom (pullback.lift_snd _ _ _) y

end

variable (A : Ab₁)

private theorem family_injective (h : LocalSections p) :
    Presheaf.IsLocallyInjective (J) (constants (K) (family U p) A) := by
  constructor
  rintro ⟨V⟩ a b hab x
  obtain ⟨z, -⟩ := (h.pull V.hom).surjective x
  exact ⟨V, 𝟙 _, constant_injective A (U := (family U p).obj V) z hab, x, rfl⟩

private theorem family_surjective (h : LocalSections p)
    (c : ∀ x, IsPreconnected (p ⁻¹' {x})) :
    Presheaf.IsLocallySurjective (J) (constants (K) (family U p) A) := by
  constructor
  intro V a x
  obtain ⟨f, hf⟩ := section_values A (U := (family U p).obj V) a
  obtain ⟨W, w, r, hw, hr⟩ := h.pull V.hom x
  have hg : IsLocallyConstant (fun y => f (r y)) :=
    f.isLocallyConstant.comp_continuous r.hom.continuous
  let O : Opens W.left := ⟨{y | f (r y) = f (r w)},
    IsLocallyConstant.iff_isOpen_fiber_apply.mp hg w⟩
  let Z := (MorphismProperty.Over.map ⊤ V.prop).obj (part W O)
  let i : Z ⟶ V := MorphismProperty.Over.homMk (part W O).hom rfl trivial
  refine ⟨Z, i, ⟨f (r w), hf ((family U p).map i) _ ?_⟩, (⟨w, rfl⟩ : O), hw⟩
  intro y
  let z : O := pullback.fst Z.hom p y
  refine Eq.trans ?_ (show f (r z.val) = f (r w) from z.property)
  apply f.apply_eq_of_isPreconnected (pullback_preconnected p V.hom c (W.hom z.val))
  · exact ConcreteCategory.congr_hom (pullback.lift_fst _ _ _) y
  · exact ConcreteCategory.congr_hom hr z.val

/-- Constant coefficients descend unchanged by direct image. -/
theorem direct_constant (h : LocalSections p) (c : ∀ x, IsPreconnected (p ⁻¹' {x})) :
    Nonempty (((constantSheaf (J) Ab₁).obj A) ≅
      ((family U p).sheafPushforwardContinuous Ab₁ (J) (K)).obj
        ((constantSheaf (K) Ab₁).obj A)) := by
  have hw : (J).W (constants (K) (family U p) A) :=
    ((J).W_iff_isLocallyBijective _).mpr ⟨family_injective U p A h, family_surjective U p A h c⟩
  let Y := ((family U p).sheafPushforwardContinuous Ab₁ (J) (K)).obj
    ((constantSheaf (K) Ab₁).obj A)
  let u := ((sheafificationAdjunction (J) Ab₁).homEquiv _ Y).symm (constants (K) (family U p) A)
  have : IsIso u := sheafification_iso _ hw
  exact ⟨asIso u⟩

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
