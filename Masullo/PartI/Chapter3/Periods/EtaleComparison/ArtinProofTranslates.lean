module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofRepresent
import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofLabel
import TauCeti.AlgebraicGeometry.Sites.Etale.Covering

/-!
# Translations on the representing étale object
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

open Stacks.Cohomology.Torsors

section
variable {X : Scheme.{0}} {A : Ab₁}
local notation "J" => Scheme.smallEtaleTopology X
local notation "H" => Functor.obj (constantSheaf J Ab₁) A
local notation "η" => toSheafify J (Functor.obj (Functor.const (Scheme.Etale X)ᵒᵖ) A)
variable {P : AbelianTorsor ((constantSheaf X.smallEtaleTopology Ab₁).obj A)} {U : X.Etale} {s : P.val.presheaf.obj (op U)}

/-- The representing morphism is surjective by local nonemptiness. -/
theorem Represents.surjective (h : Represents A P U s) : Surjective U.hom := by
  let T := Scheme.Etale.mk (𝟙 X)
  obtain ⟨R, hR, hs⟩ := P.property T
  constructor
  intro x
  obtain ⟨V, f, v, hf, hv⟩ := (Scheme.mem_smallEtaleTopology_iff R).mp hR x
  obtain ⟨z⟩ := hs hf
  obtain ⟨g, -⟩ := (h V).surjective z
  have e : g.left ≫ U.hom = f.left ≫ T.hom :=
    (MorphismProperty.Over.w g).trans (MorphismProperty.Over.w f).symm
  exact ⟨g.left v, (congrArg (fun j : V.left ⟶ X => j v) e).trans hv⟩

private theorem unique_label {V : X.Etale} (v : V.left) (a b : A)
    (h : (η).app (op V) a = (η).app (op V) b) : a = b := by
  refine label_equalizer (J) (V := V) ?_ A h
  intro R hR
  obtain ⟨W, i, _, hi, -⟩ := (Scheme.mem_smallEtaleTopology_iff _).mp hR v
  exact ⟨W, i, hi⟩

private theorem act_map {V W : X.Etale} (i : V ⟶ W) (a : A)
    (z : P.val.presheaf.obj (op W)) :
    P.val.presheaf.map i.op (P.val.act _ (Multiplicative.ofAdd ((η).app (op W) a)) z) =
      P.val.act _ (Multiplicative.ofAdd ((η).app (op V) a)) (P.val.presheaf.map i.op z) := by
  have e : (H).obj.map i.op ((η).app (op W) a) = (η).app (op V) a :=
    (ConcreteCategory.congr_hom ((η).naturality i.op) a).symm
  exact (P.val.naturality i.op _ z).trans
    (congrArg (fun x => P.val.act (op V) (Multiplicative.ofAdd x) _) e)

private theorem make_translations (h : Represents A P U s) :
    ∃ σ : A → (U ⟶ U), ∀ (V : X.Etale) (f : V ⟶ U) (a : A),
      P.val.presheaf.map (f ≫ σ a).op s =
        P.val.act _ (Multiplicative.ofAdd ((η).app (op V) a)) (P.val.presheaf.map f.op s) := by
  choose σ hσ using fun a : A => (h U).surjective
    (P.val.act _ (Multiplicative.ofAdd ((η).app (op U) a)) s)
  refine ⟨σ, ?_⟩
  intro V f a
  have e : P.val.presheaf.map (σ a).op s = _ := hσ a
  rw [op_comp, Functor.map_comp, types_comp_apply, e]
  exact act_map f a s

/-- Coordinates on a represented torsor, including the formula
for their action on every section through the universal element. -/
theorem Represents.coordinates (h : Represents A P U s) :
    ∃ σ : A → (U ⟶ U), (∀ (V : X.Etale) (f : V ⟶ U) (a : A),
      P.val.presheaf.map (f ≫ σ a).op s =
        P.val.act _ (Multiplicative.ofAdd ((η).app (op V) a)) (P.val.presheaf.map f.op s)) ∧
      σ 0 = 𝟙 U ∧ (∀ a b, σ (a+b) = σ b ≫ σ a) ∧
      (∀ (V : X.Etale) (f : V ⟶ U) (_ : V.left) (a b : A), f ≫ σ a = f ≫ σ b → a = b) ∧
      ∀ (V : X.Etale) (f g : V ⟶ U) (v : V.left),
        ∃ (W : X.Etale) (i : W ⟶ V) (a : A), v ∈ Set.range i.left ∧ i ≫ f ≫ σ a = i ≫ g := by
  obtain ⟨σ, hσ⟩ := make_translations h
  have spec (a : A) : P.val.presheaf.map (σ a).op s =
      P.val.act _ (Multiplicative.ofAdd ((η).app (op U) a)) s := by
    simpa only [Category.id_comp, op_id, P.val.presheaf.map_id, types_id_apply] using hσ U (𝟙 U) a
  refine ⟨σ, hσ, ?_, ?_, ?_, ?_⟩
  · apply (h U).injective
    change P.val.presheaf.map (σ 0).op s = P.val.presheaf.map (𝟙 U).op s
    rw [spec, map_zero, op_id, P.val.presheaf.map_id, types_id_apply]
    exact P.val.one_act _ _
  · intro a b
    apply (h U).injective
    change P.val.presheaf.map (σ (a+b)).op s = P.val.presheaf.map (σ b ≫ σ a).op s
    rw [spec, map_add, hσ, spec]
    exact act_ofAdd_add _ P _ _ _ _
  · intro V f v a b e
    have h₁ := (hσ V f a).symm.trans ((congrArg (fun u : V ⟶ U =>
      P.val.presheaf.map u.op s) e).trans (hσ V f b))
    apply unique_label v
    exact (torsorDifference_eq_of_act (H) P (op V) _ _ _ h₁).symm.trans
      (torsorDifference_eq_of_act (H) P (op V) _ _ _ rfl)
  · intro V f g v
    let d := torsorDifference (H) P (op V) (P.val.presheaf.map g.op s) (P.val.presheaf.map f.op s)
    obtain ⟨W, i, w, ⟨a, ha⟩, hw⟩ := (Scheme.mem_smallEtaleTopology_iff _).mp
      (Presheaf.imageSieve_mem J (η) (U := op V) d) v
    refine ⟨W, i, a, ⟨w, hw⟩, ?_⟩
    apply (h W).injective
    change P.val.presheaf.map (i ≫ f ≫ σ a).op s = P.val.presheaf.map (i ≫ g).op s
    rw [← Category.assoc, hσ, op_comp, op_comp, Functor.map_comp, Functor.map_comp,
      types_comp_apply, types_comp_apply]
    change (η).app (op W) a = (H).obj.map i.op d at ha
    dsimp only [d] at ha
    rw [ha, torsorDifference_naturality]
    exact torsorDifference_act _ _ _ _ _

/-- Translations act freely on arrows from nonempty objects. Any pair
of arrows differ by such a translation locally in the étale topology. -/
theorem Represents.translations (h : Represents A P U s) :
    ∃ σ : A → (U ⟶ U), σ 0 = 𝟙 U ∧ (∀ a b, σ (a+b) = σ b ≫ σ a) ∧
      (∀ (V : X.Etale) (f : V ⟶ U) (_ : V.left) (a b : A), f ≫ σ a = f ≫ σ b → a = b) ∧
      ∀ (V : X.Etale) (f g : V ⟶ U) (v : V.left),
        ∃ (W : X.Etale) (i : W ⟶ V) (a : A), v ∈ Set.range i.left ∧ i ≫ f ≫ σ a = i ≫ g := by
  obtain ⟨σ, -, hσ⟩ := h.coordinates
  exact ⟨σ, hσ⟩

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
