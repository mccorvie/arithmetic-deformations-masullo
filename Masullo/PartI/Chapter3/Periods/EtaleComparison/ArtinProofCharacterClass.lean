module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofRepresent
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Torsors.FirstCohomology.EquivH1

/-!
# Equivariant labels and the cohomology class of a torsor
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
variable {X : Scheme.{0}} {A B : Ab₁}
local notation "J" => Scheme.smallEtaleTopology X
local notation "H" => Functor.obj (constantSheaf J Ab₁) A
local notation "F" => Functor.obj (constantSheaf J Ab₁) B
local notation "η(" D ")" => toSheafify J (Functor.obj (Functor.const (Scheme.Etale X)ᵒᵖ) D)
variable {P : AbelianTorsor ((constantSheaf X.smallEtaleTopology Ab₁).obj A)}
  {U : X.Etale} {s : P.val.presheaf.obj (op U)}

/-- A degree-one class with the same universes as the comparison. -/
@[expose] def torsor_class (Q : AbelianTorsor (H)) : Sheaf.H.{2} (H) 1 :=
  torsorIsoClassesEquivH1.{2} (H) (Quotient.mk (torsorSetoid (H)) Q)

theorem torsor_class_surjective (x : Sheaf.H.{2} (H) 1) :
    ∃ Q : AbelianTorsor (H), torsor_class Q = x := by
  obtain ⟨q, hq⟩ := (torsorIsoClassesEquivH1.{2} (H)).surjective x
  obtain ⟨Q, rfl⟩ := Quotient.exists_rep q
  exact ⟨Q, hq⟩

private theorem class_of_label (χ : A ⟶ B)
    (g : ∀ V : X.Etale, P.val.presheaf.obj (op V) → (F).obj.obj (op V))
    (hg : ∀ (V W : X.Etale) (i : W ⟶ V) z,
      g W (P.val.presheaf.map i.op z) = (F).obj.map i.op (g V z))
    (he : ∀ (V : X.Etale) (a : A) z,
      g V (P.val.act _ (Multiplicative.ofAdd ((η(A)).app (op V) a)) z) =
        HAdd.hAdd (α := (F).obj.obj (op V)) (β := (F).obj.obj (op V))
        (γ := (F).obj.obj (op V)) ((η(B)).app (op V) (χ a)) (g V z)) :
    Sheaf.H.map.{2} ((constantSheaf J Ab₁).map χ) 1 (torsor_class P) = 0 := by
  let T : AbelianTorsor (F) := ⟨trivialTorsor _, trivialTorsor_isTorsor _⟩
  let q : P.val.presheaf ⟶ T.val.presheaf := {
    app V := ↾(fun z => Multiplicative.ofAdd (g V.unop z))
    naturality := by
      intro V W i
      apply ConcreteCategory.hom_ext
      intro z
      exact congrArg Multiplicative.ofAdd (hg V.unop W.unop i.unop z) }
  let φ := (constantSheaf J Ab₁).map χ
  refine Eq.trans (torsorIsoClassesEquivH1_naturality.{2} φ P T q ?_)
    (torsorIsoClassesEquivH1_trivial.{2} (F))
  intro V a z
  change g V.unop (P.val.act _ (Multiplicative.ofAdd a) z) =
    φ.hom.app V a + g V.unop z
  have hs : Presieve.IsSeparated J ((F).obj ⋙ forget Ab₁) := by
    apply Presieve.IsSheaf.isSeparated
    rw [← isSheaf_iff_isSheaf_of_type]
    exact ((sheafCompose J (forget Ab₁)).obj F).property
  apply (hs _ (Presheaf.imageSieve_mem J (η(A)) a)).ext
  rintro W i ⟨b, hb⟩
  change (F).obj.map i.op (g V.unop (P.val.act _ (Multiplicative.ofAdd a) z)) =
    (F).obj.map i.op (φ.hom.app V a + g V.unop z)
  have ha : P.val.presheaf.map i.op (P.val.act _ (Multiplicative.ofAdd a) z) =
      P.val.act _ (Multiplicative.ofAdd ((η(A)).app (op W) b)) (P.val.presheaf.map i.op z) :=
    (P.val.naturality i.op _ _).trans
      (congrArg (fun x => P.val.act _ (Multiplicative.ofAdd x) _) hb.symm)
  have hn := ConcreteCategory.congr_hom (φ.hom.naturality i.op) a
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hn
  rw [← hg, ha, he, hg, map_add, ← hn]
  have hd := ConcreteCategory.congr_hom (NatTrans.congr_app
    (toSheafify_naturality (J) ((Functor.const X.Etaleᵒᵖ).map χ)) (op W)) b
  change (η(A)).app (op W) b = (H).obj.map i.op a at hb
  rw [← hb]
  exact congrArg (fun zz : (F).obj.obj (op W) => zz + (F).obj.map i.op (g V.unop z)) hd

/-- A label on the representative that transforms by a character
annihilates the class after applying the character to coefficients. -/
theorem Represents.kills_character (r : Represents A P U s) (χ : A ⟶ B)
    (σ : A → (U ⟶ U))
    (hσ : ∀ (V : X.Etale) (f : V ⟶ U) (a : A),
      P.val.presheaf.map (f ≫ σ a).op s =
        P.val.act _ (Multiplicative.ofAdd ((η(A)).app (op V) a)) (P.val.presheaf.map f.op s))
    (b : (F).obj.obj (op U)) (hb : ∀ d,
      (F).obj.map (σ d).op b = HAdd.hAdd (α := (F).obj.obj (op U)) (β := (F).obj.obj (op U))
        (γ := (F).obj.obj (op U)) ((η(B)).app (op U) (χ d)) b) :
    Sheaf.H.map.{2} ((constantSheaf J Ab₁).map χ) 1 (torsor_class P) = 0 := by
  let t (V : X.Etale) := Equiv.ofBijective _ (r V)
  let g (V : X.Etale) (z : P.val.presheaf.obj (op V)) := (F).obj.map ((t V).symm z).op b
  have val (V : X.Etale) (i : V ⟶ U) :
      g V (P.val.presheaf.map i.op s) = (F).obj.map i.op b := by
    change (F).obj.map ((t V).symm (t V i)).op b = _
    rw [Equiv.symm_apply_apply]
  apply class_of_label χ g
  · intro V W i z
    obtain ⟨k, hk⟩ := (r V).surjective z
    change P.val.presheaf.map k.op s = z at hk
    rw [← hk, val, ← types_comp_apply, ← P.val.presheaf.map_comp, ← op_comp, val,
      op_comp, (F).obj.map_comp, ConcreteCategory.comp_apply]
  · intro V a z
    obtain ⟨k, hk⟩ := (r V).surjective z
    change P.val.presheaf.map k.op s = z at hk
    rw [← hk, ← hσ, val, val, op_comp, (F).obj.map_comp, ConcreteCategory.comp_apply, hb, map_add]
    exact congrArg (· + _) (ConcreteCategory.congr_hom ((η(B)).naturality k.op) (χ a)).symm

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
