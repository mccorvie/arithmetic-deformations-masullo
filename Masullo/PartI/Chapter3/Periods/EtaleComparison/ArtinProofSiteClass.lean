module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ArtinProofPrimitive
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TorsorClassRestriction

/-!
# Restriction of classes with constant coefficients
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
variable {X Y : Scheme.{0}} (l : Y ⟶ X) {A B : Ab₁}
local notation "J" => Scheme.smallEtaleTopology X
local notation "K" => Scheme.smallEtaleTopology Y
local notation "H" => Functor.obj (constantSheaf J Ab₁) A
local notation "F" => Functor.obj (constantSheaf K Ab₁) B

/-- Étale restriction normalized by the canonical constant-sheaf isomorphism. -/
@[expose] def restrict_first (x : Sheaf.H.{2} (H) 1) :
    Sheaf.H.{2} ((constantSheaf K Ab₁).obj A) 1 :=
  Sheaf.H.map.{2} ((etaleAbelianInverseImageConstantIso.{0,0} l).hom.app A) 1
    (etaleCohomologyRestrictionMap.{0,0,2} l (H) 1 x)

private theorem restrict_character (χ : A ⟶ B) (V : X.Etale) (a : A) :
    ((etaleAbelianInverseImageDirectImageAdj.{0,0} l).homEquiv (H) (F)
      (((etaleAbelianInverseImageConstantIso.{0,0} l).hom.app A) ≫
        (constantSheaf K Ab₁).map χ)).hom.app (op V)
      (Stacks.ConstantSheaf.constantSheafSection (J) Ab₁ A V a) =
    Stacks.ConstantSheaf.constantSheafSection (K) Ab₁ B ((smallEtaleBaseChange l).obj V) (χ a) := by
  rw [Adjunction.homEquiv_naturality_right]
  change ((constantSheaf K Ab₁).map χ).hom.app (op ((smallEtaleBaseChange l).obj V))
    (((etaleAbelianInverseImageDirectImageAdj.{0,0} l).homEquiv (H) _
      ((etaleAbelianInverseImageConstantIso.{0,0} l).hom.app A)).hom.app (op V)
        (Stacks.ConstantSheaf.constantSheafSection (J) Ab₁ A V a)) = _
  have e := ConcreteCategory.congr_hom
    (constantSheafSection_comp_homEquiv_constantIso.{0,0} l A V) a
  rw [ConcreteCategory.comp_apply] at e
  rw [e]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (toSheafify_naturality (K) ((Functor.const Y.Etaleᵒᵖ).map χ))
      (op ((smallEtaleBaseChange l).obj V))) a).symm

local notation "G" => smallEtaleBaseChange l
local notation "η" => toSheafify J (Functor.obj (Functor.const (Scheme.Etale X)ᵒᵖ) A)
local notation "δ" => toSheafify K (Functor.obj (Functor.const (Scheme.Etale Y)ᵒᵖ) B)
variable {P : AbelianTorsor ((constantSheaf X.smallEtaleTopology Ab₁).obj A)}
  {U : X.Etale} {s : P.val.presheaf.obj (op U)}

private theorem label_on_site (χ : A ⟶ B)
    (g : ∀ V : X.Etale, P.val.presheaf.obj (op V) → (F).obj.obj (op ((G).obj V)))
    (hg : ∀ (V W : X.Etale) (i : W ⟶ V) z,
      g W (P.val.presheaf.map i.op z) = (F).obj.map ((G).map i).op (g V z))
    (he : ∀ (V : X.Etale) (a : A) z,
      g V (P.val.act _ (Multiplicative.ofAdd ((η).app (op V) a)) z) =
        HAdd.hAdd (α := (F).obj.obj (op ((G).obj V))) (β := (F).obj.obj (op ((G).obj V)))
        (γ := (F).obj.obj (op ((G).obj V))) ((δ).app (op ((G).obj V)) (χ a)) (g V z)) :
    Sheaf.H.map.{2} ((constantSheaf K Ab₁).map χ) 1 (restrict_first l (torsor_class P)) = 0 := by
  let T : AbelianTorsor (F) := ⟨trivialTorsor _, trivialTorsor_isTorsor _⟩
  let α : P.val.presheaf ⟶ (G).op ⋙ T.val.presheaf := {
    app V := ↾(fun z => Multiplicative.ofAdd (g V.unop z))
    naturality := by
      intro V W i
      apply ConcreteCategory.hom_ext
      intro z
      exact congrArg Multiplicative.ofAdd (hg V.unop W.unop i.unop z) }
  let c := (etaleAbelianInverseImageConstantIso.{0,0} l).hom.app A ≫ (constantSheaf K Ab₁).map χ
  let φ := (etaleAbelianInverseImageDirectImageAdj.{0,0} l).homEquiv (H) (F) c
  rw [restrict_first, ← Sheaf.H.map_comp_apply]
  refine Eq.trans
    (sheafHMap_etaleCohomologyRestrictionMap_torsorClass.{2,0,0} l (H) (F) c P T α ?_)
    (torsorIsoClassesEquivH1_trivial.{2} (F))
  intro V a z
  let D := (etaleAbelianDirectImage.{0,0} l).obj (F)
  change g V.unop (P.val.act _ (Multiplicative.ofAdd a) z) = HAdd.hAdd (α := D.obj.obj V) (β := D.obj.obj V) (γ := D.obj.obj V) (φ.hom.app V a) (g V.unop z)
  have hs : Presieve.IsSeparated J (D.obj ⋙ forget Ab₁) := by
    apply Presieve.IsSheaf.isSeparated
    rw [← isSheaf_iff_isSheaf_of_type]
    exact ((sheafCompose J (forget Ab₁)).obj D).property
  apply (hs _ (Presheaf.imageSieve_mem J (η) a)).ext
  rintro W i ⟨b, hb⟩
  change D.obj.map i.op (g V.unop (P.val.act _ (Multiplicative.ofAdd a) z)) =
    D.obj.map i.op (HAdd.hAdd (α := D.obj.obj V) (β := D.obj.obj V) (γ := D.obj.obj V) (φ.hom.app V a) (g V.unop z))
  have ha : P.val.presheaf.map i.op (P.val.act _ (Multiplicative.ofAdd a) z) =
      P.val.act _ (Multiplicative.ofAdd ((η).app (op W) b)) (P.val.presheaf.map i.op z) :=
    (P.val.naturality i.op _ _).trans
      (congrArg (fun x => P.val.act _ (Multiplicative.ofAdd x) _) hb.symm)
  have hn := ConcreteCategory.congr_hom (φ.hom.naturality i.op) a
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hn
  change (η).app (op W) b = (H).obj.map i.op a at hb
  have hm (x y : D.obj.obj (op V.unop)) :
      D.obj.map i.op (x+y) = D.obj.map i.op x + D.obj.map i.op y := map_add _ _ _
  refine Eq.trans ?_ (hm (φ.hom.app V a) (g V.unop z)).symm
  rw [← hn, ← hb]
  exact (hg _ _ i _).symm.trans ((congrArg (g W) ha).trans
    ((he _ _ _).trans (congrArg₂ (· + ·) (restrict_character l χ W b).symm (hg _ _ i _))))

/-- A character label on the base changed representative annihilates
the actual étale restriction of the torsor class. -/
theorem Represents.kills_restriction (r : Represents A P U s) (χ : A ⟶ B)
    (σ : A → (U ⟶ U))
    (hσ : ∀ (V : X.Etale) (f : V ⟶ U) (a : A),
      P.val.presheaf.map (f ≫ σ a).op s =
        P.val.act _ (Multiplicative.ofAdd ((η).app (op V) a)) (P.val.presheaf.map f.op s))
    (b : (F).obj.obj (op ((G).obj U))) (hb : ∀ d,
      (F).obj.map ((G).map (σ d)).op b =
        HAdd.hAdd (α := (F).obj.obj (op ((G).obj U))) (β := (F).obj.obj (op ((G).obj U)))
          (γ := (F).obj.obj (op ((G).obj U))) ((δ).app (op ((G).obj U)) (χ d)) b) :
    Sheaf.H.map.{2} ((constantSheaf K Ab₁).map χ) 1 (restrict_first l (torsor_class P)) = 0 := by
  let t (V : X.Etale) := Equiv.ofBijective _ (r V)
  let g (V : X.Etale) (z : P.val.presheaf.obj (op V)) :=
    (F).obj.map ((G).map ((t V).symm z)).op b
  have val (V : X.Etale) (i : V ⟶ U) :
      g V (P.val.presheaf.map i.op s) = (F).obj.map ((G).map i).op b := by
    change (F).obj.map ((G).map ((t V).symm (t V i))).op b = _
    rw [Equiv.symm_apply_apply]
  apply label_on_site l χ g
  · intro V W i z
    obtain ⟨k, hk⟩ := (r V).surjective z
    change P.val.presheaf.map k.op s = z at hk
    rw [← hk, val, ← types_comp_apply, ← P.val.presheaf.map_comp, ← op_comp, val,
      Functor.map_comp, op_comp, (F).obj.map_comp, ConcreteCategory.comp_apply]
  · intro V a z
    obtain ⟨k, hk⟩ := (r V).surjective z
    change P.val.presheaf.map k.op s = z at hk
    rw [← hk, ← hσ, val, val, Functor.map_comp, op_comp, (F).obj.map_comp,
      ConcreteCategory.comp_apply, hb, map_add]
    exact congrArg (· + _)
      (ConcreteCategory.congr_hom ((δ).naturality ((G).map k).op) (χ a)).symm

end

end Masullo.Complete.BettiLattices.EtaleComparison.ArtinProof
