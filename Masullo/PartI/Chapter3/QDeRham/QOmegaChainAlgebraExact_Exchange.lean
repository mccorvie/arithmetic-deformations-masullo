module

public import Masullo.PartI.Chapter3.QDeRham.QOmegaChainAlgebraExact_Roofs
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan
import Masullo.PartI.Chapter3.QDeRham.QOmegaChainAlgebraExact_Exchange_Imports

/-!
# Passing an extension of spans to arbitrary towers of diagrams

A functorial extension on individual algebras works pointwise, including
for a large indexing category. The pullback and path arguments apply on
the product of the indexing categories.
-/

noncomputable section
namespace Masullo.Complete.CrystallineSite.QOmegaAlgebra.Roofs

open CategoryTheory Limits Opposite Masullo.ADII Masullo.ADII.Hab Masullo.ADII.Scholze
  Masullo.ADII.Higher Higher.IAlgebra Spans WalkingSpan.Hom

section
variable {C : Type*} [Category* C] (W : MorphismProperty C)

local notation "at0" => Functor.obj (evaluation WalkingSpan C) WalkingSpan.zero
local notation "atL" => Functor.obj (evaluation WalkingSpan C) WalkingSpan.left
local notation "atR" => Functor.obj (evaluation WalkingSpan C) WalkingSpan.right

/-- Functorial extension for a span B ← D → X. Resolve the right leg by
T → R over D → X, then map R to Z under B. Only spans with weak left
leg are tested. No universal property of the resulting square is needed. -/
public structure Exchange where
  T : (WalkingSpan ⥤ C) ⥤ C
  R : (WalkingSpan ⥤ C) ⥤ C
  Z : (WalkingSpan ⥤ C) ⥤ C
  t : T ⟶ at0
  a : T ⟶ R
  p : R ⟶ atR
  q : R ⟶ Z
  s : atL ⟶ Z
  test : ∀ F : WalkingSpan ⥤ C, W (F.map fst) →
    W (t.app F) ∧ W (p.app F) ∧ W (q.app F) ∧
    a.app F ≫ p.app F = t.app F ≫ F.map snd ∧
    a.app F ≫ q.app F = t.app F ≫ F.map fst ≫ s.app F

variable {W} (E : Exchange W)
open Localization.Construction

private def roofSpan {B X : C} (M : Roof W B X) := Limits.span M.d M.f

private def iso {B X : C} (M : Roof W B X) : W.Q.obj X ≅ W.Q.obj (E.Z.obj (roofSpan M)) :=
  let h := E.test (roofSpan M) M.hd
  (wIso _ h.2.1).symm ≪≫ wIso _ h.2.2.1

private theorem fac {B X : C} (M : Roof W B X) :
    W.Q.map M.d ≫ W.Q.map (E.s.app (roofSpan M)) = W.Q.map M.f ≫ (iso E M).hom := by
  let F := roofSpan M
  obtain ⟨ht, hp, hq, ha, hb⟩ := E.test F M.hd
  have := W.Q_inverts _ ht
  apply (cancel_epi (W.Q.map (E.t.app F))).mp
  simp only [iso]
  erw [← W.Q.map_comp, ← W.Q.map_comp, ← hb, ← Category.assoc (W.Q.map (E.t.app F)),
    ← W.Q.map_comp, ← ha, W.Q.map_comp, W.Q.map_comp, Category.assoc, ← wIso_hom _ hp,
    Iso.hom_inv_id_assoc]
  erw [wIso_hom]

private def fill : Fill W where
  Z M := E.Z.obj (roofSpan M)
  s M := E.s.app (roofSpan M)
  e M := iso E M
  fac M := fac E M
  map M N b x i h k := by
    let v : roofSpan M ⟶ roofSpan N := spanHomMk i b x h k
    refine ⟨E.Z.map v, (E.s.naturality v).symm, ?_⟩
    have hM := E.test (roofSpan M) M.hd
    have hN := E.test (roofSpan N) N.hd
    apply (cancel_epi (wIso _ hM.2.1).hom).mp
    unfold iso
    erw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, wIso_hom _ hM.2.2.1, wIso_hom _ hN.2.2.1]
    erw [Category.assoc, Iso.hom_inv_id_assoc, wIso_hom, ← Category.assoc (W.Q.map (E.p.app _)),
      ← W.Q.map_comp (E.p.app (roofSpan M)) x, ← E.p.naturality v, W.Q.map_comp, Category.assoc, ← wIso_hom _ hN.2.1,
      Iso.hom_inv_id_assoc, ← W.Q.map_comp, ← W.Q.map_comp, E.q.naturality]

section
variable (J : Type*) [Category* J]
local notation "flip" => flipFunctor WalkingSpan J C
local notation "right" => Functor.whiskeringRight J (WalkingSpan ⥤ C) C

private def onDiagrams : Exchange (diagramEquivalences W J) where
  T := flip ⋙ (right).obj E.T
  R := flip ⋙ (right).obj E.R
  Z := flip ⋙ (right).obj E.Z
  t := Functor.whiskerLeft flip ((right).map E.t)
  a := Functor.whiskerLeft flip ((right).map E.a)
  p := Functor.whiskerLeft flip ((right).map E.p)
  q := Functor.whiskerLeft flip ((right).map E.q)
  s := Functor.whiskerLeft flip ((right).map E.s)
  test F h := by
    have H (j : J) := E.test (F.flip.obj j) (h j)
    exact ⟨fun j => (H j).1, fun j => (H j).2.1, fun j => (H j).2.2.1,
      NatTrans.ext (funext fun j => (H j).2.2.2.1), NatTrans.ext (funext fun j => (H j).2.2.2.2)⟩

end
end


local notation "CA" => ChainAlgebra (CommRingCat.of Habiro)
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of Habiro)
local notation "WH" => RelativeAlgebra.weakEquivalences Habiro
local notation "oneI" => FintypeCat.of (Fin 1)
attribute [local instance] HasDerivedCategory.standard

variable {J : Type 1} [Category.{0} J]
local notation "C" => ℕᵒᵖ ⥤ J ⥤ CA
local notation "D" => ℕᵒᵖ × J ⥤ CA
local notation "W" => diagramEquivalences (diagramEquivalences (WH) J) ℕᵒᵖ

private def surj : MorphismProperty (C) := fun _ _ f => ∀ n j, Trivial ((f.app n).app j)

private theorem trans {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : surj f) (hg : surj g) : surj (f ≫ g) := by
  intro n j I hi
  exact ⟨quasiIso_comp _ _ (hφ := (hf n j I hi).1) (hφ' := (hg n j I hi).1),
    fun m => ((hg n j I hi).2 m).comp ((hf n j I hi).2 m)⟩

private theorem detect {X Y : C} (f : X ⟶ Y) (hf : IsIso ((W).Q.map f)) : W f := by
  intro n j
  let F := (evaluation ℕᵒᵖ _).obj n ⋙ (evaluation J _).obj j ⋙ (Ev) ⋙ DerivedCategory.Q
  have h : (W).IsInvertedBy F := fun _ _ g hg =>
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (hg n j)
  let e := eqToIso (Localization.Construction.fac _ h)
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
    ((NatIso.isIso_map_iff e _).mp ((Localization.Construction.lift _ h).map_isIso ((W).Q.map f)))

section
variable {A : ℕᵒᵖ ⥤ J ⥤ ChainAlgebra (CommRingCat.of Habiro)} {P : ℕᵒᵖ × J ⥤ ChainAlgebra (CommRingCat.of Habiro)}

private def outMap (f : P ⟶ Functor.uncurry.obj A) : Functor.curry.obj P ⟶ A :=
  Functor.curry.map f ≫ Functor.currying.unitIso.inv.app A

private def inMap (f : Functor.uncurry.obj A ⟶ P) : A ⟶ Functor.curry.obj P :=
  Functor.currying.unitIso.hom.app A ≫ Functor.curry.map f

private theorem out_app (f : P ⟶ Functor.uncurry.obj A) (n : ℕᵒᵖ) (j : J) :
    ((outMap f).app n).app j = f.app (n,j) := Category.comp_id _

private theorem in_app (f : Functor.uncurry.obj A ⟶ P) (n : ℕᵒᵖ) (j : J) :
    ((inMap f).app n).app j = f.app (n,j) := Category.id_comp _

private theorem out_trivial (f : P ⟶ Functor.uncurry.obj A) (h : ∀ i, Trivial (f.app i)) :
    surj (outMap f) := fun n j => by rw [out_app]; exact h (n,j)

private theorem fraction {Y : D} {e : Functor.uncurry.obj A ⟶ Y}
    (h : ∃ (P : D) (l : P ⟶ Functor.uncurry.obj A) (r : P ⟶ Y) (i : Functor.uncurry.obj A ⟶ P),
      (∀ j, Trivial (l.app j)) ∧ (∀ j, Trivial (r.app j)) ∧ i ≫ l = 𝟙 _ ∧ i ≫ r = e) :
    Fraction surj (inMap e) := by
  obtain ⟨P, l, r, i, hl, hr, hil, hir⟩ := h
  refine ⟨_, outMap l, Functor.curry.map r, inMap i, out_trivial _ hl, fun n j => hr (n,j), ?_, ?_⟩
  · refine NatTrans.ext (funext fun n => NatTrans.ext (funext fun j => ?_))
    rw [NatTrans.comp_app, NatTrans.comp_app, in_app, out_app]
    exact congr_app hil (n,j)
  · refine NatTrans.ext (funext fun n => NatTrans.ext (funext fun j => ?_))
    rw [NatTrans.comp_app, NatTrans.comp_app, in_app, in_app]
    exact congr_app hir (n,j)

end

private def system : System (W) where
  T := surj
  weak := fun _ _ _ hf n j => (hf n j oneI ⟨0⟩).1
  trans := trans
  detect := detect
  pull f g hg := by
    obtain ⟨P, p, q, e, hp, lift, -⟩ := Spans.pull (Functor.uncurry.map f) (Functor.uncurry.map g)
      (fun i => hg i.1 i.2)
    refine ⟨_, outMap p, outMap q, ?_, out_trivial _ hp, ?_⟩
    · refine NatTrans.ext (funext fun n => NatTrans.ext (funext fun j => ?_))
      rw [NatTrans.comp_app, NatTrans.comp_app, out_app, NatTrans.comp_app, NatTrans.comp_app, out_app]
      exact congr_app e (n,j)
    · intro S a b hab
      obtain ⟨c, hc, hc'⟩ := lift (Functor.uncurry.map a) (Functor.uncurry.map b)
        (by rw [← Functor.map_comp, hab, Functor.map_comp])
      refine ⟨inMap c, ?_, ?_⟩
      · refine NatTrans.ext (funext fun n => NatTrans.ext (funext fun j => ?_))
        rw [NatTrans.comp_app, NatTrans.comp_app, in_app, out_app]
        exact congr_app hc (n,j)
      · refine NatTrans.ext (funext fun n => NatTrans.ext (funext fun j => ?_))
        rw [NatTrans.comp_app, NatTrans.comp_app, in_app, out_app]
        exact congr_app hc' (n,j)
  generate w hw := by
    obtain ⟨Y, e, he, hwe⟩ := Spans.generate (Functor.uncurry.map w) (fun i => hw i.1 i.2)
    refine ⟨_, inMap e, fraction he, ?_⟩
    have k : w ≫ inMap e = inMap (Functor.uncurry.map w ≫ e) := by
      refine NatTrans.ext (funext fun n => NatTrans.ext (funext fun j => ?_))
      rw [NatTrans.comp_app, NatTrans.comp_app, in_app, in_app]
      rfl
    rw [k]
    exact fraction hwe

/-- Transport the extension of single spans to towers before localizing. -/
public theorem tower (E : Exchange (WH)) (B : C) : BaseChange.PresentsUnder (W) B :=
  presents system (fill (onDiagrams (onDiagrams E J) ℕᵒᵖ)) B

end Masullo.Complete.CrystallineSite.QOmegaAlgebra.Roofs
