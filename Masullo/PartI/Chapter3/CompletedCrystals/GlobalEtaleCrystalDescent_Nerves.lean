module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Recognition
import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Nerves_Imports

/-! # The localized and enlarged polynomial nerves -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.EtaleDescent.OpenNerve
open CategoryTheory Limits Opposite Masullo.ADII Masullo.ADII.Affine ClassicalCech
open Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Lifting Presented
local notation "Δ" => SimplexCategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => Δ × J × J
local notation "Sm" => smoothRings.FullSubcategory

open PDPrism Masullo.ADII.Scholze.RelativeNerve

section
variable (P : Presented)

theorem hasAug (a : Δ) :
    ∃ p : Aug (stageRing P.ring P.list a.len) P.ring.obj,
      ∀ j i, p.p (stageVariable P.ring P.list j i) = (P.list.val.equivFin.symm i).val := by
  obtain ⟨p,h,k,l⟩ := exists_stageAug P.ring P.list a.len
  exact ⟨⟨p,h,k⟩,l⟩

@[expose] def baseModel (a : Δ) :
    Model P.ring (label P a.len) ((redObj (DV P.ring P.list) 1).obj a) :=
  ⟨original P a.len (hasAug P a).choose (hasAug P a).choose_spec,
    listSpecialEquiv P.ring P.list a⟩

theorem baseAction {a b : Δ} (θ : a ⟶ b) :
    let f := (redObj (DV P.ring P.list) 1).map θ
    (baseModel P a).Good (baseModel P b) f ∧
    ∀ j i, f ((baseModel P a).val (j,i)) = (baseModel P b).val (θ.toOrderHom j,i) := by
  intro f
  let p := baseModel P a
  let q := baseModel P b
  let g := pdCompletionFunctor.map (stageReindex P.ring P.list θ.toOrderHom)
  have e (x) : q.e (f x) = g (p.e x) :=
    CategoryTheory.congr_fun ((redListIso P.ring P.list).hom.naturality θ) x
  have w (j i) : g (p.slots.point (j,i)) = q.slots.point (θ.toOrderHom j,i) :=
    reindex_var P.ring P.list θ.toOrderHom j i
  refine ⟨p.good q f g (liftPD_continuous _) e (fun i =>
    (congrArg q.slots.aug.π (w i.1 i.2)).trans (q.slots.point_val _)), fun j i => ?_⟩
  apply q.e.injective
  exact (e _).trans ((congrArg g (p.e.apply_symm_apply _)).trans
    ((w j i).trans (q.e.apply_symm_apply _).symm))

@[expose] def baseNerve :
    Nerve P.ring (fun i => (P.list.val.equivFin.symm i).val) (redObj (DV P.ring P.list) 1) :=
  ⟨baseModel P,fun θ => (baseAction P θ).1,fun θ => (baseAction P θ).2⟩
end

namespace Choice
variable {P : Presented} {r : P.ring.obj} {a b : Δ}
  (c : Choice P r a) (d : Choice P r b)
local notation "L" => listLabel P.ring P.list

private theorem face_res (θ : a ⟶ b) (n : ℕ+) (x : (completedOpen P r).obj a)
    (z : (listPresentation L a).toAmbient.Bf (listPresentation L a).J)
    (hz : locAt P r a n (chartRes L (a, op n, op n) z) = proj P r a n x) :
    (d.e (modOne _ ((completedOpen P r).map θ x))).val n.val = Ideal.Quotient.mk _
      (d.put (stageReindex P.ring P.list θ.toOrderHom ((listPresentation L a).fractional.rho z))) := by
  let t := (a, op n, op n)
  let s := (b, op n, op n)
  let i : listIndex L s ⟶ listIndex L t := ⟨⟨𝟙 L, le_rfl⟩, θ⟩
  obtain ⟨p,hp,he⟩ := Index.ringMap_spec i
  have hx : locAt P r b n (chartRes L s (ToricPresentation.fractionalMap p z)) =
      proj P r b n ((completedOpen P r).map θ x) := by
    have h₁ := CategoryTheory.congr_fun ((limit.π (tower P r) (op n)).naturality θ) x
    exact (congrArg (locAt P r b n) (congrArg (modRes (listIndex L s) n) (he z).symm)).trans
      ((loc_face P r θ n _).symm.trans ((congrArg (((tower P r).obj (op n)).map θ) hz).trans
        h₁.symm))
  refine (d.e_res _ n _ hx).trans ?_
  have w := fractional_rename (listPresentation L a) (listPresentation L b) p _ hp
    (stageReindex P.ring P.list θ.toOrderHom) (fun k => by
    obtain ⟨⟨j,l⟩, rfl⟩ := finProdFinEquiv.surjective k
    have hl : Index.Hom.labels i (finProdFinEquiv (j,l)) = finProdFinEquiv (θ.toOrderHom j,l) := by
      simp only [Index.Hom.labels, Equiv.symm_apply_apply]
      exact congrArg (fun t => finProdFinEquiv (θ.toOrderHom j,t))
        (P.list.val.equivFin.apply_symm_apply l)
    erw [hl]
    exact stageReindex_variable P.ring P.list _ j l) z n.val
  exact congrArg (Ideal.quotientMap _ d.put.toRingHom (pd_le d.put.isDPMorphism n.val)) w.symm

variable (R : Sm) [Algebra P.ring.obj R.obj] [IsLocalization.Away r R.obj]

theorem face (θ : a ⟶ b) :
    let g := (redObj (completedOpen P r) 1).map θ
    (c.model R).Good (d.model R) g ∧ ∀ j i, g ((c.model R).val (j,i)) =
      (d.model R).val (θ.toOrderHom j,i) := by
  intro g
  have e := c.compareMap R (d.model R) ((completedOpen P r).map θ)
    (fun i => (θ.toOrderHom i.1,i.2)) (fun _ => rfl)
    (stageReindex P.ring P.list θ.toOrderHom ≫ d.put)
    (fun i => congrArg d.put (stageReindex_variable P.ring P.list θ.toOrderHom i.1 i.2))
    (d.face_res θ)
  exact ⟨e.1,fun j i => e.2 (j,i)⟩

end Choice

@[expose] def openNerve (P : Presented) (r : P.ring.obj)
    (R : Sm) [Algebra P.ring.obj R.obj] [IsLocalization.Away r R.obj] :
    Nerve R (fun i => algebraMap P.ring.obj R.obj (P.list.val.equivFin.symm i).val)
      (redObj (completedOpen P r) 1) where
  model a := (choice P r a).some.model R
  good {a b} θ := ((choice P r a).some.face (choice P r b).some R θ).1
  action {a b} θ := ((choice P r a).some.face (choice P r b).some R θ).2

end Masullo.Complete.Crystals.EtaleDescent.OpenNerve
