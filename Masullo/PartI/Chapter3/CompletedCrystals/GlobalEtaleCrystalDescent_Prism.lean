module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Slots

/-! # Mixed prisms for two presentations of a principal open -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.EtaleDescent.OpenNerve
open CategoryTheory Limits Opposite Masullo.ADII Masullo.ADII.Affine ClassicalCech
open Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Lifting Presented
local notation "Δ" => SimplexCategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => Δ × J × J
local notation "Sm" => smoothRings.FullSubcategory

open PDPrism
open scoped Simplicial

/-- Identification of one ring in a nerve with its factorial presentation. -/
structure Model (A : Sm) {I : Type} (v : I → A.obj) (X : CommRingCat.{0}) where
  slots : Slots A v
  e : X ≃+* pdCompletion slots.D

namespace Model
variable {A : Sm} {I I' I'' : Type} {v : I → A.obj} {w : I' → A.obj} {u : I'' → A.obj}
  {X Y Z : CommRingCat.{0}} (p : Model A v X) (q : Model A w Y) (r : Model A u Z)

@[expose] def val (i : I) := p.e.symm (p.slots.point i)

def aug : X →+* A.obj := p.slots.aug.π.comp p.e.toRingHom

theorem val_aug (i : I) : p.aug (p.val i) = v i := by
  unfold aug val
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply, Slots.point_val]

theorem onto : Function.Surjective p.aug := p.slots.aug.surj.comp p.e.surjective

/-- A map of presentations is induced by a continuous PD morphism and
respects the specified residue map. -/
@[expose] def Good (f : X ⟶ Y) : Prop :=
  (∃ g : pdCompletion p.slots.D ⟶ pdCompletion q.slots.D,
    FactorialContinuous g ∧ ∀ x, q.e (f x) = g (p.e x)) ∧ ∀ x, q.aug (f x) = p.aug x

theorem good (f : X ⟶ Y) (g : pdCompletion p.slots.D ⟶ pdCompletion q.slots.D)
    (hg : FactorialContinuous g) (he : ∀ x, q.e (f x) = g (p.e x))
    (h : ∀ i, q.slots.aug.π (g (p.slots.point i)) = v i) : p.Good q f := by
  refine ⟨⟨g,hg,he⟩, fun x => ?_⟩
  change q.slots.aug.π (q.e (f x)) = p.slots.aug.π (p.e x)
  rw [he]
  obtain ⟨z,hz⟩ := p.slots.aug.onto (p.slots.aug.π (p.e x))
  have hm : p.e x - toPDCompletion _ z ∈ (pdCompletion p.slots.D).ideal :=
    (p.slots.aug.kernel _).mp (by rw [map_sub, Aug.of_apply, hz, sub_self])
  have hw := (q.slots.aug.kernel _).mpr (g.ideal_comp (Ideal.mem_map_of_mem _ hm))
  rw [map_sub,map_sub,sub_eq_zero] at hw
  exact hw.trans ((p.slots.over (B := A) q.slots.aug (RingHom.id _)
    (toPDCompletion _ ≫ g) h z).trans hz)

theorem ident : p.Good p (𝟙 _) :=
  ⟨⟨𝟙 _, fun n => ⟨n,fun _ _ h => h⟩, fun _ => rfl⟩,fun _ => rfl⟩

variable {p q r}

theorem Good.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : p.Good q f) (hg : q.Good r g) :
    p.Good r (f ≫ g) := by
  obtain ⟨⟨l,hl,el⟩,a⟩ := hf
  obtain ⟨⟨m,hm,em⟩,b⟩ := hg
  exact ⟨⟨l ≫ m,hm.comp hl,fun x => (em _).trans (congrArg m (el x))⟩,
    fun x => (b _).trans (a x)⟩

theorem Good.ext {f g : X ⟶ Y} (hf : p.Good q f) (hg : p.Good q g)
    (e : ∀ i, f (p.val i) = g (p.val i)) : f = g := by
  obtain ⟨l,hl,el⟩ := hf.1
  obtain ⟨m,hm,em⟩ := hg.1
  have h : l = m := by
    apply p.slots.ext hl hm
    intro i
    have a := (el _).symm.trans ((congrArg q.e (e i)).trans (em _))
    rwa [val, RingEquiv.apply_symm_apply] at a
  subst m
  exact ConcreteCategory.hom_ext _ _ fun x => q.e.injective ((el x).trans (em x).symm)

variable (p q)

theorem lift (y : I → Y) (hy : ∀ i, q.aug (y i) = v i) :
    ∃ f : X ⟶ Y, p.Good q f ∧ ∀ i, f (p.val i) = y i := by
  obtain ⟨g,hg,eg⟩ := p.slots.substitute q.slots.aug (fun i => q.e (y i)) hy
  let f := CommRingCat.ofHom (q.e.symm.toRingHom.comp (g.toRingHom.comp p.e.toRingHom))
  have he (x : X) : q.e (f x) = g (p.e x) := q.e.apply_symm_apply _
  refine ⟨f,p.good q f g hg he (fun i => (congrArg q.slots.aug.π (eg i)).trans (hy i)), ?_⟩
  intro i
  apply q.e.injective
  rw [he,val,RingEquiv.apply_symm_apply,eg]

end Model


/-- A simplex presentation compatible with every map of vertices. -/
structure Nerve (A : Sm) {I : Type} (v : I → A.obj) (X : Δ ⥤ CommRingCat.{0}) where
  model (a : Δ) : Model A (fun i : Fin (a.len+1) × I => v i.2) (X.obj a)
  good {a b : Δ} (θ : a ⟶ b) : (model a).Good (model b) (X.map θ)
  action {a b : Δ} (θ : a ⟶ b) (j : Fin (a.len+1)) (i : I) :
    X.map θ ((model a).val (j,i)) = (model b).val (θ.toOrderHom j,i)

namespace Nerve
variable {A : Sm} {I I' : Type} {v : I → A.obj} {w : I' → A.obj}
  {X Y : Δ ⥤ CommRingCat.{0}} (p : Nerve A v X) (q : Nerve A w Y)

private theorem reverseMap :
    ∃ f : Y ⟶ X, ∀ a, (q.model a).Good (p.model a) (f.app a) := by
  choose y hy using fun i => (p.model ⦋0⦌).onto (w i)
  let k (a : Δ) (j : Fin (a.len+1)) := SimplexCategory.const ⦋0⦌ a j
  choose f hf he using fun a => (q.model a).lift (p.model a)
    (fun z => X.map (k a z.1) (y z.2)) (fun z => ((p.good _).2 _).trans (hy z.2))
  refine ⟨{ app := f, naturality := ?_ }, hf⟩
  intro a b θ
  refine ((q.good θ).comp (hf b)).ext ((hf a).comp (p.good θ)) ?_
  rintro ⟨j,i⟩
  change f b (Y.map θ _) = X.map θ (f a _)
  rw [q.action, he, he]
  exact (CategoryTheory.congr_fun (X.map_comp (k a j) θ) (y i))

private theorem mixed (a : Δ) (f : X.obj a ⟶ X.obj a)
    (hf : (p.model a).Good (p.model a) f) :
    ∃ m : X.obj (double.obj a) ⟶ X.obj a, (p.model _).Good (p.model a) m ∧
      X.map (first.app a) ≫ m = f ∧ X.map (second.app a) ≫ m = 𝟙 _ := by
  let x (j : Fin (a.len+1)) (i) := (p.model a).val (j,i)
  let y := Fin.append (fun j => fun i => f (x j i)) x
  obtain ⟨m,hm,he⟩ := (p.model (double.obj a)).lift (p.model a)
    (fun z => y z.1 z.2) (by
      rintro ⟨j,i⟩
      change (p.model a).aug (y j i) = v i
      cases j using Fin.addCases (m := a.len+1) (n := a.len+1) <;>
        simp only [y, Fin.append_left, Fin.append_right]
      · exact (hf.2 _).trans ((p.model a).val_aug _)
      · exact (p.model a).val_aug _)
  refine ⟨m,hm,((p.good _).comp hm).ext hf ?_,
    ((p.good _).comp hm).ext (p.model a).ident ?_⟩
  · rintro ⟨j,i⟩
    exact (congrArg m (p.action _ j i)).trans ((he _).trans
      (congrFun (Fin.append_left (fun l => fun t => f (x l t)) x j) i))
  · rintro ⟨j,i⟩
    exact (congrArg m (p.action _ j i)).trans ((he _).trans
      (congrFun (Fin.append_right (fun l => fun t => f (x l t)) x j) i))

private theorem joint {a b : Δ} {f g : X.obj (double.obj a) ⟶ X.obj b}
    (hf : (p.model _).Good (p.model b) f) (hg : (p.model _).Good (p.model b) g)
    (hl : X.map (first.app a) ≫ f = X.map (first.app a) ≫ g)
    (hr : X.map (second.app a) ≫ f = X.map (second.app a) ≫ g) : f = g := by
  apply hf.ext hg
  rintro ⟨j,i⟩
  cases j using Fin.addCases (m := a.len+1) (n := a.len+1) with
  | left j =>
    exact (congrArg f (p.action (first.app a) j i)).symm.trans
      ((CategoryTheory.congr_fun hl _).trans (congrArg g (p.action (first.app a) j i)))
  | right j =>
    exact (congrArg f (p.action (second.app a) j i)).symm.trans
      ((CategoryTheory.congr_fun hr _).trans (congrArg g (p.action (second.app a) j i)))

private theorem contract (f : X ⟶ X)
    (hf : ∀ a, (p.model a).Good (p.model a) (f.app a)) : Contracts f := by
  choose m hm hl hr using fun a => p.mixed a _ (hf a)
  have nat {a b : Δ} (θ : a ⟶ b) :
      X.map (double.map θ) ≫ m b = m a ≫ X.map θ := by
    apply p.joint ((p.good _).comp (hm b)) ((hm a).comp (p.good _))
    · rw [← Category.assoc, ← X.map_comp, ← first.naturality, X.map_comp, Category.assoc,
        hl, ← Category.assoc, hl]
      exact f.naturality θ
    · rw [← Category.assoc, ← X.map_comp, ← second.naturality, X.map_comp, Category.assoc,
        hr, ← Category.assoc, hr, Category.comp_id, Category.id_comp]
      rfl
  exact ⟨{ app := m, naturality := fun _ _ θ => nat θ }, NatTrans.ext (funext hl),
    NatTrans.ext (funext hr)⟩

theorem compare (f : X ⟶ Y)
    (hf : ∀ a, (p.model a).Good (q.model a) (f.app a)) :
    (bc f).IsEquivalence ∧ H012 f := by
  obtain ⟨g,hg⟩ := p.reverseMap q
  exact PDPrism.comparison f g (p.contract _ fun a => (hf a).comp (hg a))
    (q.contract _ fun a => (hg a).comp (hf a))

end Nerve
end Masullo.Complete.Crystals.EtaleDescent.OpenNerve
