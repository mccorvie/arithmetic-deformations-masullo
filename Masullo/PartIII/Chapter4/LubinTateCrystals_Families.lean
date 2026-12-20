module

public import Masullo.PartIII.Chapter4.LubinTateCrystals_Points

/-! Compatible families over maps into a ramified thickening, Complete III.4.3.5.1.
We keep every lift, including lifts after further restriction. Thus the sheaf and
its functoriality make sense before choosing any local presentations. -/

public section
noncomputable section
namespace Masullo.ADIII.LTCrystals.Points

open NumberField IsDedekindDomain CategoryTheory Opposite AlgebraicGeometry
open scoped TensorProduct

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
    {X : Over (specB H)}
variable {C : Type 1} [Category.{0} C] {R : Cᵒᵖ ⥤ CommRingCat.{0}}

/-- Ring-valued lifts of charts, closed under pullback to another thickening. -/
structure Lifts (M : IntegralModel c) (X : Over (specB H)) (R : Cᵒᵖ ⥤ CommRingCat.{0}) where
  ok : ∀ (T : RamifiedCrisObj M X) (i : Cᵒᵖ), (R.obj i →+* Γ(T.T.left, ⊤)) → Prop
  stable {T U : RamifiedCrisObj M X} (f : U ⟶ T) {i : Cᵒᵖ} {p : R.obj i →+* Γ(T.T.left, ⊤)} :
    ok T i p → ok U i ((res f).comp p)

namespace Lifts

variable (D : Lifts M X R) (P : PresheafOfModules.{0} (R ⋙ forget₂ _ RingCat))
variable {T U Z : RamifiedCrisObj M X} {i j : Cᵒᵖ}

section Families

/-- Comparison of tensors for a map of charts with the same target ring. -/
@[expose] def change {B : Type} [CommRing B] {p : R.obj i →+* B} {q : R.obj j →+* B}
    (a : i ⟶ j) (h : ∀ x, p x = q ((R.map a).hom x)) :
    VertexTensor p B (P.obj i) →ₗ[B] VertexTensor q B (P.obj j) :=
  send (R.map a).hom (RingHom.id B) h (P.restrictₛₗ a)

theorem change_tmul {B : Type} [CommRing B] {p : R.obj i →+* B} {q : R.obj j →+* B}
    (a : i ⟶ j) (h : ∀ x, p x = q ((R.map a).hom x)) (b : B) (m : P.obj i) :
    change P a h (VertexTensor.tmul p b m) = VertexTensor.tmul (N := ↑(P.obj j)) q b (P.map a m) :=
  send_tmul (R.map a).hom (RingHom.id B) h (P.restrictₛₗ a) b m

private theorem change_pull {A B : Type} [CommRing A] [CommRing B]
    {p : R.obj i →+* A} {q : R.obj j →+* A} (a : i ⟶ j)
    (h : ∀ x, p x = q ((R.map a).hom x)) (v : A →+* B) (z : VertexTensor p A (P.obj i)) :
    pull q v (change P a h z) =
      change P (q := v.comp q) a (fun x ↦ congrArg v (h x)) (pull p v z) := by
  induction z using VertexTensor.inductionOn with
  | tmul b m => rw [change_tmul, pull_tmul p, change_tmul]; exact pull_tmul q v b (P.map a m : P.obj j)
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

@[expose] def component (f : U ⟶ T) {i : Cᵒᵖ} (p : R.obj i →+* Γ(U.T.left, ⊤)) :
    ModuleCat.{0} Γ(T.T.left, ⊤) :=
  (ModuleCat.restrictScalars (res f)).obj
    (ModuleCat.of Γ(U.T.left, ⊤) (VertexTensor p Γ(U.T.left, ⊤) (P.obj i)))

/-- One choice of a lift after restriction along an arrow into the given thickening. -/
structure Test (T : RamifiedCrisObj M X) where
  U : RamifiedCrisObj M X
  f : U ⟶ T
  i : Cᵒᵖ
  p : R.obj i →+* Γ(U.T.left, ⊤)
  ok : D.ok U i p

/-- Sections agree on every change of target ring and on every change of chart.
The former equality is tested by linear forms on the original chart module. -/
@[expose] def sections (T : RamifiedCrisObj M X) : Submodule Γ(T.T.left, ⊤)
    (∀ t : D.Test T, component P t.f t.p) where
  carrier := {z |
    (∀ ⦃U Z : RamifiedCrisObj M X⦄ (f : U ⟶ T) (k : Z ⟶ U) ⦃i : Cᵒᵖ⦄
      (p : R.obj i →+* Γ(U.T.left, ⊤)) (hp : D.ok U i p) (l : P.obj i →ₗ[R.obj i] R.obj i),
      res k (coeff p l (z ⟨U, f, i, p, hp⟩)) =
        coeff _ l (z ⟨Z, (k ≫ f), i, _, (D.stable k hp)⟩)) ∧
    (∀ ⦃U : RamifiedCrisObj M X⦄ (f : U ⟶ T) ⦃i j : Cᵒᵖ⦄ (a : i ⟶ j)
      ⦃p : R.obj i →+* Γ(U.T.left, ⊤)⦄ ⦃q : R.obj j →+* Γ(U.T.left, ⊤)⦄
      (hp : D.ok U i p) (hq : D.ok U j q) (h : ∀ x, p x = q ((R.map a).hom x)),
      change P a h (z ⟨U, f, i, p, hp⟩) = z ⟨U, f, j, q, hq⟩)}
  zero_mem' := by
    constructor
    · intro U Z f k i p hp l
      exact (congrArg (res k) (map_zero (coeff p l))).trans
        ((map_zero _).trans (map_zero _).symm)
    · intro U f i j a p q hp hq h
      exact map_zero (change P a h)
  add_mem' {x y} hx hy := by
    constructor
    · intro U Z f k i p hp l
      exact (congrArg (res k) (map_add (coeff p l) (x ⟨U, f, i, p, hp⟩) (y ⟨U, f, i, p, hp⟩))).trans
        ((map_add _ _ _).trans ((congrArg₂ (· + ·) (hx.1 f k p hp l) (hy.1 f k p hp l)).trans
          (map_add _ _ _).symm))
    · intro U f i j a p q hp hq h
      exact (map_add (change P a h) (x ⟨U, f, i, p, hp⟩) (y ⟨U, f, i, p, hp⟩)).trans
        (congrArg₂ (· + ·) (hx.2 f a hp hq h) (hy.2 f a hp hq h))
  smul_mem' b x hx := by
    constructor
    · intro U Z f k i p hp l
      let y : VertexTensor p Γ(U.T.left, ⊤) (P.obj i) := x ⟨U, f, i, p, hp⟩
      let z : VertexTensor ((res k).comp p) Γ(Z.T.left, ⊤) (P.obj i) :=
        x ⟨Z, k ≫ f, i, _, D.stable k hp⟩
      have he : res k (coeff p l y) = coeff _ l z := hx.1 f k p hp l
      change res k (coeff p l (res f b • y)) =
        coeff ((res k).comp p) l (res (k ≫ f) b • z)
      rw [map_smul (coeff p l), map_smul (coeff _ l), smul_eq_mul, smul_eq_mul, map_mul, res_comp, he]
    · intro U f i j a p q hp hq h
      let y : VertexTensor p Γ(U.T.left, ⊤) (P.obj i) := x ⟨U, f, i, p, hp⟩
      exact (map_smul (change P a h) (res f b) y).trans
        (congrArg (fun z : VertexTensor q Γ(U.T.left, ⊤) (P.obj j) ↦ res f b • z) (hx.2 f a hp hq h))

/-- The projection at one lift. -/
@[expose] def get (z : D.sections P T) (f : U ⟶ T) {i : Cᵒᵖ} {p : R.obj i →+* Γ(U.T.left, ⊤)}
    (hp : D.ok U i p) : VertexTensor p Γ(U.T.left, ⊤) (P.obj i) := z.val ⟨U, f, i, p, hp⟩

theorem ext {x y : D.sections P T}
    (h : ∀ ⦃U : RamifiedCrisObj M X⦄ (f : U ⟶ T) ⦃i : Cᵒᵖ⦄ ⦃p : R.obj i →+* Γ(U.T.left, ⊤)⦄
      (hp : D.ok U i p), D.get P x f hp = D.get P y f hp) : x = y :=
  Subtype.ext (funext fun t ↦ h t.f t.ok)

theorem get_pull (fin : ∀ i, Module.Finite (R.obj i) (P.obj i) ∧
      Module.Projective (R.obj i) (P.obj i)) (z : D.sections P T) (f : U ⟶ T)
    (k : Z ⟶ U) {p : R.obj i →+* Γ(U.T.left, ⊤)} (hp : D.ok U i p) :
    pull p (res k) (D.get P z f hp) = D.get P z (k ≫ f) (D.stable k hp) := by
  have := (fin i).1
  have := (fin i).2
  obtain ⟨n, b, l, he⟩ := frame (R.obj i) (P.obj i)
  refine (expand _ b l he _).symm.trans (Eq.trans ?_ (expand _ b l he _))
  apply Finset.sum_congr rfl
  intro j _
  rw [coeff_pull]
  exact congrArg (· • VertexTensor.tmul _ (1 : Γ(Z.T.left, ⊤)) (b j)) (z.property.1 f k p hp _)

theorem get_change (z : D.sections P T) (f : U ⟶ T) (a : i ⟶ j)
    {p : R.obj i →+* Γ(U.T.left, ⊤)} {q : R.obj j →+* Γ(U.T.left, ⊤)}
    (hp : D.ok U i p) (hq : D.ok U j q) (h : ∀ x, p x = q ((R.map a).hom x)) :
    change P a h (D.get P z f hp) = D.get P z f hq := z.property.2 f a hp hq h

end Families

section Restriction

private def restrict (k : U ⟶ T) : D.sections P T →ₛₗ[res k] D.sections P U where
  toFun z := ⟨fun t ↦ D.get P z (t.f ≫ k) t.ok, by
    constructor
    · intro V W f l i p hp a
      simp only [Category.assoc]
      exact z.property.1 (f ≫ k) l p hp a
    · intro V f i j a p q hp hq h
      exact z.property.2 (f ≫ k) a hp hq h⟩
  map_add' _ _ := rfl
  map_smul' b x := by
    apply D.ext P
    intro V f i p hp
    exact congrArg (· • D.get P x (f ≫ k) hp) (res_comp k f b)

private theorem get_restrict (k : U ⟶ T) (x : D.sections P T) (f : Z ⟶ U)
    {p : R.obj i →+* Γ(Z.T.left, ⊤)} (hp : D.ok Z i p) :
    D.get P (D.restrict P k x) f hp = D.get P x (f ≫ k) hp := rfl


private def scalar (T : RamifiedCrisObj M X) : ULift.{1} (𝓞 H) →+* Γ(T.T.left, ⊤) :=
  (overSpecBAlgMap (T := T.T) ⊤).comp (ULift.ringEquiv (R := 𝓞 H)).toRingHom

private def atObj (T : RamifiedCrisObj M X) : ModuleCat.{1} (ULift.{1} (𝓞 H)) :=
  (ModuleCat.restrictScalars (scalar T)).obj (ModuleCat.of Γ(T.T.left, ⊤) (D.sections P T))

private def presheaf : (RamifiedCrisObj M X)ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} (𝓞 H)) where
  obj T := D.atObj P T.unop
  map {T U} k := ModuleCat.ofHom (X := D.atObj P T.unop) (Y := D.atObj P U.unop)
    { __ := (D.restrict P k.unop).toAddMonoidHom
      map_smul' := fun b x ↦ (map_smulₛₗ (D.restrict P k.unop) (scalar T.unop b) x).trans
        (congrArg (· • D.restrict P k.unop x) (res_scalar k.unop b.down)) }
  map_id _ := ModuleCat.hom_ext (LinearMap.ext fun x ↦ D.ext P (fun _ f _ _ hp ↦
    congrArg (fun l ↦ D.get P x l hp) (Category.comp_id f)))
  map_comp k l := ModuleCat.hom_ext (LinearMap.ext fun x ↦ D.ext P (fun _ f _ _ hp ↦
    congrArg (fun a ↦ D.get P x a hp) (Category.assoc f l.unop k.unop).symm))

end Restriction

private theorem dep_eq {α β : Type*} {r : α → Prop} (f : ∀ a, r a → β)
    {a b : α} (ha : r a) (hb : r b) (h : a = b) : f a ha = f b hb := by
  subst b
  rfl

section Sheaf



private def Matches {S : Sieve T} (x : ∀ ⦃U : RamifiedCrisObj M X⦄ (f : U ⟶ T), S f → D.sections P U) : Prop :=
  ∀ ⦃U Z : RamifiedCrisObj M X⦄ (f : U ⟶ T) (k : Z ⟶ U) (hf : S f),
    D.restrict P k (x f hf) = x (k ≫ f) (S.downward_closed hf k)

variable {S : Sieve T}
    (x : ∀ ⦃U : RamifiedCrisObj M X⦄ (f : U ⟶ T), S f → D.sections P U)

private def localValue (f : U ⟶ T) (k : Z ⟶ U) (hk : S (k ≫ f))
    {p : R.obj i →+* Γ(U.T.left, ⊤)} (hp : D.ok U i p) :=
  D.get P (x (k ≫ f) hk) (𝟙 Z) (D.stable k hp)

private theorem glue_component
    (fin : ∀ i, Module.Finite (R.obj i) (P.obj i) ∧ Module.Projective (R.obj i) (P.obj i))
    (hs : S ∈ ramifiedCrisTopology M X T) (hx : D.Matches P (S := S) x)
    (f : U ⟶ T) {p : R.obj i →+* Γ(U.T.left, ⊤)} (hp : D.ok U i p) :
    ∃ y : VertexTensor p Γ(U.T.left, ⊤) (P.obj i),
      ∀ ⦃Z : RamifiedCrisObj M X⦄ (k : Z ⟶ U) (hk : S (k ≫ f)),
        pull p (res k) y = D.localValue P x f k hk hp := by
  have := (fin i).1
  have := (fin i).2
  refine tensor_glue ((ramifiedCrisTopology M X).pullback_stable f hs) p
    (fun _ k hk ↦ D.localValue P x f k hk hp) ?_
  intro Z W k a hk l
  dsimp only [localValue]
  rw [← coeff_pull, D.get_pull P fin]
  have h := hx (k ≫ f) a hk
  have ha : x ((a ≫ k) ≫ f) ((S.pullback f).downward_closed hk a) = D.restrict P a (x (k ≫ f) hk) := by
    exact (dep_eq (fun r : W ⟶ T ↦ x r) _ _ (Category.assoc a k f)).trans h.symm
  rw [Category.comp_id, ha, get_restrict, Category.id_comp]
  have hr : (res (a ≫ k)).comp p = (res a).comp ((res k).comp p) :=
    RingHom.ext fun b ↦ res_comp k a (p b)
  exact dep_eq (r := D.ok W i) (fun q hq ↦ coeff q l (D.get P (x (k ≫ f) hk) a hq)) _ _ hr.symm

private theorem glue_sections
    (fin : ∀ i, Module.Finite (R.obj i) (P.obj i) ∧ Module.Projective (R.obj i) (P.obj i))
    (hs : S ∈ ramifiedCrisTopology M X T) (hx : D.Matches P (S := S) x) :
    ∃! z : D.sections P T, ∀ ⦃U : RamifiedCrisObj M X⦄ (f : U ⟶ T) (hf : S f),
      D.restrict P f z = x f hf := by
  let y := fun {U : RamifiedCrisObj M X} (f : U ⟶ T) {i : Cᵒᵖ} {p : R.obj i →+* Γ(U.T.left, ⊤)}
      (hp : D.ok U i p) ↦ (D.glue_component P x fin hs hx f hp).choose
  have hy {U Z : RamifiedCrisObj M X} (f : U ⟶ T) (k : Z ⟶ U) (hk : S (k ≫ f))
      {i : Cᵒᵖ} {p : R.obj i →+* Γ(U.T.left, ⊤)} (hp : D.ok U i p) :
      pull p (res k) (y f hp) = D.get P (x (k ≫ f) hk) (𝟙 Z) (D.stable k hp) :=
    (D.glue_component P x fin hs hx f hp).choose_spec k hk
  have hy' {U Z : RamifiedCrisObj M X} (f : U ⟶ T) (k : Z ⟶ U) (hk : S (k ≫ f))
      {i : Cᵒᵖ} {p : R.obj i →+* Γ(U.T.left, ⊤)} (hp : D.ok U i p) (l : P.obj i →ₗ[R.obj i] R.obj i) :
      res k (coeff p l (y f hp)) =
        coeff _ l (D.get P (x (k ≫ f) hk) (𝟙 Z) (D.stable k hp)) := by
    rw [← coeff_pull, hy f k hk hp]
  refine ⟨⟨fun t ↦ y t.f t.ok, ?_⟩, ?_, ?_⟩
  · constructor
    · intro U Z f k i p hp l
      apply separated ((ramifiedCrisTopology M X).pullback_stable (k ≫ f) hs)
      intro W a ha
      have hk : S ((a ≫ k) ≫ f) := by rw [Category.assoc]; exact ha
      change res a (res k (coeff p l (y f hp))) = res a (coeff _ l (y (k ≫ f) (D.stable k hp)))
      rw [← res_comp, hy' f (a ≫ k) hk hp, hy' (k ≫ f) a ha]
      have ha' : x ((a ≫ k) ≫ f) hk = x (a ≫ k ≫ f) ha :=
        dep_eq (fun r : W ⟶ T ↦ x r) hk ha (Category.assoc a k f)
      rw [ha']
      exact dep_eq (r := D.ok W i) (fun q hq ↦ coeff q l (D.get P (x (a ≫ k ≫ f) ha) (𝟙 W) hq))
        _ _ (RingHom.ext fun b ↦ res_comp k a (p b))
    · intro U f i j a p q hp hq h
      have := (fin j).1
      have := (fin j).2
      apply tensor_ext ((ramifiedCrisTopology M X).pullback_stable f hs) q
      intro Z k hk
      change pull q (res k) (change P a h (y f hp)) = pull q (res k) (y f hq)
      rw [change_pull, hy f k hk hp, hy f k hk hq]
      exact D.get_change P _ _ a _ _ _
  · intro U f hf
    apply D.ext P
    intro Z k i p hp
    change y (k ≫ f) hp = D.get P (x f hf) k hp
    have := (fin i).1
    have := (fin i).2
    obtain ⟨n, b, l, he⟩ := frame (R.obj i) (P.obj i)
    refine (expand _ b l he _).symm.trans (Eq.trans ?_ (expand _ b l he _))
    apply Finset.sum_congr rfl
    intro j _
    apply congrArg (· • VertexTensor.tmul p (1 : Γ(Z.T.left, ⊤)) (b j))
    have h₁ : S (𝟙 Z ≫ k ≫ f) := by rw [Category.id_comp]; exact S.downward_closed hf k
    have h₂ : x (𝟙 Z ≫ k ≫ f) h₁ = D.restrict P k (x f hf) :=
      (dep_eq (fun r : Z ⟶ T ↦ x r) h₁ _ (Category.id_comp _)).trans (hx f k hf).symm
    rw [← res_id Z (coeff p (l j) (y (k ≫ f) hp)), hy' _ _ h₁, h₂, get_restrict, Category.id_comp]
    exact dep_eq (r := D.ok Z i) (fun q hq ↦ coeff q (l j) (D.get P (x f hf) k hq))
      _ _ (RingHom.ext fun b ↦ res_id Z (p b))
  · intro z hz
    apply D.ext P
    intro U f i p hp
    have := (fin i).1
    have := (fin i).2
    apply tensor_ext ((ramifiedCrisTopology M X).pullback_stable f hs) p
    intro Z k hk
    change pull p (res k) (D.get P z f hp) = pull p (res k) (y f hp)
    rw [D.get_pull P fin, hy f k hk hp, ← hz (k ≫ f) hk, get_restrict, Category.id_comp]

private theorem isSheaf
    (fin : ∀ i, Module.Finite (R.obj i) (P.obj i) ∧ Module.Projective (R.obj i) (P.obj i)) :
    Presheaf.IsSheaf (ramifiedCrisTopology M X) (D.presheaf P) := by
  rw [Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget _), isSheaf_iff_isSheaf_of_type]
  intro T S hs x hx
  refine D.glue_sections P (S := S) (fun _ f h ↦ x f h) fin hs ?_
  intro U Z f k hf
  let Q := D.presheaf P ⋙ forget _
  exact (hx k (𝟙 Z) hf (S.downward_closed hf k) (Category.id_comp _).symm).trans
    (by rw [op_id, Q.map_id]; rfl)

end Sheaf

section Coefficients

variable {P} {Q L : PresheafOfModules.{0} (R ⋙ forget₂ _ RingCat)}

/-- Apply a morphism of coefficients at one fixed lift. -/
@[expose] def act (φ : P ⟶ Q) {B : Type} [CommRing B] (p : R.obj i →+* B) :
    VertexTensor p B (P.obj i) →ₗ[B] VertexTensor p B (Q.obj i) :=
  send (RingHom.id (R.obj i)) (RingHom.id B) (fun _ ↦ rfl) (φ.app i).hom

theorem act_tmul (φ : P ⟶ Q) {B : Type} [CommRing B] (p : R.obj i →+* B)
    (b : B) (m : P.obj i) :
    act φ p (VertexTensor.tmul p b m) = VertexTensor.tmul p b (φ.app i m) :=
  send_tmul (RingHom.id (R.obj i)) (RingHom.id B) (fun _ ↦ rfl) (φ.app i).hom b m

private theorem act_pull (φ : P ⟶ Q) {A B : Type} [CommRing A] [CommRing B]
    (p : R.obj i →+* A) (v : A →+* B) (z : VertexTensor p A (P.obj i)) :
    pull p v (act φ p z) = act φ (v.comp p) (pull p v z) := by
  induction z using VertexTensor.inductionOn with
  | tmul b m => rw [act_tmul, pull_tmul p v b m, act_tmul]; exact pull_tmul p v b (φ.app i m : Q.obj i)
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

private theorem act_change (φ : P ⟶ Q) {B : Type} [CommRing B] (a : i ⟶ j)
    {p : R.obj i →+* B} {q : R.obj j →+* B} (h : ∀ x, p x = q ((R.map a).hom x))
    (z : VertexTensor p B (P.obj i)) :
    change Q a h (act φ p z) = act φ q (change P a h z) := by
  induction z using VertexTensor.inductionOn with
  | tmul b m =>
    rw [act_tmul, change_tmul, change_tmul, act_tmul φ q b (P.map a m : P.obj j)]
    exact congrArg (fun t : Q.obj j ↦ VertexTensor.tmul q b t)
      (PresheafOfModules.naturality_apply φ a m).symm
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- The finite projectivity and local evaluation properties used by descent. -/
structure Ready (D : Lifts M X R) (P : PresheafOfModules.{0} (R ⋙ forget₂ _ RingCat)) : Prop where
  finite : ∀ i, Module.Finite (R.obj i) (P.obj i) ∧ Module.Projective (R.obj i) (P.obj i)
  exists_lift (T : RamifiedCrisObj M X) : IsAffine T.T.left → ∃ i p, D.ok T i p
  evaluation (T : RamifiedCrisObj M X) : IsAffine T.T.left → ∀ i p (hp : D.ok T i p),
    Function.Bijective (fun z : D.sections P T ↦ D.get P z (𝟙 T) hp)

variable {D}

private def applyMap (hP : D.Ready P) (φ : P ⟶ Q) (T : RamifiedCrisObj M X) :
    D.sections P T →ₗ[Γ(T.T.left, ⊤)] D.sections Q T where
  toFun z := ⟨fun t ↦ act φ t.p (D.get P z t.f t.ok), by
    constructor
    · intro U Z f k i p hp l
      change res k (coeff p l (act φ p (D.get P z f hp))) =
        coeff _ l (act φ _ (D.get P z (k ≫ f) (D.stable k hp)))
      rw [← coeff_pull, act_pull, D.get_pull P hP.finite]
    · intro U f i j a p q hp hq h
      exact (act_change φ a h (D.get P z f hp)).trans (congrArg (act φ q) (D.get_change P z f a hp hq h))⟩
  map_add' x y := D.ext Q fun _ f _ p hp ↦ map_add (act φ p) (D.get P x f hp) (D.get P y f hp)
  map_smul' b x := D.ext Q fun _ f _ p hp ↦ map_smul (act φ p) (res f b) (D.get P x f hp)

/-- Evaluation at a lift, linear for the ambient functions. -/
def eval (hP : D.Ready P) (hT : IsAffine T.T.left) {p : R.obj i →+* Γ(T.T.left, ⊤)}
    (hp : D.ok T i p) : D.sections P T ≃ₗ[Γ(T.T.left, ⊤)] VertexTensor p Γ(T.T.left, ⊤) (P.obj i) :=
  LinearEquiv.ofBijective
    ({ toFun := fun z ↦ D.get P z (𝟙 T) hp
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun b z ↦ congrArg (· • D.get P z (𝟙 T) hp) (res_id T b) } :
        D.sections P T →ₗ[Γ(T.T.left, ⊤)] VertexTensor p Γ(T.T.left, ⊤) (P.obj i))
    (hP.evaluation T hT i p hp)

private theorem restrict_eval (hP : D.Ready P) (hT : IsAffine T.T.left) (hU : IsAffine U.T.left)
    (f : U ⟶ T) {p : R.obj i →+* Γ(T.T.left, ⊤)} (hp : D.ok T i p) (z : D.sections P T) :
    eval hP hU (D.stable f hp) (D.restrict P f z) = pull p (res f) (eval hP hT hp z) := by
  change D.get P z (𝟙 U ≫ f) _ = pull p (res f) (D.get P z (𝟙 T) hp)
  rw [get_pull D P hP.finite, Category.id_comp, Category.comp_id]

/-- Descent of a finite projective diagram with bijective evaluation on affine lifts. -/
def crystal (hP : D.Ready P) : RamifiedCrisCrystal M X where
  sheaf := ⟨D.presheaf P, D.isSheaf P hP.finite⟩
  modStruct T := inferInstanceAs (Module Γ(T.T.left, ⊤) (D.sections P T))
  scalarTower T := by
    let : Algebra (ULift.{1} (𝓞 H)) Γ(T.T.left, ⊤) := (scalar T).toAlgebra
    let : Module Γ(T.T.left, ⊤) ((D.presheaf P).obj (op T)) :=
      inferInstanceAs (Module Γ(T.T.left, ⊤) (D.sections P T))
    change IsScalarTower (ULift.{1} (𝓞 H)) Γ(T.T.left, ⊤) ((D.presheaf P).obj (op T))
    refine ⟨fun b a z ↦ ?_⟩
    exact mul_smul (scalar T b) a (z : D.sections P T)
  map_smul f a z := map_smulₛₗ (D.restrict P f) a z
  baseChange_bijective {U T} f hU hT := by
    obtain ⟨i, p, hp⟩ := hP.exists_lift T hT
    have := (hP.finite i).1
    have := (hP.finite i).2
    refine base_bijective p (res f) (eval hP hT hp) (eval hP hU (D.stable f hp)) _ ?_
    intro a z
    exact (map_smul (eval hP hU (D.stable f hp)) a (D.restrict P f z)).trans
      (congrArg (a • ·) (restrict_eval hP hT hU f hp z))

theorem finite_projective (hP : D.Ready P) (T : RamifiedCrisObj M X) (hT : IsAffine T.T.left) :
    letI := (crystal hP).modStruct T
    Module.Finite Γ(T.T.left, ⊤) ((crystal hP).sheaf.obj.obj (op T)) ∧
    Module.Projective Γ(T.T.left, ⊤) ((crystal hP).sheaf.obj.obj (op T)) := by
  obtain ⟨i, p, hp⟩ := hP.exists_lift T hT
  have := (hP.finite i).1
  have := (hP.finite i).2
  obtain ⟨hf, hj⟩ := projective (V := P.obj i) p
  let e := (eval hP hT hp).symm
  change Module.Finite Γ(T.T.left, ⊤) (D.sections P T) ∧ Module.Projective Γ(T.T.left, ⊤) (D.sections P T)
  exact ⟨Module.Finite.of_surjective e.toLinearMap e.surjective, Module.Projective.of_equiv e⟩

/-- Linear morphism of the descended sheaves induced by a map of diagrams. -/
def map (hP : D.Ready P) (hQ : D.Ready Q) (φ : P ⟶ Q) :
    (crystal hP).sheaf ⟶ (crystal hQ).sheaf :=
  ObjectProperty.homMk
    { app := fun T ↦ ModuleCat.ofHom (X := D.atObj P T.unop) (Y := D.atObj Q T.unop)
        { __ := (applyMap hP φ T.unop).toAddMonoidHom
          map_smul' := fun b z ↦ (applyMap hP φ T.unop).map_smul (scalar T.unop b) z }
      naturality := fun _ _ _ ↦ rfl }

theorem map_linear (hP : D.Ready P) (hQ : D.Ready Q) (φ : P ⟶ Q)
    (T : RamifiedCrisObj M X) (b : Γ(T.T.left, ⊤)) (z : (crystal hP).sheaf.obj.obj (op T)) :
    (map hP hQ φ).hom.app (op T) (((crystal hP).modStruct T).smul b z) =
      ((crystal hQ).modStruct T).smul b ((map hP hQ φ).hom.app (op T) z) :=
  (applyMap hP φ T).map_smul b z

theorem map_id (hP : D.Ready P) : map hP hP (𝟙 P) = 𝟙 _ := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro z
  apply D.ext P
  intro U f i p hp
  change act (𝟙 P) p (D.get P z f hp) = D.get P z f hp
  induction D.get P z f hp using VertexTensor.inductionOn with
  | tmul b m => exact act_tmul (𝟙 P) p b m
  | add _ _ hx hy => rw [map_add, hx, hy]

theorem map_comp (hP : D.Ready P) (hQ : D.Ready Q) (hL : D.Ready L) (φ : P ⟶ Q) (ψ : Q ⟶ L) :
    map hP hL (φ ≫ ψ) = map hP hQ φ ≫ map hQ hL ψ := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext T
  apply ConcreteCategory.hom_ext
  intro z
  apply D.ext L
  intro U f i p hp
  change act (φ ≫ ψ) p (D.get P z f hp) = act ψ p (act φ p (D.get P z f hp))
  induction D.get P z f hp using VertexTensor.inductionOn with
  | tmul b m => rw [act_tmul, act_tmul, act_tmul]; rfl
  | add _ _ hx hy => rw [map_add, hx, hy, map_add, map_add]

/-- The canonical identification on every affine lift. -/
def value (hP : D.Ready P) (hT : IsAffine T.T.left) {p : R.obj i →+* Γ(T.T.left, ⊤)}
    (hp : D.ok T i p) :
    VertexTensor p Γ(T.T.left, ⊤) (P.obj i) ≃+ (crystal hP).sheaf.obj.obj (op T) :=
  (eval hP hT hp).symm.toAddEquiv

theorem value_smul (hP : D.Ready P) (hT : IsAffine T.T.left) {p : R.obj i →+* Γ(T.T.left, ⊤)}
    (hp : D.ok T i p) (b : Γ(T.T.left, ⊤)) (z : VertexTensor p Γ(T.T.left, ⊤) (P.obj i)) :
    value hP hT hp (b • z) = ((crystal hP).modStruct T).smul b (value hP hT hp z) :=
  map_smul (eval hP hT hp).symm b z

theorem value_pull (hP : D.Ready P) (hT : IsAffine T.T.left) (hU : IsAffine U.T.left)
    (f : U ⟶ T) {p : R.obj i →+* Γ(T.T.left, ⊤)} (hp : D.ok T i p)
    (z : VertexTensor p Γ(T.T.left, ⊤) (P.obj i)) :
    (crystal hP).sheaf.obj.map f.op (value hP hT hp z) =
      value hP hU (D.stable f hp) (pull p (res f) z) := by
  apply (eval hP hU (D.stable f hp)).injective
  exact (restrict_eval hP hT hU f hp ((eval hP hT hp).symm z)).trans
    ((congrArg (pull p (res f)) ((eval hP hT hp).apply_symm_apply z)).trans
      ((eval hP hU (D.stable f hp)).apply_symm_apply _).symm)

theorem value_change (hP : D.Ready P) (hT : IsAffine T.T.left) (a : i ⟶ j)
    {p : R.obj i →+* Γ(T.T.left, ⊤)} {q : R.obj j →+* Γ(T.T.left, ⊤)}
    (hp : D.ok T i p) (hq : D.ok T j q) (h : ∀ x, p x = q ((R.map a).hom x))
    (z : VertexTensor p Γ(T.T.left, ⊤) (P.obj i)) :
    value hP hT hp z = value hP hT hq (change P a h z) := by
  exact (eval hP hT hq).eq_symm_apply.mpr
    ((D.get_change P ((eval hP hT hp).symm z) (𝟙 T) a hp hq h).symm.trans
      (congrArg (change P a h) ((eval hP hT hp).apply_symm_apply z)))

theorem value_map (hP : D.Ready P) (hQ : D.Ready Q) (φ : P ⟶ Q)
    (hT : IsAffine T.T.left) {p : R.obj i →+* Γ(T.T.left, ⊤)} (hp : D.ok T i p)
    (z : VertexTensor p Γ(T.T.left, ⊤) (P.obj i)) :
    (map hP hQ φ).hom.app (op T) (value hP hT hp z) = value hQ hT hp (act φ p z) :=
  (eval hQ hT hp).eq_symm_apply.mpr (congrArg (act φ p) ((eval hP hT hp).apply_symm_apply z))

end Coefficients
end Lifts
end Masullo.ADIII.LTCrystals.Points
