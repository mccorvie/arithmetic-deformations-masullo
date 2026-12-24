module

public import Masullo.PartI.Chapter3.QDeRham.QOmegaChainAlgebraExact_BaseChange
import Masullo.PartI.Chapter3.QDeRham.QOmegaChainAlgebraExact_Roofs_Imports

/-!
# Maps out of fixed coefficients

Work with roofs B ← D → X. Besides refining D, allow two maps from a
common target which agree after a weak equivalence. This second relation
is preserved by lifting over a surjective weak equivalence, by pulling back
both maps and then lifting the diagonal. No projective model structure on
large diagram categories is required.
-/

noncomputable section
namespace Masullo.Complete.CrystallineSite.QOmegaAlgebra.Roofs

open CategoryTheory Limits Masullo.ADII.Descent.Coherent Localization.Construction

variable {C : Type*} [Category* C] (W : MorphismProperty C)

/-- A map which is a section of one trivial map followed by another. -/
@[expose] public def Fraction (T : MorphismProperty C) {X Y : C} (f : X ⟶ Y) : Prop :=
  ∃ (P : C) (l : P ⟶ X) (r : P ⟶ Y) (i : X ⟶ P),
    T l ∧ T r ∧ i ≫ l = 𝟙 X ∧ i ≫ r = f

/-- Pullbacks in the distinguished class and a factorization test for
inverting all weak equivalences. Only existence of lifts is needed. -/
public structure System where
  T : MorphismProperty C
  weak : T ≤ W
  trans : ∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D), T f → T g → T (f ≫ g)
  detect : ∀ {A B} (f : A ⟶ B), IsIso (W.Q.map f) → W f
  pull : ∀ {A B D : C} (f : A ⟶ D) (g : B ⟶ D), T g →
    ∃ (P : C) (p : P ⟶ A) (q : P ⟶ B), p ≫ f = q ≫ g ∧ T p ∧
      ∀ {S : C} (a : S ⟶ A) (b : S ⟶ B), a ≫ f = b ≫ g →
        ∃ c : S ⟶ P, c ≫ p = a ∧ c ≫ q = b
  generate : ∀ {A B} (w : A ⟶ B), W w →
    ∃ (Y : C) (e : B ⟶ Y), Fraction T e ∧ Fraction T (w ≫ e)

/-- A strict representative with variable source. -/
public structure Roof (B X : C) where
  D : C
  d : D ⟶ B
  f : D ⟶ X
  hd : W d

variable {W} {B X Y Z : C}

private def post (R : Roof W B X) (u : X ⟶ Y) : Roof W B Y :=
  ⟨R.D, R.d, R.f ≫ u, R.hd⟩

private inductive Step : Roof W B X → Roof W B X → Prop
  | refine (R S : Roof W B X) (i : R.D ⟶ S.D) (a : i ≫ S.d = R.d) (b : i ≫ S.f = R.f) :
      Step R S
  | parallel {P A : C} (R : Roof W B P) (l r : P ⟶ X) (w : A ⟶ P) (hw : W w)
      (e : w ≫ l = w ≫ r) : Step (post R l) (post R r)

private def cls (R : Roof W B X) : Quot (Step (W := W) (B := B) (X := X)) := Quot.mk _ R

private theorem post_sound (u : X ⟶ Y) {R S : Roof W B X} (h : Step R S) :
    cls (post R u) = cls (post S u) := by
  apply Quot.sound
  cases h with
  | refine R S i a b =>
    exact .refine _ _ i a ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ u) b))
  | parallel R l r w hw e =>
    have h (k) : post (post R k) u = post R (k ≫ u) := by unfold post; rw [Category.assoc]
    rw [h, h]
    exact .parallel _ _ _ w hw (by rw [← Category.assoc, e, Category.assoc])

private def classes (W : MorphismProperty C) (B : C) : C ⥤ Type _ where
  obj X := Quot (Step (W := W) (B := B) (X := X))
  map u := TypeCat.ofHom (Quot.lift (fun R => cls (post R u)) (fun _ _ h => post_sound u h))
  map_id X := by
    apply ConcreteCategory.hom_ext
    exact fun q => Quot.inductionOn q fun R => Quot.sound
      (Step.refine _ _ (𝟙 R.D) (Category.id_comp _) ((Category.id_comp _).trans (Category.comp_id _).symm))
  map_comp u v := by
    apply ConcreteCategory.hom_ext
    exact fun q => Quot.inductionOn q fun R => Quot.sound
      (Step.refine _ _ (𝟙 R.D) (Category.id_comp _) ((Category.id_comp _).trans (Category.assoc _ _ _)))

variable (S : System W)

private theorem comp {a : X ⟶ Y} {b : Y ⟶ Z} (ha : W a) (hb : W b) (S : System W) : W (a ≫ b) := by
  have := W.Q_inverts _ ha
  have := W.Q_inverts _ hb
  apply S.detect
  rw [W.Q.map_comp]
  infer_instance

section
variable {u : X ⟶ Y}

private structure Lift (R : Roof W B Y) where
  L : Roof W B X
  p : L.D ⟶ R.D
  a : p ≫ R.d = L.d
  b : p ≫ R.f = L.f ≫ u
  universal : ∀ {A : C} (i : A ⟶ R.D) (j : A ⟶ X), i ≫ R.f = j ≫ u →
    ∃ k : A ⟶ L.D, k ≫ p = i ∧ k ≫ L.f = j

private theorem exists_lift (hu : S.T u) (R : Roof W B Y) : Nonempty (Lift (u := u) R) := by
  obtain ⟨P, p, q, e, hp, h⟩ := S.pull R.f u hu
  exact ⟨⟨⟨P, p ≫ R.d, q, comp (S.weak _ hp) R.hd S⟩, p, rfl, e, h⟩⟩

private theorem compare {R : Roof W B Y} (K : Lift (u := u) R) (L : Roof W B X)
    (i : L.D ⟶ R.D) (a : i ≫ R.d = L.d) (b : i ≫ R.f = L.f ≫ u) :
    cls L = cls K.L := by
  obtain ⟨k, hk, hk'⟩ := K.universal i L.f b
  exact Quot.sound (Step.refine _ _ k (by rw [← K.a, ← Category.assoc, hk, a]) hk')

private theorem parallel (hu : S.T u) {P A : C} (R : Roof W B P) (l r : P ⟶ Y) (w : A ⟶ P)
    (hw : W w) (e : w ≫ l = w ≫ r)
    (L : Lift (u := u) (post R l)) (M : Lift (u := u) (post R r)) :
    cls L.L = cls M.L := by
  obtain ⟨Q, a, b, h, ha, lift⟩ := S.pull l u hu
  obtain ⟨Q', a', b', h', ha', lift'⟩ := S.pull (a ≫ r) u hu
  obtain ⟨D, i, j, hij, hi, -⟩ := S.pull R.f (a' ≫ a) (S.trans _ _ ha' ha)
  obtain ⟨V, v, z, hv, hV, -⟩ := S.pull (w ≫ l) u hu
  obtain ⟨k, hk, hk'⟩ := lift (v ≫ w) z (by rw [Category.assoc, hv])
  obtain ⟨k', hk₂, hk₃⟩ := lift' k z (by rw [← Category.assoc, hk, Category.assoc, ← e, hv])
  have hw' : W k' := by
    have := W.Q_inverts _ (comp (S.weak _ ha') (S.weak _ ha) S)
    apply S.detect
    rw [← isIso_comp_right_iff _ (W.Q.map (a' ≫ a)), ← W.Q.map_comp,
      ← Category.assoc, hk₂, hk]
    exact W.Q_inverts _ (comp (S.weak _ hV) hw S)
  let N : Roof W B Q' := ⟨D, i ≫ R.d, j, comp (S.weak _ hi) R.hd S⟩
  have hl : cls (post N (a' ≫ b)) = cls L.L := by
    apply compare L _ i rfl
    change i ≫ R.f ≫ l = (j ≫ a' ≫ b) ≫ u
    rw [← Category.assoc, hij, Category.assoc, Category.assoc, h, Category.assoc, Category.assoc]
  have hr : cls (post N b') = cls M.L := by
    apply compare M _ i rfl
    change i ≫ R.f ≫ r = (j ≫ b') ≫ u
    rw [← Category.assoc, hij, Category.assoc, Category.assoc, h', Category.assoc]
  exact hl.symm.trans ((Quot.sound (Step.parallel N _ _ k' hw'
    (by rw [← Category.assoc, hk₂, hk', hk₃]))).trans hr)

end

section
variable {u : X ⟶ Y}

private theorem iso_trivial (hu : S.T u) (B : C) : IsIso ((classes W B).map u) := by
  let K (R : Roof W B Y) := (exists_lift S hu R).some
  have sound (R R' : Roof W B Y) (h : Step R R') :
      cls (K R).L = cls (K R').L := by
    cases h with
    | refine R R' i a b =>
      exact compare (K R') _ ((K R).p ≫ i)
        (by rw [Category.assoc, a, (K R).a]) (by rw [Category.assoc, b, (K R).b])
    | parallel R l r w hw e => exact parallel S hu R l r w hw e _ _
  let v : (classes W B).obj Y ⟶ (classes W B).obj X :=
    TypeCat.ofHom (Quot.lift (fun R => cls (K R).L) sound)
  refine ⟨v, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    exact fun q => Quot.inductionOn q fun R =>
      (compare (K (post R u)) R (𝟙 _) (Category.id_comp _) (Category.id_comp _)).symm
  · apply ConcreteCategory.hom_ext
    exact fun q => Quot.inductionOn q fun R => Quot.sound
      (Step.refine (post (K R).L u) R (K R).p (K R).a (K R).b)

end

private theorem iso_fraction (B : C) {u : X ⟶ Y} (hu : Fraction S.T u) :
    IsIso ((classes W B).map u) := by
  obtain ⟨P, l, r, i, hl, hr, hi, rfl⟩ := hu
  have := iso_trivial S hl B
  have := iso_trivial S hr B
  have h : IsIso ((classes W B).map i) := by
    rw [← isIso_comp_right_iff _ ((classes W B).map l), ← Functor.map_comp, hi, CategoryTheory.Functor.map_id]
    infer_instance
  rw [Functor.map_comp]
  infer_instance

include S in
private theorem inverts (B : C) : W.IsInvertedBy (classes W B) := by
  intro A D w hw
  obtain ⟨Y, e, he, hwe⟩ := S.generate w hw
  have := iso_fraction S B he
  rw [← isIso_comp_right_iff _ ((classes W B).map e), ← Functor.map_comp]
  exact iso_fraction S B hwe


/-- Replace a roof by a strict map to a weakly equivalent target.
Squares of roofs give strict squares, with no choice of composition law. -/
public structure Fill (W : MorphismProperty C) where
  Z : ∀ {B X}, Roof W B X → C
  s : ∀ {B X} (R : Roof W B X), B ⟶ Z R
  e : ∀ {B X} (R : Roof W B X), W.Q.obj X ≅ W.Q.obj (Z R)
  fac : ∀ {B X} (R : Roof W B X), W.Q.map R.d ≫ W.Q.map (s R) = W.Q.map R.f ≫ (e R).hom
  map : ∀ {B X B' X'} (R : Roof W B X) (R' : Roof W B' X') (b : B ⟶ B') (x : X ⟶ X')
    (k : R.D ⟶ R'.D), R.d ≫ b = k ≫ R'.d → R.f ≫ x = k ≫ R'.f →
      ∃ z : Z R ⟶ Z R', s R ≫ z = b ≫ s R' ∧ (e R).hom ≫ W.Q.map z = W.Q.map x ≫ (e R').hom

variable (H : Fill W)

local notation "U" => Under.forget B
local notation "Vu" => W.inverseImage (Under.forget B)
local notation "π" => push (U) (W := Vu) (V := W) le_rfl

private def Obj (R : Roof W B X) := Under.mk (H.s R)

private def Over (R : Roof W B X) (R' : Roof W B Y) (g : W.Q.obj X ⟶ W.Q.obj Y) : Prop :=
  ∃ f : (Vu).Q.obj (Obj H R) ⟶ (Vu).Q.obj (Obj H R'),
    (H.e R).hom ≫ (π) f = g ≫ (H.e R').hom

private theorem chain {R : Roof W B X} {R' : Roof W B Y} {R'' : Roof W B Z}
    {g : W.Q.obj X ⟶ W.Q.obj Y} {h : W.Q.obj Y ⟶ W.Q.obj Z}
    (a : Over H R R' g) (b : Over H R' R'' h) : Over H R R'' (g ≫ h) := by
  obtain ⟨f, hf⟩ := a
  obtain ⟨k, hk⟩ := b
  refine ⟨f ≫ k, ?_⟩
  erw [push_comp, ← Category.assoc, hf, Category.assoc, hk, Category.assoc]
  rfl

private theorem forward (R : Roof W B X) (R' : Roof W B Y) (x : X ⟶ Y)
    (k : R.D ⟶ R'.D) (a : k ≫ R'.d = R.d) (b : k ≫ R'.f = R.f ≫ x) :
    Over H R R' (W.Q.map x) := by
  obtain ⟨z, hz, he⟩ := H.map R R' (𝟙 _) x k ((Category.comp_id _).trans a.symm) b.symm
  let v : Obj H R ⟶ Obj H R' := Under.homMk z (hz.trans (Category.id_comp _))
  exact ⟨(Vu).Q.map v, by rw [push_map]; exact he⟩

include S in
private theorem backward (R : Roof W B X) (R' : Roof W B Y) (x : X ⟶ Y) (hx : W x)
    (k : R.D ⟶ R'.D) (a : k ≫ R'.d = R.d) (b : k ≫ R'.f = R.f ≫ x) :
    Over H R' R (wInv x hx) := by
  obtain ⟨z, hz, he⟩ := H.map R R' (𝟙 _) x k ((Category.comp_id _).trans a.symm) b.symm
  let v : Obj H R ⟶ Obj H R' := Under.homMk z (hz.trans (Category.id_comp _))
  have := W.Q_inverts _ hx
  have hz' : IsIso (W.Q.map z) := by rw [← isIso_comp_left_iff (H.e R).hom, he]; infer_instance
  have hv : (Vu) v := S.detect z hz'
  refine ⟨wInv v hv, ?_⟩
  apply (cancel_mono (W.Q.map z)).mp
  erw [Category.assoc, Category.assoc, he, ← Category.assoc (wInv x hx),
    ← wIso_hom x hx, wInv, Iso.inv_hom_id, Category.id_comp]
  change (H.e R').hom ≫ (π) (wInv v hv) ≫ W.Q.map ((U).map v) = _
  erw [← push_map (U) (W := Vu) (V := W) le_rfl, ← push_comp,
    ← wIso_hom v hv, wInv, Iso.inv_hom_id, ← (Vu).Q.map_id, push_map, (U).map_id,
    W.Q.map_id, Category.comp_id]

private def Same (R R' : Roof W B X) : Prop :=
  Over H R R' (𝟙 _) ∧ Over H R' R (𝟙 _)

private theorem join {R R' R'' : Roof W B X} (h : Same H R R') (k : Same H R' R'') :
    Same H R R'' :=
  ⟨by simpa only [Category.id_comp] using chain H h.1 k.1,
   by simpa only [Category.id_comp] using chain H k.2 h.2⟩

private theorem rev {R R' : Roof W B X} (h : Same H R R') : Same H R' R := ⟨h.2, h.1⟩

include S in
private theorem of_refine (R R' : Roof W B X) (i : R.D ⟶ R'.D)
    (a : i ≫ R'.d = R.d) (b : i ≫ R'.f = R.f) : Same H R R' := by
  have h : W (𝟙 X) := S.detect _ (by rw [W.Q.map_id]; infer_instance)
  have e : wInv (𝟙 X) h = 𝟙 _ := by
    have k := (wIso _ h).inv_hom_id
    rw [wIso_hom, W.Q.map_id, Category.comp_id] at k
    exact k
  have hb := b.trans (Category.comp_id _).symm
  exact ⟨by rw [← W.Q.map_id]; exact forward H R R' _ i a hb,
    by rw [← e]; exact backward S H R R' _ h i a hb⟩

include S in
private theorem common {P : C} (R : Roof W B P) (a : P ⟶ Z) (l r : P ⟶ X)
    (j : X ⟶ Y) (hj : W j) (p q : Z ⟶ Y) (hp : W p) (hq : W q)
    (hl : a ≫ p = l ≫ j) (hr : a ≫ q = r ≫ j) (he : W.Q.map p = W.Q.map q) :
    Over H (post R l) (post R r) (𝟙 _) := by
  have step (v : P ⟶ X) (k : Z ⟶ Y) (hk : a ≫ k = v ≫ j) (hw : W k) :
      Over H (post R v) (post R a) (W.Q.map j ≫ wInv k hw) ∧
      Over H (post R a) (post R v) (W.Q.map k ≫ wInv j hj) := by
    let N := post (post R v) j
    have e : 𝟙 R.D ≫ N.f = (post R a).f ≫ k := by
      change 𝟙 _ ≫ (R.f ≫ v) ≫ j = (R.f ≫ a) ≫ k
      rw [Category.id_comp, Category.assoc, Category.assoc, hk]
    exact ⟨chain H (forward H _ N j (𝟙 _) (Category.id_comp _) (Category.id_comp _))
      (backward S H _ N k hw _ (Category.id_comp _) e),
      chain H (forward H _ N k _ (Category.id_comp _) e)
        (backward S H _ N j hj (𝟙 _) (Category.id_comp _) (Category.id_comp _))⟩
  have t := chain H (step l p hl hp).1 (step r q hr hq).2
  rwa [← he, Category.assoc, ← Category.assoc (wInv p hp), ← wIso_hom p hp,
    wInv, Iso.inv_hom_id, Category.id_comp, ← wIso_hom j hj, wInv, Iso.hom_inv_id] at t

-- Extend A → X along w : A → P. The two factorizations through P
-- give weak maps to the same extension of the identity span. This
-- permits comparison even when neither l nor r is itself weak.
include S in
private theorem of_parallel {P A : C} (R : Roof W B P) (l r : P ⟶ X) (w : A ⟶ P)
    (hw : W w) (e : w ≫ l = w ≫ r) : Same H (post R l) (post R r) := by
  let M : Roof W P X := ⟨A, w, w ≫ l, hw⟩
  let I : Roof W X X := ⟨X, 𝟙 X, 𝟙 X, S.detect _ (by rw [W.Q.map_id]; infer_instance)⟩
  have hi : (H.e I).hom = W.Q.map (H.s I) := by
    have t := H.fac I
    change W.Q.map (𝟙 X) ≫ _ = W.Q.map (𝟙 X) ≫ _ at t
    rw [W.Q.map_id, Category.id_comp, Category.id_comp] at t
    exact t.symm
  have hj : W (H.s I) := S.detect _ (hi ▸ (H.e I).isIso_hom)
  have lift (v : P ⟶ X) (hv : w ≫ v = w ≫ l) :
      ∃ z : H.Z M ⟶ H.Z I, H.s M ≫ z = v ≫ H.s I ∧
        W.Q.map z = (H.e M).inv ≫ (H.e I).hom := by
    obtain ⟨z, hz, hm⟩ := H.map M I v (𝟙 _) (w ≫ l) (hv.trans (Category.comp_id _).symm) rfl
    rw [W.Q.map_id, Category.id_comp] at hm
    exact ⟨z, hz, by rw [← hm, Iso.inv_hom_id_assoc]⟩
  obtain ⟨p, hp, ep⟩ := lift l rfl
  obtain ⟨q, hq, eq⟩ := lift r e.symm
  have wp := S.detect p (by rw [ep]; infer_instance)
  have wq := S.detect q (by rw [eq]; infer_instance)
  exact ⟨common S H R _ _ _ _ hj _ _ wp wq hp hq (ep.trans eq.symm),
    common S H R _ _ _ _ hj _ _ wq wp hq hp (eq.trans ep.symm)⟩

include S in
private theorem sound {R R' : Roof W B X} (h : cls R = cls R') : Same H R R' := by
  have k : Relation.EqvGen Step R R' := Quot.eqvGen_exact h
  clear h
  induction k with
  | refl R => exact of_refine S H R R (𝟙 _) (Category.id_comp _) (Category.id_comp _)
  | symm _ _ _ ih => exact rev H ih
  | trans _ _ _ _ _ h k => exact join H h k
  | rel _ _ h =>
    cases h with
    | refine R R' i a b => exact of_refine S H _ _ i a b
    | parallel R l r w hw e => exact of_parallel S H R l r w hw e


private def action (B : C) (g : W.Q.obj X ⟶ W.Q.obj Y) :
    (classes W B).obj X ⟶ (classes W B).obj Y :=
  let i := inverts S B
  let e := eqToIso (fac _ i)
  (e.app X).inv ≫ (lift _ i).map g ≫ (e.app Y).hom

private theorem act_comp (B : C) (g : W.Q.obj X ⟶ W.Q.obj Y) (h : W.Q.obj Y ⟶ W.Q.obj Z) :
    action S B (g ≫ h) = action S B g ≫ action S B h := by
  simp only [action, CategoryTheory.Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

private theorem act_map (B : C) (u : X ⟶ Y) : action S B (W.Q.map u) = (classes W B).map u := by
  let i := inverts S B
  let e := eqToIso (fac _ i)
  change (e.app X).inv ≫ (W.Q ⋙ lift _ i).map u ≫ (e.app Y).hom = _
  erw [Iso.app_hom, e.hom.naturality, Iso.app_inv, Iso.inv_hom_id_app_assoc]

private theorem act_id (B X : C) : action S B (𝟙 (W.Q.obj X)) = 𝟙 _ := by
  rw [← W.Q.map_id, act_map, CategoryTheory.Functor.map_id]

private theorem transport (R : Roof W B X) (g : W.Q.obj X ⟶ W.Q.obj Y) :
    ∃ L : Roof W B Y, Over H R L g ∧ action S B g (cls R) = cls L := by
  induction g using hom_induction_fixed_source with
  | id =>
    exact ⟨R, (sound S H (R := R) rfl).1, by rw [act_id]; rfl⟩
  | comp_map u g ih =>
    obtain ⟨L, h, he⟩ := ih
    refine ⟨post L u, chain H h (forward H L _ u (𝟙 _) (Category.id_comp _) (Category.id_comp _)),
      ?_⟩
    rw [act_comp, act_map]
    exact congrArg ((classes W B).map u) he
  | comp_wInv u hu g ih =>
    obtain ⟨L, h, he⟩ := ih
    obtain ⟨q, hq⟩ := (isIso_iff_bijective ((classes W B).map u)).mp
      (inverts S B u hu) |>.surjective (cls L)
    obtain ⟨M, rfl⟩ := Quot.exists_rep q
    have hm : cls (post M u) = cls L := hq
    have hv := chain H (sound S H hm).2
      (backward S H M (post M u) u hu (𝟙 _) (Category.id_comp _) (Category.id_comp _))
    rw [Category.id_comp] at hv
    refine ⟨M, chain H h hv, ?_⟩
    apply ((isIso_iff_bijective ((classes W B).map u)).mp (inverts S B u hu)).injective
    apply Eq.trans _ hq.symm
    change (action S B (g ≫ wInv u hu) ≫ (classes W B).map u) (cls R) = _
    rw [← act_map, ← act_comp, Category.assoc, ← wIso_hom u hu, wInv,
      Iso.inv_hom_id, Category.comp_id, he]

private theorem under_map {X Y : Under B} (f : (Vu).Q.obj X ⟶ (Vu).Q.obj Y) :
    W.Q.map X.hom ≫ push (U) (W := Vu) (V := W) le_rfl f = W.Q.map Y.hom := by
  induction f using hom_induction_fixed_source with
  | id => erw [← (Vu).Q.map_id X, push_map, (U).map_id, W.Q.map_id, Category.comp_id]
  | comp_map g f h =>
    rw [push_comp, push_map, ← Category.assoc, h, ← W.Q.map_comp, Under.forget_map, Under.w]
  | comp_wInv g hg f h =>
    have := W.Q_inverts ((U).map g) hg
    apply (cancel_mono (W.Q.map ((U).map g))).mp
    erw [← push_map (U) (W := Vu) (V := W) le_rfl, Category.assoc, ← push_comp,
      Category.assoc, ← wIso_hom g hg, wInv, Iso.inv_hom_id, Category.comp_id, h]
    rw [wIso_hom, push_map, ← W.Q.map_comp, Under.forget_map, Under.w]

private def strict (S : System W) (a : B ⟶ X) : Roof W B X :=
  ⟨B, 𝟙 _, a, S.detect _ (by rw [W.Q.map_id]; infer_instance)⟩

private theorem strict_fac (a : B ⟶ X) :
    W.Q.map (H.s (strict S a)) = W.Q.map a ≫ (H.e (strict S a)).hom := by
  have t := H.fac (strict S a)
  change W.Q.map (𝟙 B) ≫ _ = _ at t
  rw [W.Q.map_id, Category.id_comp] at t
  exact t

private theorem strict_action (a : B ⟶ X) :
    action S B (W.Q.map a) (cls (strict S (𝟙 B))) = cls (strict S a) := by
  rw [act_map]
  exact Quot.sound (Step.refine (post (strict S (𝟙 B)) a) (strict S a) (𝟙 _) (Category.id_comp _) rfl)

private theorem strict_iso (A : Under B) :
    ∃ v : (Vu).Q.obj A ⟶ (Vu).Q.obj (Obj H (strict S A.hom)),
      IsIso v ∧ (π) v = (H.e (strict S A.hom)).hom := by
  let R := strict S A.hom
  let I := strict S (𝟙 A.right)
  let T := Under.mk (A.hom ≫ H.s I)
  have ei : W.Q.map (H.s I) = (H.e I).hom := by
    have h := strict_fac S H (𝟙 A.right)
    rw [W.Q.map_id, Category.id_comp] at h
    exact h
  obtain ⟨z, hz, he⟩ := H.map R I A.hom (𝟙 _) A.hom
    ((Category.id_comp _).trans (Category.comp_id _).symm) rfl
  rw [W.Q.map_id, Category.id_comp] at he
  let a : A ⟶ T := Under.homMk (H.s I) rfl
  let b : Obj H R ⟶ T := Under.homMk z hz
  have ha : (Vu) a := S.detect (H.s I) (by rw [ei]; infer_instance)
  have hb : (Vu) b := S.detect z (by rw [← isIso_comp_left_iff (H.e R).hom, he]; infer_instance)
  have := (Vu).Q_inverts _ ha
  have := (Vu).Q_inverts _ hb
  refine ⟨(Vu).Q.map a ≫ inv ((Vu).Q.map b), by infer_instance, ?_⟩
  have := W.Q_inverts ((U).map b) hb
  apply (cancel_mono (W.Q.map ((U).map b))).mp
  erw [← push_map (U) (W := Vu) (V := W) le_rfl, ← push_comp, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id, push_map, push_map]
  exact ei.trans he.symm

/-- Paper: Complete Theorem I.3.5.1.1, p. 98. A strict extension of roofs
suffices for both lifts in the comparison of under categories. -/
public theorem presents (S : System W) (H : Fill W) (B : C) :
    BaseChange.PresentsUnder W B := by
  constructor
  · intro X
    rw [← objEquiv_apply_symm_apply W X]
    intro g
    obtain ⟨L, ⟨v, hv⟩, -⟩ := transport S H (strict S (𝟙 B)) g
    refine ⟨Obj H L, (H.e L).symm, ?_⟩
    have h := strict_fac S H (𝟙 B)
    rw [W.Q.map_id, Category.id_comp] at h
    have t := under_map v
    erw [h, hv] at t
    erw [← t, Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · intro A D g hg
    obtain ⟨L, h, e⟩ := transport S H (strict S A.hom) g
    have eq : cls L = cls (strict S D.hom) := by
      rw [← e, ← strict_action S A.hom]
      change (action S B (W.Q.map A.hom) ≫ action S B g) (cls (strict S (𝟙 B))) = _
      rw [← act_comp, hg, strict_action]
    obtain ⟨f, hf⟩ := chain H h (sound S H eq).1
    rw [Category.comp_id] at hf
    obtain ⟨i, hi, ei⟩ := strict_iso S H A
    obtain ⟨j, hj, ej⟩ := strict_iso S H D
    refine ⟨i ≫ f ≫ inv j, ?_⟩
    apply (cancel_mono (H.e (strict S D.hom)).hom).mp
    erw [← ej, ← push_comp, Category.assoc, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id, push_comp, ei, hf, ej]

end Masullo.Complete.CrystallineSite.QOmegaAlgebra.Roofs
