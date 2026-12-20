module

public import Masullo.PartIII.Chapter4.LubinTateCrystals_ChartTensor

/-! Complete III.4.3.5.1, p. 334. Transport of a Cartesian module on the diagram
of lifts. A zigzag from the identity to a constant diagram identifies the fibers
independently of all choices. This only needs to hold locally on thickenings. -/

public section
noncomputable section
namespace Masullo.ADIII.LTCrystals.Points.Lifts

open CategoryTheory Opposite AlgebraicGeometry NumberField
open Masullo.ADIV (chartPullback)

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
    {X : Over (specB H)}
variable {C : Type 1} [Category.{0} C] {R : Cᵒᵖ ⥤ CommRingCat.{0}}
    (D : Lifts M X R)
variable {T U Z : RamifiedCrisObj M X}

/-- A lift to a fixed thickening. -/
structure Point (T : RamifiedCrisObj M X) where
  i : Cᵒᵖ
  p : R.obj i →+* Γ(T.T.left, ⊤)
  ok : D.ok T i p

namespace Point
variable {D}

/-- A change of chart preserving the specified point. -/
structure Arrow (x y : D.Point T) where
  a : x.i ⟶ y.i
  comm (b : R.obj x.i) : x.p b = y.p ((R.map a).hom b)

@[expose] def down (x : D.Point T) (f : U ⟶ T) : D.Point U :=
  ⟨x.i, (res f).comp x.p, D.stable f x.ok⟩

@[expose] def Arrow.down {x y : D.Point T} (u : Arrow x y) (f : U ⟶ T) :
    Arrow (x.down f) (y.down f) :=
  ⟨u.a, fun b ↦ congrArg (res f) (u.comm b)⟩

@[expose] def Arrow.unit (x : D.Point T) : Arrow x x :=
  ⟨𝟙 x.i, by intro b; rw [R.map_id]; rfl⟩

@[expose] def Arrow.chain {x y z : D.Point T} (u : Arrow x y) (v : Arrow y z) : Arrow x z :=
  ⟨u.a ≫ v.a, fun b ↦ by
    rw [R.map_comp]
    exact (u.comm _).trans (v.comm _)⟩

/-- An endofunctor on lifts. Its identity and composition laws can be
tested after forgetting to charts, since an arrow is determined there. -/
structure Diagram (D : Lifts M X R) (T : RamifiedCrisObj M X) where
  obj : D.Point T → D.Point T
  map {x y} : Arrow x y → Arrow (obj x) (obj y)
  unit (x) : (map (Arrow.unit x)).a = 𝟙 (obj x).i
  chain {x y z} (u : Arrow x y) (v : Arrow y z) :
    (map (u.chain v)).a = (map u).a ≫ (map v).a

/-- A natural family of arrows between two assignments. -/
structure Transformation (A B : Diagram D T) where
  app : ∀ x, Arrow (A.obj x) (B.obj x)
  square {x y} (u : Arrow x y) : (A.map u).a ≫ (app y).a = (app x).a ≫ (B.map u).a

@[expose] def identity (D : Lifts M X R) (T : RamifiedCrisObj M X) : Diagram D T :=
  ⟨id, fun u ↦ u, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

@[expose] def constant (o : D.Point T) : Diagram D T :=
  ⟨fun _ ↦ o, fun _ ↦ Arrow.unit o, fun _ ↦ rfl, fun _ _ ↦ (Category.id_comp _).symm⟩

/-- A contraction using natural transformations in either direction. -/
@[expose] def Contractible (D : Lifts M X R) (T : RamifiedCrisObj M X) : Prop :=
  ∃ o : D.Point T, Relation.EqvGen (fun A B ↦ Nonempty (Transformation A B))
    (identity D T) (constant o)

variable (P : PresheafOfModules.{0} (R ⋙ forget₂ _ RingCat))

@[expose] def fiber (x : D.Point T) : ModuleCat.{0} Γ(T.T.left, ⊤) :=
  ModuleCat.of _ (VertexTensor x.p Γ(T.T.left, ⊤) (P.obj x.i))

variable {x y z : D.Point T}

@[expose] def push (u : Arrow x y) : x.fiber P →ₗ[Γ(T.T.left, ⊤)] y.fiber P :=
  change P u.a u.comm

@[expose] def restrict (x : D.Point T) (f : U ⟶ T) :
    x.fiber P →ₛₗ[res f] (x.down f).fiber P := pull x.p (res f)

private theorem square {w : D.Point T} (a : Arrow x y) (b : Arrow y w) (u : Arrow x z)
    (v : Arrow z w) (h : a.a ≫ b.a = u.a ≫ v.a) (m : x.fiber P) :
    push P b (push P a m) = push P v (push P u m) := by
  change VertexTensor x.p Γ(T.T.left, ⊤) (P.obj x.i) at m
  change change P b.a b.comm (change P a.a a.comm m) = change P v.a v.comm (change P u.a u.comm m)
  induction m using VertexTensor.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | tmul r m =>
    rw [change_tmul, change_tmul]
    refine (change_tmul P b.a b.comm r (P.map a.a m)).trans (Eq.trans ?_
      (change_tmul P v.a v.comm r (P.map u.a m)).symm)
    exact congrArg (fun t : P.obj w.i ↦ VertexTensor.tmul w.p r t)
      ((P.map_comp_apply a.a b.a m).symm.trans
        ((P.congr_map_apply h m).trans (P.map_comp_apply u.a v.a m)))

private theorem restrict_push (a : Arrow x y) (f : U ⟶ T) (m : x.fiber P) :
    y.restrict P f (push P a m) = push P (a.down f) (x.restrict P f m) := by
  change VertexTensor x.p Γ(T.T.left, ⊤) (P.obj x.i) at m
  change pull y.p (res f) (change P a.a a.comm m) =
    change P a.a (a.down f).comm (pull x.p (res f) m)
  induction m using VertexTensor.inductionOn with
  | add m n hm hn =>
    rw [map_add, map_add, hm, hn, map_add]
    exact (map_add (push P (a.down f)) (x.restrict P f m) (x.restrict P f n)).symm
  | tmul r m =>
    rw [change_tmul, pull_tmul x.p]
    exact (pull_tmul y.p (res f) r (P.map a.a m : P.obj y.i)).trans
      (change_tmul P a.a (a.down f).comm _ _).symm

private theorem id_push (x : D.Point T) (u : Arrow x x) (hu : u.a = 𝟙 x.i) (m : x.fiber P) :
    push P u m = m := by
  change VertexTensor x.p Γ(T.T.left, ⊤) (P.obj x.i) at m
  change change P u.a u.comm m = m
  induction m using VertexTensor.inductionOn with
  | add a b ha hb => rw [map_add, ha, hb]
  | tmul r m =>
    refine (change_tmul P u.a u.comm r m).trans ?_
    exact congrArg (fun t : P.obj x.i ↦ VertexTensor.tmul x.p r t)
      ((P.congr_map_apply hu m).trans (ConcreteCategory.congr_hom (P.map_id _) m))

/-- A trivialization of a diagram of fibers. -/
private def Trivialized (A : Diagram D T) (o : D.Point T) : Prop :=
  ∃ e : ∀ x, (A.obj x).fiber P ≃ o.fiber P,
    ∀ ⦃x y⦄ (u : Arrow x y) (m : (A.obj x).fiber P), e y (push P (A.map u) m) = e x m

private theorem push_bijective
    (cart : ∀ ⦃i j⦄ (a : i ⟶ j), IsIso (chartPullback R P a))
    (a : Arrow x y) : Function.Bijective (push P a) := by
  have := cart a.a
  exact change_bijective P a.a a.comm

private theorem trivial_iff
    (cart : ∀ ⦃i j⦄ (a : i ⟶ j), IsIso (chartPullback R P a))
    {A B : Diagram D T} (t : Transformation A B) (o : D.Point T) :
    Trivialized P A o ↔ Trivialized P B o := by
  let g (x) := Equiv.ofBijective (push P (t.app x)) (push_bijective P cart _)
  constructor
  · rintro ⟨e, he⟩
    refine ⟨fun x ↦ (g x).symm.trans (e x), ?_⟩
    intro x y u m
    obtain ⟨v, rfl⟩ := (g x).surjective m
    have h : push P (B.map u) (g x v) = g y (push P (A.map u) v) :=
      (square P _ _ _ _ (t.square u) v).symm
    simp only [h, Equiv.trans_apply, Equiv.symm_apply_apply, he u]
  · rintro ⟨e, he⟩
    refine ⟨fun x ↦ (g x).trans (e x), ?_⟩
    intro x y u m
    exact (congrArg (e y) (square P _ _ _ _ (t.square u) m)).trans (he u _)

private theorem trivial
    (cart : ∀ ⦃i j⦄ (a : i ⟶ j), IsIso (chartPullback R P a))
    (h : Contractible D T) : ∃ o, Trivialized P (identity D T) o := by
  obtain ⟨o, ho⟩ := h
  have he {A B : Diagram D T}
      (k : Relation.EqvGen (fun A B ↦ Nonempty (Transformation A B)) A B) :
      Trivialized P A o ↔ Trivialized P B o := by
    induction k with
    | rel _ _ t => exact trivial_iff P cart t.some o
    | refl => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h e => exact h.trans e
  exact ⟨o, (he ho).mpr ⟨fun _ ↦ Equiv.refl _, fun _ _ u m ↦ id_push P o _ rfl m⟩⟩

private theorem connected (h : Contractible D T) (Q : D.Point T → Prop)
    (hq : ∀ ⦃x y⦄ (_ : Arrow x y), Q x ↔ Q y) (x y : D.Point T) : Q x ↔ Q y := by
  obtain ⟨o, ho⟩ := h
  have aux {A B : Diagram D T}
      (k : Relation.EqvGen (fun A B ↦ Nonempty (Transformation A B)) A B)
      (v : D.Point T) : Q (A.obj v) ↔ Q (B.obj v) := by
    induction k with
    | rel _ _ t => exact hq (t.some.app v)
    | refl => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h e => exact h.trans e
  exact (aux ho x).trans (aux ho y).symm

/-- Two tensors give the same answer to every predicate invariant under chart
changes. Equivalently they are connected by a zigzag of changes of chart. -/
private def Related (x : D.Point T) (m : x.fiber P) (y : D.Point T) (n : y.fiber P) : Prop :=
  ∀ Q : ∀ x : D.Point T, x.fiber P → Prop,
    (∀ ⦃i j⦄ (u : Arrow i j) (z : i.fiber P), Q j (push P u z) ↔ Q i z) → (Q x m ↔ Q y n)

private theorem related_exists
    (cart : ∀ ⦃i j⦄ (a : i ⟶ j), IsIso (chartPullback R P a))
    (h : Contractible D T)
    (x : D.Point T) (m : x.fiber P) (y : D.Point T) : ∃ n, Related P x m y n := by
  obtain ⟨o, e, he⟩ := trivial P cart h
  refine ⟨(e y).symm (e x m), fun Q hQ ↦ ?_⟩
  let a (i : D.Point T) : i.fiber P := (e i).symm (e x m)
  have ha (i j : D.Point T) (u : Arrow i j) : push P u (a i) = a j :=
    (e j).injective ((he u _).trans (((e i).apply_symm_apply _).trans
      ((e j).apply_symm_apply _).symm))
  have hb := connected h (fun i ↦ Q i (a i)) (fun i j u ↦
    (hQ u (a i)).symm.trans (by rw [ha])) x y
  exact (show Q x m ↔ Q x (a x) by exact iff_of_eq (congrArg (Q x)
    ((e x).symm_apply_apply m).symm)).trans hb

private theorem related_unique
    (cart : ∀ ⦃i j⦄ (a : i ⟶ j), IsIso (chartPullback R P a))
    (h : Contractible D T) {m : x.fiber P} {a b : y.fiber P}
    (ha : Related P x m y a) (hb : Related P x m y b) : a = b := by
  obtain ⟨o, e, he⟩ := trivial P cart h
  let Q (i : D.Point T) (v : i.fiber P) := e i v = e x m
  have hQ : ∀ ⦃i j⦄ (u : Arrow i j) (v : i.fiber P), Q j (push P u v) ↔ Q i v :=
    fun _ _ u v ↦ iff_of_eq (congrArg (· = e x m) (he u v))
  exact (e y).injective (((ha Q hQ).mp rfl).trans ((hb Q hQ).mp rfl).symm)

private theorem related_pull {m : x.fiber P} {n : y.fiber P} (h : Related P x m y n) (f : U ⟶ T) :
    Related P (x.down f) (x.restrict P f m) (y.down f) (y.restrict P f n) := by
  intro Q hQ
  apply h (fun i z ↦ Q (i.down f) (i.restrict P f z))
  intro i j u z
  rw [restrict_push]
  exact hQ _ _

private theorem pull_comp {A B E G V : Type} [CommRing A] [CommRing B] [CommRing E] [CommRing G]
    [AddCommGroup V] [Module A V] (p : A →+* B) (f : B →+* E) (g : E →+* G)
    (m : VertexTensor p B V) :
    pull p (g.comp f) m = pull (f.comp p) g (pull p f m) := by
  induction m using VertexTensor.inductionOn with
  | tmul b x => rw [pull_tmul, pull_tmul, pull_tmul]; rfl
  | add _ _ hx hy => rw [map_add, hx, hy, map_add, map_add]

private theorem twice (f : U ⟶ T) (k : Z ⟶ U) (x : D.Point T) (m : x.fiber P)
    (Q : ∀ a : D.Point Z, a.fiber P → Prop) :
    Q (x.down (k ≫ f)) (x.restrict P (k ≫ f) m) ↔
      Q ((x.down f).down k) ((x.down f).restrict P k (x.restrict P f m)) := by
  suffices ∀ v : Γ(T.T.left, ⊤) →+* Γ(Z.T.left, ⊤), v = (res k).comp (res f) →
      ∀ h : D.ok Z x.i (v.comp x.p), Q ⟨_, _, h⟩ (pull x.p v m) ↔
        Q ((x.down f).down k) ((x.down f).restrict P k (x.restrict P f m)) from
    this _ (RingHom.ext (res_comp f k)) _
  rintro _ rfl h
  exact iff_of_eq (congrArg (Q ⟨_, _, h⟩) (pull_comp x.p (res f) (res k) m))

private def agrees (x : D.Point T) (m : x.fiber P) (y : D.Point T) (n : y.fiber P)
    (f : U ⟶ T) : Prop :=
  Related P (x.down f) (x.restrict P f m) (y.down f) (y.restrict P f n)

private theorem matches_comp (x : D.Point T) (m : x.fiber P) (y : D.Point T)
    (n : y.fiber P) (f : U ⟶ T) (k : Z ⟶ U) :
    agrees P x m y n (k ≫ f) ↔
      agrees P (x.down f) (x.restrict P f m) (y.down f) (y.restrict P f n) k :=
  (twice P f k x m (fun a z ↦ Related P a z (y.down (k ≫ f)) (y.restrict P (k ≫ f) n))).trans
    (twice P f k y n (Related P _ _))

/-- Contractions are only required on the members of a covering family. -/
@[expose] def LocallyContractible (D : Lifts M X R) : Prop :=
  ∀ (T : RamifiedCrisObj M X) (s : Sieve T),
    (∀ ⦃U : RamifiedCrisObj M X⦄ (f : U ⟶ T), Contractible D U → s f) →
      s ∈ ramifiedCrisTopology M X T

private def Local (x : D.Point T) (m : x.fiber P) (y : D.Point T) (n : y.fiber P) : Prop :=
  ∀ ⦃U : RamifiedCrisObj M X⦄ (f : U ⟶ T), Contractible D U → agrees P x m y n f

private theorem local_pull {m : x.fiber P} {n : y.fiber P} (h : Local P x m y n) (f : U ⟶ T) :
    Local P (x.down f) (x.restrict P f m) (y.down f) (y.restrict P f n) :=
  fun _ k hk ↦ (matches_comp P x m y n f k).mp (h (k ≫ f) hk)

private theorem local_of_related {m : x.fiber P} {n : y.fiber P} (h : Related P x m y n) :
    Local P x m y n := fun _ f _ ↦ related_pull P h f

private theorem local_twice (x : D.Point T) (m : x.fiber P)
    (f : U ⟶ T) (k : Z ⟶ U) (y : D.Point Z) (n : y.fiber P) :
    Local P (x.down (k ≫ f)) (x.restrict P (k ≫ f) m) y n ↔
      Local P ((x.down f).down k) ((x.down f).restrict P k (x.restrict P f m)) y n :=
  twice P f k x m (fun a v ↦ Local P a v y n)

private theorem fiber_ext
    (cover : LocallyContractible D)
    (fin : ∀ i, Module.Finite (R.obj i) (P.obj i) ∧ Module.Projective (R.obj i) (P.obj i))
    {m n : x.fiber P}
    (h : ∀ ⦃U : RamifiedCrisObj M X⦄ (f : U ⟶ T), Contractible D U →
      x.restrict P f m = x.restrict P f n) : m = n := by
  have := (fin x.i).1
  have := (fin x.i).2
  obtain ⟨d, b, l, he⟩ := frame (R.obj x.i) (P.obj x.i)
  refine (expand x.p b l he m).symm.trans (Eq.trans ?_ (expand x.p b l he n))
  apply Finset.sum_congr rfl
  intro i _
  let c := coeff x.p (l i)
  let s : Sieve T :=
    { arrows := fun _ f ↦ res f (c m) = res f (c n)
      downward_closed := by
        intro U Z f e k
        rw [res_comp, res_comp, e] }
  have hc ⦃U⦄ (f : U ⟶ T) (hf : Contractible D U) : s f :=
    (coeff_pull x.p (res f) (l i) m).symm.trans
      ((congrArg (coeff _ (l i)) (h f hf)).trans (coeff_pull _ _ _ _))
  exact congrArg (· • VertexTensor.tmul x.p (1 : Γ(T.T.left, ⊤)) (b i))
    (separated (cover T s hc) (fun _ _ hf ↦ hf))

private theorem local_unique
    (cart : ∀ ⦃i j⦄ (a : i ⟶ j), IsIso (chartPullback R P a))
    (cover : LocallyContractible D)
    (fin : ∀ i, Module.Finite (R.obj i) (P.obj i) ∧ Module.Projective (R.obj i) (P.obj i))
    {m : x.fiber P} {a b : y.fiber P}
    (ha : Local P x m y a) (hb : Local P x m y b) : a = b :=
  fiber_ext P cover fin fun _ f h ↦ related_unique P cart h (ha f h) (hb f h)

private theorem local_exists
    (cart : ∀ ⦃i j⦄ (a : i ⟶ j), IsIso (chartPullback R P a))
    (cover : LocallyContractible D)
    (fin : ∀ i, Module.Finite (R.obj i) (P.obj i) ∧ Module.Projective (R.obj i) (P.obj i))
    (x : D.Point T) (m : x.fiber P) (y : D.Point T) :
    ∃ n, Local P x m y n := by
  have := (fin y.i).1
  have := (fin y.i).2
  let s : Sieve T :=
    { arrows := fun _ f ↦ ∃ n, Local P (x.down f) (x.restrict P f m) (y.down f) n
      downward_closed := by
        rintro U Z f ⟨n, hn⟩ k
        refine ((twice P f k x m (fun a v ↦ ∃ w, Local P a v (y.down (k ≫ f)) w))).mpr ?_
        have he : y.down (k ≫ f) = (y.down f).down k :=
          (twice P f k y 0 (fun a _ ↦ a = (y.down f).down k)).mpr rfl
        rw [he]
        exact ⟨_, local_pull P hn k⟩ }
  have hc ⦃U⦄ (f : U ⟶ T) (h : Contractible D U) : s f := by
    obtain ⟨n, hn⟩ := related_exists P cart h (x.down f) (x.restrict P f m) (y.down f)
    exact ⟨n, local_of_related P hn⟩
  let t {U} (f : U ⟶ T) (hf : s f) :
      VertexTensor ((res f).comp y.p) Γ(U.T.left, ⊤) (P.obj y.i) := hf.choose
  have H ⦃U Z⦄ (f : U ⟶ T) (k : Z ⟶ U) (hf : s f) (l : P.obj y.i →ₗ[R.obj y.i] R.obj y.i) :
      res k (coeff ((res f).comp y.p) l (t f hf)) =
        coeff ((res (k ≫ f)).comp y.p) l (t _ (s.downward_closed hf k)) := by
    let Q (a : D.Point Z) (v : a.fiber P) :=
      ∀ w, Local P a v (y.down (k ≫ f)) w →
        res k (coeff ((res f).comp y.p) l (t f hf)) = coeff ((res (k ≫ f)).comp y.p) l w
    refine (twice P f k x m Q).mpr ?_ _ (s.downward_closed hf k).choose_spec
    let a := (x.down f).down k
    let v := (x.down f).restrict P k (x.restrict P f m)
    have hj := local_pull P hf.choose_spec k
    have aux (p : R.obj y.i →+* Γ(Z.T.left, ⊤)) (hp : D.ok Z y.i p)
        (e : p = (res k).comp ((res f).comp y.p)) (w : VertexTensor p Γ(Z.T.left, ⊤) (P.obj y.i))
        (hw : Local P a v ⟨_, p, hp⟩ w) :
        res k (coeff ((res f).comp y.p) l (t f hf)) = coeff p l w := by
      subst p
      exact (coeff_pull _ _ _ _).symm.trans
        (congrArg (coeff _ l) (local_unique P cart cover fin hj hw))
    exact aux _ (D.stable _ y.ok) (RingHom.ext fun b ↦ res_comp f k (y.p b))
  obtain ⟨w, hw⟩ := tensor_glue (V := ↑(P.obj y.i)) (cover T s hc) y.p (fun _ f hf ↦ t f hf) H
  refine ⟨w, fun U f h ↦ ?_⟩
  have e : y.restrict P f w = t f (hc f h) := hw f _
  change Related P (x.down f) (x.restrict P f m) (y.down f) (y.restrict P f w)
  rw [e]
  obtain ⟨n, hn⟩ := related_exists P cart h (x.down f) (x.restrict P f m) (y.down f)
  exact (show t f (hc f h) = n from local_unique P cart cover fin (hc f h).choose_spec
    (local_of_related P hn)).symm ▸ hn

private theorem zero_move (x : D.Point T) (m : x.fiber P) :
    Local P (x.down (𝟙 T)) (x.restrict P (𝟙 T) m) x m := by
  suffices ∀ v : Γ(T.T.left, ⊤) →+* Γ(T.T.left, ⊤), v = RingHom.id _ →
      ∀ h : D.ok T x.i (v.comp x.p), Local P ⟨_, _, h⟩ (pull x.p v m) x m from
    this _ (RingHom.ext (res_id T)) _
  rintro _ rfl h
  have e : pull x.p (RingHom.id _) m = m := by
    change VertexTensor x.p Γ(T.T.left, ⊤) (P.obj x.i) at m
    induction m using VertexTensor.inductionOn with
    | tmul a b => exact pull_tmul x.p _ _ _
    | add _ _ ha hb => rw [map_add, ha, hb]
  exact local_of_related P (fun Q _ ↦ iff_of_eq (congrArg (Q x) e))

private theorem extend
    (cart : ∀ ⦃i j⦄ (a : i ⟶ j), IsIso (chartPullback R P a))
    (cover : LocallyContractible D)
    (fin : ∀ i, Module.Finite (R.obj i) (P.obj i) ∧ Module.Projective (R.obj i) (P.obj i))
    (x : D.Point T) (m : x.fiber P) :
    ∃ z : D.sections P T, D.get P z (𝟙 T) x.ok = m := by
  let t (w : D.Test T) := (local_exists P cart cover fin (x.down w.f)
    (x.restrict P w.f m) ⟨w.i, w.p, w.ok⟩).choose
  have ht {U} (f : U ⟶ T) (y : D.Point U) :
      Local P (x.down f) (x.restrict P f m) y (t ⟨_, f, _, _, y.ok⟩) :=
    (local_exists P cart cover fin _ _ y).choose_spec
  refine ⟨⟨fun w ↦ t w, ?_, ?_⟩, local_unique P cart cover fin (ht (𝟙 T) x) (zero_move P x m)⟩
  · intro U Z f k i p hp l
    let y : D.Point U := ⟨i, p, hp⟩
    have he := (local_twice P x m f k _ _).mpr (local_pull P (ht f y) k)
    exact (coeff_pull p (res k) l _).symm.trans (congrArg (coeff _ l)
      (local_unique P cart cover fin he (ht (k ≫ f) (y.down k))))
  · intro U f i j a p q hp hq h
    let y : D.Point U := ⟨i, p, hp⟩
    let z : D.Point U := ⟨j, q, hq⟩
    let e : Arrow y z := ⟨a, h⟩
    refine local_unique P cart cover fin ?_ (ht f z)
    intro Z k hk Q hQ
    refine (ht f y k hk Q hQ).trans ?_
    exact (hQ (e.down k) _).symm.trans (iff_of_eq (congrArg (Q (z.down k))
      (restrict_push P e k _).symm))

/-- Paper: Complete III.4.3.5.1, p. 334. Local contractions give a unique section
with each prescribed value, compatibly with all further base changes. -/
theorem evaluation_bijective
    (cart : ∀ ⦃i j⦄ (a : i ⟶ j), IsIso (chartPullback R P a))
    (cover : LocallyContractible D)
    (fin : ∀ i, Module.Finite (R.obj i) (P.obj i) ∧ Module.Projective (R.obj i) (P.obj i))
    (x : D.Point T) :
    Function.Bijective (fun z : D.sections P T ↦ D.get P z (𝟙 T) x.ok) := by
  refine ⟨?_, extend P cart cover fin x⟩
  intro a b he
  change D.get P a (𝟙 T) x.ok = D.get P b (𝟙 T) x.ok at he
  apply D.ext P
  intro U f i p hp
  let y : D.Point U := ⟨i, p, hp⟩
  apply fiber_ext P cover fin (x := y)
  intro Z k hk
  let Q (v : D.Point Z) := D.get P a (k ≫ f) v.ok = D.get P b (k ≫ f) v.ok
  have hQ : ∀ ⦃v w : D.Point Z⦄ (_ : Arrow v w), Q v ↔ Q w := by
    intro v w d
    have h (s : D.sections P T) :
        push P d (D.get P s (k ≫ f) v.ok) = D.get P s (k ≫ f) w.ok :=
      D.get_change P s _ d.a v.ok w.ok d.comm
    exact (push_bijective P cart d).injective.eq_iff.symm.trans
      (iff_of_eq (congrArg₂ Eq (h a) (h b)))
  have hv : Q (x.down (k ≫ f)) := by
    have e := congrArg (pull x.p (res (k ≫ f))) he
    rw [D.get_pull P fin, D.get_pull P fin, Category.comp_id] at e
    exact e
  exact (D.get_pull P fin a f k hp).trans
    (((connected hk Q hQ _ (y.down k)).mp hv).trans (D.get_pull P fin b f k hp).symm)

end Point
end Masullo.ADIII.LTCrystals.Points.Lifts
