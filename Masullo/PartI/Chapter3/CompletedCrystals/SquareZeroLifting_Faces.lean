module

public import Masullo.PartI.Chapter3.CompletedCrystals.SquareZeroLifting_Linear

/-! Pullbacks of arrows, including arrows between distinct positions. -/

public section
noncomputable section
namespace Masullo.ADII.Site.Lifting
open CategoryTheory ModuleCat Opposite Masullo.Complete.Crystals
open scoped Simplicial
local notation "Δ" => SimplexCategory

namespace Step

section
open scoped TensorProduct
variable {R T U V : Type} [CommRing R] [CommRing T] [CommRing U] [CommRing V]
  {P Q : ModuleCat.{0} R} {X Y : ModuleCat.{0} T}
  {I J : ModuleCat.{0} U} {A D : ModuleCat.{0} V}
  {p : R →+* T} {q : T →+* V} {r : R →+* U} {s : U →+* V}

@[expose] def send (p : R →+* T) (a : (extendScalars p).obj P ≅ X) (x : P) : X :=
  a.hom (gen p x)

private theorem send_add (p : R →+* T) (a : (extendScalars p).obj P ≅ X) (x y : P) :
    send p a (x+y) = send p a x + send p a y := by
  simp only [send, gen_add, map_add]

private theorem send_smul (p : R →+* T) (a : (extendScalars p).obj P ≅ X) (r : R) (x : P) :
    send p a (r • x) = p r • send p a x := by
  simp only [send, gen_smul, map_smul]

private theorem by_gen {K : Type} [CommRing K] (k : K →+* R) {M : ModuleCat.{0} K}
    (t : R →+* V) (f g : (extendScalars k).obj M → A)
    (fa : ∀ x y, f (x+y) = f x + f y) (ga : ∀ x y, g (x+y) = g x + g y)
    (fs : ∀ r x, f (r • x) = t r • f x) (gs : ∀ r x, g (r • x) = t r • g x)
    (h : ∀ x : M, f (gen k x) = g (gen k x))
    (x : (extendScalars k).obj M) : f x = g x := by
  let := k.toAlgebra
  change TensorProduct K R M at x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => exact (fa x y).trans ((congrArg₂ (· + ·) hx hy).trans (ga x y).symm)
  | tmul z x =>
    have hz : z • gen k x = (z ⊗ₜ[K] x : TensorProduct K R M) := by
      rw [gen, extendRestrictScalarsAdj_unit_app_apply]
      exact (TensorProduct.smul_tmul' z (1 : R) x).trans (by rw [smul_eq_mul, mul_one])
    rw [← hz]
    exact (fs z _).trans ((congrArg (t z • ·) (h x)).trans (gs z _).symm)

private theorem tri_gen {K : Type} [CommRing K] (k : K →+* R) {M : ModuleCat.{0} K}
    (a : (extendScalars p).obj ((extendScalars k).obj M) ≅ X)
    (b : (extendScalars q).obj X ≅ A) {t : R →+* V}
    (c : (extendScalars t).obj ((extendScalars k).obj M) ≅ A)
    (e : q.comp p = t)
    (h : ∀ x : M, send q b (send p a (gen k x)) = send t c (gen k x)) :
    ∀ x, send q b (send p a x) = send t c x :=
  by_gen k (q.comp p) (fun x => send q b (send p a x)) (send t c)
    (by intros; rw [send_add, send_add]) (send_add _ _)
    (by intros; rw [send_smul, send_smul]; rfl)
    (by intros; rw [e, send_smul]) h

theorem square_gen {K : Type} [CommRing K] (k : K →+* R) {M : ModuleCat.{0} K}
    (a : (extendScalars p).obj ((extendScalars k).obj M) ≅ X)
    (b : (extendScalars q).obj X ≅ A)
    (c : (extendScalars r).obj ((extendScalars k).obj M) ≅ I)
    (d : (extendScalars s).obj I ≅ A)
    (e : q.comp p = s.comp r)
    (h : ∀ x : M, send q b (send p a (gen k x)) = send s d (send r c (gen k x))) :
    ∀ x, send q b (send p a x) = send s d (send r c x) :=
  by_gen k (q.comp p) (fun x => send q b (send p a x)) (fun x => send s d (send r c x))
    (by intros; rw [send_add, send_add]) (by intros; rw [send_add, send_add])
    (by intros; rw [send_smul, send_smul]; rfl)
    (by intros; rw [e, send_smul, send_smul]; rfl) h

private theorem triangle
    (a : (extendScalars p).obj P ≅ X) (a' : (extendScalars p).obj Q ≅ Y)
    (b : (extendScalars q).obj X ≅ A) (b' : (extendScalars q).obj Y ≅ D)
    {t : R →+* V} (c : (extendScalars t).obj P ≅ A) (c' : (extendScalars t).obj Q ≅ D)
    (h : ∀ x, send q b (send p a x) = send t c x)
    (h' : ∀ x, send q b' (send p a' x) = send t c' x) (f : P ⟶ Q) :
    act q b b' (act p a a' f) = act t c c' f := by
  apply ext_gen c
  intro x
  refine Eq.trans ?_ (act_gen c c' f x).symm
  change act q b b' _ (send t c x) = send t c' (f x)
  rw [← h, ← h']
  exact (act_gen b b' _ _).trans (congrArg (send q b') (act_gen a a' f x))

theorem square
    (a : (extendScalars p).obj P ≅ X) (a' : (extendScalars p).obj Q ≅ Y)
    (b : (extendScalars q).obj X ≅ A) (b' : (extendScalars q).obj Y ≅ D)
    (c : (extendScalars r).obj P ≅ I) (c' : (extendScalars r).obj Q ≅ J)
    (d : (extendScalars s).obj I ≅ A) (d' : (extendScalars s).obj J ≅ D)
    (h : ∀ x, send q b (send p a x) = send s d (send r c x))
    (h' : ∀ x, send q b' (send p a' x) = send s d' (send r c' x)) (f : P ⟶ Q) :
    act q b b' (act p a a' f) = act s d d' (act r c c' f) := by
  apply ext_gen b
  let F := act q b b' (act p a a' f)
  let G := act s d d' (act r c c' f)
  let η := (extendRestrictScalarsAdj q).unit.app X ≫ (restrictScalars q).map b.hom
  suffices η ≫ (restrictScalars q).map F = η ≫ (restrictScalars q).map G from
    fun x => CategoryTheory.congr_fun this x
  apply ext_gen a
  intro x
  change F (send q b (send p a x)) = G (send q b (send p a x))
  rw [h]
  refine Eq.trans ?_ (Eq.trans (h' (f x)) ?_)
  · rw [← h]
    exact (act_gen b b' _ _).trans (congrArg (send q b') (act_gen a a' f x))
  · exact ((act_gen d d' _ _).trans (congrArg (send s d') (act_gen c c' f x))).symm

end

section
variable {A B D : CommRingCat.{0}}

private theorem comp_gen (f : A ⟶ B) (g : B ⟶ D) (k : A ⟶ D) (h : f ≫ g = k)
    (M : ModuleCat.{0} A) (x : M) :
    (pullComp f g k h M).inv (gen k.hom x) = gen g.hom (gen f.hom x) := by
  subst k
  exact extendScalarsComp_hom_app_one_tmul f.hom g.hom M x

private theorem comp_gen_hom (f : A ⟶ B) (g : B ⟶ D) (k : A ⟶ D) (h : f ≫ g = k)
    (M : ModuleCat.{0} A) (x : M) :
    (pullComp f g k h M).hom (gen g.hom (gen f.hom x)) = gen k.hom x := by
  rw [← comp_gen f g k h M x]
  exact congrArg (fun a => a (gen k.hom x)) (pullComp f g k h M).inv_hom_id

private theorem eq_gen (k : A ⟶ D) (M : ModuleCat.{0} A) (k' : A ⟶ D) (e : k = k') (x : M) :
    (eqToIso (congrArg (fun a : A ⟶ D => (extendScalars a.hom).obj M) e)).hom
      (gen k.hom x) = gen k'.hom x := by
  subst k'
  rfl
end

section
variable {B B' : SimplexCategory ⥤ CommRingCat.{0}} (α : B' ⟶ B)
theorem swap_gen {M : ModuleCat.{0} (B'.obj ⦋0⦌)} {n : ℕ} (i : Fin (n+1)) (x : M) :
    (pullSwap α (M' := M) i).hom (gen (α.app ⦋n⦌).hom
      (gen (B'.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).hom x)) =
    gen (B.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)).hom (gen (α.app ⦋0⦌).hom x) := by
  let θ := SimplexCategory.const ⦋0⦌ ⦋n⦌ i
  let e := α.naturality θ
  let t := eqToIso (congrArg (fun a : B'.obj ⦋0⦌ ⟶ B.obj ⦋n⦌ =>
    (extendScalars a.hom).obj M) e)
  let j := pullComp (α.app ⦋0⦌) (B.map θ) _ rfl M
  exact (congrArg j.inv ((congrArg t.hom
    (comp_gen_hom (B'.map θ) (α.app ⦋n⦌) _ rfl M x)).trans (eq_gen _ M _ e x))).trans
      (comp_gen _ _ _ rfl M x)
end

variable {B D E : Δ ⥤ CommRingCat.{0}} {m n k : ℕ}
  {P Q L : ModuleCat.{0} (B.obj ⦋0⦌)}
  {X Y : ModuleCat.{0} (D.obj ⦋0⦌)}
  {i j l : Fin (m+1)}

local notation "pos" i:max => SimplexCategory.const ⦋0⦌ ⦋_⦌ i
theorem trans_gen (θ : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m+1)) (x : P) :
    send (B.map θ).hom (pullTrans B θ i P) (gen (B.map (pos i)).hom x) =
      gen (B.map (pos (θ.toOrderHom i))).hom x :=
  comp_gen_hom _ _ _ _ P x

@[expose] def face (θ : ⦋m⦌ ⟶ ⦋n⦌) (i j : Fin (m+1)) :
    (pull B i P ⟶ pull B j Q) →+
      (pull B (θ.toOrderHom i) P ⟶ pull B (θ.toOrderHom j) Q) :=
  act (B.map θ).hom (pullTrans B θ i P) (pullTrans B θ j Q)

theorem face_comp (θ : ⦋m⦌ ⟶ ⦋n⦌) (f : pull B i P ⟶ pull B j Q) (g : pull B j Q ⟶ pull B l L) :
    face θ i l (f ≫ g) = face θ i j f ≫ face θ j l g :=
  act_comp _ (pullTrans B θ j Q) _ f g

theorem face_smul (θ : ⦋m⦌ ⟶ ⦋n⦌) (r : B.obj ⦋m⦌) (f : pull B i P ⟶ pull B j Q) :
    face θ i j (r • f) = B.map θ r • face θ i j f :=
  act_smul _ _ _ _

theorem face_pull (θ : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m+1)) (f : P ⟶ Q) :
    face θ i i (pullMap (B := B) i f) = pullMap (B := B) (θ.toOrderHom i) f := by
  apply gen_ext (B.map (pos (θ.toOrderHom i))).hom
  intro x
  refine Eq.trans ?_ (map_gen _ f x).symm
  rw [← trans_gen θ i, ← trans_gen θ i]
  exact (act_gen _ _ _ _).trans (congrArg (send _ (pullTrans B θ i Q)) (map_gen _ f x))

private theorem trans_trans (θ : ⦋m⦌ ⟶ ⦋n⦌) (φ : ⦋n⦌ ⟶ ⦋k⦌) (i : Fin (m+1))
    (P : ModuleCat.{0} (B.obj ⦋0⦌)) :
    ∀ x, send (B.map φ).hom (pullTrans B φ (θ.toOrderHom i) P)
        (send (B.map θ).hom (pullTrans B θ i P) x) =
      send (B.map (θ ≫ φ)).hom (pullTrans B (θ ≫ φ) i P) x := by
  refine tri_gen (B.map (pos i)).hom (pullTrans B θ i P)
    (pullTrans B φ (θ.toOrderHom i) P) (pullTrans B (θ ≫ φ) i P) ?_ ?_
  · rw [Functor.map_comp]; rfl
  · intro x
    exact (congrArg (send _ (pullTrans B φ (θ.toOrderHom i) P)) (trans_gen θ i x)).trans
      ((trans_gen φ (θ.toOrderHom i) x).trans (trans_gen (θ ≫ φ) i x).symm)

theorem face_face (θ : ⦋m⦌ ⟶ ⦋n⦌) (φ : ⦋n⦌ ⟶ ⦋k⦌)
    (f : pull B i P ⟶ pull B j Q) :
    face φ _ _ (face θ i j f) = face (θ ≫ φ) i j f :=
  triangle _ _ _ _ _ _ (trans_trans θ φ i P) (trans_trans θ φ j Q) f

section Change
variable (u : B ⟶ D)
  (a : (extendScalars (u.app ⦋0⦌).hom).obj P ≅ X)
  (b : (extendScalars (u.app ⦋0⦌).hom).obj Q ≅ Y)

@[expose] def atPos (i : Fin (m+1)) :
    (extendScalars (u.app ⦋m⦌).hom).obj (pull B i P) ≅ pull D i X :=
  pullSwap u i ≪≫ pullMapIso (B := D) i a

theorem atPos_gen (i : Fin (m+1)) (x : P) :
    send _ (atPos u a i) (gen (B.map (pos i)).hom x) =
      gen (D.map (pos i)).hom (send _ a x) :=
  (congrArg (pullMap (B := D) i a.hom) (swap_gen u i x)).trans (map_gen _ _ _)

@[expose] def changeAt (i j : Fin (m+1)) : (pull B i P ⟶ pull B j Q) →+ (pull D i X ⟶ pull D j Y) :=
  act _ (atPos u a i) (atPos u b j)

theorem change_comp {Z : ModuleCat.{0} (D.obj ⦋0⦌)}
    (c : (extendScalars (u.app ⦋0⦌).hom).obj L ≅ Z)
    (f : pull B i P ⟶ pull B j Q) (g : pull B j Q ⟶ pull B l L) :
    changeAt u a c i l (f ≫ g) = changeAt u a b i j f ≫ changeAt u b c j l g :=
  act_comp _ (atPos u b j) _ f g

theorem change_smul (r : B.obj ⦋m⦌) (f : pull B i P ⟶ pull B j Q) :
    changeAt u a b i j (r • f) = u.app ⦋m⦌ r • changeAt u a b i j f :=
  act_smul _ _ _ _

private theorem atPos_trans (θ : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m+1)) :
    ∀ x, send _ (atPos u a (θ.toOrderHom i)) (send _ (pullTrans B θ i P) x) =
      send _ (pullTrans D θ i X) (send _ (atPos u a i) x) := by
  refine square_gen (B.map (pos i)).hom _ _ _ _ ?_ ?_
  · rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp, u.naturality]
  · intro x
    exact ((congrArg (send _ (atPos u a (θ.toOrderHom i))) (trans_gen θ i x)).trans
      (atPos_gen u a _ x)).trans (((congrArg (send _ (pullTrans D θ i X))
        (atPos_gen u a i x)).trans (trans_gen θ i (send _ a x))).symm)

theorem change_face (θ : ⦋m⦌ ⟶ ⦋n⦌) (f : pull B i P ⟶ pull B j Q) :
    changeAt u a b _ _ (face θ i j f) = face θ i j (changeAt u a b i j f) :=
  square _ _ _ _ _ _ _ _ (atPos_trans u a θ i) (atPos_trans u b θ j) f

theorem change_pull (i : Fin (m+1)) (f : P ⟶ Q) :
    changeAt u a b i i (pullMap (B := B) i f) = pullMap (B := D) i (act _ a b f) := by
  have h := square (Iso.refl _) (Iso.refl _) (atPos u a i) (atPos u b i) a b
    (Iso.refl _) (Iso.refl _) (atPos_gen u a i) (atPos_gen u b i) f
  have refl {R S : Type} [CommRing R] [CommRing S] (p : R →+* S)
      {M N : ModuleCat.{0} R} (g : M ⟶ N) :
      act p (Iso.refl _) (Iso.refl _) g = (extendScalars p).map g := by
    exact gen_ext p fun x => (act_gen _ _ g x).trans (map_gen p g x).symm
  rw [refl] at h
  exact h.trans (refl _ _)

theorem change_edge (M : Strat B) :
    changeAt u (P := M.M) (Q := M.M) (Iso.refl _) (Iso.refl _) 1 0 M.σ.ε.hom =
      ((bc u).obj M).σ.ε.hom := by
  have h (i : Fin 2) : atPos u (P := M.M) (Iso.refl _) i = pullSwap u i := by
    apply Iso.ext
    exact (congrArg ((pullSwap u (M' := M.M) i).hom ≫ ·)
      ((extendScalars (D.map (pos i)).hom).map_id _)).trans (Category.comp_id _)
  unfold changeAt
  rw [h, h]
  rfl

end Change

end Step
end Masullo.ADII.Site.Lifting
