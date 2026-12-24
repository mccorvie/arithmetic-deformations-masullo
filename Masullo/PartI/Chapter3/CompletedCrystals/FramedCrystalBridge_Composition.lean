module

public import Masullo.PartI.Chapter3.CompletedCrystals.SquareZeroLifting

/-! Scalar extension along composites on the completed nerve.
The comparison on modules is the usual tensor associativity map.
We check it on the edge before applying it to changes of presentation. -/

public section
noncomputable section
namespace Masullo.Complete.Crystals
open CategoryTheory ModuleCat Masullo.ADII.Site.Lifting
open scoped Simplicial TensorProduct
local notation "Δ" => SimplexCategory

namespace FrameChange

open Step
-- As in SquareZeroLifting_Faces, compare scalar extensions by the images
-- of their distinguished generators.
section
open scoped TensorProduct
variable {R T U V : Type} [CommRing R] [CommRing T] [CommRing U] [CommRing V]
  {P Q : ModuleCat.{0} R} {X Y : ModuleCat.{0} T}
  {I J : ModuleCat.{0} U} {A D : ModuleCat.{0} V}
  {p : R →+* T} {q : T →+* V} {r : R →+* U} {s : U →+* V}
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

private theorem conjugate (a : (extendScalars p).obj P ≅ X)
    (b : (extendScalars p).obj Q ≅ Y) {L N : ModuleCat.{0} T} (i : X ≅ L) (j : Y ≅ N)
    (f : P ⟶ Q) {g : L ⟶ N} (h : act p (a ≪≫ i) (b ≪≫ j) f = g) :
    i.hom ≫ g = act p a b f ≫ j.hom := by
  rw [← h]
  apply ext_gen a
  intro x
  exact (act_gen (a ≪≫ i) (b ≪≫ j) f x).trans (congrArg j.hom (act_gen a b f x)).symm

end

variable {A B C : Δ ⥤ CommRingCat.{0}}
local notation "v(" f ")" => CommRingCat.Hom.hom (NatTrans.app f ⦋0⦌)
section Composition
variable (f : A ⟶ B) (g : B ⟶ C) (k : A ⟶ C)

private theorem comp_gen (h : f ≫ g = k) {M : ModuleCat.{0} (A.obj ⦋0⦌)} (x : M) :
    (pullComp (f.app ⦋0⦌) (g.app ⦋0⦌) (k.app ⦋0⦌) (NatTrans.congr_app h _) M).hom
      (gen v(g) (gen v(f) x)) = gen v(k) x := by
  let e := pullComp (f.app ⦋0⦌) (g.app ⦋0⦌) (k.app ⦋0⦌) (NatTrans.congr_app h _) M
  have he : e.inv (gen v(k) x) = gen v(g) (gen v(f) x) := by
    subst k
    exact extendScalarsComp_hom_app_one_tmul v(f) v(g) M x
  rw [← he]
  exact CategoryTheory.congr_fun e.inv_hom_id _

private theorem twice (h : f ≫ g = k) (M : ModuleCat.{0} (A.obj ⦋0⦌)) (i : Fin 2) :
    ∀ x, send _ (atPos g (pullComp (f.app ⦋0⦌) (g.app ⦋0⦌) (k.app ⦋0⦌)
      (NatTrans.congr_app h _) M) i) (send _ (pullSwap f (M' := M) i) x) =
      send _ (pullSwap k (M' := M) i) x := by
  refine tri_gen (A.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).hom _ _ _ ?_ ?_
  · exact congrArg CommRingCat.Hom.hom (NatTrans.congr_app h _)
  · intro x
    let a := pullComp (f.app ⦋0⦌) (g.app ⦋0⦌) (k.app ⦋0⦌) (NatTrans.congr_app h _) M
    exact (congrArg (send _ (atPos g a i)) (Step.swap_gen f i x)).trans
      ((atPos_gen g a i _).trans ((congrArg (gen (C.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).hom)
        (comp_gen f g k h x)).trans (Step.swap_gen k i x).symm))

private def compAt (h : f ≫ g = k) (X : Strat A) :
    (bc g).obj ((bc f).obj X) ≅ (bc k).obj X :=
  let a := pullComp (f.app ⦋0⦌) (g.app ⦋0⦌) (k.app ⦋0⦌) (NatTrans.congr_app h _) X.M
  Strat.isoMk a (by
    exact conjugate (p := (g.app ⦋1⦌).hom) (pullSwap g (M' := ((bc f).obj X).M) (1 : Fin 2))
      (pullSwap g (M' := ((bc f).obj X).M) (0 : Fin 2)) (pullMapIso (B := C) 1 a)
      (pullMapIso (B := C) 0 a) ((bc f).obj X).σ.ε.hom
      (triangle _ _ _ _ _ _ (twice f g k h X.M 1) (twice f g k h X.M 0) X.σ.ε.hom))

/-- Paper: Complete Theorem I.3.4.2.1, p. 97. The comparison for successive
extensions is induced by transitivity of scalar extension on the vertex. -/
def compIso (h : f ≫ g = k) : bc f ⋙ bc g ≅ bc k :=
  NatIso.ofComponents (compAt f g k h) (by
    intro X Y a
    apply Strat.Hom.ext
    apply ((extendRestrictScalarsAdj v(g)).homEquiv _ _).injective
    refine Step.gen_ext v(f) (P := X.M) (fun x => ?_)
    let b (M : ModuleCat.{0} (A.obj ⦋0⦌)) :=
      (pullComp (f.app ⦋0⦌) (g.app ⦋0⦌) (k.app ⦋0⦌) (NatTrans.congr_app h _) M).hom
    change b Y.M ((extendScalars v(g)).map ((extendScalars v(f)).map a.hom)
      (gen v(g) (gen v(f) x))) =
        (extendScalars v(k)).map a.hom (b X.M (gen v(g) (gen v(f) x)))
    dsimp only [b]
    rw [Step.map_gen, Step.map_gen, comp_gen f g k h, comp_gen f g k h, Step.map_gen])

/-- A generator extended in two steps goes to the same generator as
extension in one step. -/
theorem compIso_gen (h : f ≫ g = k) (X : Strat A) (x : X.M) :
    ((compIso f g k h).hom.app X).hom (gen v(g) (gen v(f) x)) = gen v(k) x :=
  comp_gen f g k h x

theorem compIso_inv_gen (h : f ≫ g = k) (X : Strat A) (x : X.M) :
    ((compIso f g k h).inv.app X).hom (gen v(k) x) = gen v(g) (gen v(f) x) := by
  rw [← compIso_gen f g k h X x]
  exact CategoryTheory.congr_fun (congrArg Strat.Hom.hom ((compIso f g k h).hom_inv_id_app X)) _

end Composition

section Iso

-- Use the identity extension on the full nerve, as in DescentLifting.
private theorem id_baseChange {R : Type} [CommRing R] (M : ModuleCat.{0} R) :
    IsIso (((extendRestrictScalarsAdj (RingHom.id R)).homEquiv M M).symm
      ((restrictScalarsId R).inv.app M)) := by
  erw [← homEquiv_extendScalarsId, Equiv.symm_apply_apply]
  infer_instance

private def idExtension (A : Δ ⥤ CommRingCat.{0}) :
    Extension (Functor.whiskerLeft (opOpEquivalence Δ).functor (𝟙 A)) where
  push := 𝟭 _
  unit M t := (restrictScalarsId _).inv.app (M.obj.obj t)
  baseChange M t := id_baseChange (M.obj.obj t)
  natural _ _ _ _ _ := rfl
  on_maps _ _ _ := rfl

/-- Extension along the identity acts as the identity on stratifications. -/
def idIso (A : Δ ⥤ CommRingCat.{0}) : bc (𝟙 A) ≅ 𝟭 _ :=
  Iso.isoCompInverse (H := nerveEquiv A)
    (nerve_bc (idExtension A) ≪≫ (nerveEquiv A).functor.rightUnitor) ≪≫
    (nerveEquiv A).unitIso.symm

/-- Changing the presentation of the same cosimplicial ring. -/
theorem bc_iso (e : A ≅ B) : (bc e.hom).IsEquivalence :=
  let E := CategoryTheory.Equivalence.mk (bc e.hom) (bc e.inv)
    (compIso e.hom e.inv _ e.hom_inv_id ≪≫ idIso A).symm
    (compIso e.inv e.hom _ e.inv_hom_id ≪≫ idIso B)
  (inferInstance : E.functor.IsEquivalence)

end Iso
end FrameChange
end Masullo.Complete.Crystals
