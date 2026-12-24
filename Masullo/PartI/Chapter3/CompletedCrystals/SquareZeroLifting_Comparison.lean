module

public import Masullo.PartI.Chapter3.CompletedCrystals.SquareZeroLifting_Obstruction

/-! Compatibility of the error calculation with an arbitrary square of coefficient maps. -/

public section
noncomputable section
namespace Masullo.ADII.Site.Lifting
open CategoryTheory ModuleCat Opposite Masullo.Complete.Crystals
open scoped Simplicial
local notation "Δ" => SimplexCategory

namespace Step

local notation:max "pos" i:max => SimplexCategory.const ⦋0⦌ ⦋_⦌ i
local notation:max "Nv" M:max => CategoryTheory.Functor.obj (Equivalence.functor (nerveEquiv _)) M
local notation:max "Fib" M:max n:max => fiber _ (Nv M) ⦋n⦌
variable {B D E F : Δ ⥤ CommRingCat.{0}} {m n : ℕ}
  {P Q L : ModuleCat.{0} (B.obj ⦋0⦌)}
  {M N H : Strat D} {i j l : Fin (m+1)}
  {u : B ⟶ D}

local notation:max "E₁" P:max Q:max => (pull B (1 : Fin 2) P ⟶ pull B (0 : Fin 2) Q)

variable {p : B ⟶ E} {r : E ⟶ F} {g : D ⟶ F}
local notation:max "ext₀" P:max =>
  CategoryTheory.Functor.obj (extendScalars (CommRingCat.Hom.hom (NatTrans.app p ⦋0⦌))) P
local notation:max "extM" P:max => CategoryTheory.Functor.obj (bc g) P
local notation:max "extMap" =>
  CategoryTheory.Functor.map (extendScalars (CommRingCat.Hom.hom (NatTrans.app p ⦋0⦌)))
local notation:max "push" i:max j:max => changeAt p (Iso.refl _) (Iso.refl _) i j

private theorem trans_gen' {R T U : CommRingCat.{0}} (a : R ⟶ T) (b : T ⟶ U)
    (k : R ⟶ U) (h : a ≫ b = k) {P : ModuleCat.{0} R} (x : P) :
    (pullComp a b k h P).inv (gen k.hom x) = gen b.hom (gen a.hom x) := by
  subst k
  exact extendScalarsComp_hom_app_one_tmul a.hom b.hom P x

namespace Model
variable (A : Model u M) (G : Model u N)

@[expose] def base (h : u ≫ g = p ≫ r) (A : Model u M) : Model r (extM M) where
  V := ext₀ A.V
  fp := FP.ext _ A.fp
  iso :=
    pullComp (p.app ⦋0⦌) (r.app ⦋0⦌) _ rfl A.V ≪≫
    (pullComp (u.app ⦋0⦌) (g.app ⦋0⦌) (p.app ⦋0⦌ ≫ r.app ⦋0⦌)
      (NatTrans.congr_app h _) A.V).symm ≪≫ (extendScalars (g.app ⦋0⦌).hom).mapIso A.iso

private theorem base_gen (h : u ≫ g = p ≫ r) (x : A.V) :
    send _ (base h A).iso (gen (p.app ⦋0⦌).hom x) = gen (g.app ⦋0⦌).hom (send _ A.iso x) := by
  let a := pullComp (p.app ⦋0⦌) (r.app ⦋0⦌) _ rfl A.V
  let b := pullComp (u.app ⦋0⦌) (g.app ⦋0⦌) (p.app ⦋0⦌ ≫ r.app ⦋0⦌)
    (NatTrans.congr_app h _) A.V
  let z := gen (p.app ⦋0⦌ ≫ r.app ⦋0⦌).hom x
  have ha : a.hom (gen (r.app ⦋0⦌).hom (gen (p.app ⦋0⦌).hom x)) = z :=
    (congrArg a.hom (trans_gen' _ _ _ rfl x).symm).trans (CategoryTheory.congr_fun a.inv_hom_id z)
  have hb : b.inv z = gen (g.app ⦋0⦌).hom (gen (u.app ⦋0⦌).hom x) :=
    trans_gen' _ _ _ (NatTrans.congr_app h _) x
  exact (congrArg ((extendScalars (g.app ⦋0⦌).hom).map A.iso.hom)
    ((congrArg b.inv ha).trans hb)).trans (map_gen _ _ _)

private theorem base_origin (h : u ≫ g = p ≫ r) (x : A.V) :
    send _ (base h A).origin (gen (p.app ⦋0⦌).hom x) =
      send _ (nerveChange g M ⦋0⦌) (send _ A.origin x) :=
  (congrArg (nerveVertex (extM M)).hom (base_gen A h x)).trans
    (nerve_origin g M (send _ A.iso x)).symm

private theorem base_coord (h : u ≫ g = p ≫ r) (i : Fin (m+1)) :
    ∀ x, send _ ((base h A).coord i) (send _ (atPos p (P := A.V) (Iso.refl _) i) x) =
      send _ (nerveChange g M ⦋m⦌) (send _ (A.coord i) x) := by
  refine square_gen (B.map (pos i)).hom _ _ _ _ ?_ ?_
  · exact congrArg CommRingCat.Hom.hom (NatTrans.congr_app h.symm _)
  · intro x
    let z : Fib M 0 := send _ A.origin x
    let W := (Nv (extM M)).obj.map (pos i).op.op
    have l := (congrArg (send _ ((base h A).coord i)) (atPos_gen p (P := A.V)
      (Iso.refl _) i x)).trans ((coord_gen (base h A) i _).trans (congrArg W (base_origin A h x)))
    exact l.trans (((congrArg (send _ (nerveChange g M ⦋m⦌)) (A.coord_gen i x)).trans
      (nerve_map g M (pos i) z)).symm)

theorem base_eval (h : u ≫ g = p ≫ r) (b : pull B i A.V ⟶ pull B j G.V) :
    (base h A).eval (base h G) i j (push i j b) =
      act _ (nerveChange g M ⦋m⦌) (nerveChange g N ⦋m⦌) (A.eval G i j b) :=
  square _ _ _ _ _ _ _ _ (base_coord A h i) (base_coord G h j) b

theorem base_eval₀ (h : u ≫ g = p ≫ r) (a : A.V ⟶ G.V) :
    (base h A).eval₀ (base h G) (extMap a) =
      act _ (nerveChange g M ⦋0⦌) (nerveChange g N ⦋0⦌) (A.eval₀ G a) := by
  have e : act (p.app ⦋0⦌).hom (Iso.refl _) (Iso.refl _) a = extMap a :=
    gen_ext _ fun x => (act_gen _ _ a x).trans (map_gen _ a x).symm
  rw [← e]
  exact square _ _ _ _ _ _ _ _ (base_origin A h) (base_origin G h) a

theorem base_residue (h : u ≫ g = p ≫ r) (e : E₁ A.V A.V) (he : A.eval A 1 0 e = 𝟙 _) :
    (base h A).eval (base h A) 1 0 (push 1 0 e) = 𝟙 _ := by
  rw [base_eval, he, act_id]

end Model

theorem push_curv (e : E₁ P P) :
    curv (B := E) (push 1 0 e) = push 2 0 (curv e) := by
  rw [curv, curv, map_sub, change_comp p _ (Iso.refl _) _, change_cut, change_cut, change_cut]

theorem refl_map (a : P ⟶ Q) :
    act (p.app ⦋0⦌).hom (Iso.refl _) (Iso.refl _) a = extMap a :=
  gen_ext _ fun x => (act_gen _ _ a x).trans (map_gen _ a x).symm

theorem push_diff (e : E₁ P P) (f : E₁ Q Q) (a : P ⟶ Q) :
    diff (B := E) (push 1 0 e) (push 1 0 f) (extMap a) = push 1 0 (diff e f a) := by
  rw [diff, diff, map_sub, change_comp p _ (Iso.refl _) _, change_comp p _ (Iso.refl _) _,
    change_pull, change_pull, refl_map]

namespace Model

@[expose] def ofIso (X : Strat B) (α : (bc u).obj X ≅ M) : Model u M where
  V := X.M
  fp := ⟨X.fin, X.proj⟩
  iso := (Strat.forget D).mapIso α

private theorem commute {C : Type*} [Category* C] {P Q X Y L R T : C}
    (k : P ⟶ Q) (s : Q ⟶ Y) (t : P ⟶ X) (l : X ⟶ L) (m : Y ⟶ R)
    (e : X ⟶ Y) (f : L ⟶ R) (a : L ⟶ T) (b : R ⟶ T)
    (h : k ≫ s = t ≫ e) (i : l ≫ f = e ≫ m) (j : f ≫ b = a) :
    k ≫ (s ≫ m) ≫ b = (t ≫ l) ≫ a := by
  simp only [Category.assoc]
  rw [← Category.assoc, h, Category.assoc, ← Category.assoc e, ← i, Category.assoc, j]

theorem ofIso_residue (X : Strat B) (α : (bc u).obj X ≅ M) :
    (ofIso X α).eval (ofIso X α) 1 0 X.σ.ε.hom = 𝟙 _ := by
  let a := (ofIso X α).coord (1 : Fin 2)
  let b := (ofIso X α).coord (0 : Fin 2)
  let k := (extendScalars (u.app ⦋1⦌).hom).map X.σ.ε.hom
  let t := pullSwap u (M' := X.M) (1 : Fin 2)
  let s := pullSwap u (M' := X.M) (0 : Fin 2)
  have he : k ≫ s.hom = t.hom ≫ ((bc u).obj X).σ.ε.hom :=
    (t.hom_inv_id_assoc _).symm
  have h : k ≫ b.hom = a.hom := by
    exact commute k s.hom t.hom _ _ _ _ _ _ he α.hom.comm (nerveAt_edge M)
  exact (congrArg (a.inv ≫ ·) h).trans a.inv_hom_id

theorem self_residue (X : Strat B) (u : B ⟶ D) :
    (ofIso X (Iso.refl ((bc u).obj X))).eval (ofIso X (Iso.refl ((bc u).obj X)))
      1 0 X.σ.ε.hom = 𝟙 _ := ofIso_residue X _

end Model
end Step
end Masullo.ADII.Site.Lifting
