module

public import Masullo.PartI.Chapter3.CompletedCrystals.SquareZeroLifting_Faces

/-! Scalar extension into the actual simplex modules of the reduced nerve. -/

public section
noncomputable section
namespace Masullo.ADII.Site.Lifting
open CategoryTheory ModuleCat Opposite Masullo.Complete.Crystals
open scoped Simplicial
local notation "Δ" => SimplexCategory

namespace Step

local notation "pos" i:max => SimplexCategory.const ⦋0⦌ ⦋_⦌ i
local notation "Nv" M:max => CategoryTheory.Functor.obj (Equivalence.functor (nerveEquiv _)) M
local notation "Fib" M:max n:max => fiber _ (Nv M) ⦋n⦌
variable {B D E F : Δ ⥤ CommRingCat.{0}} {m n : ℕ}
  {M N H : Strat D} {i j l : Fin (m+1)}
  {u : B ⟶ D}

/-- A lift of the degree-zero module with its specified identification on reduction. -/
structure Model (u : B ⟶ D) (M : Strat D) where
  V : ModuleCat.{0} (B.obj ⦋0⦌)
  fp : FP V
  iso : (extendScalars (u.app ⦋0⦌).hom).obj V ≅ M.M

namespace Model
variable (A : Model u M) (G : Model u N) (K : Model u H)

@[expose] def origin : (extendScalars (u.app ⦋0⦌).hom).obj A.V ≅ Fib M 0 :=
  A.iso ≪≫ nerveVertex M

@[expose] def coord (i : Fin (m+1)) : (extendScalars (u.app ⦋m⦌).hom).obj (pull B i A.V) ≅ Fib M m :=
  atPos u A.iso i ≪≫ nerveAt M i

@[expose] def eval (i j : Fin (m+1)) :
    (pull B i A.V ⟶ pull B j G.V) →+ (Fib M m ⟶ Fib N m) :=
  act _ (A.coord i) (G.coord j)

@[expose] def eval₀ : (A.V ⟶ G.V) →+ (Fib M 0 ⟶ Fib N 0) := act _ A.origin G.origin

theorem eval_comp (f : pull B i A.V ⟶ pull B j G.V) (g : pull B j G.V ⟶ pull B l K.V) :
    A.eval K i l (f ≫ g) = A.eval G i j f ≫ G.eval K j l g :=
  act_comp _ (G.coord j) _ f g

theorem coord_gen (i : Fin (m+1)) (x : A.V) :
    send _ (A.coord i) (gen (B.map (pos i)).hom x) =
      (Nv M).obj.map (pos i).op.op (send _ A.origin x) :=
  (congrArg (nerveAt M i).hom (atPos_gen u A.iso i x)).trans (nerveAt_gen M i _)

@[expose] def along (M : Strat D) (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    (extendScalars (D.map θ).hom).obj (Fib M m) ≅ Fib M n :=
  cartIso (Nv M).property.1 θ.op.op

private theorem along_gen (M : Strat D) (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : Fib M m) :
    send _ (along M θ) x = (Nv M).obj.map θ.op.op x := by
  let p := (D.map θ).hom
  let a : Fib M m ⟶ (restrictScalars p).obj (Fib M n) := (Nv M).obj.map θ.op.op
  exact congrArg (fun g => g x)
    (((extendRestrictScalarsAdj p).homEquiv (Fib M m) (Fib M n)).apply_symm_apply a)

private theorem coord_trans (θ : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m+1)) :
    ∀ x, send _ (A.coord (θ.toOrderHom i)) (send _ (pullTrans B θ i A.V) x) =
      send _ (along M θ) (send _ (A.coord i) x) := by
  refine square_gen (B.map (pos i)).hom _ _ _ _ ?_ ?_
  · rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp, u.naturality]
  · intro x
    let z : Fib M 0 := send _ A.origin x
    exact ((congrArg (send _ (A.coord (θ.toOrderHom i))) (trans_gen θ i x)).trans
      (A.coord_gen _ x)).trans (((Nv M).obj.map_comp_apply (pos i).op.op θ.op.op
        z).trans (((congrArg (send _ (along M θ)) (A.coord_gen i x)).trans
          (along_gen M θ _)).symm))

theorem eval_face (θ : ⦋m⦌ ⟶ ⦋n⦌) (f : pull B i A.V ⟶ pull B j G.V) :
    A.eval G _ _ (face θ i j f) = act _ (along M θ) (along N θ) (A.eval G i j f) :=
  square _ _ _ _ _ _ _ _ (A.coord_trans θ i) (G.coord_trans θ j) f

theorem eval_pull (i : Fin (m+1)) (f : A.V ⟶ G.V) :
    A.eval G i i (pullMap (B := B) i f) =
      act _ (along M (pos i)) (along N (pos i)) (A.eval₀ G f) := by
  have h := square (Iso.refl _) (Iso.refl _) (A.coord i) (G.coord i) A.origin G.origin
    (along M (pos i)) (along N (pos i))
    (fun x => (A.coord_gen i x).trans (along_gen M (pos i) (send _ A.origin x)).symm)
    (fun x => (G.coord_gen i x).trans (along_gen N (pos i) (send _ G.origin x)).symm) f
  have h' : act (B.map (pos i)).hom (Iso.refl _) (Iso.refl _) f = pullMap (B := B) i f :=
    gen_ext _ fun x => (act_gen _ _ f x).trans (map_gen _ f x).symm
  rw [h'] at h
  exact h

theorem transport (M N : Strat D) (θ : ⦋m⦌ ⟶ ⦋n⦌) (z : (homCech M N).obj ⦋m⦌) :
    act _ (along M θ) (along N θ) (homCechValue M N _ z) =
      homCechValue M N _ ((homCech M N).map θ z) := by
  apply ext_gen (along M θ)
  intro x
  exact (act_gen _ _ _ x).trans ((along_gen N θ _).trans
    ((homCech_transport M N θ z x).symm.trans
      (congrArg (homCechValue M N _ _) (along_gen M θ x).symm)))

private theorem reflexive (M : Strat D) (x : M.M) :
    (nerveAt M (0 : Fin 1)).hom (gen (D.map (pos (0 : Fin 1))).hom x) =
      (nerveVertex M).hom x := by
  rw [nerveAt_gen]
  change (Nv M).obj.map ((SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op.op) _ = _
  rw [SimplexCategory.const_eq_id]
  change (Nv M).obj.map (𝟙 _) _ = _
  simp only [PresheafOfModules.map_id]
  rfl

variable (g : D ⟶ F)
theorem nerve_origin (M : Strat D) (x : M.M) :
    send _ (nerveChange g M ⦋0⦌) ((nerveVertex M).hom x) =
      (nerveVertex ((bc g).obj M)).hom (gen (g.app ⦋0⦌).hom x) := by
  let i : Fin 1 := 0
  let y := gen (D.map (pos i)).hom x
  let a := (extendScalars (g.app ⦋0⦌).hom).mapIso (nerveAt M i)
  let b := pullSwap g (M' := M.M) i ≪≫ nerveAt ((bc g).obj M) i
  have h : a.hom (gen (g.app ⦋0⦌).hom y) = gen (g.app ⦋0⦌).hom ((nerveVertex M).hom x) :=
    (map_gen _ (nerveAt M i).hom y).trans (congrArg (gen _) (reflexive M x))
  exact (congrArg (nerveChange g M ⦋0⦌).hom h.symm).trans
    ((CategoryTheory.congr_fun (a.hom_inv_id_assoc b.hom) (gen (g.app ⦋0⦌).hom y)).trans
      ((congrArg (nerveAt ((bc g).obj M) i).hom (swap_gen g i x)).trans
        (reflexive ((bc g).obj M) _)))

theorem nerve_map (M : Strat D) (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : Fib M m) :
    send _ (nerveChange g M ⦋n⦌) ((Nv M).obj.map θ.op.op x) =
      (Nv ((bc g).obj M)).obj.map θ.op.op (send _ (nerveChange g M ⦋m⦌) x) := by
  let T := (exists_extension (CategoryTheory.Functor.whiskerLeft (opOpEquivalence Δ).functor g)).some
  let e := (nerve_bc T).app M
  let t := op (op ⦋n⦌)
  have hi : Function.Injective (e.hom.hom.app t) := by
    intro a b h
    have he := congrArg (fun z => z.hom.app t) e.hom_inv_id
    exact (CategoryTheory.congr_fun he a).symm.trans
      ((congrArg (e.inv.hom.app t) h).trans (CategoryTheory.congr_fun he b))
  apply hi
  exact (nerve_bc_gen g T M _ _).trans ((T.natural (Nv M) θ.op.op x).symm.trans
    ((congrArg ((T.push.obj (Nv M)).obj.map θ.op.op) (nerve_bc_gen g T M _ x).symm).trans
      (PresheafOfModules.naturality_apply e.hom.hom θ.op.op _).symm))

theorem comparison (M N : Strat D) (z : (homCech M N).obj ⦋n⦌) :
    act _ (nerveChange g M ⦋n⦌) (nerveChange g N ⦋n⦌) (homCechValue M N _ z) =
      homCechValue _ _ _ ((homCechMap g M N).app ⦋n⦌ z) := by
  apply ext_gen (nerveChange g M ⦋n⦌)
  exact fun x => (act_gen _ _ _ x).trans (homCechMap_gen g M N _ z x).symm

end Model

end Step
end Masullo.ADII.Site.Lifting
