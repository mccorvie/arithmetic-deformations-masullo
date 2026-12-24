module

public import Masullo.PartI.Chapter3.CompletedCrystals.CompletedStratificationNerve
import Masullo.PartI.Chapter3.CompletedCrystals.ReducedPDNerveComparison_Prism_Imports

/-! # The two-block prism with cartesian coefficients

Complete I.3.4.2.1, pp. 96–97. Put the two choices of lift on successive
blocks. The inclusions compare the two scalar extensions with one common
extension. In particular the first face acts by transport, even when it
changes the lift at the initial vertex.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals.PDPrism

open CategoryTheory ModuleCat Opposite AlgebraicTopology Masullo.ADII.Site Masullo.ADII.Site.Lifting
open scoped Simplicial
local notation "Δ" => SimplexCategory
local notation "Alt" => alternatingCofaceMapComplex AddCommGrpCat

@[expose] def twice {a b : ℕ} (θ : Fin a →o Fin b) : Fin (a+a) →o Fin (b+b) where
  toFun := Fin.append (Fin.castAdd b ∘ θ) (Fin.natAdd b ∘ θ)
  monotone' := by
    intro i j hij
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right, Function.comp_apply,
        Fin.le_def, Fin.val_castAdd, Fin.val_natAdd] at hij ⊢
    · exact θ.monotone hij
    · omega
    · omega
    · exact Nat.add_le_add_left (θ.monotone (Nat.le_of_add_le_add_left hij)) _

theorem twice_left {a b : ℕ} (θ : Fin a →o Fin b) (i : Fin a) :
    twice θ (Fin.castAdd a i) = Fin.castAdd b (θ i) := Fin.append_left _ _ _

theorem twice_right {a b : ℕ} (θ : Fin a →o Fin b) (i : Fin a) :
    twice θ (Fin.natAdd a i) = Fin.natAdd b (θ i) := Fin.append_right _ _ _

@[expose] def double : Δ ⥤ Δ where
  obj a := .mk (a.len+1+a.len)
  map φ := SimplexCategory.Hom.mk (twice φ.toOrderHom)
  map_id a := by
    ext i : 3
    change twice (OrderHom.id : Fin (a.len+1) →o _) i = i
    cases i using Fin.addCases (m := a.len+1) (n := a.len+1) <;>
      (simp only [twice_left, twice_right]; rfl)
  map_comp {a b c} φ ψ := by
    ext i : 3
    change twice (ψ.toOrderHom.comp φ.toOrderHom) i =
      twice ψ.toOrderHom (twice φ.toOrderHom i)
    cases i using Fin.addCases (m := a.len+1) (n := a.len+1) <;>
      (simp only [twice_left, twice_right]; rfl)

@[expose] def first : 𝟭 Δ ⟶ double where
  app a := SimplexCategory.Hom.mk
    ⟨Fin.castAdd (a.len+1), fun _ _ h => h⟩
  naturality {a b} φ := by
    ext i : 3
    exact (Fin.append_left _ _ i).symm

@[expose] def second : 𝟭 Δ ⟶ double where
  app a := SimplexCategory.Hom.mk
    ⟨Fin.natAdd (a.len+1), fun _ _ h => Nat.add_le_add_left h _⟩
  naturality {a b} φ := by
    ext i : 3
    exact (Fin.append_right _ _ i).symm

section

private def cutOrder {n : ℕ} (j : Fin (n+1)) : Fin (n+2) →o Fin (n+1+(n+1)) :=
    ⟨fun i => if i.val ≤ j.val then Fin.castAdd (n+1) (j.predAbove i)
      else Fin.natAdd (n+1) (j.predAbove i), by
      intro a b h
      have h' := (SimplexCategory.σ j).toOrderHom.monotone h
      change (j.predAbove a).val ≤ (j.predAbove b).val at h'
      dsimp only
      split <;> split <;> simp only [Fin.le_def, Fin.val_castAdd, Fin.val_natAdd] <;> omega⟩

private def cut {n : ℕ} (j : Fin (n+1)) : ⦋n+1⦌ ⟶ double.obj ⦋n⦌ :=
  SimplexCategory.Hom.mk (cutOrder j)

private theorem cut_val {n : ℕ} (j : Fin (n+1)) (i : Fin (n+2)) :
    ((cut j).toOrderHom i).val = if i.val ≤ j.val then i.val else n+1+(i.val-1) := by
  change (if _ then Fin.castAdd (n+1) (j.predAbove i) else Fin.natAdd (n+1) (j.predAbove i)).val = _
  simp only [apply_ite Fin.val, Fin.val_castAdd, Fin.val_natAdd, Fin.predAbove,
    Fin.lt_def, Fin.val_castSucc, apply_dite Fin.val, Fin.val_pred, Fin.coe_castPred]
  split_ifs <;> omega

private theorem after_cut {n m : ℕ} (j : Fin (n+1)) (θ : ⦋n⦌ ⟶ ⦋m⦌) (i : Fin (n+2)) :
    ((cut j ≫ double.map θ).toOrderHom i).val =
      if i.val ≤ j.val then (θ.toOrderHom (j.predAbove i)).val
      else m+1+(θ.toOrderHom (j.predAbove i)).val := by
  change (twice θ.toOrderHom (if i.val ≤ j.val then Fin.castAdd (n+1) (j.predAbove i)
    else Fin.natAdd (n+1) (j.predAbove i))).val = _
  split <;> simp only [twice_left, twice_right, Fin.val_castAdd, Fin.val_natAdd]


private theorem pred_val {n : ℕ} (j : Fin (n+1)) (i : Fin (n+2)) :
    (j.predAbove i).val = if j.val < i.val then i.val - 1 else i.val := by
  simp only [Fin.predAbove, Fin.lt_def, Fin.val_castSucc, apply_dite Fin.val, Fin.val_pred, Fin.coe_castPred]
  split_ifs <;> omega

private theorem succ_val {n : ℕ} (j : Fin (n+2)) (i : Fin (n+1)) :
    (j.succAbove i).val = if i.val < j.val then i.val else i.val + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, apply_ite Fin.val, Fin.val_succ]

private theorem delta_val {n : ℕ} (j : Fin (n+2)) (i : Fin (n+1)) :
    ((SimplexCategory.δ j).toOrderHom i).val = if i.val < j.val then i.val else i.val + 1 :=
  succ_val j i

private theorem sigma_val {n : ℕ} (j : Fin (n+1)) (i : Fin (n+2)) :
    ((SimplexCategory.σ j).toOrderHom i).val = if j.val < i.val then i.val - 1 else i.val :=
  pred_val j i

private def interpolate (X : Δ ⥤ AddCommGrpCat.{0}) :
    SimplicialObject.Homotopy (NatTrans.op (Functor.whiskerRight first X))
      (NatTrans.op (Functor.whiskerRight second X)) where
  h j := (X.map (cut j)).op
  h_zero_comp_δ_zero n := by
    change (X.map (SimplexCategory.δ 0) ≫ X.map (cut (0 : Fin (n+1)))).op =
      (X.map (second.app ⦋n⦌)).op
    apply congrArg Quiver.Hom.op
    rw [← X.map_comp]
    apply congrArg X.map
    ext x : 3
    apply Fin.ext
    change ((cut (0 : Fin (n+1))).toOrderHom ((SimplexCategory.δ 0).toOrderHom x)).val =
      n+1+x.val
    simp [cut_val, delta_val]
  h_last_comp_δ_last n := by
    change (X.map (SimplexCategory.δ (Fin.last (n+1))) ≫ X.map (cut (Fin.last n))).op =
      (X.map (first.app ⦋n⦌)).op
    apply congrArg Quiver.Hom.op
    rw [← X.map_comp]
    apply congrArg X.map
    ext x : 3
    apply Fin.ext
    change ((cut (Fin.last n)).toOrderHom ((SimplexCategory.δ (Fin.last (n+1))).toOrderHom x)).val =
      x.val
    simp only [cut_val, delta_val, Fin.val_last]
    split_ifs <;> omega
  h_succ_comp_δ_castSucc_of_lt i j hij := by
    change (X.map (SimplexCategory.δ i.castSucc) ≫ X.map (cut j.succ)).op =
      (X.map (cut j) ≫ X.map (double.map (SimplexCategory.δ i))).op
    apply congrArg Quiver.Hom.op
    rw [← X.map_comp, ← X.map_comp]
    apply congrArg X.map
    ext x : 3
    apply Fin.ext
    rw [after_cut]
    simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
    simp only [cut_val, delta_val, pred_val, Fin.val_succ,
      Fin.val_castSucc, Fin.le_def] at *
    split_ifs <;> omega
  h_succ_comp_δ_castSucc_succ j := by
    change (X.map (SimplexCategory.δ j.castSucc.succ) ≫ X.map (cut j.succ)).op =
      (X.map (SimplexCategory.δ j.castSucc.succ) ≫ X.map (cut j.castSucc)).op
    apply congrArg Quiver.Hom.op
    rw [← X.map_comp, ← X.map_comp]
    apply congrArg X.map
    ext x : 3
    apply Fin.ext
    simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
    simp only [cut_val, delta_val, Fin.val_succ,
      Fin.val_castSucc] at *
    split_ifs <;> omega
  h_castSucc_comp_δ_succ_of_lt i j hji := by
    change (X.map (SimplexCategory.δ i.succ) ≫ X.map (cut j.castSucc)).op =
      (X.map (cut j) ≫ X.map (double.map (SimplexCategory.δ i))).op
    apply congrArg Quiver.Hom.op
    rw [← X.map_comp, ← X.map_comp]
    apply congrArg X.map
    ext x : 3
    apply Fin.ext
    rw [after_cut]
    simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
    simp only [cut_val, delta_val, pred_val, Fin.val_succ,
      Fin.val_castSucc, Fin.lt_def] at *
    split_ifs <;> omega
  h_comp_σ_castSucc_of_le i j hij := by
    change (X.map (SimplexCategory.σ i.castSucc) ≫ X.map (cut j)).op =
      (X.map (cut j.succ) ≫ X.map (double.map (SimplexCategory.σ i))).op
    apply congrArg Quiver.Hom.op
    rw [← X.map_comp, ← X.map_comp]
    apply congrArg X.map
    ext x : 3
    apply Fin.ext
    rw [after_cut]
    simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
    simp only [cut_val, sigma_val, pred_val, Fin.val_succ,
      Fin.val_castSucc, Fin.le_def] at *
    split_ifs <;> omega
  h_comp_σ_succ_of_lt i j hji := by
    change (X.map (SimplexCategory.σ i.succ) ≫ X.map (cut j)).op =
      (X.map (cut j.castSucc) ≫ X.map (double.map (SimplexCategory.σ i))).op
    apply congrArg Quiver.Hom.op
    rw [← X.map_comp, ← X.map_comp]
    apply congrArg X.map
    ext x : 3
    apply Fin.ext
    rw [after_cut]
    simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply]
    simp only [cut_val, sigma_val, pred_val, Fin.val_succ,
      Fin.val_castSucc, Fin.le_def] at *
    split_ifs <;> omega

private def unopIso (X : CosimplicialObject AddCommGrpCat.{0}) :
    (alternatingCofaceMapComplex _).obj X ≅ ((alternatingFaceMapComplex _).obj X.op).unop :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j hij
    obtain rfl : i+1 = j := hij
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    change (((alternatingFaceMapComplex _).obj X.op).d (i+1) i).unop =
      (AlternatingCofaceMapComplex.obj X).d i (i+1)
    refine (congrArg Quiver.Hom.unop (AlternatingFaceMapComplex.obj_d_eq X.op i)).trans ?_
    exact (AlternatingCofaceMapComplex.d_eq_unop_d X i).symm.trans
      (CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD X) i).symm)


/-- The alternating prism sum, including the endpoint terms in degree zero. -/
def homotopy (X : Δ ⥤ AddCommGrpCat.{0}) :
    Homotopy ((Alt).map (Functor.whiskerRight first X))
      ((Alt).map (Functor.whiskerRight second X)) := by
  let H := (((interpolate X).toChainHomotopy.unop).compLeft
    (unopIso X).hom).compRight (unopIso (double ⋙ X)).inv
  refine (Homotopy.ofEq ?_).trans (H.trans (Homotopy.ofEq ?_))
  all_goals
    ext n : 1
    exact ConcreteCategory.hom_ext _ _ fun _ => rfl

end

local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian (onNerve B))
local notation "atΔ" t:arg => op (op t)
local notation:max "Extn" u:arg => Extension (Functor.whiskerLeft (CategoryTheory.Equivalence.functor (opOpEquivalence Δ)) u)

section
variable {S T U : Type} [CommRing S] [CommRing T] [CommRing U]
  {L : ModuleCat.{0} S} {M : ModuleCat.{0} T} {N : ModuleCat.{0} U}

private def Generates (p : S →+* T) (a : L → M) : Prop :=
  ∃ e : (extendScalars p).obj L ≅ M, ∀ x, e.hom (gen p x) = a x

private theorem Generates.comp {p : S →+* T} {q : T →+* U} {r : S →+* U}
    {a : L → M} {b : M → N} (ha : Generates p a) (hb : Generates q b)
    (h : q.comp p = r) : Generates r (fun x => b (a x)) := by
  subst r
  obtain ⟨e, he⟩ := ha
  obtain ⟨d, hd⟩ := hb
  refine ⟨(extendScalarsComp p q).app L ≪≫ (extendScalars q).mapIso e ≪≫ d, fun x => ?_⟩
  have w : (extendScalars q).map e.hom (gen q (gen p x)) = gen q (e.hom (gen p x)) :=
    congrArg (fun k => k (gen p x)) ((extendRestrictScalarsAdj q).unit.naturality e.hom).symm
  have w' : ((extendScalarsComp p q).app L).hom (gen (q.comp p) x) = gen q (gen p x) :=
    extendScalarsComp_hom_app_one_tmul p q L x
  simp only [Iso.trans_hom, Functor.mapIso_hom, ModuleCat.comp_apply, w', w, he, hd]

private theorem Generates.ext {p : S →+* T} {a : L → M} (ha : Generates p a)
    {Y : ModuleCat.{0} T} {f g : M ⟶ Y} (h : ∀ x, f (a x) = g (a x)) : f = g := by
  obtain ⟨e, he⟩ := ha
  apply (cancel_epi e.hom).mp
  apply ((extendRestrictScalarsAdj p).homEquiv _ _).injective
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  exact (congrArg f (he x)).trans ((h x).trans (congrArg g (he x)).symm)

private theorem Generates.compare {p : S →+* T} {a : L → M} {Y : ModuleCat.{0} T}
    {b : L → Y} (ha : Generates p a) (hb : Generates p b) :
    ∃ e : M ≅ Y, ∀ x, e.hom (a x) = b x := by
  obtain ⟨e, he⟩ := ha
  obtain ⟨d, hd⟩ := hb
  refine ⟨e.symm ≪≫ d, fun x => ?_⟩
  rw [← he]
  exact (congrArg (fun k => k (gen p x)) (e.hom_inv_id_assoc d.hom)).trans (hd x)
end

variable {A B C : Δ ⥤ CommRingCat.{0}}

private structure Step (u : A ⟶ B) (F : Cart A ⥤ Cart B) where
  send (X : Cart A) (t : Δ) : fiber A X t → fiber B (F.obj X) t
  base (X t) : Generates (u.app t).hom (send X t)
  natural (X) {t s : Δ} (f : t ⟶ s) (x : fiber A X t) :
    (F.obj X).obj.map f.op.op (send X t x) = send X s (X.obj.map f.op.op x)
  maps {X Y : Cart A} (g : X ⟶ Y) (t : Δ) (x : fiber A X t) :
    (F.map g).hom.app (atΔ t) (send X t x) = send Y t (g.hom.app (atΔ t) x)

namespace Step
variable {u : A ⟶ B} {F G : Cart A ⥤ Cart B}

private def ofExt (u : A ⟶ B) (P : Extn u) : Step u P.push where
  send X t x := P.unit X (atΔ t) x
  base X t := ⟨extensionIso u P X t, extensionIso_gen u P X t⟩
  natural X {_ _} f x := P.natural X f.op.op x
  maps g t x := P.on_maps g (atΔ t) x

private def comp {v : B ⟶ C} {H : Cart B ⥤ Cart C} (p : Step u F) (q : Step v H) :
    Step (u ≫ v) (F ⋙ H) where
  send X t x := q.send _ t (p.send X t x)
  base X t := (p.base X t).comp (q.base _ t) rfl
  natural X {_ s} f x := (q.natural _ f _).trans (congrArg (q.send _ s) (p.natural X f x))
  maps g t x := (q.maps (F.map g) t _).trans (congrArg (q.send _ t) (p.maps g t x))

private def ident (A : Δ ⥤ CommRingCat.{0}) : Step (𝟙 A) (𝟭 _) where
  send _ _ x := x
  base X t := ⟨(extendScalarsId _).app (fiber A X t), extendScalarsId_hom_app_one_tmul _⟩
  natural _ {_ _} _ _ := rfl
  maps _ _ _ := rfl


private def atIso (p : Step u F) (q : Step u G) (X : Cart A) (t : Δ) : fiber B (F.obj X) t ≅ fiber B (G.obj X) t :=
  ((p.base X t).compare (q.base X t)).choose

private theorem atIso_send (p : Step u F) (q : Step u G) (X : Cart A) (t : Δ) (x : fiber A X t) :
    (p.atIso q X t).hom (p.send X t x) = q.send X t x :=
  ((p.base X t).compare (q.base X t)).choose_spec x

private theorem atIso_natural (p : Step u F) (q : Step u G) (X : Cart A) {t s : Δ} (f : t ⟶ s) :
    (F.obj X).obj.map f.op.op ≫ (restrictScalars (B.map f).hom).map (p.atIso q X s).hom =
      (p.atIso q X t).hom ≫ (G.obj X).obj.map f.op.op := by
  refine (p.base X t).ext fun x => ?_
  exact (congrArg (p.atIso q X s).hom (p.natural X f x)).trans
    ((p.atIso_send q X s _).trans ((q.natural X f x).symm.trans
      (congrArg ((G.obj X).obj.map f.op.op) (p.atIso_send q X t x)).symm))

private def objIso (p : Step u F) (q : Step u G) (X : Cart A) : F.obj X ≅ G.obj X :=
  ObjectProperty.isoMk _ (PresheafOfModulesOfCommRing.isoMk
    (fun t => p.atIso q X t.unop.unop) (fun _ _ f => p.atIso_natural q X f.unop.unop))

private def compare (p : Step u F) (q : Step u G) : F ≅ G :=
  NatIso.ofComponents (p.objIso q) (by
    intro X Y f
    apply ObjectProperty.hom_ext
    apply PresheafOfModules.hom_ext
    intro t
    refine (p.base X t.unop.unop).ext fun x => ?_
    exact (congrArg (p.atIso q Y t.unop.unop).hom (p.maps f _ x)).trans
      ((p.atIso_send q Y _ _).trans ((q.maps f _ x).symm.trans
        (congrArg ((G.map f).hom.app t) (p.atIso_send q X _ x)).symm)))

variable {X Y : Cart A}

private def Covers (p : Step u F) (U : HomDiagram X Y) (V : HomDiagram (F.obj X) (F.obj Y))
    (φ : U.groups ⟶ V.groups) : Prop :=
  ∀ (t : Δ) (l : U.groups.obj t) (x : fiber A X t),
    V.value t (φ.app t l) (p.send X t x) = p.send Y t (U.value t l x)

private theorem square (p : Step u F) (q : Step u G) (U : HomDiagram X Y) (V : HomDiagram (F.obj X) (F.obj Y))
    (W : HomDiagram (G.obj X) (G.obj Y)) (φ : U.groups ⟶ V.groups) (ψ : U.groups ⟶ W.groups)
    (h : p.Covers U V φ) (k : q.Covers U W ψ) :
    φ ≫ (V.congr W (p.objIso q X) (p.objIso q Y)).hom = ψ := by
  apply NatTrans.ext
  funext t
  ext1
  refine AddMonoidHom.ext fun l => (W.value t).injective ?_
  apply (cancel_epi (p.atIso q X t).hom).mp
  refine (p.base X t).ext fun x => ?_
  exact (V.congr_apply W (p.objIso q X) (p.objIso q Y) t (φ.app t l) (p.send X t x)).trans
    ((congrArg (p.atIso q Y t).hom (h t l x)).trans
      ((p.atIso_send q Y t _).trans ((k t l x).symm.trans
        (congrArg (W.value t (ψ.app t l)) (p.atIso_send q X t x)).symm)))

end Step

private def reindex (A : Δ ⥤ CommRingCat.{0}) : Cart A ⥤ Cart (double ⋙ A) :=
  (finiteCartesian (onNerve (double ⋙ A))).lift ((finiteCartesian (onNerve A)).ι ⋙
    PresheafOfModules.pushforward₀OfCommRingCat double.op (onNerve A))
    (fun M => ⟨fun _ _ f => M.property.1 (double.op.op.map f),
      fun i => M.property.2 (double.op.op.obj i)⟩)

private def leg (A : Δ ⥤ CommRingCat.{0}) (α : 𝟭 Δ ⟶ double) : A ⟶ double ⋙ A :=
  Functor.whiskerRight α A

private def restriction (A : Δ ⥤ CommRingCat.{0}) (α : 𝟭 Δ ⟶ double) :
    Step (leg A α) (reindex A) where
  send X t x := X.obj.map (α.app t).op.op x
  base X t := by
    let m := X.obj.map (α.app t).op.op
    let e := (extendRestrictScalarsAdj (A.map (α.app t)).hom).homEquiv
      (fiber A X t) (fiber A X (double.obj t))
    refine ⟨@asIso _ _ _ _ _ (X.property.1 (α.app t).op.op), fun x => ?_⟩
    exact congrArg (fun k => k x) (e.apply_symm_apply m)
  natural X {t s} f x := by
    refine (X.obj.map_comp_apply (α.app t).op.op (double.map f).op.op x).symm.trans
      (Eq.trans ?_ (X.obj.map_comp_apply f.op.op (α.app s).op.op x))
    exact congrArg (fun k : t ⟶ double.obj s => X.obj.map k.op.op x) (α.naturality f).symm
  maps g t x := PresheafOfModules.naturality_apply g.hom (α.app t).op.op x

private def pulled {X Y : Cart A} (U : HomDiagram X Y) :
    HomDiagram ((reindex A).obj X) ((reindex A).obj Y) where
  groups := double ⋙ U.groups
  value t := U.value (double.obj t)
  transport f := U.transport (double.map f)

/-- A mixed map on the two consecutive blocks gives a prism between
a composite and the identity. -/
@[expose] def Contracts (u : A ⟶ A) : Prop :=
  ∃ m : double ⋙ A ⟶ A, Functor.whiskerRight first A ≫ m = u ∧
    Functor.whiskerRight second A ≫ m = 𝟙 A

private theorem endpoint {F G : Cart A ⥤ Cart B} {u v : A ⟶ B}
    (p : Step u F) (q : Step v G) (h : u = v) :
    Nonempty (F ≅ G) := by
  subst v
  exact ⟨p.compare q⟩

private theorem contractsIso {F : Cart A ⥤ Cart A} {u : A ⟶ A}
    (p : Step u F) (h : Contracts u) : Nonempty (F ≅ 𝟭 _) := by
  obtain ⟨m, l, r⟩ := h
  obtain ⟨P⟩ := exists_extension (Functor.whiskerLeft (opOpEquivalence Δ).functor m)
  let q := Step.ofExt m P
  obtain ⟨a⟩ := endpoint ((restriction A first).comp q) p l
  obtain ⟨b⟩ := endpoint ((restriction A second).comp q) (Step.ident A) r
  exact ⟨a.symm ≪≫ b⟩

private def cohom (i : ℕ) : (Δ ⥤ AddCommGrpCat.{0}) ⥤ AddCommGrpCat.{0} :=
  alternatingCofaceMapComplex _ ⋙ HomologicalComplex.homologyFunctor _ (.up ℕ) i

private theorem sameIso {F G : Cart A ⥤ Cart B} {u v : A ⟶ B}
    (p : Step u F) (q : Step v G) (h : u = v)
    {X Y : Cart A} (U : HomDiagram X Y) (V : HomDiagram (F.obj X) (F.obj Y))
    (W : HomDiagram (G.obj X) (G.obj Y)) (φ : U.groups ⟶ V.groups) (ψ : U.groups ⟶ W.groups)
    (a : p.Covers U V φ) (b : q.Covers U W ψ) :
    ∃ e : V.groups ≅ W.groups, φ ≫ e.hom = ψ := by
  subst v
  exact ⟨_, p.square q U V W φ ψ a b⟩

private theorem contractsHomotopy {F : Cart A ⥤ Cart A} {u : A ⟶ A}
    (p : Step u F) (h : Contracts u) {X Y : Cart A}
    (U : HomDiagram X Y) (V : HomDiagram (F.obj X) (F.obj Y))
    (φ : U.groups ⟶ V.groups) (a : p.Covers U V φ) :
    ∃ e : U.groups ≅ V.groups, Nonempty (Homotopy ((Alt).map φ) ((Alt).map e.hom)) := by
  obtain ⟨m, l, r⟩ := h
  obtain ⟨P⟩ := exists_extension (Functor.whiskerLeft (opOpEquivalence Δ).functor m)
  let q := Step.ofExt m P
  let W := cartHom (P.push.obj ((reindex A).obj X)) (P.push.obj ((reindex A).obj Y))
  let ψ := homDiagramMap m P (pulled U) W
  let k (α : 𝟭 Δ ⟶ double) : U.groups ⟶ W.groups := Functor.whiskerRight α U.groups ≫ ψ
  have hk (α : 𝟭 Δ ⟶ double) : ((restriction A α).comp q).Covers U W (k α) :=
    fun t z x => (homDiagramMap_spec m P (pulled U) W t _ (X.obj.map (α.app t).op.op x)).trans
      (congrArg (q.send _ t) (U.transport (α.app t) z x))
  obtain ⟨e, he⟩ := sameIso ((restriction A first).comp q) p l U W V
    (k first) φ (hk first) a
  obtain ⟨d, hd⟩ := sameIso ((restriction A second).comp q) (Step.ident A) r U W U
    (k second) (𝟙 _) (hk second) (fun _ _ _ => rfl)
  have h₂ : k second = d.inv := by
    rw [← Category.id_comp d.inv, ← hd, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have H : Homotopy ((Alt).map (k first)) ((Alt).map (k second)) := by
    unfold k
    erw [Functor.map_comp, Functor.map_comp]
    exact (homotopy U.groups).compRight ((Alt).map ψ)
  refine ⟨d.symm ≪≫ e, ⟨?_⟩⟩
  change Homotopy ((Alt).map φ) ((Alt).map (d.inv ≫ e.hom))
  erw [← he, ← h₂, Functor.map_comp, Functor.map_comp]
  exact H.compRight ((Alt).map e.hom)

/-- Paper: Complete Theorem I.3.4.2.1, pp. 96–97. For the actual Čech
comparison of a composite and the identity, the mixed edge identifies
the coefficients. The alternating prism gives a cochain homotopy in all
degrees. Transport includes the coface omitting the initial vertex. -/
theorem homCech_homotopy {u : A ⟶ A} (h : Contracts u) (M N : Strat A) :
    ∃ e : homCech M N ≅ homCech ((bc u).obj M) ((bc u).obj N),
      Nonempty (Homotopy ((Alt).map (homCechMap u M N)) ((Alt).map e.hom)) := by
  obtain ⟨P⟩ := exists_extension (Functor.whiskerLeft (opOpEquivalence Δ).functor u)
  let X := (nerveEquiv A).functor.obj M
  let Y := (nerveEquiv A).functor.obj N
  let U : HomDiagram X Y := {
    groups := homCech M N
    value := homCechValue M N
    transport := fun f => homCech_transport M N f }
  let V := cartHom (P.push.obj X) (P.push.obj Y)
  let φ := homDiagramMap u P U V
  obtain ⟨e, ⟨H⟩⟩ := contractsHomotopy (Step.ofExt u P) h U V φ (homDiagramMap_spec u P U V)
  obtain ⟨i, j, w⟩ := homCechMap_compare u M N P (Iso.refl _) (Iso.refl _) U V φ
    (homDiagramMap_spec u P U V)
  have he : homCechMap u M N = i.hom ≫ φ ≫ j.inv := by
    rw [← Category.assoc, ← w, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine ⟨i ≪≫ e ≪≫ j.symm, ⟨?_⟩⟩
  change Homotopy _ ((Alt).map (i.hom ≫ e.hom ≫ j.inv))
  erw [he, Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
  exact (H.compRight ((Alt).map j.inv)).compLeft ((Alt).map i.hom)

private theorem contractsTest {F : Cart A ⥤ Cart A} {u : A ⟶ A}
    (p : Step u F) (h : Contracts u) {X Y : Cart A}
    (U : HomDiagram X Y) (V : HomDiagram (F.obj X) (F.obj Y))
    (φ : U.groups ⟶ V.groups) (a : p.Covers U V φ) (i : ℕ) :
    IsIso ((cohom i).map φ) := by
  obtain ⟨e, ⟨H⟩⟩ := contractsHomotopy p h U V φ a
  have w : (cohom i).map φ = (cohom i).map e.hom := H.homologyMap_eq i
  rw [w]
  infer_instance

private theorem pairTest (u : A ⟶ B) (v : B ⟶ A) (h : Contracts (u ≫ v))
    (P : Extn u) (Q : Extn v) {X Y : Cart A} (U : HomDiagram X Y)
    (V : HomDiagram (P.push.obj X) (P.push.obj Y))
    (W : HomDiagram (Q.push.obj (P.push.obj X)) (Q.push.obj (P.push.obj Y))) (i : ℕ) :
    IsIso ((cohom i).map (homDiagramMap u P U V) ≫ (cohom i).map (homDiagramMap v Q V W)) := by
  rw [← Functor.map_comp]
  apply contractsTest ((Step.ofExt u P).comp (Step.ofExt v Q)) h U W _ _ i
  intro t l x
  exact (homDiagramMap_spec v Q V W t _ (P.unit X (atΔ t) x)).trans
    (congrArg (fun y => Q.unit (P.push.obj Y) (atΔ t) y) (homDiagramMap_spec u P U V t l x))

private theorem cancelTest {D : Type*} [Category* D] [Balanced D] {L M N O : D}
    (a : L ⟶ M) (b : M ⟶ N) (c : N ⟶ O) (h : IsIso (a ≫ b)) (k : IsIso (b ≫ c)) :
    IsIso a := by
  have := mono_of_mono b c
  have := epi_of_epi a b
  have := isIso_of_mono_of_epi b
  exact (isIso_comp_right_iff a b).mp h

/-- Paper: Complete Theorem I.3.4.2.1, pp. 96–97. A reverse map and mixed
lifts for the two composites suffice for descent and the actual Čech maps.
The generator equation uses the full transport of the Hom diagram. -/
theorem comparison (u : A ⟶ B) (v : B ⟶ A)
    (h : Contracts (u ≫ v)) (k : Contracts (v ≫ u)) :
    (bc u).IsEquivalence ∧ H012 u := by
  obtain ⟨P⟩ := exists_extension (Functor.whiskerLeft (opOpEquivalence Δ).functor u)
  obtain ⟨Q⟩ := exists_extension (Functor.whiskerLeft (opOpEquivalence Δ).functor v)
  constructor
  · apply (bc_isEquivalence_iff u P).mpr
    obtain ⟨e⟩ := contractsIso ((Step.ofExt u P).comp (Step.ofExt v Q)) h
    obtain ⟨d⟩ := contractsIso ((Step.ofExt v Q).comp (Step.ofExt u P)) k
    exact (CategoryTheory.Equivalence.mk P.push Q.push e.symm d).isEquivalence_functor
  · apply (lowDegrees_iff u P).mp
    intro X Y
    let U := cartHom X Y
    let V := cartHom (P.push.obj X) (P.push.obj Y)
    let W := cartHom (Q.push.obj (P.push.obj X)) (Q.push.obj (P.push.obj Y))
    let Z := cartHom (P.push.obj (Q.push.obj (P.push.obj X)))
      (P.push.obj (Q.push.obj (P.push.obj Y)))
    refine ⟨U, V, homDiagramMap u P U V, homDiagramMap_spec u P U V, fun j => ?_⟩
    exact cancelTest _ _ _ (pairTest u v h P Q U V W j.val) (pairTest v u k Q P V W Z j.val)

end Masullo.Complete.Crystals.PDPrism
