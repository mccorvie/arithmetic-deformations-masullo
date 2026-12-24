module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeNerveTotalLocalization_Descent

/-!
# Split operators and the relative nerve

A chain of split operators determines a compatible family by transporting
each subchain to its final arity. The resulting map is an isomorphism.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.TotalLoc.Split

open CategoryTheory SSet TauCeti Opposite RelativeNerve
open scoped Simplicial

variable (R : Type) [CommRing R]

local notation "P" => splitFibres R ⋙ MarkedSSet.forget

section Cone

variable {R} {k l : SimplexCategory} {m n : FinPointed.{1}}
  {X Y Z : (Grothendieck (splitCat R))}

private def raise (φ : X ⟶ Y) (u : X.base ⟶ m) (v : Y.base ⟶ m)
    (h : φ.base ≫ v = u) :
    (Packet.shift R u).obj X.fiber ⟶ (Packet.shift R v).obj Y.fiber := by
  subst u
  exact (Packet.shift R v).map φ.fiber

private theorem raise_comp (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (u : X.base ⟶ m) (v : Y.base ⟶ m) (w : Z.base ⟶ m)
    (h : φ.base ≫ v = u) (h' : ψ.base ≫ w = v) (h'' : (φ ≫ ψ).base ≫ w = u) :
    raise (φ ≫ ψ) u w h'' = raise φ u v h ≫ raise ψ v w h' := by
  subst u v
  rfl

private theorem raise_map (φ : X ⟶ Y) (u : X.base ⟶ m) (v : Y.base ⟶ m)
    (h : φ.base ≫ v = u) (w : m ⟶ n) (h' : φ.base ≫ v ≫ w = u ≫ w) :
    raise φ (u ≫ w) (v ≫ w) h' = (Packet.shift R w).map (raise φ u v h) := by
  subst u
  rfl

private def cone (x : (nerve ((Grothendieck (splitCat R)))).obj (op k))
    (u : ∀ i, (x.obj i).base ⟶ m)
    (h : ∀ {i j} (f : i ⟶ j), (x.map f).base ≫ u j = u i) :
    (nerve (Packet R m)).obj (op k) where
  obj i := (Packet.shift R (u i)).obj (x.obj i).fiber
  map f := raise (x.map f) _ _ (h f)
  map_id i := by
    have aux (φ : x.obj i ⟶ x.obj i) (e : φ = 𝟙 _) (he) :
        raise φ (u i) (u i) he = 𝟙 _ := by subst φ; rfl
    exact aux _ (x.map_id i) _
  map_comp {i j k} f g := by
    have aux (φ : x.obj i ⟶ x.obj k) (e : φ = x.map f ≫ x.map g) (he) :
        raise φ (u i) (u k) he = raise (x.map f) _ _ (h f) ≫ raise (x.map g) _ _ (h g) := by
      subst φ
      exact raise_comp _ _ _ _ _ _ _ _
    exact aux _ (x.map_comp f g) _

private theorem cone_map (x : (nerve ((Grothendieck (splitCat R)))).obj (op k))
    (u : ∀ i, (x.obj i).base ⟶ m) (v : ∀ i, (x.obj i).base ⟶ n)
    (hu hv) (w : n ⟶ m) (e : ∀ i, u i = v i ≫ w) :
    cone x u hu = (nerveMap (Packet.shift R w)).app _ (cone x v hv) := by
  have he : u = fun i ↦ v i ≫ w := funext e
  subst u
  change (cone x _ hu : Fin (k.len + 1) ⥤ Packet R m) = cone x v hv ⋙ Packet.shift R w
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro i j f
  exact raise_map _ _ _ (hv f) _ (hu f)

private def atLast (x : (nerve ((Grothendieck (splitCat R)))).obj (op k)) :
    (nerve (Packet R (x.obj (Fin.last k.len)).base)).obj (op k) :=
  cone x (fun i ↦ (x.map (homOfLE (Fin.le_last i))).base)
    fun {_i j} f ↦ congrArg Grothendieck.Hom.base (x.map_comp f (homOfLE (Fin.le_last j))).symm

private theorem atLast_map (x : (nerve ((Grothendieck (splitCat R)))).obj (op k)) (β : l ⟶ k) :
    (nerve (Packet R (x.obj (Fin.last k.len)).base)).map β.op (atLast x) =
      (nerveMap (Packet.shift R (x.map (homOfLE (Fin.le_last (tip β)))).base)).app _
        (atLast ((nerve ((Grothendieck (splitCat R)))).map β.op x)) := by
  let y := (nerve ((Grothendieck (splitCat R)))).map β.op x
  let w := (x.map (homOfLE (Fin.le_last (tip β)))).base
  let u := fun i ↦ (x.map (homOfLE (Fin.le_last (β.toOrderHom i)))).base
  let v := fun i ↦ (y.map (homOfLE (Fin.le_last i))).base
  have e (i) : u i = v i ≫ w :=
    congrArg Grothendieck.Hom.base
      (x.map_comp (homOfLE (β.toOrderHom.monotone (Fin.le_last i)))
        (homOfLE (Fin.le_last (tip β))))
  have hu {i j} (f : i ⟶ j) : (y.map f).base ≫ u j = u i :=
    congrArg Grothendieck.Hom.base (x.map_comp
      (homOfLE (β.toOrderHom.monotone (leOfHom f))) (homOfLE (Fin.le_last _))).symm
  have hv {i j} (f : i ⟶ j) : (y.map f).base ≫ v j = v i :=
    congrArg Grothendieck.Hom.base (y.map_comp f (homOfLE (Fin.le_last j))).symm
  exact cone_map y u v hu hv w e

end Cone

/-- The map from the ordinary Grothendieck construction of split operators. -/
def toRelative : nerve ((Grothendieck (splitCat R))) ⟶ relNerve (P) where
  app _ := ↾fun x ↦ ⟨(nerveMap (Grothendieck.forget (splitCat R))).app _ x, {
    val := fun α ↦ atLast ((nerve ((Grothendieck (splitCat R)))).map α.op x)
    compat := fun α β ↦ atLast_map ((nerve ((Grothendieck (splitCat R)))).map α.op x) β }⟩
  naturality _ _ _ := rfl


section Spines

open SimplexCategory

universe u
variable {B : Type u} [Category.{u} B] {F : B ⥤ SSet.{u}} {n : ℕ}
  {b : (nerve B) _⦋n⦌} {x y : Family F b}

private theorem agree {k l : SimplexCategory} (a : k ⟶ ⦋n⦌) (d : l ⟶ k)
    (h : x.val (d ≫ a) = y.val (d ≫ a)) :
    (F.obj (b.obj (tip a))).map d.op (x.val a) = (F.obj (b.obj (tip a))).map d.op (y.val a) := by
  rw [x.compat, y.compat, h]

private theorem agree_at {k l : SimplexCategory} (a : k ⟶ ⦋n⦌) (d : l ⟶ k)
    (e : tip (d ≫ a) = tip a) (h : x.val a = y.val a) :
    x.val (d ≫ a) = y.val (d ≫ a) := by
  have t (i j : Fin (n+1)) (h : i ≤ j) (e : i = j) :
      IsIso (push F b h) := by
    subst j
    rw [push_self]
    infer_instance
  have := t _ _ (tip_le a d) e
  exact (mono_iff_injective ((push F b (tip_le a d)).app (op l))).1 inferInstance
    ((x.compat a d).symm.trans ((congrArg _ h).trans (y.compat a d)))

private theorem triangles [∀ i, (F.obj i).IsStrictSegal]
    (i j k : Fin (n+1)) (h : i ≤ j) (h' : j ≤ k)
    (e : x.val (mkOfLe i j h) = y.val (mkOfLe i j h))
    (e' : x.val (mkOfLe j k h') = y.val (mkOfLe j k h')) :
    x.val (mkOfLe i k (h.trans h')) = y.val (mkOfLe i k (h.trans h')) := by
  let a := mkOfLeComp i j k h h'
  have ha : x.val a = y.val a := by
    apply (IsStrictSegal.segal (X := F.obj (b.obj (tip a))) 2).injective
    apply SSet.Path.ext'
    intro r
    rw [spine_arrow, spine_arrow]
    apply agree
    fin_cases r
    · erw [show mkOfSucc (0 : Fin 2) ≫ a = mkOfLe i j h from Hom.ext_one_left _ _]
      exact e
    · erw [show mkOfSucc (1 : Fin 2) ≫ a = mkOfLe j k h' from Hom.ext_one_left _ _]
      exact e'
  rw [show mkOfLe i k (h.trans h') = SimplexCategory.diag 2 ≫ a from Hom.ext_one_left _ _]
  exact agree_at _ _ rfl ha

private theorem all_edges [∀ i, (F.obj i).IsStrictSegal]
    (hv : ∀ i, x.val (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) =
      y.val (SimplexCategory.const ⦋0⦌ ⦋n⦌ i))
    (he : ∀ i, x.val (mkOfSucc i) = y.val (mkOfSucc i))
    (i j : Fin (n+1)) (h : i ≤ j) :
    x.val (mkOfLe i j h) = y.val (mkOfLe i j h) := by
  by_cases e : i = j
  · subst j
    rw [show mkOfLe i i h = SimplexCategory.σ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋n⦌ i
      from Hom.ext_one_left _ _]
    exact agree_at _ _ rfl (hv i)
  let t : Fin n := ⟨i.val, by omega⟩
  have h' : t.succ ≤ j := by change i.val + 1 ≤ j.val; omega
  exact triangles i t.succ j (Fin.castSucc_le_succ t) h' (he t) (all_edges hv he _ _ h')
termination_by j.val - i.val
decreasing_by change j.val - (i.val + 1) < _; omega

private theorem family_ext [∀ i, (F.obj i).IsStrictSegal]
    (hv : ∀ i, x.val (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) =
      y.val (SimplexCategory.const ⦋0⦌ ⦋n⦌ i))
    (he : ∀ i, x.val (mkOfSucc i) = y.val (mkOfSucc i)) : x = y := by
  apply Family.ext
  funext k a
  apply (IsStrictSegal.segal (X := F.obj (b.obj (tip a))) k.len).injective
  refine SSet.Path.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · rw [spine_vertex, spine_vertex]
    apply agree
    rw [show SimplexCategory.const ⦋0⦌ ⦋k.len⦌ i ≫ a =
      SimplexCategory.const ⦋0⦌ ⦋n⦌ (a.toOrderHom i) from Hom.ext_zero_left _ _]
    exact hv _
  · rw [spine_arrow, spine_arrow]
    apply agree
    rw [show mkOfSucc i ≫ a = mkOfLe _ _ (a.toOrderHom.monotone (Fin.castSucc_le_succ i))
      from Hom.ext_one_left _ _]
    exact all_edges hv he _ _ _

private theorem spine_inj [∀ i, (F.obj i).IsStrictSegal] :
    Function.Injective ((relNerve F).spine n) := by
  rintro ⟨b,x⟩ ⟨c,y⟩ h
  have e : b = c := by
    apply (IsStrictSegal.segal (X := nerve B) n).injective
    exact SSet.Path.ext (funext fun i ↦ congrArg Sigma.fst (congrArg (fun p ↦ p.vertex i) h))
      (funext fun i ↦ congrArg Sigma.fst (congrArg (fun p ↦ p.arrow i) h))
  subst c
  refine congrArg (Sigma.mk b) (family_ext (fun i ↦ ?_) (fun i ↦ ?_))
  · have hv := eq_of_heq (Sigma.mk.inj (congrArg (fun p ↦ p.vertex i) h)).2
    have ht := congrArg (fun z ↦ z.val (𝟙 ⦋0⦌)) hv
    change x.val (𝟙 _ ≫ _) = y.val (𝟙 _ ≫ _) at ht
    rwa [Category.id_comp] at ht
  · have he := eq_of_heq (Sigma.mk.inj (congrArg (fun p ↦ p.arrow i) h)).2
    have ht := congrArg (fun z ↦ z.val (𝟙 ⦋1⦌)) he
    change x.val (𝟙 _ ≫ _) = y.val (𝟙 _ ≫ _) at ht
    rwa [Category.id_comp] at ht

end Spines


section Lifting

universe v
variable {A C : SSet.{v}}

/-- The strict Segal source supplies higher simplices by lifting the spine. -/
private theorem iso_of_edges [A.IsStrictSegal] (p : A ⟶ C)
    (h : ∀ n, Function.Injective (C.spine n))
    (h₁ : Function.Bijective (p.app (op ⦋1⦌))) : IsIso p := by
  have h₀ : Function.Bijective (p.app (op ⦋0⦌)) := by
    constructor
    · intro x y e
      have he : A.σ 0 x = A.σ 0 y := h₁.1
        ((NatTrans.naturality_apply p _ x).trans
          ((congrArg _ e).trans (NatTrans.naturality_apply p _ y).symm))
      exact (A.δ_comp_σ_self_apply 0 x).symm.trans
        ((congrArg (A.δ 0) he).trans (A.δ_comp_σ_self_apply 0 y))
    · intro z
      obtain ⟨x,hx⟩ := h₁.2 (C.σ 0 z)
      refine ⟨A.δ 0 x, (NatTrans.naturality_apply p _ x).trans ?_⟩
      change C.δ 0 _ = z
      rw [hx]
      exact C.δ_comp_σ_self_apply 0 z
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨k⟩
  induction k using SimplexCategory.rec with | _ m
  rw [isIso_iff_bijective]
  refine ⟨fun x y e ↦ (IsStrictSegal.segal (X := A) m).injective ?_, fun w ↦ ?_⟩
  · refine SSet.Path.ext (funext fun i ↦ h₀.1 ?_) (funext fun i ↦ h₁.1 ?_)
    · rw [spine_vertex, spine_vertex, NatTrans.naturality_apply, NatTrans.naturality_apply, e]
    · rw [spine_arrow, spine_arrow, NatTrans.naturality_apply, NatTrans.naturality_apply, e]
  · obtain ⟨x,hx⟩ := (IsStrictSegal.segal (X := A) m).surjective
      { vertex i := Function.surjInv h₀.2 ((C.spine m w).vertex i)
        arrow i := Function.surjInv h₁.2 ((C.spine m w).arrow i)
        arrow_src i := h₀.1 <| (NatTrans.naturality_apply p _ _).trans <|
          (congrArg (C.map _) (Function.surjInv_eq h₁.2 _)).trans <|
            ((C.spine m w).arrow_src i).trans (Function.surjInv_eq h₀.2 _).symm
        arrow_tgt i := h₀.1 <| (NatTrans.naturality_apply p _ _).trans <|
          (congrArg (C.map _) (Function.surjInv_eq h₁.2 _)).trans <|
            ((C.spine m w).arrow_tgt i).trans (Function.surjInv_eq h₀.2 _).symm }
    refine ⟨x, h m (SSet.Path.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))⟩
    · rw [spine_vertex, ← NatTrans.naturality_apply, ← spine_vertex, hx]
      exact Function.surjInv_eq h₀.2 _
    · rw [spine_arrow, ← NatTrans.naturality_apply, ← spine_arrow, hx]
      exact Function.surjInv_eq h₁.2 _

end Lifting

section Edges

open SimplexCategory

private def start (x : (relNerve (P)) _⦋1⦌) : Σ n, Packet R n :=
  ⟨x.1.obj 0, (x.2.val (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).obj 0⟩

private def lastArrow (x : (relNerve (P)) _⦋1⦌) : Σ n, Arrow (Packet R n) :=
  ⟨x.1.obj 1, Arrow.mk (x.2.val (𝟙 ⦋1⦌)).hom⟩

private theorem edge_ext (x y : (relNerve (P)) _⦋1⦌)
    (h : x.1 = y.1) (h₀ : start R x = start R y)
    (h₁ : lastArrow R x = lastArrow R y) : x = y := by
  obtain ⟨b,x⟩ := x
  obtain ⟨c,y⟩ := y
  obtain rfl : b = c := h
  let : ∀ i, ((P).obj i).IsStrictSegal := fun i ↦
    inferInstanceAs (nerve (Packet R i)).IsStrictSegal
  have e : x.val (𝟙 ⦋1⦌) = y.val (𝟙 ⦋1⦌) :=
    ComposableArrows.arrowEquiv.injective (eq_of_heq (Sigma.mk.inj h₁).2)
  refine congrArg (Sigma.mk b) (family_ext (fun i ↦ ?_) (fun i ↦ ?_))
  · fin_cases i
    · exact (ComposableArrows.ext₀ (eq_of_heq (Sigma.mk.inj h₀).2))
    · have he := agree_at (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) rfl e
      rw [Category.comp_id] at he
      exact he
  · obtain rfl := Subsingleton.elim i 0
    rw [mkOfSucc_eq_id]
    exact e

private theorem onto_aux {n m : FinPointed.{1}} (u : n ⟶ m) (X : Packet R n)
    (f : Arrow (Packet R m)) (e : f.left = (Packet.shift R u).obj X) :
    ∃ z : (nerve (Grothendieck (splitCat R))) _⦋1⦌,
      ((toRelative R).app _ z).1 = ComposableArrows.mk₁ u ∧
      start R ((toRelative R).app _ z) = ⟨n,X⟩ ∧ lastArrow R ((toRelative R).app _ z) = ⟨m,f⟩ := by
  obtain ⟨Y,Z,g⟩ := f
  change Y = _ at e
  subst Y
  let φ : (⟨n,X⟩ : Grothendieck (splitCat R)) ⟶ ⟨m,Z⟩ := ⟨u,g⟩
  refine ⟨ComposableArrows.mk₁ φ, (nerveMap_app_mk₁ (Grothendieck.forget (splitCat R)) φ),
    rfl, rfl⟩

private theorem onto : Function.Surjective ((toRelative R).app (op ⦋1⦌)) := by
  rintro ⟨b,x⟩
  obtain ⟨n,m,u,rfl⟩ := ComposableArrows.mk₁_surjective b
  let d := SimplexCategory.const ⦋0⦌ ⦋1⦌ 0
  have h := x.compat (𝟙 ⦋1⦌) d
  have hh : x.val (d ≫ 𝟙 _) = x.val d := by
    have hh (a : ⦋0⦌ ⟶ ⦋1⦌) (e : a = d) : HEq (x.val a) (x.val d) := by subst a; rfl
    exact eq_of_heq (hh _ (Category.comp_id d))
  rw [hh] at h
  obtain ⟨z,hb,h₀,h₁⟩ := onto_aux R u ((x.val d).obj 0)
    (Arrow.mk (x.val (𝟙 ⦋1⦌)).hom) (congrArg (fun t ↦ t.obj 0) h)
  exact ⟨z,edge_ext R _ _ hb h₀ h₁⟩


private theorem inj_aux {n m n' m' : FinPointed.{1}} {X : Packet R n} {Y : Packet R m}
    {X' : Packet R n'} {Y' : Packet R m'} (u : n ⟶ m) (v : n' ⟶ m')
    (f : (Packet.shift R u).obj X ⟶ Y) (g : (Packet.shift R v).obj X' ⟶ Y')
    (h : Arrow.mk u = Arrow.mk v)
    (h₀ : (⟨n,X⟩ : Σ n, Packet R n) = ⟨n',X'⟩)
    (h₁ : (⟨m,Arrow.mk f⟩ : Σ m, Arrow (Packet R m)) = ⟨m',Arrow.mk g⟩) :
    ComposableArrows.mk₁ (show (⟨n,X⟩ : Grothendieck (splitCat R)) ⟶ ⟨m,Y⟩ from ⟨u,f⟩) =
      ComposableArrows.mk₁ (show (⟨n',X'⟩ : Grothendieck (splitCat R)) ⟶ ⟨m',Y'⟩ from ⟨v,g⟩) := by
  obtain rfl : n = n' := congrArg Arrow.left h
  obtain rfl : m = m' := congrArg Arrow.right h
  obtain rfl : u = v := eq_of_heq (congr_arg_heq Arrow.hom h)
  obtain rfl : X = X' := eq_of_heq (Sigma.mk.inj h₀).2
  have he : Arrow.mk f = Arrow.mk g := eq_of_heq (Sigma.mk.inj h₁).2
  obtain rfl : Y = Y' := congrArg Arrow.right he
  obtain rfl : f = g := eq_of_heq (congr_arg_heq Arrow.hom he)
  rfl

private theorem inj : Function.Injective ((toRelative R).app (op ⦋1⦌)) := by
  intro a b e
  obtain ⟨⟨n,X⟩,⟨m,Y⟩,⟨u,f⟩,rfl⟩ := ComposableArrows.mk₁_surjective a
  obtain ⟨⟨n',X'⟩,⟨m',Y'⟩,⟨v,g⟩,rfl⟩ := ComposableArrows.mk₁_surjective b
  exact inj_aux R (X := X) (Y := Y) (X' := X') (Y' := Y') u v f g
    (congrArg (fun z ↦ Arrow.mk z.1.hom) e)
    (congrArg (start R) e) (congrArg (lastArrow R) e)

instance toRelativeIso : IsIso (toRelative R) := by
  let : ∀ i, ((P).obj i).IsStrictSegal := fun i ↦
    inferInstanceAs (nerve (Packet R i)).IsStrictSegal
  exact iso_of_edges _ (fun _ ↦ spine_inj) ⟨inj R,onto R⟩

end Edges


/-- The split comparison takes a fibre arrow to the corresponding
constant-base edge of the first-vertex model. -/
theorem fibre_edge {n : FinPointed.{1}} {X Y : Packet R n} (f : X ⟶ Y) :
    (firstComparison (P)).app (op ⦋1⦌)
        ⟨ComposableArrows.mk₁ (𝟙 n),(nerve.edgeMk f).edge⟩ =
      (toRelative R).app (op ⦋1⦌) (nerve.edgeMk ((Grothendieck.ι (splitCat R) n).map f)).edge := by
  refine edge_ext R _ _ ?_ rfl rfl
  exact (nerveMap_app_mk₁ (Grothendieck.forget (splitCat R))
    ((Grothendieck.ι (splitCat R) n).map f)).symm

/-- The operator comparison defined using the split ordinary equivalence. -/
@[expose] def viaSplit : nerve (KFlatOp R) ⟶ relNerve (P) :=
  nerveMap (toSplit R) ≫ toRelative R

/-- The two components of the operator comparison on an ordinary
arrow. This is the defining calculation needed from the source module. -/
@[expose] def ArrowFormula : Prop :=
  ∀ {X Y : KFlatOp R} (φ : X ⟶ Y),
    let a := (operatorComparison R).app _ (nerve.edgeMk φ).edge
    ((⟨a.1.obj 0,(a.2.val (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).obj 0⟩ : Σ n, Packet R n),
      (⟨a.1.obj 1, Arrow.mk (a.2.val (𝟙 ⦋1⦌)).hom⟩ : Σ n, Arrow (Packet R n))) =
    (⟨X.base,Packet.pureObj X⟩,⟨Y.base,Arrow.mk (vertical R φ)⟩)

private theorem agree_edge (h : ArrowFormula R) (w : (nerve (KFlatOp R)) _⦋1⦌) :
    (operatorComparison R).app _ w = (viaSplit R).app _ w := by
  obtain ⟨X,Y,φ,rfl⟩ := ComposableArrows.mk₁_surjective w
  change _ = (toRelative R).app (op ⦋1⦌) ((nerveMap (toSplit R)).app (op ⦋1⦌) (ComposableArrows.mk₁ φ))
  rw [nerveMap_app_mk₁]
  refine edge_ext R _ _ ?_ (congrArg Prod.fst (h φ)) (congrArg Prod.snd (h φ))
  have he := ConcreteCategory.congr_hom (congr_app (operatorComparison_over R) (op ⦋1⦌))
    (ComposableArrows.mk₁ φ)
  exact he.trans ((nerveMap_app_mk₁ (arity R) φ).trans
    (nerveMap_app_mk₁ (Grothendieck.forget (splitCat R)) ((toSplit R).map φ)).symm)

/-- The calculation on arrows determines the entire comparison. -/
theorem viaSplit_eq (h : ArrowFormula R) : operatorComparison R = viaSplit R := by
  let : ∀ i, ((P).obj i).IsStrictSegal := fun i ↦
    inferInstanceAs (nerve (Packet R i)).IsStrictSegal
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro x
  apply spine_inj (n := k.unop.len)
  refine SSet.Path.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · rw [spine_vertex, spine_vertex, ← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    let y := (nerve (KFlatOp R)).map (SimplexCategory.const ⦋0⦌ ⦋k.unop.len⦌ i).op x
    have he := agree_edge R h ((nerve (KFlatOp R)).σ 0 y)
    have e : (relNerve (P)).σ 0 ((operatorComparison R).app _ y) =
        (relNerve (P)).σ 0 ((viaSplit R).app _ y) :=
      (NatTrans.naturality_apply (operatorComparison R) (SimplexCategory.σ 0).op y).symm.trans
        (he.trans (NatTrans.naturality_apply (viaSplit R) (SimplexCategory.σ 0).op y))
    exact ((relNerve (P)).δ_comp_σ_self_apply 0 _).symm.trans
      ((congrArg ((relNerve (P)).δ 0) e).trans ((relNerve (P)).δ_comp_σ_self_apply 0 _))
  · rw [spine_arrow, spine_arrow, ← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    exact agree_edge R h _

open CategoryOfOperators
local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)

/-- The comparison with localized fibres via the ordinary split category. -/
@[expose] def splitTotal : nerve (KFlatOp R) ⟶ relNerve (D R) :=
  viaSplit R ≫ relMap (localizeFibres R)

theorem splitTotal_over :
    splitTotal R ≫ relNerveProj (D R) = nerveMap.{1,1} (arity R) := by rfl

/-- Canonical pushforwards go to coCartesian edges. Their vertical part
is the evaluation isomorphism of the formally transported packet. -/
theorem splitTotal_tensor (X : KFlatOp R) (m : FinPointed.{1}) (u : X.base ⟶ m) :
    ((nerve.edgeMk (X.toPushforward u)).map (splitTotal R)).IsCoCartesian
      (relNerveProj (D R)) := by
  apply coCartesian_of_good
  let f := X.toPushforward u
  unfold Good
  refine (Edge.isEquivalence_iff_of_edge_eq (e' :=
    (nerve.edgeMk (vertical R f)).map ((localizeFibres R).app m)) ?_).mpr ?_
  · apply congrArg (((localizeFibres R).app m).app _)
    exact (ComposableArrows.mk₁_hom (atLast (R := R)
      ((nerveMap (toSplit R)).app _ (nerve.edgeMk f).edge))).symm
  · apply Edge.IsEquivalence.map
    exact (nerve.isEquivalence_edgeMk_iff _).mpr
      (inferInstanceAs (IsIso (Packet.evaluateIso ((Packet.shift R u).obj (Packet.pureObj X))).hom))

/-- The split model and the original comparison agree on every tuple fibre. -/
theorem splitTotal_onTuples (n : FinPointed.{1}) :
    (nerveFiberIso Flat n).hom ≫ fiber.map (splitTotal R) (splitTotal_over R) n.vertex =
      totalOnTuples R n := by
  rw [totalOnTuples_eq]
  apply (cancel_mono (fiber (relNerveProj (D R)) n.vertex).ι).mp
  erw [Category.assoc, fiber.map_ι, ← Category.assoc, Category.assoc (tuples R n ≫ _)]
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro x
  let y : (nerve (KFlatOp R)).obj k := x ⋙ ι Flat n
  have h : ((nerveFiberIso Flat n).hom ≫
      (fiber (nerveMap.{1,1} (arity R)) n.vertex).ι).app k x = y :=
    nerveFiberIso_hom_app_coe Flat n k x
  erw [NatTrans.comp_app_apply, h, NatTrans.comp_app_apply]
  symm
  refine fibre_inclusion_eq (D R) n _ (((splitTotal R).app k y).2) ?_
  intro l α
  exact (ConcreteCategory.congr_hom (((localizeFibres R).app n).naturality α.op)
    ((tuples R n).app k x)).symm

end Masullo.Complete.EInfinity.TotalLoc.Split
