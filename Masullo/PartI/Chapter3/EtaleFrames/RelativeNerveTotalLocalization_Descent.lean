module

public import Masullo.PartI.Chapter3.EtaleFrames.RelativeNerveTotalLocalization_Comparison

/-!
# Global descent for first-vertex models

Paper: HinichDK, §2.2.4, p. 20, (36)–(37).
Use strict extension over each simplex relative to its entire boundary.
The simplicial set of such extensions then has a section over the nerve.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.TotalLoc

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits
open Opposite SSet RelativeNerve TauCeti
open scoped Simplicial

universe u
variable {B : Type u} [Category.{u} B] {F G : B ⥤ SSet.{u}} {n : ℕ}

/-- Apply a natural transformation in the first fibre. -/
@[expose] def firstMap (q : F ⟶ G) : firstNerve F ⟶ firstNerve G where
  app _ := ↾fun x ↦ ⟨x.1,(q.app (x.1.obj 0)).app _ x.2⟩
  naturality k l f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨b,x⟩
    let h := Fin.zero_le (f.unop.toOrderHom 0)
    have e := ConcreteCategory.congr_hom (congr_app (q.naturality (b.map (homOfLE h))) l)
      ((F.obj (b.obj 0)).map f x)
    have e' := ConcreteCategory.congr_hom ((q.app (b.obj 0)).naturality f) x
    exact Sigma.ext rfl (heq_of_eq (e.trans (congrArg ((push G b h).app l) e')))

theorem firstMap_compare (q : F ⟶ G) :
    firstMap q ≫ firstComparison G = firstComparison F ≫ relMap q := by
  refine NatTrans.ext (funext fun i ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  let t : (mappingSimplex F x.1).obj i := ⟨stdSimplex.objEquiv.symm (𝟙 _),x.2⟩
  exact ConcreteCategory.congr_hom (congr_app (Mapping.map_comparison x.1 q) i) t

namespace Descent

variable (F) (b : (nerve B) _⦋n⦌)

private def rim := (boundary.{u} n).preimage (mappingProj F b)

private def prism : F.obj (b.obj 0) ⊗ Δ[n] ⟶ mappingSimplex F b where
  app _ := ↾fun z ↦ ⟨z.2,(push F b (Fin.zero_le (Mapping.first z.2))).app _ z.1⟩
  naturality k l f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨x,a⟩
    let h := Fin.zero_le (Mapping.first a)
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact (ConcreteCategory.congr_hom (congr_app (push_comp F b h
      (Mapping.first_le a f)).symm l) ((F.obj (b.obj 0)).map f x)).trans
        (congrArg ((push F b (Mapping.first_le a f)).app l)
          (ConcreteCategory.congr_hom ((push F b h).naturality f) x))

private def front : F.obj (b.obj 0) ⊗ (∂Δ[n] : SSet) ⟶ rim F b :=
  Subcomplex.lift (F.obj (b.obj 0) ◁ ∂Δ[n].ι ≫ prism F b) (by
    rintro _ _ ⟨x,rfl⟩
    exact x.2.property)

private theorem push_id {i : SimplexCategoryᵒᵖ} (j : Fin (n+1)) (hj : j = 0) :
    Function.Bijective ((push F b (Fin.zero_le j)).app i) := by
  subst j
  rw [push_self]
  exact Function.bijective_id

private theorem hits {i : SimplexCategoryᵒᵖ} (x : (Δ[n] : SSet.{u}).obj i)
    (hx : x ∉ (boundary n).obj _) : Mapping.first x = 0 := by
  obtain ⟨j,h⟩ := (not_not.mp (show ¬¬Function.Surjective (stdSimplex.asOrderHom x) from hx)) 0
  exact le_antisymm (((stdSimplex.asOrderHom x).monotone (Fin.zero_le j)).trans h.le)
    (Fin.zero_le _)

private theorem prism_pushout : IsPushout (front F b) (F.obj (b.obj 0) ◁ ∂Δ[n].ι)
    (rim F b).ι (prism F b) where
  w := Subcomplex.lift_ι _ _
  isColimit' := ⟨evaluationJointlyReflectsColimits _ (fun k ↦ by
    refine (isColimitMapCoconePushoutCoconeEquiv _ _).invFun (IsPushout.isColimit ?_)
    refine Types.isPushout_of_isPullback_of_mono' ?_ ?_ ?_
    · dsimp
      rw [Types.isPullback_iff]
      refine ⟨rfl, ?_, ?_⟩
      · rintro ⟨x,⟨a,ha⟩⟩ ⟨y,⟨c,hc⟩⟩ ⟨_,h⟩
        change (x,a) = (y,c) at h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj h; rfl
      · rintro ⟨z,hz⟩ ⟨x,a⟩ h
        change z = (prism F b).app _ (x,a) at h
        subst z
        exact ⟨(x,⟨a,hz⟩),rfl,rfl⟩
    · ext z
      refine iff_of_true ?_ (Set.mem_univ _)
      obtain ⟨a,x⟩ := z
      by_cases ha : a ∈ (boundary n).obj _
      · exact Or.inl ⟨⟨_,ha⟩,rfl⟩
      obtain ⟨y,hy⟩ := (push_id F b _ (hits a ha)).surjective x
      exact Or.inr ⟨(y,a),Sigma.ext rfl (heq_of_eq hy)⟩
    · dsimp
      rintro ⟨x,a⟩ ⟨y,c⟩ hx _ h
      obtain rfl : a = c := congrArg Sigma.fst h
      have ha : a ∉ (boundary n).obj _ := fun ha ↦ hx ⟨(x,⟨a,ha⟩),rfl⟩
      exact Prod.ext ((push_id F b _ (hits a ha)).injective
        (eq_of_heq (Sigma.mk.inj h).2)) rfl)⟩

variable {F b} {Z Y : SSet.{u}} (q : F ⟶ G) (p : Z ⟶ Y)
  (f : firstNerve F ⟶ Z) (g : firstNerve G ⟶ Y)

private def rimMap (b : (nerve B) _⦋n⦌) : (rim F b : SSet) ⟶ rim G b :=
  Subcomplex.lift ((rim F b).ι ≫ Mapping.map b q) (by
    rintro _ _ ⟨x,rfl⟩
    exact x.property)

private def Piece (b : (nerve B) _⦋n⦌) :=
  {l : mappingSimplex G b ⟶ Z //
    Mapping.map b q ≫ l = chainMap F b ≫ f ∧ l ≫ p = chainMap G b ≫ g}

private def restrict {m : ℕ} (b : (nerve B) _⦋n⦌) (t : Piece q p f g b)
    (α : ⦋m⦌ ⟶ ⦋n⦌) : Piece q p f g ((nerve B).map α.op b) :=
  ⟨Mapping.reindex G b α ≫ t.val, by
    rw [← Category.assoc, ← Mapping.reindex_map, Category.assoc, t.property.1]
    rfl, by rw [Category.assoc, t.property.2]; rfl⟩

private def pieces : SSet.{u} where
  obj k := Σ b : (nerve B).obj k, Piece q p f g b
  map α := ↾fun x ↦ ⟨(nerve B).map α x.1, restrict q p f g x.1 x.2 α.unop⟩
  map_id k := by
    apply ConcreteCategory.hom_ext
    rintro ⟨b,l⟩
    refine congrArg (Sigma.mk b) (Subtype.ext ?_)
    have he : Mapping.reindex G b (𝟙 _) = 𝟙 _ := by
      refine NatTrans.ext (funext fun i ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
      exact Sigma.ext (by apply stdSimplex.objEquiv.injective; ext; rfl) (heq_of_eq rfl)
    exact (congrArg (· ≫ l.val) he).trans (Category.id_comp _)
  map_comp _ _ := rfl

private def proj : pieces q p f g ⟶ nerve B where
  app _ := ↾fun x ↦ x.1
  naturality _ _ _ := rfl

section Read

variable {q p f g}

private def above {k : SimplexCategory} (x : (pieces q p f g).obj (op k))
    {c : (nerve B).obj (op k)} (e : (proj q p f g).app _ x = c) :
    Piece q p f g c := e ▸ x.2

private theorem above_restrict {k m : SimplexCategory} (x : (pieces q p f g).obj (op k))
    {c : (nerve B).obj (op k)} (e : (proj q p f g).app _ x = c) (α : m ⟶ k)
    (y : (pieces q p f g).obj (op m)) (h : (proj q p f g).app _ y = (nerve B).map α.op c)
    (eq : (pieces q p f g).map α.op x = y) :
    restrict q p f g c (above x e) α = above y h := by
  subst c y
  rfl

private theorem above_mk {k : SimplexCategory} (x : (pieces q p f g).obj (op k))
    {c : (nerve B).obj (op k)} (e : (proj q p f g).app _ x = c) :
    (⟨c, above x e⟩ : (pieces q p f g).obj (op k)) = x := by
  subst c
  rfl

private def value {k : SimplexCategory} {c : (nerve B).obj (op k)}
    (t : Piece q p f g c) (x : (G.obj (c.obj 0)).obj (op k)) : Z.obj (op k) :=
  t.val.app _ ⟨stdSimplex.objEquiv.symm (𝟙 k), x⟩

private theorem value_restrict {k m : SimplexCategory} {c : (nerve B).obj (op k)}
    (t : Piece q p f g c) (α : m ⟶ k) (x : (G.obj (c.obj (α.toOrderHom 0))).obj (op m)) :
    value (restrict q p f g c t α) x = t.val.app _ ⟨stdSimplex.objEquiv.symm α, x⟩ := by
  apply congrArg (t.val.app _)
  exact Sigma.ext (by apply stdSimplex.objEquiv.injective; ext; rfl) (heq_of_eq rfl)

private theorem value_comp {k m : SimplexCategory} {c : (nerve B).obj (op k)}
    (t : Piece q p f g c) (α : m ⟶ k) (x : (G.obj (c.obj 0)).obj (op k)) :
    value (restrict q p f g c t α) (firstAction G c x α α) = Z.map α.op (value t x) := by
  rw [value_restrict]
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (t.val.naturality α.op)
    ⟨stdSimplex.objEquiv.symm (𝟙 k),x⟩)
  apply congrArg (t.val.app _)
  exact Sigma.ext (by apply stdSimplex.objEquiv.injective; ext; rfl) (heq_of_eq rfl)

variable {A : (Δ[n] : SSet.{u}).Subcomplex}

private def onFace {k : SimplexCategory}
    (s : (A : SSet) ⟶ pieces q p f g)
    (e : s ≫ proj q p f g = A.ι ≫ SSet.yonedaEquiv.symm b)
    (α : k ⟶ ⦋n⦌) (h : stdSimplex.objEquiv.symm α ∈ A.obj (op k)) :
    Piece q p f g ((nerve B).map α.op b) :=
  above (s.app _ ⟨_,h⟩) (ConcreteCategory.congr_hom (congr_app e _) ⟨_,h⟩)

private theorem onFace_pre {k m : SimplexCategory}
    (s : (A : SSet) ⟶ pieces q p f g)
    (e : s ≫ proj q p f g = A.ι ≫ SSet.yonedaEquiv.symm b)
    (α : k ⟶ ⦋n⦌)
    (h : stdSimplex.objEquiv.symm α ∈ A.obj (op k)) (β : m ⟶ k) :
    restrict q p f g _ (onFace s e α h) β = onFace s e (β ≫ α) (A.map β.op h) :=
  above_restrict _ _ _ _ _ (ConcreteCategory.congr_hom (s.naturality β.op) ⟨_,h⟩).symm


private def rimLift (s : (∂Δ[n] : SSet) ⟶ pieces q p f g)
    (e : s ≫ proj q p f g = ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm b) :
    (rim G b : SSet) ⟶ Z where
  app _ := ↾fun x ↦ value (onFace s e (stdSimplex.objEquiv x.val.1) x.property) x.val.2
  naturality k m α := by
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨a,x⟩,ha⟩
    have h := value_comp (onFace s e (stdSimplex.objEquiv a) ha) α.unop x
    rw [onFace_pre s e (stdSimplex.objEquiv a) ha α.unop] at h
    exact h

private theorem rimLift_left (s : (∂Δ[n] : SSet) ⟶ pieces q p f g)
    (e : s ≫ proj q p f g = ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm b) :
    rimMap q b ≫ rimLift s e = (rim F b).ι ≫ chainMap F b ≫ f := by
  refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  let t := onFace s e (stdSimplex.objEquiv x.val.1) x.property
  exact ConcreteCategory.congr_hom (congr_app t.property.1 k)
    ⟨stdSimplex.objEquiv.symm (𝟙 k.unop), x.val.2⟩

private theorem rimLift_right (s : (∂Δ[n] : SSet) ⟶ pieces q p f g)
    (e : s ≫ proj q p f g = ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm b) :
    rimLift s e ≫ p = (rim G b).ι ≫ chainMap G b ≫ g := by
  refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  let t := onFace s e (stdSimplex.objEquiv x.val.1) x.property
  exact ConcreteCategory.congr_hom (congr_app t.property.2 k)
    ⟨stdSimplex.objEquiv.symm (𝟙 k.unop), x.val.2⟩

private theorem recover (s : (∂Δ[n] : SSet) ⟶ pieces q p f g)
    (e : s ≫ proj q p f g = ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm b)
    (l : Piece q p f g b) (h : (rim G b).ι ≫ l.val = rimLift s e) :
    ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm (⟨b,l⟩ : (pieces q p f g) _⦋n⦌) = s := by
  refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun a ↦ ?_)
  let α := stdSimplex.objEquiv a.val
  have he := ConcreteCategory.congr_hom (congr_app e k) a
  refine Eq.trans ?_ (above_mk (s.app _ a) he)
  change Sigma.mk _ (restrict q p f g b l α) = Sigma.mk _ (onFace s e α a.property)
  refine congrArg (Sigma.mk _) (Subtype.ext (NatTrans.ext (funext fun i ↦
    ConcreteCategory.hom_ext _ _ fun z ↦ ?_)))
  let β := stdSimplex.objEquiv z.1
  refine Eq.trans ?_ (value_restrict (onFace s e α a.property) β z.2)
  rw [onFace_pre s e α a.property β]
  exact ConcreteCategory.congr_hom (congr_app h i)
    ⟨⟨stdSimplex.objEquiv.symm (β ≫ α),z.2⟩, (boundary n).map β.op a.property⟩

end Read

private theorem prism_map (b : (nerve B) _⦋n⦌) :
    prism F b ≫ Mapping.map b q = q.app (b.obj 0) ▷ Δ[n] ≫ prism G b := by
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  rintro ⟨x,a⟩
  have h := ConcreteCategory.congr_hom (congr_app
    (q.naturality (b.map (homOfLE (Fin.zero_le (Mapping.first a))))) k) x
  exact Sigma.ext rfl (heq_of_eq h)

private theorem front_map (b : (nerve B) _⦋n⦌) :
    front F b ≫ rimMap q b = q.app (b.obj 0) ▷ (∂Δ[n] : SSet) ≫ front G b := by
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  rintro ⟨x,a,ha⟩
  have h := ConcreteCategory.congr_hom (congr_app
    (q.naturality (b.map (homOfLE (Fin.zero_le (Mapping.first a))))) k) x
  exact Subtype.ext (Sigma.ext rfl (heq_of_eq h))

private theorem chain_map (b : (nerve B) _⦋n⦌) :
    Mapping.map b q ≫ chainMap G b = chainMap F b ≫ firstMap q := rfl


section Glue

variable {q p f g}

private theorem prism_square (b : (nerve B) _⦋n⦌) (e : firstMap q ≫ g = f ≫ p) :
    q.app (b.obj 0) ▷ Δ[n] ≫ prism G b ≫ chainMap G b ≫ g =
      (prism F b ≫ chainMap F b ≫ f) ≫ p := by
  rw [← Category.assoc, ← prism_map, Category.assoc, ← Category.assoc (Mapping.map _ _),
    chain_map, Category.assoc, e, Category.assoc, Category.assoc]

private theorem face_square (s : (∂Δ[n] : SSet) ⟶ pieces q p f g)
    (e : s ≫ proj q p f g = ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm b) :
    q.app (b.obj 0) ▷ (∂Δ[n] : SSet) ≫ front G b ≫ rimLift s e =
      F.obj (b.obj 0) ◁ ∂Δ[n].ι ≫ prism F b ≫ chainMap F b ≫ f := by
  rw [← Category.assoc, ← front_map, Category.assoc, rimLift_left,
    ← Category.assoc, (prism_pushout F b).w, Category.assoc]

private theorem face_square_right (s : (∂Δ[n] : SSet) ⟶ pieces q p f g)
    (e : s ≫ proj q p f g = ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm b) :
    G.obj (b.obj 0) ◁ ∂Δ[n].ι ≫ prism G b ≫ chainMap G b ≫ g =
      (front G b ≫ rimLift s e) ≫ p := by
  rw [Category.assoc (front _ _), rimLift_right, ← Category.assoc (front _ _),
    (prism_pushout G b).w, Category.assoc]

private theorem glue (s : (∂Δ[n] : SSet) ⟶ pieces q p f g)
    (e : s ≫ proj q p f g = ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm b)
    (l : G.obj (b.obj 0) ⊗ Δ[n] ⟶ Z)
    (hl : q.app (b.obj 0) ▷ Δ[n] ≫ l = prism F b ≫ chainMap F b ≫ f)
    (hr : l ≫ p = prism G b ≫ chainMap G b ≫ g)
    (h : G.obj (b.obj 0) ◁ ∂Δ[n].ι ≫ l = front G b ≫ rimLift s e) :
    ∃ t : Piece q p f g b, (rim G b).ι ≫ t.val = rimLift s e := by
  let r := (prism_pushout G b).desc _ _ h.symm
  have h₁ : (rim G b).ι ≫ r = rimLift s e := (prism_pushout G b).inl_desc _ _ _
  have h₂ : prism G b ≫ r = l := (prism_pushout G b).inr_desc _ _ _
  refine ⟨⟨r, (prism_pushout F b).hom_ext ?_ ?_, (prism_pushout G b).hom_ext ?_ ?_⟩, h₁⟩
  · have hm : rimMap q b ≫ (rim G b).ι = (rim F b).ι ≫ Mapping.map b q :=
      Subcomplex.lift_ι _ _
    rw [← Category.assoc, ← hm, Category.assoc, h₁, rimLift_left]
  · rw [← Category.assoc, prism_map, Category.assoc, h₂, hl]
  · rw [← Category.assoc, h₁, rimLift_right]
  · rw [← Category.assoc, h₂, hr]

private theorem globalize (s : nerve B ⟶ pieces q p f g)
    (e : s ≫ proj q p f g = 𝟙 _) :
    ∃ l : firstNerve G ⟶ Z, firstMap q ≫ l = f ∧ l ≫ p = g := by
  let t (k : SimplexCategoryᵒᵖ) (c : (nerve B).obj k) :=
    above (s.app _ c) (ConcreteCategory.congr_hom (congr_app e k) c)
  let l : firstNerve G ⟶ Z :=
    { app k := ↾fun x ↦ value (t k x.1) x.2
      naturality k m α := by
        apply ConcreteCategory.hom_ext
        rintro ⟨c,x⟩
        have h : restrict q p f g c (t k c) α.unop = t m ((nerve B).map α c) :=
          above_restrict _ _ _ _ _ (ConcreteCategory.congr_hom (s.naturality α) c).symm
        have hv := value_comp (t k c) α.unop x
        erw [h] at hv
        exact hv }
  refine ⟨l, ?_, ?_⟩
  · refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    exact ConcreteCategory.congr_hom (congr_app (t k x.1).property.1 k)
      ⟨stdSimplex.objEquiv.symm (𝟙 k.unop),x.2⟩
  · refine NatTrans.ext (funext fun k ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    exact ConcreteCategory.congr_hom (congr_app (t k x.1).property.2 k)
      ⟨stdSimplex.objEquiv.symm (𝟙 k.unop),x.2⟩

end Glue


section Localize

open MorphismProperty

variable (M : B ⥤ MarkedSSet.{u})
local notation "S" => M ⋙ MarkedSSet.forget
local notation "T" => M ⋙ functorialLoc

/-- The vertical markings coming from all the first-vertex prisms. -/
def markings : Set ((firstNerve (S)) _⦋1⦌) :=
  {w | ∃ (n : ℕ) (b : (nerve B) _⦋n⦌) (t : (Δ[n] : SSet.{u}) _⦋0⦌),
    ∃ v ∈ (M.obj (b.obj 0)).marked,
      (lift (𝟙 _) (SSet.const t) ≫ prism (S) b ≫ chainMap (S) b).app _ v = w}

private theorem map_inverts (w : (firstNerve (S)) _⦋1⦌) (hw : w ∈ markings M) :
    ((Edge.mk' w).map (firstMap (Mapping.units M))).IsEquivalence := by
  obtain ⟨d,c,t,v,hv,rfl⟩ := hw
  have h : (lift (𝟙 _) (SSet.const t) ≫ prism (S) c ≫ chainMap (S) c) ≫
      firstMap (Mapping.units M) = unitMap (M.obj (c.obj 0)) ≫
        lift (𝟙 _) (SSet.const t) ≫ prism (T) c ≫ chainMap (T) c := by
    rw [Category.assoc, Category.assoc, ← chain_map, ← Category.assoc (prism _ _),
      prism_map]
    rfl
  have he := ((unitMap_loc (M.obj (c.obj 0))).isEquivalence_map v hv).map
    (lift (𝟙 _) (SSet.const t) ≫ prism (T) c ≫ chainMap (T) c)
  exact (Edge.isEquivalence_iff_of_edge_eq (e' := _) (ConcreteCategory.congr_hom
    (congr_app h _) v)).mpr he

section Families

variable {K L W : SSet.{u}} [Quasicategory W] (j : K ⟶ L) [Mono j]
  (a : firstNerve (M ⋙ MarkedSSet.forget) ⟶ (ihom L).obj W) (c : firstNerve (M ⋙ functorialLoc) ⟶ (ihom K).obj W)


private theorem extend (e : firstMap (Mapping.units M) ≫ c = a ≫ ((pre j).app W))
    (hf : ∀ w ∈ markings M, ((Edge.mk' w).map a).IsEquivalence)
    (s : (∂Δ[n] : SSet) ⟶ pieces (Mapping.units M) ((pre j).app W) a c)
    (hs : s ≫ proj (Mapping.units M) ((pre j).app W) a c = ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm b) :
    ∃ t : Piece (Mapping.units M) ((pre j).app W) a c b, (rim (M ⋙ functorialLoc) b).ι ≫ t.val = rimLift s hs := by
  obtain ⟨l,hl,hr,h⟩ := prism_lift (M.obj (b.obj 0)) ∂Δ[n].ι j
    (prism (M ⋙ MarkedSSet.forget) b ≫ chainMap (M ⋙ MarkedSSet.forget) b ≫ a)
    (prism (M ⋙ functorialLoc) b ≫ chainMap (M ⋙ functorialLoc) b ≫ c)
    (front (M ⋙ functorialLoc) b ≫ rimLift s hs)
    (fun t w hw ↦ (Edge.isEquivalence_iff_of_edge_eq
      (e := (Edge.mk' w).map (lift (𝟙 _) (SSet.const t) ≫ prism (S) b ≫ chainMap (S) b ≫ a))
      (e' := (Edge.mk' ((lift (𝟙 _) (SSet.const t) ≫ prism (S) b ≫
        chainMap (S) b).app _ w)).map a) rfl).mpr
      (hf _ ⟨n,b,t,w,hw,rfl⟩))
    (prism_square b e) (face_square s hs) (face_square_right s hs)
  exact glue s hs l hl hr h

private theorem lift_family (e : firstMap (Mapping.units M) ≫ c = a ≫ ((pre j).app W))
    (hf : ∀ w ∈ markings M, ((Edge.mk' w).map a).IsEquivalence) :
    ∃ l : firstNerve (M ⋙ functorialLoc) ⟶ (ihom L).obj W,
      firstMap (Mapping.units M) ≫ l = a ∧ l ≫ (pre j).app W = c := by
  have hp : (monomorphisms SSet.{u}).rlp (proj (Mapping.units M) ((pre j).app W) a c) := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨d⟩
    refine ⟨fun {s t} sq ↦ ?_⟩
    obtain ⟨b,rfl⟩ := SSet.yonedaEquiv.symm.surjective t
    obtain ⟨l,h⟩ := extend M j a c e hf s sq.w
    refine ⟨⟨{ l := SSet.yonedaEquiv.symm (⟨b,l⟩ : (pieces (Mapping.units M) ((pre j).app W) a c) _⦋d⦌),
                fac_left := recover s sq.w l h,
                fac_right := ?_ }⟩⟩
    erw [SSet.yonedaEquiv_symm_comp]
    rfl
  have := isSplitEpi_of_rlp_monomorphisms hp
  exact globalize (section_ _) (IsSplitEpi.id _)

end Families

/-- Paper: HinichDK, (36)–(37), p. 20. The first-vertex model localizes
globally at the vertical markings, by extension over simplex boundaries. -/
theorem firstMap_isLocalization :
    IsLocalization (firstMap (Mapping.units M)) (markings M) where
  isIso_homotopyCategoryHomMk_map w hw := (map_inverts M w hw).isIso_homotopyCategoryHomMk
  isCategoricalEquivalence Y _ := by
    apply QCat.IsCategoricalEquivalence.of_rlp_monomorphisms
    intro K L j (_ : Mono j)
    refine ⟨fun {a c} sq ↦ ?_⟩
    let p := firstMap (Mapping.units M)
    let V := markings M
    let c' := c ≫ (functorsInverting V Y).ι
    have hw : a ≫ (pre p).app Y = j ≫ c' := by
      rw [← functorsInverting.precomp_ι p (fun w hw ↦ (map_inverts M w hw).isIso_homotopyCategoryHomMk)]
      exact sq.w_assoc _
    obtain ⟨l,hl,hlp⟩ := lift_family M j (ihomSwapEquiv _ _ Y c') (ihomSwapEquiv _ _ Y a)
      (by rw [← ihomSwapEquiv_comp_pre_app, hw, ihomSwapEquiv_comp]) (by
        intro w hw'
        apply (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2
        intro x
        have he := (ihomObj₀Equiv_symm_mem_functorsInverting_iff V
          (ihomObj₀Equiv _ _ (c.app _ x).val)).1
          (by rw [Equiv.symm_apply_apply]; exact (c.app _ x).property) w hw'
        have hv : ihomObj₀Equiv _ _ (c.app _ x).val =
            ihomSwapEquiv _ _ Y c' ≫ evalAt x Y := (ihomSwapEquiv_evalAt c' x).symm
        rw [hv] at he
        exact (Edge.isEquivalence_iff_of_edge_eq (e := (Edge.mk' w).map
          (ihomSwapEquiv _ _ Y c' ≫ evalAt x Y)) (e' :=
          ((Edge.mk' w).map (ihomSwapEquiv _ _ Y c')).map (evalAt x Y)) rfl).1 he)
    refine ⟨⟨{ l := (ihomSwapEquiv _ L Y).symm l, fac_left := ?_, fac_right := ?_ }⟩⟩
    · apply (ihomSwapEquiv _ K Y).injective
      rw [ihomSwapEquiv_comp, Equiv.apply_symm_apply, hlp]
    · erw [← cancel_mono (functorsInverting V Y).ι, Category.assoc, functorsInverting.precomp_ι]
      apply (ihomSwapEquiv _ L Y).injective
      rw [ihomSwapEquiv_comp_pre_app, Equiv.apply_symm_apply, hl]


/-- Every marked edge in the first-vertex model comes from a marked
edge of a fibre. This includes the transported edges in a prism. -/
theorem marked_edge (w : (firstNerve (S)) _⦋1⦌) (hw : w ∈ markings M) :
    ∃ (c : B) (v : (M.obj c).toSSet _⦋1⦌), v ∈ (M.obj c).marked ∧
      w = ⟨ComposableArrows.mk₁ (𝟙 c),v⟩ := by
  obtain ⟨d,c,t,v,hv,rfl⟩ := hw
  let j := stdSimplex.asOrderHom t 0
  let a := (SSet.const (X := (M.obj (c.obj 0)).toSSet) t).app (op ⦋1⦌) v
  let u := c.map (homOfLE (Fin.zero_le j))
  refine ⟨c.obj j, (M.map u).hom.app _ v, (M.map u).map_mem_marked hv, ?_⟩
  have h : (nerve B).map (stdSimplex.objEquiv a).op c = ComposableArrows.mk₁ (𝟙 (c.obj j)) := by
    refine (ComposableArrows.mk₁_hom _).symm.trans ?_
    exact congrArg ComposableArrows.mk₁ (c.map_id j)
  exact Sigma.ext h (heq_of_eq rfl)

/-- The copy of each marked fibre arrow over the identity is marked. -/
theorem mark_fibre (c : B) (v : (M.obj c).toSSet _⦋1⦌) (hv : v ∈ (M.obj c).marked) :
    (⟨ComposableArrows.mk₁ (𝟙 c),v⟩ : (firstNerve (S)) _⦋1⦌) ∈ markings M := by
  let b : (nerve B) _⦋1⦌ := ComposableArrows.mk₁ (𝟙 c)
  let t : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
  refine ⟨1,b,t,v,hv,?_⟩
  refine Sigma.ext ?_ (heq_of_eq ?_)
  · exact (ComposableArrows.mk₁_hom _).symm
  · exact ConcreteCategory.congr_hom (congr_app (push_self (S) b 0) _) v

end Localize

section Composition

variable {A C D : SSet.{u}}

/-- Postcomposing by a categorical equivalence preserves localization,
even if the intermediate simplicial set is not fibrant. -/
theorem comp_empty {i : A ⟶ C} {k : C ⟶ D} {V : Set (A _⦋1⦌)}
    (hi : IsLocalization i V) (hk : IsLocalization k ∅) :
    IsLocalization (i ≫ k) V := by
  refine ⟨isIso_homotopyCategoryHomMk_map_comp V hi.isIso_homotopyCategoryHomMk_map k,
    fun E _ ↦ ?_⟩
  have hid := isLocalization_id (D := C) ∅ (fun _ h ↦ False.elim h)
  have hc : QCat.IsCategoricalEquivalence
      (X := ⟨(ihom D).obj E, inferInstance⟩) (Y := ⟨(ihom C).obj E, inferInstance⟩)
      (ObjectProperty.homMk ((pre k).app E)) := by
    apply (hid.isCategoricalEquivalence E).of_comp_right
    rw [← functorsInverting.homMk_precomp_comp]
    have h : IsLocalization (𝟙 C ≫ k) ∅ := by rw [Category.id_comp]; exact hk
    exact h.isCategoricalEquivalence E
  exact functorsInverting.homMk_precomp_comp i hi.isIso_homotopyCategoryHomMk_map k E ▸
    hc.comp (hi.isCategoricalEquivalence E)

end Composition

/-- Paper: HinichDK, §2.2.4, p. 20. The map from the first-vertex model
into the relative nerve of the fibre localizations has the localization
universal property for all quasicategories. -/
theorem global (M : B ⥤ MarkedSSet.{u}) :
    IsLocalization (firstComparison (M ⋙ MarkedSSet.forget) ≫ relMap (Mapping.units M))
      (markings M) := by
  rw [← firstMap_compare]
  let : ∀ b, Quasicategory ((M ⋙ functorialLoc).obj b) :=
    fun b ↦ functorialLocQuasicategory (M.obj b)
  exact comp_empty (firstMap_isLocalization M) (firstComparison_isLocalization _)

end Descent

end Masullo.Complete.EInfinity.TotalLoc
