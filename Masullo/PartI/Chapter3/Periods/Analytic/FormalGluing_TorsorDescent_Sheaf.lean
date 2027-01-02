module

public import StacksFrontier.CategoryTheory.Sites.Cohomology.Torsors.FirstCohomology
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ConstantSheafInverseImage

/-!
# Torsors under a constant sheaf and actions of the constant group

Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. Let `H` be the constant sheaf on
an abelian group `M`. An action of `M` on a sheaf of sets `F` extends uniquely to an action of `H`.
If the map `M × F → F × F`, `(m, s) ↦ (s, m s)`, is locally bijective and `F` has sections locally,
then `F` is a torsor under `H`. A map between torsors is equivariant for the constant sheaves as
soon as it is equivariant for the elements of `M`.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.TorsorDescent
open CategoryTheory Opposite Stacks.Cohomology.Torsors

universe t v u

section Product
variable {C : Type u} [Category.{v} C]

/-- The product of two presheaves of sets. -/
@[expose] def prodPresheaf (P Q : Cᵒᵖ ⥤ Type t) : Cᵒᵖ ⥤ Type t where
  obj U := P.obj U × Q.obj U
  map f := ↾fun x ↦ (P.map f x.1, Q.map f x.2)
  map_id U := by ext x <;> simp
  map_comp f g := by ext x <;> simp

variable (J : GrothendieckTopology C)

theorem prodPresheaf_isSheaf {P Q : Cᵒᵖ ⥤ Type t} (hP : Presheaf.IsSheaf J P)
    (hQ : Presheaf.IsSheaf J Q) : Presheaf.IsSheaf J (prodPresheaf P Q) := by
  rw [isSheaf_iff_isSheaf_of_type] at hP hQ ⊢
  intro U S hS x hx
  obtain ⟨a, ha, ha'⟩ := hP S hS (fun V f hf ↦ (x f hf).1)
    fun _ _ _ g₁ g₂ _ _ h₁ h₂ e ↦ congrArg Prod.fst (hx g₁ g₂ h₁ h₂ e)
  obtain ⟨b, hb, hb'⟩ := hQ S hS (fun V f hf ↦ (x f hf).2)
    fun _ _ _ g₁ g₂ _ _ h₁ h₂ e ↦ congrArg Prod.snd (hx g₁ g₂ h₁ h₂ e)
  exact ⟨(a, b), fun V f hf ↦ Prod.ext (ha f hf) (hb f hf), fun y hy ↦
    Prod.ext (ha' _ fun V f hf ↦ congrArg Prod.fst (hy f hf))
      (hb' _ fun V f hf ↦ congrArg Prod.snd (hy f hf))⟩

end Product

section Constant
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{t}] (M : AddCommGrpCat.{t})

/-- The section of the constant sheaf given by an element of the group. -/
@[expose] def constSection (U : Cᵒᵖ) (m : M) :
    ((constantSheaf J AddCommGrpCat.{t}).obj M).obj.obj U :=
  (toSheafify J ((Functor.const Cᵒᵖ).obj M)).app U m

theorem constSection_zero (U : Cᵒᵖ) : constSection J M U 0 = 0 :=
  map_zero ((toSheafify J ((Functor.const Cᵒᵖ).obj M)).app U).hom

theorem constSection_add (U : Cᵒᵖ) (a b : M) :
    constSection J M U (a + b) = constSection J M U a + constSection J M U b :=
  map_add ((toSheafify J ((Functor.const Cᵒᵖ).obj M)).app U).hom a b

theorem constSection_map {U V : Cᵒᵖ} (f : U ⟶ V) (m : M) :
    ((constantSheaf J AddCommGrpCat.{t}).obj M).obj.map f (constSection J M U m) =
      constSection J M V m :=
  (ConcreteCategory.congr_hom
    ((toSheafify J ((Functor.const Cᵒᵖ).obj M)).naturality f) m).symm

variable [J.WEqualsLocallyBijective AddCommGrpCat.{t}]

/-- Every section of the constant sheaf is locally given by elements of the group. -/
theorem exists_constSection {U : C}
    (h : ((constantSheaf J AddCommGrpCat.{t}).obj M).obj.obj (op U)) :
    ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), S f → ∃ m : M,
      ((constantSheaf J AddCommGrpCat.{t}).obj M).obj.map f.op h = constSection J M (op V) m :=
  ⟨_, (inferInstance : Presheaf.IsLocallySurjective J
    (toSheafify J ((Functor.const Cᵒᵖ).obj M))).imageSieve_mem h,
    fun _ _ ⟨m, hm⟩ ↦ ⟨m, hm.symm⟩⟩

/-- Elements of the group which give the same section agree locally. -/
theorem constSection_locally_injective {U : C} (a b : M)
    (h : constSection J M (op U) a = constSection J M (op U) b) :
    ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), S f → a = b :=
  ⟨_, (inferInstance : Presheaf.IsLocallyInjective J
    (toSheafify J ((Functor.const Cᵒᵖ).obj M))).equalizerSieve_mem a b h,
    fun _ _ e ↦ e⟩

end Constant

section Local
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- Sections of a sheaf of sets which agree locally are equal. -/
theorem eq_of_locally {F : Cᵒᵖ ⥤ Type t} (hF : Presheaf.IsSheaf J F) {U : C} {a b : F.obj (op U)}
    (h : ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), S f → F.map f.op a = F.map f.op b) : a = b := by
  obtain ⟨S, hS, h⟩ := h
  exact ((isSheaf_iff_isSheaf_of_type J F).mp hF).isSeparated S hS |>.ext fun V f hf ↦ h f hf

/-- Local sections of a sheaf of sets, each determined uniquely by a property stable under
restriction, glue to a section with this property. -/
theorem exists_glue {F : Cᵒᵖ ⥤ Type t} (hF : Presheaf.IsSheaf J F) {U : C}
    (P : ∀ ⦃V : C⦄, (V ⟶ U) → F.obj (op V) → Prop)
    (hP : ∀ ⦃V W : C⦄ (f : V ⟶ U) (g : W ⟶ V) (x : F.obj (op V)), P f x → P (g ≫ f) (F.map g.op x))
    (hu : ∀ ⦃V : C⦄ (f : V ⟶ U) (x y : F.obj (op V)), P f x → P f y → x = y)
    (S : Sieve U) (hS : S ∈ J U) (h : ∀ ⦃V : C⦄ (f : V ⟶ U), S f → ∃ x, P f x) :
    ∃ x : F.obj (op U), ∀ ⦃V : C⦄ (f : V ⟶ U), S f → P f (F.map f.op x) := by
  choose x hx using h
  obtain ⟨y, hy, -⟩ := (isSheaf_iff_isSheaf_of_type J F).mp hF S hS (fun V f hf ↦ x f hf)
    fun V₁ V₂ W g₁ g₂ f₁ f₂ h₁ h₂ e ↦
      hu (g₁ ≫ f₁) _ _ (hP _ _ _ (hx f₁ h₁)) (e ▸ hP _ _ _ (hx f₂ h₂))
  exact ⟨y, fun V f hf ↦ (hy f hf).symm ▸ hx f hf⟩

end Local

section Action
variable {C : Type u} [Category.{v} C]

/-- An action of an abelian group on a presheaf of sets. -/
structure GroupAction (M : AddCommGrpCat.{t}) (F : Cᵒᵖ ⥤ Type t) where
  /-- The action of an element. -/
  act (m : M) : F ⟶ F
  act_zero : act 0 = 𝟙 F
  act_add (a b : M) : act (a + b) = act b ≫ act a

variable {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat.{t}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{t}] [J.WEqualsLocallyBijective (Type t)]
  {M : AddCommGrpCat.{t}}

local notation "Hs" => Functor.obj (constantSheaf J AddCommGrpCat) M

/-- The elements of the group as sections of the constant sheaf, times a presheaf. -/
private def unitProd (F : Cᵒᵖ ⥤ Type t) :
    prodPresheaf ((Functor.const Cᵒᵖ).obj (M : Type t)) F ⟶
      prodPresheaf ((Hs).obj ⋙ forget AddCommGrpCat.{t}) F where
  app U := ↾fun x ↦ (constSection J M U x.1, x.2)
  naturality U V f := by
    ext x
    exact Prod.ext (constSection_map J M f x.1).symm rfl

private theorem unitProd_mem (F : Cᵒᵖ ⥤ Type t) : J.W (unitProd (J := J) (M := M) F) := by
  rw [GrothendieckTopology.W_iff_isLocallyBijective]
  refine ⟨⟨fun {U} x y h ↦ ?_⟩, ⟨fun {U} x ↦ ?_⟩⟩
  · have h₁ : (constSection J M U x.1, x.2) = (constSection J M U y.1, y.2) := h
    obtain ⟨S, hS, h'⟩ := constSection_locally_injective (U := U.unop) J M x.1 y.1
      (congrArg Prod.fst h₁)
    have h₂ : x.2 = y.2 := (Prod.ext_iff.mp h₁).2
    refine J.superset_covering (fun V f hf ↦ ?_) hS
    exact Prod.ext (h' f hf) (congrArg (F.map f.op) h₂)
  · obtain ⟨S, hS, h'⟩ := exists_constSection J M x.1
    refine J.superset_covering (fun V f hf ↦ ?_) hS
    obtain ⟨m, hm⟩ := h' f hf
    exact ⟨(m, F.map f.op x.2), Prod.ext hm.symm rfl⟩

namespace GroupAction
variable {F : Cᵒᵖ ⥤ Type t} (A : GroupAction M F)

private def actionMap : prodPresheaf ((Functor.const Cᵒᵖ).obj (M : Type t)) F ⟶ F where
  app U := ↾fun x ↦ (A.act x.1).app U x.2
  naturality U V f := by
    ext x
    exact (A.act x.1).naturality_apply f x.2

private theorem exists_extend (hF : Presheaf.IsSheaf J F) :
    ∃ g : prodPresheaf ((Hs).obj ⋙ forget AddCommGrpCat.{t}) F ⟶ F,
    unitProd F ≫ g = A.actionMap :=
  (unitProd_mem F F hF).2 A.actionMap

/-- The action of the sections of the constant sheaf which extends an action of the group. -/
def extend (hF : Presheaf.IsSheaf J F) (U : Cᵒᵖ) (h : (Hs).obj.obj U) (s : F.obj U) : F.obj U :=
  (A.exists_extend hF).choose.app U (h, s)

theorem extend_const (hF : Presheaf.IsSheaf J F) (U : Cᵒᵖ) (m : M) (s : F.obj U) :
    A.extend hF U (constSection J M U m) s = (A.act m).app U s :=
  let z : (prodPresheaf ((Functor.const Cᵒᵖ).obj (M : Type t)) F).obj U := (m, s)
  ConcreteCategory.congr_hom (NatTrans.congr_app (A.exists_extend hF).choose_spec U) z

theorem extend_map (hF : Presheaf.IsSheaf J F) {U V : Cᵒᵖ} (f : U ⟶ V) (h : (Hs).obj.obj U)
    (s : F.obj U) :
    F.map f (A.extend hF U h s) = A.extend hF V ((Hs).obj.map f h) (F.map f s) :=
  let z : (prodPresheaf ((Hs).obj ⋙ forget AddCommGrpCat.{t}) F).obj U := (h, s)
  ((A.exists_extend hF).choose.naturality_apply f z).symm

theorem extend_zero (hF : Presheaf.IsSheaf J F) (U : Cᵒᵖ)
    (s : F.obj U) : A.extend hF U (0 : (Hs).obj.obj U) s = s := by
  rw [← constSection_zero J M U, extend_const, A.act_zero]
  rfl

theorem extend_add (hF : Presheaf.IsSheaf J F) (U : Cᵒᵖ) (h k : (Hs).obj.obj U) (s : F.obj U) :
    A.extend hF U (h + k) s = A.extend hF U h (A.extend hF U k s) := by
  obtain ⟨S, hS, h'⟩ := exists_constSection (U := U.unop) J M h
  obtain ⟨T, hT, k'⟩ := exists_constSection (U := U.unop) J M k
  refine eq_of_locally (U := U.unop) hF ⟨S ⊓ T, J.intersection_covering hS hT, fun V f hf ↦ ?_⟩
  obtain ⟨a, ha⟩ := h' f hf.1
  obtain ⟨b, hb⟩ := k' f hf.2
  rw [extend_map, extend_map, extend_map, map_add, ha, hb, ← constSection_add, extend_const,
    extend_const, extend_const, A.act_add]
  rfl

/-- The action is locally simply transitive, and there are sections locally. -/
structure IsLocalTorsor (J : GrothendieckTopology C) : Prop where
  injective {U : C} (s : F.obj (op U)) (a b : M) :
    (A.act a).app (op U) s = (A.act b).app (op U) s →
      ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), S f → a = b
  surjective {U : C} (s t : F.obj (op U)) : ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), S f →
    ∃ m : M, F.map f.op t = (A.act m).app (op V) (F.map f.op s)
  nonempty (U : C) : ∃ S ∈ J U, ∀ ⦃V : C⦄ ⦃f : V ⟶ U⦄, S f → Nonempty (F.obj (op V))

variable {A}

private theorem extend_injective (hF : Presheaf.IsSheaf J F) (hA : A.IsLocalTorsor J) {U : C}
    (h k : (Hs).obj.obj (op U)) (s : F.obj (op U))
    (e : A.extend hF (op U) h s = A.extend hF (op U) k s) : h = k := by
  have hH : Presheaf.IsSheaf J ((Hs).obj ⋙ forget AddCommGrpCat.{t}) :=
    ((sheafCompose J (forget AddCommGrpCat.{t})).obj (Hs)).property
  obtain ⟨S, hS, h'⟩ := exists_constSection J M h
  obtain ⟨T, hT, k'⟩ := exists_constSection J M k
  refine eq_of_locally hH ⟨S ⊓ T, J.intersection_covering hS hT, fun V f hf ↦ ?_⟩
  obtain ⟨a, ha⟩ := h' f hf.1
  obtain ⟨b, hb⟩ := k' f hf.2
  have e' := congrArg (F.map f.op) e
  rw [extend_map, extend_map, ha, hb, extend_const, extend_const] at e'
  obtain ⟨R, hR, hab⟩ := hA.injective _ a b e'
  refine ha.trans (Eq.trans (eq_of_locally hH ⟨R, hR, fun W g hg ↦ ?_⟩) hb.symm)
  rw [hab g hg]

private theorem extend_surjective (hF : Presheaf.IsSheaf J F) (hA : A.IsLocalTorsor J) {U : C}
    (s t : F.obj (op U)) :
    ∃ h : (Hs).obj.obj (op U), A.extend hF (op U) h s = t := by
  have hH : Presheaf.IsSheaf J ((Hs).obj ⋙ forget AddCommGrpCat.{t}) :=
    ((sheafCompose J (forget AddCommGrpCat.{t})).obj (Hs)).property
  obtain ⟨S, hS, h⟩ := hA.surjective s t
  obtain ⟨x, hx⟩ := exists_glue hH
    (fun V f (x : (Hs).obj.obj (op V)) ↦ A.extend hF (op V) x (F.map f.op s) = F.map f.op t)
    (fun V W f g x e ↦ by
      have e' := congrArg (F.map g.op) e
      rw [extend_map] at e'
      rw [op_comp, F.map_comp]
      exact e')
    (fun V f x y e₁ e₂ ↦ extend_injective hF hA x y _ (e₁.trans e₂.symm)) S hS
    (fun V f hf ↦ by
      obtain ⟨m, hm⟩ := h f hf
      exact ⟨constSection J M (op V) m, (A.extend_const hF _ m _).trans hm.symm⟩)
  exact ⟨x, eq_of_locally hF ⟨S, hS, fun V f hf ↦ (A.extend_map hF f.op x s).trans (hx f hf)⟩⟩

end GroupAction

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. A sheaf of sets with a locally simply transitive
action of an abelian group, as a torsor under the constant sheaf. -/
@[expose] def GroupAction.torsor {F : Cᵒᵖ ⥤ Type t} (A : GroupAction M F)
    (hF : Presheaf.IsSheaf J F) (hA : A.IsLocalTorsor J) : AbelianTorsor (Hs) :=
  ⟨{ presheaf := F
     isSheaf := hF
     act U h s := A.extend hF U (Multiplicative.toAdd h) s
     one_act U s := A.extend_zero hF U s
     mul_act U g h s := A.extend_add hF U _ _ s
     naturality f h s := A.extend_map hF f _ s
     simplyTransitive U _ s t := by
      obtain ⟨h, hh⟩ := extend_surjective (U := U.unop) hF hA s t
      exact ⟨Multiplicative.ofAdd h, hh, fun k hk ↦
        extend_injective (U := U.unop) hF hA k h s (hk.trans hh.symm)⟩ }, hA.nonempty⟩

end Action

section Equivariant
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{t}] [J.WEqualsLocallyBijective AddCommGrpCat.{t}]
  {M : AddCommGrpCat.{t}}

/-- The action of an element of the group on the sections of a torsor under the constant sheaf. -/
@[expose] def constAct (T : AbelianTorsor ((constantSheaf J AddCommGrpCat.{t}).obj M)) (U : Cᵒᵖ)
    (m : M) (s : T.val.presheaf.obj U) : T.val.presheaf.obj U :=
  T.val.act U (Multiplicative.ofAdd (constSection J M U m)) s

theorem torsor_constAct [J.WEqualsLocallyBijective (Type t)] {F : Cᵒᵖ ⥤ Type t}
    (A : GroupAction M F) (hF : Presheaf.IsSheaf J F) (hA : A.IsLocalTorsor J) (U : Cᵒᵖ) (m : M)
    (s : F.obj U) : constAct (A.torsor hF hA) U m s = (A.act m).app U s :=
  A.extend_const hF U m s

/-- The group acts on every torsor under the constant sheaf. -/
@[expose] def torsorAction (T : AbelianTorsor ((constantSheaf J AddCommGrpCat.{t}).obj M)) :
    GroupAction M T.val.presheaf where
  act m :=
    { app U := ↾constAct T U m
      naturality U V f := by
        ext s
        refine ((T.val.naturality f _ s).trans ?_).symm
        exact congrArg (fun h ↦ T.val.act V h (T.val.presheaf.map f s))
          (congrArg Multiplicative.ofAdd (constSection_map J M f m)) }
  act_zero := by
    ext U s
    exact (congrArg (fun h ↦ T.val.act U h s)
      (congrArg Multiplicative.ofAdd (constSection_zero J M U))).trans (T.val.one_act U s)
  act_add a b := by
    ext U s
    exact (congrArg (fun h ↦ T.val.act U h s)
      (congrArg Multiplicative.ofAdd (constSection_add J M U a b))).trans (T.val.mul_act U _ _ s)

theorem torsorAction_app (T : AbelianTorsor ((constantSheaf J AddCommGrpCat.{t}).obj M)) (m : M)
    (U : Cᵒᵖ) (s : T.val.presheaf.obj U) : ((torsorAction T).act m).app U s = constAct T U m s :=
  rfl

/-- The action of the group on a torsor under the constant sheaf is locally simply transitive. -/
theorem torsorAction_isLocalTorsor
    (T : AbelianTorsor ((constantSheaf J AddCommGrpCat.{t}).obj M)) :
    (torsorAction T).IsLocalTorsor J where
  injective {U} s a b h := by
    obtain ⟨g, -, hg⟩ := T.val.simplyTransitive (op U) ⟨s⟩ s (constAct T (op U) b s)
    have e := (hg _ h).trans (hg _ rfl).symm
    exact constSection_locally_injective J M a b (congrArg Multiplicative.toAdd e)
  surjective {U} s t := by
    obtain ⟨g, hg, -⟩ := T.val.simplyTransitive (op U) ⟨s⟩ s t
    obtain ⟨S, hS, h⟩ := exists_constSection J M (Multiplicative.toAdd g)
    refine ⟨S, hS, fun V f hf ↦ ?_⟩
    obtain ⟨m, hm⟩ := h f hf
    refine ⟨m, ?_⟩
    rw [← hg]
    refine (T.val.naturality f.op g s).trans ?_
    exact congrArg (fun h ↦ T.val.act (op V) h (T.val.presheaf.map f.op s))
      (congrArg Multiplicative.ofAdd hm)
  nonempty := T.property

local notation "Hs" => Functor.obj (constantSheaf J AddCommGrpCat) M

/-- Two maps out of the product of the constant sheaf with a presheaf are equal if they agree on the
elements of the group. -/
theorem constant_ext {F F' : Cᵒᵖ ⥤ Type t} (hF : Presheaf.IsSheaf J F)
    (a b : ∀ U : Cᵒᵖ, (Hs).obj.obj U → F'.obj U → F.obj U)
    (ha : ∀ {U V : Cᵒᵖ} (f : U ⟶ V) h s, F.map f (a U h s) = a V ((Hs).obj.map f h) (F'.map f s))
    (hb : ∀ {U V : Cᵒᵖ} (f : U ⟶ V) h s, F.map f (b U h s) = b V ((Hs).obj.map f h) (F'.map f s))
    (hab : ∀ U m s, a U (constSection J M U m) s = b U (constSection J M U m) s) (U : Cᵒᵖ)
    (h : (Hs).obj.obj U) (s : F'.obj U) : a U h s = b U h s := by
  obtain ⟨S, hS, h'⟩ := exists_constSection (U := U.unop) J M h
  refine eq_of_locally (U := U.unop) hF ⟨S, hS, fun V f hf ↦ ?_⟩
  obtain ⟨m, hm⟩ := h' f hf
  rw [ha, hb, hm, hab]

/-- A morphism of torsors under the constant sheaf from a map which is equivariant for the elements
of the group. -/
@[expose] def torsorHom (T T' : AbelianTorsor ((constantSheaf J AddCommGrpCat.{t}).obj M))
    (φ : T.val.presheaf ⟶ T'.val.presheaf)
    (hφ : ∀ U m s, φ.app U (constAct T U m s) = constAct T' U m (φ.app U s)) :
    T.val.Hom T'.val where
  hom := φ
  map_act U g s := constant_ext T'.val.isSheaf
    (fun U h s ↦ φ.app U (T.val.act U (Multiplicative.ofAdd h) s))
    (fun U h s ↦ T'.val.act U (Multiplicative.ofAdd h) (φ.app U s))
    (fun f h s ↦ (φ.naturality_apply f _).symm.trans
      (congrArg (φ.app _) (T.val.naturality f (Multiplicative.ofAdd h) s)))
    (fun f h s ↦ (T'.val.naturality f (Multiplicative.ofAdd h) _).trans
      (congrArg (T'.val.act _ _) (φ.naturality_apply f s).symm))
    hφ U (Multiplicative.toAdd g) s

end Equivariant

end Masullo.Complete.BettiLattices.FormalGluing.TorsorDescent
