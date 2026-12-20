module

public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.AffineRestriction
public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.PointSections
import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.SmoothBar_Imports

/-! # Affine descent for the smooth point bar

Resolve the coefficients on the affine category. In a fixed bidegree each
chain contributes a coinduced diagram at its first vertex with value the
injective module at its last vertex. Restriction therefore determines maps
into this diagram and its restriction is injective. The same holds in each
total degree because the antidiagonals are finite.
-/

noncomputable section
namespace Masullo.Complete.UncompletedCrystalline.AffineRestriction

open CategoryTheory Limits Opposite HomologicalComplex HomologicalComplex₂
open scoped Simplicial
attribute [local instance] AffineCris.cochainSigns

local notation "upN" => ComplexShape.up ℕ
local notation "SMod" => (ModuleCat ℤ : Type 1)
local notation "BMod" => (ModuleCat ℤ : Type 2)
local notation "emb" => ComplexShape.embeddingUpNat

variable {J A : Type 1} [Category.{0} J] [Category.{0} A]

section Total

variable {i : A ⥤ J} (B : J ⥤ HomologicalComplex₂ BMod upN upN)
local notation "tot" => HomologicalComplex₂.totalFunctor BMod upN upN upN
local notation "entry(" p "," q ")" => (B ⋙ HomologicalComplex.eval _ _ p ⋙ HomologicalComplex.eval _ _ q)

private theorem local_total (h : ∀ p q, LocalTerm i (entry(p,q))) (n : ℕ) :
    LocalTerm i (B ⋙ tot ⋙ HomologicalComplex.eval _ _ n) := by
  let ι := {x : ℕ × ℕ // x.1 + x.2 = n}
  have : Finite ι := by
    refine Finite.of_injective (fun x : ι => (⟨x.val.1, by have := x.property; omega⟩ : Fin (n+1))) ?_
    intro x y he
    have e : x.val.1 = y.val.1 := congrArg Fin.val he
    have hx := x.property
    have hy := y.property
    exact Subtype.ext (Prod.ext e (by omega))
  let X := fun a : ι => entry(a.val.1,a.val.2)
  let Y := B ⋙ tot ⋙ HomologicalComplex.eval _ _ n
  let u (a : ι) : X a ⟶ Y :=
    { app j := (B.obj j).ιTotal upN a.val.1 a.val.2 n a.property
      naturality _ _ f := (ιTotal_map _ _ (B.map f) upN _ _ _ a.property).symm }
  apply LocalTerm.cofan (B := X) (fun a => h _ _) u
  apply evaluationJointlyReflectsColimits
  intro j
  refine { desc := fun s => (B.obj j).totalDesc (c₁₂ := upN) (i₁₂ := n)
              (fun p q h => s.ι.app ⟨⟨(p, q), h⟩⟩)
           fac := fun s a => ?_
           uniq := fun s m hm => ?_ }
  · exact ι_totalDesc _ _ a.as.val.1 a.as.val.2 a.as.property
  · apply total.hom_ext
    intro p q e
    rw [ι_totalDesc]
    exact hm ⟨⟨(p,q), e⟩⟩

private theorem local_extend (F : J ⥤ CochainComplex BMod ℕ)
    (h : ∀ n, LocalTerm i (F ⋙ HomologicalComplex.eval _ _ n)) (m : ℤ) :
    LocalTerm i (F ⋙ (emb).extendFunctor _ ⋙ HomologicalComplex.eval _ _ m) := by
  by_cases hm : ∃ n, (emb).f n = m
  · obtain ⟨n, e⟩ := hm
    refine LocalTerm.of_iso ?_ (h n)
    exact NatIso.ofComponents (fun j => (F.obj j).extendXIso emb e) (by
      intro j k f
      change (extendMap (F.map f) emb).f m ≫ _ = _ ≫ (F.map f).f n
      rw [extendMap_f _ _ e, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id])
  · exact LocalTerm.zero fun j => (F.obj j).isZero_extend_X emb m (fun n e => hm ⟨n, e⟩)

end Total

section Resolution

private theorem eval_injective (x : A) :
    ((evaluation A SMod).obj x).PreservesInjectiveObjects := by
  have : (evaluationLeftAdjoint SMod x).PreservesMonomorphisms := by
    constructor
    intro M M' g hg
    have (j : A) : Mono (((evaluationLeftAdjoint SMod x).map g).app j) := by
      let t := (Functor.const (Discrete (x ⟶ j))).map g
      have : Mono t := NatTrans.mono_of_mono_app _
      exact inferInstanceAs (Mono ((colim (J := Discrete (x ⟶ j)) (C := SMod)).map t))
    exact NatTrans.mono_of_mono_app _
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (evaluationAdjunctionRight SMod x)

private theorem resolve [EssentiallySmall.{0} A] (F : A ⥤ CochainComplex SMod ℕ) :
    ∃ (I : A ⥤ CochainComplex SMod ℕ) (t : F ⟶ I), QuasiIso (termDiagramsMap t) ∧
      ∀ a n, Injective (liftModules.obj ((I.obj a).X n)) := by
  let e := equivSmallModel.{0} Aᵒᵖ
  have : IsGrothendieckAbelian.{0} ((SmallModel.{0} Aᵒᵖ)ᵒᵖ ⥤ SMod) :=
    IsGrothendieckAbelian.of_equivalence (sheafBotEquivalence (C := SmallModel.{0} Aᵒᵖ) SMod)
  have : IsGrothendieckAbelian.{0} (A ⥤ SMod) :=
    IsGrothendieckAbelian.of_equivalence (e.rightOp.congrLeft (E := SMod)).symm
  let K := termDiagrams F
  obtain ⟨L, i, hi, hL, hge⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (K.extend emb) 0
  let U := (emb).extendFunctor (A ⥤ SMod)
  let j : K ⟶ L.restriction emb := U.preimage (i ≫ inv (L.ιStupidTrunc emb))
  have hj : extendMap j emb = i ≫ inv (L.ιStupidTrunc emb) := U.map_preimage _
  refine ⟨(L.restriction emb).asFunctor, complexOfFunctorsToFunctorToComplex.map j, ?_, ?_⟩
  · change QuasiIso j
    rw [← quasiIso_extendMap_iff j emb, hj]
    infer_instance
  · intro a n
    have := eval_injective a
    exact (ModuleCat.uliftFunctor.{1,0} ℤ).injective_obj_of_injective
      (((evaluation A SMod).obj a).injective_obj_of_injective (hL (n : ℤ)))

private theorem cochain_exact (P : A ⥤ Type) (q : ℕ) :
    (pointComplex P ⋙ HomologicalComplex.eval BMod upN q).PreservesHomology := by
  apply Functor.preservesHomology_of_map_exact
  intro K hK
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  have pre (σ : ComposableArrows A q) (p : P.obj (σ.obj 0)) :
      ∃ y : K.X₁.obj (σ.obj (Fin.last q)), K.f.app _ y =
        (show PointCochain P K.X₂ ⦋q⦌ from x) σ p :=
    (ShortComplex.moduleCat_exact_iff _).mp
      (hK.map ((evaluation A SMod).obj (σ.obj (Fin.last q)))) _
        (congrFun (congrFun hx σ) p)
  choose y hy using pre
  exact ⟨y, funext fun σ => funext fun p => hy σ p⟩

private theorem change_coefficients {F I : A ⥤ CochainComplex SMod ℕ} (t : F ⟶ I)
    (ht : QuasiIso (termDiagramsMap t)) (P : (A ⥤ Type)ᵒᵖ) :
    QuasiIso (total.map ((pointBicomplexMap t).app P) upN) := by
  apply Masullo.ADII.Descent.quasiIso_totalMap_of_rows
  intro q
  have := cochain_exact P.unop q
  exact quasiIso_map_of_preservesHomology (termDiagramsMap t)
    (pointComplex P.unop ⋙ HomologicalComplex.eval BMod upN q)

end Resolution

section Entries

variable (i : Aᵒᵖ ⥤ J) (M : A ⥤ SMod) (q : ℕ)

/-- Points of a diagram of test objects. -/
@[expose] public def points (i : Aᵒᵖ ⥤ J) : J ⥤ A ⥤ Type :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj i.rightOp

private def cell : Jᵒᵖ ⥤ BMod where
  obj X := (pointCochains ((points i).obj X.unop) M).obj ⦋q⦌
  map f := (pointCochainsPullback ((points i).map f.unop) M).app ⦋q⦌
  map_id _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun σ => funext fun p => ?_)
    exact congrArg (x σ) (Category.comp_id p)
  map_comp f g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun σ => funext fun p => ?_)
    exact congrArg (x σ) (Category.assoc p g.unop f.unop).symm

local notation "Ch" => ComposableArrows A q
local notation "fst(" σ ")" => Functor.obj σ (0 : Fin (q+1))
local notation "last(" σ ")" => Functor.obj σ (Fin.last q)
local notation "coef(" σ ")" => Functor.obj liftModules (Functor.obj M (last(σ)))

private def intHom {X Y : BMod} (f : X →+ Y) : X ⟶ Y := ModuleCat.ofHom
  { toFun := f
    map_add' := map_add f
    map_smul' := fun n x => by simpa using map_intCast_smul f ℤ ℤ n x }

/-- Evaluation at the identity over the first vertex. -/
private def ev (σ : Ch) :
    (cell i M q).obj (i.rightOp.obj (fst(σ))) ⟶ coef(σ) :=
  intHom
    { toFun := fun x => ULift.up (x σ (𝟙 _))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

private theorem evaluate_map {X : Jᵒᵖ ⥤ BMod} (u : X ⟶ cell i M q)
    (j : Jᵒᵖ) (x : X.obj j) (σ : Ch) (p : i.obj (op (fst(σ))) ⟶ j.unop) :
    (u.app j x) σ p =
      (show ULift.{1} (M.obj (last(σ))) from
        (u.app (i.rightOp.obj (fst(σ))) ≫ ev i M q σ) (X.map p.op x)).down := by
  have h := ConcreteCategory.congr_hom (u.naturality p.op) x
  exact (congrArg ((u.app j x) σ) (Category.id_comp p).symm).trans
    (congrFun (congrFun h σ) (𝟙 _)).symm

private def assemble {X : Jᵒᵖ ⥤ BMod}
    (u : ∀ σ : Ch, X.obj (i.rightOp.obj (fst(σ))) ⟶ coef(σ)) : X ⟶ cell i M q where
  app j := intHom
    { toFun := fun x σ p => (show ULift.{1} (M.obj (last(σ))) from u σ (X.map p.op x)).down
      map_zero' := by
        refine funext fun σ => funext fun p => ?_
        rw [map_zero, map_zero]
        rfl
      map_add' := by
        intro x y
        refine funext fun σ => funext fun p => ?_
        rw [map_add, map_add]
        rfl }
  naturality j k f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun σ => funext fun p => ?_)
    exact congrArg (fun a => (show ULift.{1} (M.obj (last(σ))) from u σ a).down)
      (ConcreteCategory.congr_hom (X.map_comp f p.op).symm x)

private def vertex (h : i.rightOp.FullyFaithful) {a b : A}
    (p : i.obj (op b) ⟶ i.obj (op a)) : a ⟶ b :=
  h.preimage p.op

private theorem vertex_comp (h : i.rightOp.FullyFaithful) {a b c : A} (f : a ⟶ b) (p : i.obj (op c) ⟶ i.obj (op b)) :
    vertex i h (p ≫ i.map f.op) = f ≫ vertex i h p :=
  (h.preimage_comp (i.rightOp.map f) p.op).trans (congrArg (· ≫ vertex i h p) (h.preimage_map f))

private def assembleAffine (h : i.rightOp.FullyFaithful) {X : A ⥤ BMod}
    (u : ∀ σ : Ch, X.obj (fst(σ)) ⟶ coef(σ)) : X ⟶ i.rightOp ⋙ cell i M q where
  app a := intHom
    { toFun := fun x σ p =>
        (show ULift.{1} (M.obj (last(σ))) from u σ
          (X.map (vertex i h (a := a) (b := fst(σ)) p) x)).down
      map_zero' := by
        refine funext fun σ => funext fun p => ?_
        rw [map_zero, map_zero]
        rfl
      map_add' := by
        intro x y
        refine funext fun σ => funext fun p => ?_
        rw [map_add, map_add]
        rfl }
  naturality a b f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun σ => funext fun p => ?_)
    have he := (congrArg X.map (vertex_comp i h (c := fst(σ)) f p)).trans (X.map_comp _ _)
    exact congrArg (fun y => (show ULift.{1} (M.obj (last(σ))) from u σ y).down)
      (ConcreteCategory.congr_hom he.symm x)

private theorem evaluate_affine (h : i.rightOp.FullyFaithful) {X : A ⥤ BMod} (u : X ⟶ i.rightOp ⋙ cell i M q)
    (a : A) (x : X.obj a) (σ : Ch) (p : i.obj (op (fst(σ))) ⟶ i.obj (op a)) :
    (u.app a x) σ p =
      (show ULift.{1} (M.obj (last(σ))) from
        (u.app (fst(σ)) ≫ ev i M q σ) (X.map (vertex i h p) x)).down := by
  let f := vertex i h (a := a) (b := fst(σ)) p
  have w : i.map f.op = p :=
    Quiver.Hom.op_inj (h.map_preimage (X := a) (Y := fst(σ)) p.op)
  have he := ConcreteCategory.congr_hom (u.naturality f) x
  exact (congrArg ((u.app a x) σ) ((Category.id_comp (i.map f.op)).trans w).symm).trans
    (congrFun (congrFun he σ) (𝟙 _)).symm

private theorem cell_restrict (h : i.rightOp.FullyFaithful) (X : Jᵒᵖ ⥤ BMod) :
    Function.Bijective (Functor.whiskerLeft i.rightOp : (X ⟶ cell i M q) → _) := by
  constructor
  · intro u v huv
    refine NatTrans.ext (funext fun j => ModuleCat.hom_ext (LinearMap.ext fun x =>
      funext fun σ => funext fun p => ?_))
    have he : u.app (i.rightOp.obj (fst(σ))) = v.app (i.rightOp.obj (fst(σ))) :=
      NatTrans.congr_app huv (fst(σ))
    erw [evaluate_map i M q u, evaluate_map i M q v, he]
  · intro u
    refine ⟨assemble i M q (X := X) (fun σ => u.app (fst(σ)) ≫ ev i M q σ), ?_⟩
    refine NatTrans.ext (funext fun a => ModuleCat.hom_ext (LinearMap.ext fun x =>
      funext fun σ => funext fun p => ?_))
    have e : i.rightOp.map (vertex i h (a := a) (b := fst(σ)) p) = p.op := h.map_preimage _
    refine Eq.trans ?_ (evaluate_affine i M q h u a x σ p).symm
    exact congrArg (fun y => (u.app (fst(σ)) y) σ (𝟙 _))
      (ConcreteCategory.congr_hom (congrArg X.map e.symm) x)

private theorem cell_local (h : i.rightOp.FullyFaithful) (hM : ∀ a, Injective (liftModules.obj (M.obj a))) :
    LocalTerm i.rightOp (cell i M q) where
  restrict := cell_restrict i M q h
  injective := by
    constructor
    intro X Y u f hf
    have he (b : A) : Mono (f.app b) := (NatTrans.mono_iff_mono_app _).mp hf b
    let v (σ : Ch) := Injective.factorThru (u.app (fst(σ)) ≫ ev i M q σ) (f.app (fst(σ)))
    refine ⟨assembleAffine i M q h (X := Y) v, ?_⟩
    refine NatTrans.ext (funext fun a => ModuleCat.hom_ext (LinearMap.ext fun x =>
      funext fun σ => funext fun p => ?_))
    let g := vertex i h (a := a) (b := fst(σ)) p
    have heq : f.app a ≫ Y.map g ≫ v σ = X.map g ≫ u.app (fst(σ)) ≫ ev i M q σ := by
      rw [← Category.assoc, ← f.naturality g, Category.assoc, Injective.comp_factorThru]
    exact (congrArg ULift.down (ConcreteCategory.congr_hom heq x)).trans
      (evaluate_affine i M q h u a x σ p).symm

end Entries

local notation "tot" => HomologicalComplex₂.totalFunctor BMod upN upN upN
local notation "bar(" i "," F ")" => (Functor.op (points i) ⋙ pointBicomplex F ⋙ tot ⋙ ComplexShape.Embedding.extendFunctor emb BMod)

/-- The bar admits a natural replacement whose terms are injective on
the affine category and determined there by ordinary right Kan extension. -/
public theorem bar_resolution [EssentiallySmall.{0} A] (i : Aᵒᵖ ⥤ J)
    (h : i.rightOp.FullyFaithful) (F : A ⥤ CochainComplex SMod ℕ) :
    ∃ (I : A ⥤ CochainComplex SMod ℕ) (t : bar(i,F) ⟶ bar(i,I)),
      (∀ j, QuasiIso (t.app j)) ∧
      (∀ j, CochainComplex.IsStrictlyGE ((bar(i,I)).obj j) 0) ∧
      ∀ n, LocalTerm i.rightOp (bar(i,I) ⋙ HomologicalComplex.eval _ _ n) := by
  obtain ⟨I, t, ht, hI⟩ := resolve F
  refine ⟨I, Functor.whiskerLeft (points i).op
    (Functor.whiskerRight (pointBicomplexMap t) (tot ⋙ (emb).extendFunctor BMod)),
    fun j => ?_, fun j => ?_, ?_⟩
  · exact (quasiIso_extendMap_iff _ emb).mpr
      (change_coefficients t ht ((points i).op.obj j))
  · exact inferInstanceAs (CochainComplex.IsStrictlyGE
      ((((points i).op ⋙ pointBicomplex I ⋙ tot).obj j).extend emb) 0)
  · refine local_extend (i := i.rightOp) ((points i).op ⋙ pointBicomplex I ⋙ tot) ?_
    refine local_total (i := i.rightOp) ((points i).op ⋙ pointBicomplex I) ?_
    intro p q
    exact cell_local i ((termDiagrams I).X p) q h (fun a => hI a p)

end Masullo.Complete.UncompletedCrystalline.AffineRestriction
