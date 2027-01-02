module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_FibreEval_Free
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_FibreEval_Slice

/-!
# Free tests over the marked charts

The Čech–Alexander resolutions of all presentations give free tests. The marked lifts of the
generators define a map from the resulting diagram to every family of marked Adams envelopes. On
a fixed presentation it is the evaluation of the affine comparison, hence a quasi-isomorphism.
-/

public section
noncomputable section

namespace Masullo.ADIV.FibreEval

open AlgebraicGeometry CategoryTheory
open Masullo.PartII.Chapter2 (etaleAlgebra Chart)
open Masullo.ADIV.CompletedSupplements Masullo.ADIV.PrimeComparison
open Masullo.ADIV.PrimewiseComparisonUncompleted
open Masullo.ADIV.PrimeComparison.Uncompleted (jointOfBridge residueAlgebra)

universe u

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]
  (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes)

local notation "Â" => AdicCompletion G.I A
local notation "L" => jointOfBridge N
local notation "Ĝ" => JointCompletion.prism L
local notation "Q" => JointCompletion.normalization L
local notation "B" => CompletedBase Ĝ p

/-- The prime of the free tests. -/
local instance instPrimeFibreMarked : Fact p.val.Prime := ⟨p.property⟩

/-- The coordinate ring of a presentation over the residue ring of the completed prism. -/
local instance instFibreMarkedAlgebra (v : Chart f) :
    Algebra (Â ⧸ GlobalPrism.I Ĝ) v.U.left.unop :=
  residueAlgebra N (etaleAlgebra f v.U)

private theorem scalars (v : Chart f) :
    Spec.map (CommRingCat.ofHom (algebraMap (Â ⧸ GlobalPrism.I Ĝ) v.U.left.unop)) =
      v.U.hom ≫ (L).structureMap f := slice_scalars f N v

/-- The free tests given by the Čech–Alexander resolutions of all presentations. -/
private def resolved (c : ∀ v : Chart f, PrimeComparison.Chart Ĝ v.U.left.unop)
    (hc : ∀ v, (c v).generators = v.V) (F₀ : ∀ v, MarkedDiagram Q (c v) p)
    (hF : ∀ v, (F₀ v).IsCechAlexander) :
    FreeTests f ((L).structureMap f) Q p where
  test v a := ofMarking (scalars f N v) ((F₀ v).point a)
  label v _ := 𝟙 ((Scheme.AffineEtale.Spec X).obj v.U)
  gen v a i := (F₀ v).lift a (i.1, ⟨i.2.val, (hc v).symm ▸ i.2.property⟩)
  residue v a ρ hρ i := by
    refine ((F₀ v).residue a _).trans ?_
    exact RingHom.congr_fun ((ofMarking_isMark (scalars f N v) ((F₀ v).point a)).unique hρ) i.2.val
  univ v a t g ρ hρ s hs := by
    have hl := hρ.scalars (scalars f N v)
    let s' (i : Fin (a.len+1) × (c v).generators) : t.ring :=
      s (i.1, ⟨i.2.val, hc v ▸ i.2.property⟩)
    obtain ⟨h, ⟨hh, hs'⟩, hu⟩ := hF v a t.ring (toMarking t ρ hl) s' fun i =>
      (hs _).trans (toMarking_coordinate t ρ hl i.2.val).symm
    obtain ⟨hd, hm⟩ := (toMarking_preserves t ρ hl ((F₀ v).point a) h).mp hh
    refine ⟨fromMarking (scalars f N v) ((F₀ v).point a) g ρ hρ h hd hm,
      ⟨Category.comp_id g, fun i => hs' _⟩, fun h' ⟨hg, hs₁⟩ => ?_⟩
    have hg' : PrismTest.Hom.space h' = g := (Category.comp_id _).symm.trans hg
    refine PrismTest.Hom.ext hg' (hu _ ⟨?_, fun i => hs₁ (i.1, ⟨i.2.val, hc v ▸ i.2.property⟩)⟩)
    exact (toMarking_preserves t ρ hl ((F₀ v).point a) (PrismTest.Hom.ring h')).mpr
      ⟨PrismTest.Hom.delta h', mark_of_hom (scalars f N v) ((F₀ v).point a) h' ρ (hg'.symm ▸ hρ)⟩

/-- The marked lifts of the generators define a map from any free diagram to the marked charts. -/
theorem exists_toMarked (F : FreeTests f ((L).structureMap f) Q p) (M : MarkedCharts f N k p L) :
    ∃ τ : F.functor ⟶ (Charts.forget f).prod (𝟭 SimplexCategory) ⋙ M.test,
      ∀ (v : Chart f) (a : SimplexCategory),
        PrismTest.Hom.space (τ.app (Charts.up v, a)) ≫ F.label v a = (M.space (v,a)).hom ∧
        ∀ l, (PrismTest.Hom.ring (τ.app (Charts.up v, a))).hom (F.gen v a l) =
          M.poly (v,a) (MvPolynomial.X l ^ p.val) := by
  have hr (v : Chart f) (a : SimplexCategory) (l : v.Variables a.len) :
      Ideal.Quotient.mk _ (M.poly (v,a) (MvPolynomial.X l ^ p.val)) = M.mark (v,a) l.2.val := by
    have h := M.residue (v,a) (MvPolynomial.X l)
    rw [AllOrders.polyPsi_X] at h
    refine h.symm.trans (congrArg (M.mark (v,a)) ?_)
    exact MvPolynomial.eval₂Hom_X' _ _ l
  choose h hs hg using fun (v : Chart f) (a : SimplexCategory) =>
    (F.univ v a (M.test.obj (v,a)) (M.space (v,a)).hom (M.mark (v,a)) (M.point (v,a)) _
      (hr v a)).exists
  refine ⟨{ app := fun i => h i.1.down i.2, naturality := fun i j φ => ?_ },
    fun v a => ⟨hs v a, hg v a⟩⟩
  refine F.hom_ext ?_ fun l => ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (F.functor_label φ)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hs _ _)).trans ?_)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (hs _ _)).symm
    exact (M.space_map (i := (i.1.down, i.2)) (j := (j.1.down, j.2))
      (Charts.homDown φ.1, φ.2)).symm
  · refine (congrArg (PrismTest.Hom.ring (h _ _)).hom (F.functor_gen φ l)).trans ?_
    refine (hg _ _ _).trans (Eq.trans ?_ (congrArg (PrismTest.Hom.ring (M.test.map
      (X := (i.1.down, i.2)) (Y := (j.1.down, j.2)) (Charts.homDown φ.1, φ.2))).hom
        (hg _ _ l)).symm)
    refine Eq.trans ?_ (M.substitution (i := (i.1.down, i.2)) (j := (j.1.down, j.2))
      (Charts.homDown φ.1, φ.2) _).symm
    refine congrArg (M.poly (j.1.down, j.2)) ?_
    rw [map_pow, MvPolynomial.rename_X]
    rfl

section Resolved

private theorem resolved_map (c : ∀ v : Chart f, PrimeComparison.Chart Ĝ v.U.left.unop)
    (hc : ∀ v, (c v).generators = v.V)
    (F₀ : ∀ v, MarkedDiagram Q (c v) p) (hF : ∀ v, (F₀ v).IsCechAlexander) (v : Charts f)
    {a b : SimplexCategory} (θ : a ⟶ b) :
    PrismTest.Hom.ring ((resolved f N p c hc F₀ hF).functor.map
      (X := (v, a)) (Y := (v, b)) (𝟙 v, θ)) = (F₀ v.down).algebras.map θ := by
  let F := resolved f N p c hc F₀ hF
  let hU := scalars f N v.down
  have hm := ofMarking_isMark hU ((F₀ v.down).point b)
  obtain ⟨hd, hr⟩ := (F₀ v.down).compatible θ
  let h : F.functor.obj (v,a) ⟶ F.functor.obj (v,b) :=
    fromMarking hU ((F₀ v.down).point a) (t := ofMarking hU ((F₀ v.down).point b))
      (𝟙 _) _ hm ((F₀ v.down).algebras.map θ) hd fun x => by
        obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective
          (((F₀ v.down).point a).mark (pullbackCoordinate Ĝ v.down.U.left.unop p x))
        exact (congrArg (cartierMap _) hs.symm).trans (hr _ s hs.symm).symm
  have e : F.functor.map (X := (v, a)) (Y := (v, b)) (𝟙 v, θ) = h := by
    refine F.hom_ext ((F.functor_label _).trans ?_) fun l => (F.functor_gen _ l).trans ?_
    · exact congrArg (𝟙 _ ≫ ·) ((Scheme.AffineEtale.Spec X).map_id _)
    · exact ((F₀ v.down).substitution θ (l.1, ⟨l.2.val, (hc _).symm ▸ l.2.property⟩)).symm
  exact congrArg PrismTest.Hom.ring e

/-- On a fixed presentation the map from the resolved free tests to the marked charts is the
evaluation of the affine comparison. -/
private theorem resolved_slice (M : MarkedCharts f N k p L)
    (c : ∀ v : Chart f, PrimeComparison.Chart Ĝ v.U.left.unop)
    (hc : ∀ v, (c v).generators = v.V) (F₀ : ∀ v, MarkedDiagram Q (c v) p)
    (hF : ∀ v, (F₀ v).IsCechAlexander)
    (τ : (resolved f N p c hc F₀ hF).functor ⟶
      (Charts.forget f).prod (𝟭 SimplexCategory) ⋙ M.test)
    (hτ : ∀ (v : Chart f) (a : SimplexCategory),
      PrismTest.Hom.space (τ.app (Charts.up v, a)) ≫ (resolved f N p c hc F₀ hF).label v a =
        (M.space (v,a)).hom ∧
      ∀ l, (PrismTest.Hom.ring (τ.app (Charts.up v, a))).hom
        ((resolved f N p c hc F₀ hF).gen v a l) = M.poly (v,a) (MvPolynomial.X l ^ p.val))
    (v : Chart f) (D : MarkedDiagram Q (c v) p) (α : (F₀ v).algebras ⟶ D.algebras)
    (hα : IsEvaluation (F := F₀ v) (D := D) α)
    (e : ∀ a : SimplexCategory, D.algebras.obj a ≅ (M.test.obj (v,a)).ring)
    (hd : ∀ (a : SimplexCategory) (s : D.algebras.obj a),
      (e a).hom.hom ((D.point a).delta.delta s) =
        (M.test.obj (v,a)).delta.delta ((e a).hom.hom s))
    (hm : ∀ (a : SimplexCategory) (r : v.U.left.unop) (s : D.algebras.obj a),
      (D.point a).mark (pullbackCoordinate Ĝ v.U.left.unop p r) = Ideal.Quotient.mk _ s →
        M.mark (v,a) r = Ideal.Quotient.mk _ ((e a).hom.hom s))
    (hl : ∀ (a : SimplexCategory) (j : Fin (a.len+1)) (x : v.V),
      (e a).hom.hom (D.lift a (j, ⟨x.val, (hc v).symm ▸ x.property⟩)) =
        M.poly (v,a) (MvPolynomial.X (j,x) ^ p.val)) (a : SimplexCategory) :
    PrismTest.Hom.ring (τ.app (Charts.up v, a)) = α.app a ≫ (e a).hom := by
  let F := resolved f N p c hc F₀ hF
  let hU := scalars f N v
  obtain ⟨⟨hαd, hαm⟩, hαl⟩ := hα a
  let h : F.test v a ⟶ M.test.obj (v,a) :=
    fromMarking hU ((F₀ v).point a) (M.space (v,a)).hom (M.mark (v,a)) (M.point (v,a))
      (α.app a ≫ (e a).hom)
      (fun s => (congrArg (e a).hom.hom (hαd s)).trans (hd a _)) fun x => by
        obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective
          (((F₀ v).point a).mark (pullbackCoordinate Ĝ v.U.left.unop p x))
        refine (congrArg (cartierMap (α.app a ≫ (e a).hom)) hs.symm).trans ?_
        exact (hm a x _ (hαm _ s hs.symm)).symm
  have eq : τ.app (Charts.up v, a) = h := by
    refine F.hom_ext ((hτ v a).1.trans (Category.comp_id _).symm) fun l => ?_
    refine ((hτ v a).2 l).trans ((hl a l.1 l.2).symm.trans ?_)
    exact congrArg (e a).hom.hom (hαl (l.1, ⟨l.2.val, (hc v).symm ▸ l.2.property⟩)).symm
  exact congrArg PrismTest.Hom.ring eq

end Resolved

/-- A natural map of cosimplicial modules which agrees with a quasi-isomorphism up to natural
isomorphisms is a quasi-isomorphism on the alternating coface complexes. -/
private theorem quasi_of_iso {R : Type u} [CommRing R]
    {S S' E E' : CosimplicialObject (ModuleCat.{u} R)} (α : S ⟶ S') (β : E ⟶ E')
    (i : S ≅ E) (i' : S' ≅ E') (h : α ≫ i'.hom = i.hom ≫ β)
    (hα : QuasiIso ((AlgebraicTopology.alternatingCofaceMapComplex _).map α)) :
    QuasiIso ((AlgebraicTopology.alternatingCofaceMapComplex _).map β) := by
  let K := AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{u} R)
  refine (quasiIso_iff_of_arrow_mk_iso (K.map α) (K.map β)
    (Arrow.isoMk (K.mapIso i) (K.mapIso i') ?_)).mp hα
  exact (K.map_comp _ _).symm.trans ((congrArg K.map h.symm).trans (K.map_comp _ _))

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–204. There are free tests on all presentations
with a map to the marked charts which, on each presentation, is a quasi-isomorphism of the
alternating coface complexes. -/
theorem exists_free_comparison (M : MarkedCharts f N k p L) :
    ∃ (F : FreeTests f ((L).structureMap f) Q p)
      (τ : F.functor ⟶ (Charts.forget f).prod (𝟭 SimplexCategory) ⋙ M.test),
      ∀ v : Charts f, QuasiIso ((AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{u} B)).map
        ((Functor.curry.map (Functor.whiskerRight τ
          (PrismTest.rings ((L).structureMap f) Q p ⋙ modules B))).app v)) := by
  have hs (v : Chart f) : ∃ (c : PrimeComparison.Chart Ĝ v.U.left.unop) (hc : c.generators = v.V)
      (F₀ D : MarkedDiagram Q c p) (α : F₀.algebras ⟶ D.algebras)
      (e : ∀ a : SimplexCategory, D.algebras.obj a ≅ (M.test.obj (v,a)).ring),
      F₀.IsCechAlexander ∧ D.IsAdamsDiagonal ∧ IsEvaluation (F := F₀) (D := D) α ∧
      (∀ {a b : SimplexCategory} (θ : a ⟶ b), D.algebras.map θ ≫ (e b).hom =
        (e a).hom ≫ PrismTest.Hom.ring (M.test.map (𝟙 v, θ))) ∧
      (∀ (a : SimplexCategory) (s : D.algebras.obj a),
        (e a).hom.hom ((D.point a).delta.delta s) =
          (M.test.obj (v,a)).delta.delta ((e a).hom.hom s)) ∧
      (∀ (a : SimplexCategory) (r : v.U.left.unop) (s : D.algebras.obj a),
        (D.point a).mark (pullbackCoordinate Ĝ v.U.left.unop p r) = Ideal.Quotient.mk _ s →
          M.mark (v,a) r = Ideal.Quotient.mk _ ((e a).hom.hom s)) ∧
      ∀ (a : SimplexCategory) (j : Fin (a.len+1)) (x : v.V),
        (e a).hom.hom (D.lift a (j, ⟨x.val, hc.symm ▸ x.property⟩)) =
          M.poly (v,a) (MvPolynomial.X (j,x) ^ p.val) := exists_slice f N k p v M
  choose c hc F₀ D α e hF hD hα hn hd hm hl using hs
  let F := resolved f N p c hc F₀ hF
  obtain ⟨τ, hτ⟩ := exists_toMarked f N k p F M
  refine ⟨F, τ, fun (v : Chart f) => ?_⟩
  let Φ := PrismTest.rings ((L).structureMap f) Q p ⋙ modules B
  let i : (F₀ v).algebras ⋙ modules B ≅ (Functor.curry.obj (F.functor ⋙ Φ)).obj v :=
    NatIso.ofComponents (fun a => Iso.refl _) fun {a b} θ =>
      (Category.comp_id _).trans ((congrArg (modules B).map
        (resolved_map f N p c hc F₀ hF v θ).symm).trans (Category.id_comp _).symm)
  let i' : (D v).algebras ⋙ modules B ≅ (Functor.curry.obj
      (((Charts.forget f).prod (𝟭 SimplexCategory) ⋙ M.test) ⋙ Φ)).obj v :=
    NatIso.ofComponents (fun a => (modules B).mapIso (e v a)) fun {a b} θ =>
      ((modules B).map_comp _ _).symm.trans ((congrArg (modules B).map (hn v θ)).trans
        ((modules B).map_comp _ _))
  refine quasi_of_iso (Functor.whiskerRight (α v) (modules B)) _ i i' ?_
    (p_comparison (F₀ v) (D v) (hF v) (hD v) (α v) (hα v))
  refine NatTrans.ext (funext fun a => ?_)
  refine ((modules B).map_comp _ _).symm.trans (Eq.trans ?_ (Category.id_comp _).symm)
  exact congrArg (modules B).map (resolved_slice f N k p M c hc F₀ hF τ hτ v (D v) (α v) (hα v)
    (e v) (hd v) (hm v) (hl v) a).symm

end Masullo.ADIV.FibreEval
