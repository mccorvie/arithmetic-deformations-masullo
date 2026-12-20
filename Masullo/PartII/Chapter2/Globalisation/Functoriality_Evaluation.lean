module

public import Masullo.PartII.Chapter2.Globalisation.CrystallineDiagram
public import Masullo.PartII.Chapter2.Globalisation.Functoriality_PD
import Masullo.GeneralBases.Completion
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.UncompletedCofinality.EstimateFlat
import Masullo.PartII.Chapter1.Factorial.GlobalPrismSupplements.UncompletedFibre

/-! # Evaluation of the PD nerve on thickenings

For each bounded thickening the map to its own factorial completion is
invertible. A tuple of lifts of the generators therefore evaluates the
completed PD envelope in the ring of the thickening. The evaluation is
functorial in the lifts, the target, and the variables.
-/

public section
noncomputable section
namespace Masullo.PartII.Chapter2.FactorialNerve

open CategoryTheory Crystalline MvPolynomial
open ADIV.AllOrders (envelopeHom_exists isDPMorphism_botDPRing)
open scoped Simplicial

universe u
variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A}
local notation "B" => (A ⧸ G.I)
variable {V W : Presentation (A ⧸ G.I)} {a b : SimplexCategory}

section Bounded

variable {R : CommAlgCat.{u} (A ⧸ G.I)}

private theorem complete (T : Thickening R) :
    Function.Bijective (pdSystem T.D.B.dividedPowers).of := by
  obtain ⟨m, n, h⟩ := T.D.bounded
  exact System.bijective_of_bot _ (max m.val n.val)
    (factorial_smul_pdFiltration_eq_bot _ m.pos n.pos h)

private def uncomplete (T : Thickening R) : (pdSystem T.D.B.dividedPowers).limit →+* T.D.B :=
  (RingEquiv.ofBijective _ (complete T)).symm.toRingHom

private theorem uncomplete_of (T : Thickening R) (x : T.D.B) :
    uncomplete T ((pdSystem T.D.B.dividedPowers).of x) = x :=
  (RingEquiv.ofBijective _ (complete T)).symm_apply_apply x

private theorem pd_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    {I : Ideal R} {J : Ideal S} {K : Ideal T}
    {δ : DividedPowers I} {ε : DividedPowers J} {γ : DividedPowers K}
    {f : R →+* S} {g : S →+* T} {h : R →+* T}
    (hf : δ.IsDPMorphism ε f) (hg : ε.IsDPMorphism γ g) (hh : δ.IsDPMorphism γ h)
    (he : g.comp f = h) (x : (pdSystem δ).limit) :
    pdMap hg (pdMap hf x) = pdMap hh x := by
  subst h
  apply Subtype.ext
  funext n
  change Ideal.quotientMap _ g (pd_le hg n)
    (Ideal.quotientMap _ f (pd_le hf n) (x.val n)) =
    Ideal.quotientMap _ (g.comp f) (pd_le hh n) (x.val n)
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← hz]
  rfl

private theorem uncomplete_natural {R' : CommAlgCat.{u} B}
    (T : Thickening R) (T' : Thickening R')
    (g : T.D.B →+* T'.D.B)
    (hg : T.D.B.dividedPowers.IsDPMorphism T'.D.B.dividedPowers g)
    (x : (pdSystem T.D.B.dividedPowers).limit) :
    g (uncomplete T x) = uncomplete T' (pdMap hg x) := by
  obtain ⟨z, rfl⟩ := (complete T).surjective x
  rw [uncomplete_of, pdMap_of, uncomplete_of]

end Bounded

local notation "P(" V "," a ")" => MvPolynomial (Presentation.Variables (G := G) V (SimplexCategory.len a)) B
local notation "F(" V "," a ")" => chart (G := G) V (SimplexCategory.len a)
local notation "D(" V "," a ")" => ADIV.AllOrders.Presentation.pdEnvelope (chart (G := G) V (SimplexCategory.len a))

/-- One lift of each generator at each vertex into a common thickening. -/
structure Tuple (V : Presentation B) (a : SimplexCategory) (T : Thickening V.R.ring) where
  val : V.Variables a.len → T.D.B
  aug (i : V.Variables a.len) : T.D.augmentation (val i) = T.point.hom i.2.val

namespace Tuple

variable {T : Thickening V.R.ring} {T' : Thickening W.R.ring}

private theorem lifts (t : Tuple V a T) :
    ∃ e : (D(V,a)).object →+* T.D.B,
      e.comp (D(V,a)).algebraMap.toRingHom = (aeval (R := B) t.val).toRingHom ∧
      (D(V,a)).object.dividedPowers.IsDPMorphism T.D.B.dividedPowers e := by
  apply envelopeHom_exists _ _ _ _ (isDPMorphism_botDPRing _ _)
  have he : T.D.augmentation.toRingHom.comp (aeval (R := B) t.val).toRingHom =
      T.point.hom.toRingHom.comp (F(V,a)).baseEval := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun j => ?_)
    · change T.D.augmentation (aeval (R := B) t.val (C r)) =
        T.point.hom (aeval (F(V,a)).gen (C r))
      rw [aeval_C, aeval_C]
      exact (T.D.augmentation.commutes r).trans (T.point.hom.commutes r).symm
    · change T.D.augmentation (aeval (R := B) t.val (X j)) =
        T.point.hom (aeval (F(V,a)).gen (X j))
      rw [aeval_X, aeval_X]
      exact t.aug j
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  rw [← T.D.ker_eq]
  exact RingHom.mem_ker.mpr ((RingHom.congr_fun he x).trans
    ((congrArg T.point.hom (RingHom.mem_ker.mp hx)).trans (map_zero _)))

/-- Substitution on the PD envelope before completion. -/
def raw (t : Tuple V a T) : (D(V,a)).object →+* T.D.B := t.lifts.choose


/-- The evaluation on the uncompleted envelope preserves divided powers. -/
theorem raw_pd (t : Tuple V a T) :
    (D(V,a)).object.dividedPowers.IsDPMorphism T.D.B.dividedPowers t.raw :=
  t.lifts.choose_spec.2

/-- On polynomials the evaluation is substitution of the tuple. -/
theorem raw_poly (t : Tuple V a T) (p : P(V,a)) :
    t.raw ((D(V,a)).algebraMap.toRingHom p) = aeval (R := B) t.val p :=
  RingHom.congr_fun t.lifts.choose_spec.1 p

/-- Uniqueness on the envelope reduces to the values on the polynomial ring. -/
theorem raw_unique (t : Tuple V a T) (e : (D(V,a)).object →+* T.D.B)
    (he : (D(V,a)).object.dividedPowers.IsDPMorphism T.D.B.dividedPowers e)
    (hp : ∀ p, e ((D(V,a)).algebraMap.toRingHom p) = aeval (R := B) t.val p) :
    e = t.raw := by
  have h : e.comp (D(V,a)).algebraMap.toRingHom = t.raw.comp (D(V,a)).algebraMap.toRingHom :=
    RingHom.ext (fun p => (hp p).trans (t.raw_poly p).symm)
  refine congrArg DividedPowers.DPMorphism.toRingHom
    (envelopeHom_ext _ _ (.mk' he) (.mk' t.raw_pd) ?_ h)
  have hcomp : e.comp (D(V,a)).structureMap.toRingHom = t.raw.comp (D(V,a)).structureMap.toRingHom := by
    rw [← (D(V,a)).algebraMap_comp, ← RingHom.comp_assoc, ← RingHom.comp_assoc, h]
  apply DividedPowers.DPMorphism.ext
  funext x
  exact DFunLike.congr_fun hcomp x

/-- The substitution fixes base scalars. -/
theorem raw_alg (t : Tuple V a T) (r : B) :
    t.raw ((D(V,a)).structureMap.toRingHom r) = algebraMap B T.D.B r :=
  (congrArg t.raw (RingHom.congr_fun (D(V,a)).algebraMap_comp r).symm).trans
    ((RingHom.congr_fun t.lifts.choose_spec.1 (C r)).trans (aeval_C _ _))

private def evaluation (t : Tuple V a T) : term V a ⟶ T.functions := by
  letI := (F(V,a)).pdLimitAlgebra
  let e := (uncomplete T).comp (pdMap t.lifts.choose_spec.2)
  refine CommAlgCat.ofHom { e with commutes' := fun r => ?_ }
  exact (congrArg (uncomplete T) (pdMap_of t.lifts.choose_spec.2
    ((D(V,a)).structureMap.toRingHom r))).trans ((uncomplete_of T _).trans (t.raw_alg r))

/-- Evaluate a completed PD function on a tuple in the thickening. -/
def eval (t : Tuple V a T) : ((diagram G).obj V).obj a ⟶ T.functions :=
  (coord V a).hom ≫ t.evaluation



/-- If a factorial level vanishes on the target, it suffices to know the
input at that level. -/
theorem eval_bound (t : Tuple V a T) (N : ℕ)
    (h : (pdSystem T.D.B.dividedPowers).level N = ⊥)
    (x : ((diagram G).obj V).obj a) (d : (D(V,a)).object)
    (hd : Ideal.Quotient.mk ((F(V,a)).pdLevels.level N) d =
      (show (F(V,a)).pdLevels.limit from (coord V a).hom.hom x).val N) :
    t.eval.hom x = t.raw d := by
  let y : (F(V,a)).pdLevels.limit := (coord V a).hom.hom x
  let z := pdMap t.raw_pd y
  have hN : z.val N = Ideal.Quotient.mk _ (t.raw d) := by
    change Ideal.quotientMap _ t.raw (pd_le t.raw_pd N) (y.val N) = _
    rw [show y.val N = _ from hd.symm]
    rfl
  obtain ⟨b,hb⟩ := (complete T).surjective z
  rw [← hb] at hN
  change Ideal.Quotient.mk _ b = _ at hN
  rw [Ideal.Quotient.eq, h, Ideal.mem_bot, sub_eq_zero] at hN
  exact (congrArg (uncomplete T) hb.symm).trans ((uncomplete_of T _).trans hN)

private theorem raw_natural (t : Tuple V a T) (t' : Tuple W b T')
    (g : V ⟶ W) (θ : a ⟶ b) (f : T.functions ⟶ T'.functions)
    (hf : T.D.B.dividedPowers.IsDPMorphism T'.D.B.dividedPowers f.hom.toRingHom)
    (he : ∀ i, f.hom (t.val i) = t'.val (Presentation.substitute g θ i)) :
    f.hom.toRingHom.comp t.raw = t'.raw.comp (substitution g θ).pdMap := by
  let s := substitution g θ
  have h : (f.hom.toRingHom.comp t.raw).comp (D(V,a)).algebraMap.toRingHom =
      (t'.raw.comp s.pdMap).comp (D(V,a)).algebraMap.toRingHom := by
    have h₁ : t.raw.comp (D(V,a)).algebraMap.toRingHom = (aeval (R := B) t.val).toRingHom :=
      t.lifts.choose_spec.1
    have h₂ : t'.raw.comp (D(W,b)).algebraMap.toRingHom = (aeval (R := B) t'.val).toRingHom :=
      t'.lifts.choose_spec.1
    erw [RingHom.comp_assoc _ t.raw f.hom.toRingHom, h₁, RingHom.comp_assoc, s.pdMap_comp_algebraMap, ← RingHom.comp_assoc,
      h₂]
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · change f.hom (aeval (R := B) t.val (C r)) = aeval (R := B) t'.val (s.reducedHom (C r))
      erw [s.reducedHom_C r, aeval_C, aeval_C]
      exact f.hom.commutes r
    · change f.hom (aeval (R := B) t.val (X i)) =
        aeval (R := B) t'.val ((substitution g θ).reducedHom (X i))
      rw [sub_X, aeval_X, aeval_X]
      exact he i
  have h₁ := hf.comp _ t.lifts.choose_spec.2
  have h₂ := t'.lifts.choose_spec.2.comp _ s.pdMap_isDPMorphism
  refine congrArg DividedPowers.DPMorphism.toRingHom
    (envelopeHom_ext _ _ (.mk' h₁) (.mk' h₂) ?_ h)
  have hcomp : (f.hom.toRingHom.comp t.raw).comp (D(V,a)).structureMap.toRingHom =
      (t'.raw.comp s.pdMap).comp (D(V,a)).structureMap.toRingHom := by
    rw [← (D(V,a)).algebraMap_comp, ← RingHom.comp_assoc, ← RingHom.comp_assoc, h]
    rfl
  apply DividedPowers.DPMorphism.ext
  funext x
  exact DFunLike.congr_fun hcomp x

private theorem evaluation_natural (t : Tuple V a T) (t' : Tuple W b T')
    (g : V ⟶ W) (θ : a ⟶ b) (f : T.functions ⟶ T'.functions)
    (hf : T.D.B.dividedPowers.IsDPMorphism T'.D.B.dividedPowers f.hom.toRingHom)
    (he : ∀ i, f.hom (t.val i) = t'.val (Presentation.substitute g θ i)) :
    letI := (F(V,a)).pdLimitAlgebra
    letI := (F(W,b)).pdLimitAlgebra
    CommAlgCat.ofHom (substitution g θ).pdLimitMap ≫ t'.evaluation = t.evaluation ≫ f := by
  let := (F(V,a)).pdLimitAlgebra
  let := (F(W,b)).pdLimitAlgebra
  let h := hf.comp _ t.lifts.choose_spec.2
  refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
  have ha := pd_comp (substitution g θ).pdMap_isDPMorphism t'.lifts.choose_spec.2 h
    (t.raw_natural t' g θ f hf he).symm x
  have hb := pd_comp t.lifts.choose_spec.2 hf h rfl x
  exact (congrArg (uncomplete T') (ha.trans hb.symm)).trans
    (uncomplete_natural T T' _ hf _).symm

/-- Evaluation commutes with a simultaneous change of simplex, labels and target. -/
theorem eval_natural (t : Tuple V a T) (t' : Tuple W b T')
    (g : V ⟶ W) (θ : a ⟶ b) (f : T.functions ⟶ T'.functions)
    (hf : T.D.B.dividedPowers.IsDPMorphism T'.D.B.dividedPowers f.hom.toRingHom)
    (he : ∀ i, f.hom (t.val i) = t'.val (Presentation.substitute g θ i)) :
    ((diagram G).map g).app a ≫ ((diagram G).obj W).map θ ≫ t'.eval = t.eval ≫ f := by
  let := (F(V,a)).pdLimitAlgebra
  let := (F(W,b)).pdLimitAlgebra
  erw [eval, eval, ← Category.assoc _ (coord W b).hom, ← Category.assoc, coord_map,
    Category.assoc, evaluation_natural t t' g θ f hf he, Category.assoc]

end Tuple


open Thickening

/-- A set-theoretic lift of each generator through the augmentation. -/
def chosen (T : Thickening V.R.ring) (v : V.V) : T.D.B :=
  (T.D.surjective (T.point.hom v.val)).choose

/-- Each chosen lift has the required reduction. -/
theorem chosen_aug (T : Thickening V.R.ring) (v : V.V) :
    T.D.augmentation (chosen (V := V) T v) = T.point.hom v.val :=
  (T.D.surjective (T.point.hom v.val)).choose_spec

/-- The structure arrow to the last vertex. -/
@[expose] def leg (σ : ComposableArrows (Thickening V.R.ring) a.len) (i : Fin (a.len+1)) :
    σ.obj i ⟶ σ.obj (Fin.last a.len) :=
  σ.map (homOfLE (Fin.le_last i))

/-- A lift at each vertex, carried to the last object of the chain. -/
@[expose] def chainTuple (V : Presentation B) (a : SimplexCategory)
    (σ : ComposableArrows (Thickening V.R.ring) a.len) :
    Tuple V a (σ.obj (Fin.last a.len)) where
  val i := (leg (a := a) σ i.1).ring (chosen (V := V) (σ.obj i.1) i.2)
  aug i := by
    let f := leg (a := a) σ i.1
    exact (f.aug _).trans
      ((congrArg f.base.hom (chosen_aug (V := V) (σ.obj i.1) i.2)).trans
        (ConcreteCategory.congr_hom f.under i.2.val))

/-- Evaluate on all chains simultaneously. -/
@[expose] def onChains (V : Presentation B) (a : SimplexCategory) :
    ((diagram G).obj V).obj a →ₐ[B] (chainAlgebras V.R.ring).obj a :=
  AlgHom.pi fun σ => (chainTuple V a σ).eval.hom

/-- Evaluation commutes with cofaces and codegeneracies. -/
theorem onChains_simplex (V : Presentation B) (θ : a ⟶ b) (x : ((diagram G).obj V).obj a) :
    onChains V b ((((diagram G).obj V).map θ).hom x) =
      ((chainAlgebras V.R.ring).map θ).hom (onChains V a x) := by
  funext σ
  let f := chainLast θ σ
  have h := Tuple.eval_natural (chainTuple V a (chainMap θ σ)) (chainTuple V b σ)
    (𝟙 V) θ (Hom.functions f) f.pd (fun i => by
      have he : leg (a := a) (chainMap θ σ) i.1 ≫ f =
          leg (a := b) σ (θ.toOrderHom i.1) :=
        (σ.map_comp (homOfLE _) (homOfLE _)).symm
      exact congrArg (fun m => (Hom.functions m).hom
        (chosen (V := V) (σ.obj (θ.toOrderHom i.1)) i.2)) he)
  rw [(diagram G).map_id, NatTrans.id_app, Category.id_comp] at h
  exact ConcreteCategory.congr_hom h x

/-- The lifts of generators use only the augmentation and the values of the
generators. They are therefore the same lifts on restricting a thickening. -/
theorem onChains_labels (g : V ⟶ W) (a : SimplexCategory)
    (x : ((diagram G).obj V).obj a) :
    onChains W a ((((diagram G).map g).app a).hom x) =
      ((chainPullback ((SmoothAlgebra.toAlgebra B).map g.base)).app a).hom
        (onChains V a x) := by
  funext σ
  let r := (SmoothAlgebra.toAlgebra B).map g.base
  let T := σ.obj (Fin.last a.len)
  have h := Tuple.eval_natural (chainTuple V a (σ ⋙ restrict r)) (chainTuple W a σ)
    g (𝟙 a) (𝟙 T.functions)
    (DividedPowers.DPMorphism.id T.D.B.dividedPowers).isDPMorphism (fun _ => rfl)
  rw [((diagram G).obj W).map_id, Category.id_comp] at h
  exact ConcreteCategory.congr_hom h x

end Masullo.PartII.Chapter2.FactorialNerve
