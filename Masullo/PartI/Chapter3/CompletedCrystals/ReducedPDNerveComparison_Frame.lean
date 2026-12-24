module

public import Masullo.PartI.Chapter3.CompletedCrystals.ReducedPDNerveComparison_List
public import Masullo.PartI.Chapter3.CompletedCrystals.ReducedPDNerveComparison_Level
import Masullo.PartI.Chapter3.CompletedCrystals.ReducedPDNerveComparison_Frame_Imports

/-! # Reduction of the frame nerve -/

public section
noncomputable section
namespace Masullo.Complete.Crystals
open CategoryTheory Limits Opposite Masullo.ADII Masullo.ADII.Affine ClassicalCech
open Masullo.ADII.Site (Frame)
open Masullo.ADII.Site.Frame Masullo.ADII.Site.Lifting Masullo.ADII.Site.ChartLabels
local notation "Δ" => SimplexCategory
local notation "S" => Polynomial ℤ

namespace PDFrame
variable (F : Frame) (a : Δ)

private def slice :=
  (Functor.curry.obj ((Functor.curry.obj F.diagonalDiagram).obj a)).obj (op (1 : ℕ+))

private theorem equiv :
    ∃ e : (limit (slice F a) : CommRingCat) ≃+* pdCompletion (envelope F.R a.len).object,
      ∀ (x : (limit (slice F a) : CommRingCat)) (i : ℕ+),
        (e x).val i.val = forward F a i (limit.π (slice F a) (op i) x) := by
  choose b hk hv hp he using inverse F a
  let L := pdSystem (envelope F.R a.len).object.dividedPowers
  refine towerEquiv L (slice F a) (forward F a) b hk ?_ he ?_
  · intro i j h x
    let t := (a, op (1 : ℕ+), op j)
    let s := (a, op (1 : ℕ+), op i)
    let g : t ⟶ s := (𝟙 a, 𝟙 _, (homOfLE h).op)
    let p := Ideal.Quotient.factor (L.anti (show i.val ≤ j.val from h))
    suffices u : p.comp (forward F a j) = (forward F a i).comp (F.simplexMap g) from
      RingHom.congr_fun u x
    apply levelExt
    · intro k y
      erw [RingHom.comp_apply, forward_endpoint, Ideal.Quotient.factor_mk, RingHom.comp_apply,
        simplexMap_endpoint, forward_endpoint]
      rfl
    · intro y
      refine (congrArg p (forward_poly F a j y)).trans ?_
      refine Eq.trans (Ideal.Quotient.factor_mk _ _) ?_
      exact ((congrArg (forward F a i) (F.simplexMap_precision_poly a g.2 y)).trans
        (forward_poly F a i y)).symm
  · intro i j h x y hy
    let t := (a, op (1 : ℕ+), op j)
    let s := (a, op (1 : ℕ+), op i)
    let g : t ⟶ s := (𝟙 a, 𝟙 _, (homOfLE ((triple i).trans h)).op)
    let d := Ideal.Quotient.lift (L.level j.val) (b i)
      (le_trans (L.anti (show (3*i).val ≤ j.val from h)) (hk i))
    suffices u : F.simplexMap g = d.comp (forward F a j) from
      (RingHom.congr_fun u x).trans ((congrArg d hy).trans (Ideal.Quotient.lift_mk _ _ _))
    apply levelExt
    · intro k z
      erw [simplexMap_endpoint, RingHom.comp_apply, forward_endpoint]
      exact (hv i k z).symm
    · intro z
      exact (F.simplexMap_precision_poly a g.2 z).trans
        ((hp i z).symm.trans (congrArg d (forward_poly F a j z)).symm)

private theorem reductionEquiv :
    ∃ e : reduction.obj ((DXalg F).obj a) ≃+* pdCompletion (envelope F.R a.len).object,
      ∀ (x : F.completedDiagonal.obj a) (i : ℕ+),
        (e (modOne _ x)).val i.val = forward F a i (F.completedProj a 1 i x) := by
  obtain ⟨e,he⟩ := equiv F a
  obtain ⟨d,hd,_⟩ := F.completedDiagonal_quotient a 1
  have h : (Ideal.span {algebraMap S ((DXalg F).obj a) Masullo.ADII.h} : Ideal (F.completedDiagonal.obj a)) =
      Ideal.span {F.completedDiagonalParameter a} ^ (1 : ℕ+).val := by
    rw [PNat.val_ofNat, pow_one]
    exact congrArg (fun x => Ideal.span {x})
      ((DXalg_scalar F a _).trans (F.completedDiagonalParameter_def a).symm)
  let f := (Ideal.quotEquivOfEq (R := F.completedDiagonal.obj a) h).trans (d.trans e)
  refine ⟨modOneEquiv _ f, fun x i => ?_⟩
  have hx : f (Ideal.Quotient.mk _ x) = e (F.completedPrecisionProjection a 1 x) := by
    erw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk, RingEquiv.trans_apply]
    exact congrArg e (RingHom.congr_fun hd x)
  have hh : limit.π (slice F a) (op i) (F.completedPrecisionProjection a 1 x) =
      F.completedProj a 1 i x := by
    rw [completedPrecisionProjection_def, completedProj_def]
    rfl
  exact (congrArg (fun z : pdCompletion (envelope F.R a.len).object => z.val i.val)
    ((modOneEquiv_mk _ f x).trans hx)).trans
      ((he _ i).trans (congrArg (forward F a i) hh))

/-- Actual order-one reduction, identified at every factorial level. -/
def frameEquiv :
    reduction.obj ((DXalg F).obj a) ≃+* pdCompletion (envelope F.R a.len).object :=
  (reductionEquiv F a).choose

theorem frameEquiv_proj (x : F.completedDiagonal.obj a) (i : ℕ+) :
    (frameEquiv F a (modOne _ x)).val i.val = forward F a i (F.completedProj a 1 i x) :=
  (reductionEquiv F a).choose_spec x i

theorem frameEquiv_vertex (j : Fin (a.len+1)) (x : F.R.obj) :
    frameEquiv F a (modOne _ (F.completedEndpoint a j x)) =
      toPDCompletion _ (vertex F.R j x) := by
  apply pdExt
  intro i
  rw [frameEquiv_proj, completedEndpoint_proj, forward_endpoint]
  rfl

section Naturality
variable (F : Frame) {a b : Δ} (θ : a ⟶ b)

private theorem restrict_natural :
    stageReindex (base F.dim) (coords F.dim) θ.toOrderHom ≫ restrict F b =
      restrict F a ≫ reindex (𝟙 F.R) θ.toOrderHom := by
  unfold restrict
  erw [← Category.assoc, stagePD_natural, Category.assoc, Category.assoc, reindex_comp, reindex_comp,
    Category.id_comp]
  rfl

/-- The map on a finite quotient of the ordinary envelope. -/
@[expose] def finitePD {D E : DividedPowerRing.{0}} (r : D ⟶ E) (n : ℕ) :=
  Ideal.quotientMap _ r.toRingHom (pd_le r.isDPMorphism n)

theorem finitePD_mk {D E : DividedPowerRing.{0}} (r : D ⟶ E) (n : ℕ) (x : D) :
    finitePD r n (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (r x) :=
  Ideal.quotientMap_mk

theorem finitePD_val {D E : DividedPowerRing.{0}} (r : D ⟶ E) (n : ℕ) (x : pdCompletion D) :
    finitePD r n (x.val n) = (pdCompletionFunctor.map r x).val n := by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (x.val n)
  exact (congrArg (finitePD r n) hy.symm).trans
    ((finitePD_mk r n y).trans (pdMap_res r x n y hy.symm).symm)

private theorem rho_natural (n : ℕ+) (x : polyEnvelope F.dim a) :
    Ideal.Quotient.mk (order F b n)
      (restrict F b ((diagonalPresentation F.dim b).fractional.rho (polySimplexMap F.dim θ x))) =
    Ideal.Quotient.mk (order F b n)
      (reindex (𝟙 F.R) θ.toOrderHom
        (restrict F a ((diagonalPresentation F.dim a).fractional.rho x))) := by
  let L := coordLabel F
  let g : listIndex L (b,op n,op n) ⟶ listIndex L (a,op n,op n) := ⟨⟨𝟙 L, le_rfl⟩, θ⟩
  obtain ⟨p, hp, _⟩ := Index.ringMap_spec g
  have hl : Index.Hom.labels g =
      ToricPresentation.blockIndex (e := L.generators.val.card) θ.toOrderHom := by
    funext k
    refine congrArg (fun i => finProdFinEquiv (θ.toOrderHom (finProdFinEquiv.symm k).1, i)) ?_
    exact L.generators.val.equivFin.apply_symm_apply _
  have hmap : ToricPresentation.fractionalMap p = polySimplexMap F.dim θ := by
    apply polySimplexMap_unique
    intro y
    exact (fractionalMap_coeff p y).trans (congrArg (polyCoeff F.dim b)
      (RingHom.congr_fun (hp.trans (congrArg (fun k =>
        (MvPolynomial.rename k (R := S)).toRingHom) hl)) y))
  let r := stageReindex (base F.dim) (coords F.dim) θ.toOrderHom
  have h := fractional_rename (diagonalPresentation F.dim a) (diagonalPresentation F.dim b)
    p _ hp r (by
      intro k
      obtain ⟨⟨j,l⟩,rfl⟩ := finProdFinEquiv.surjective k
      erw [hl, ToricPresentation.blockIndex, Equiv.symm_apply_apply]
      exact stageReindex_variable _ _ _ j l) x n.val
  let z := (diagonalPresentation F.dim a).fractional.rho x
  let v := finitePD (restrict F b) n.val
  refine Eq.trans ?_ ((congrArg v h.symm).trans ((finitePD_mk (restrict F b) n.val (r z)).trans
    (congrArg (Ideal.Quotient.mk (order F b n))
      (ConcreteCategory.congr_hom (restrict_natural F θ) z))))
  erw [hmap]
  exact (finitePD_mk (restrict F b) n.val _).symm

private theorem frame_natural (x : (DXalg F).obj a) :
    frameEquiv F b (modOne _ ((DXalg F).map θ x)) =
      pdCompletionFunctor.map (reindex (𝟙 F.R) θ.toOrderHom) (frameEquiv F a (modOne _ x)) := by
  apply pdExt
  intro n
  let t := (a, op (1 : ℕ+), op n)
  let s := (b, op (1 : ℕ+), op n)
  let g : t ⟶ s := (θ, 𝟙 _)
  let r := reindex (𝟙 F.R) θ.toOrderHom
  have he : (forward F b n).comp (F.simplexMap g) = (finitePD r n.val).comp (forward F a n) := by
    apply levelExt
    · intro j y
      exact ((congrArg (forward F b n) (F.simplexMap_endpoint g j y)).trans
        (forward_endpoint F b n _ _)).trans
        (((congrArg (finitePD r n.val) (forward_endpoint F a n j y)).trans
          ((finitePD_mk r n.val _).trans (congrArg (Ideal.Quotient.mk (order F b n))
            (reindex_vertex (𝟙 F.R) θ.toOrderHom j y)))).symm)
    · intro y
      have hp := (F.simplexMap_poly g (polyResidue F.dim t y)).trans
        (congrArg (F.fromPoly s) (polyQuotientMap_residue F.dim g y))
      exact ((congrArg (forward F b n) hp).trans (forward_poly F b n _)).trans
        ((rho_natural F θ n y).trans
          ((congrArg (finitePD r n.val) (forward_poly F a n y)).trans
            (finitePD_mk r n.val _)).symm)
  exact (frameEquiv_proj F b _ n).trans ((congrArg (forward F b n)
    (F.completedDiagonal_map_proj θ 1 n x)).trans ((RingHom.congr_fun he _).trans
      ((congrArg (finitePD r n.val) (frameEquiv_proj F a x n).symm).trans
        (finitePD_val r n.val _))))

end Naturality
end PDFrame

open PDFrame

/-- Paper: Complete Theorem I.3.4.2.1, p. 96. The reduction of the frame
nerve is the factorially completed ordinary PD nerve of the identity
presentation, with its actual simplicial operators. -/
@[expose] def redFrameIso (F : Frame) : redObj (DXalg F) 1 ≅ PDnerve F.R F.R :=
  NatIso.ofComponents (fun a => (frameEquiv F a).toCommRingCatIso) (by
    intro a b θ
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨z,rfl⟩ := modOne_surjective ((DXalg F).obj a) x
    exact (congrArg (frameEquiv F b) (modOne_map ((DXalg F).map θ) z)).trans
      (frame_natural F θ z))

end Masullo.Complete.Crystals
