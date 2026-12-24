module

public import Masullo.PartI.Chapter3.CompletedCrystals.SquareZeroLifting_Limit
public import Masullo.PartI.Chapter3.CompletedCrystals.SquareZeroLifting_Tower

/-!
# Lifting complete stratifications (Complete I.3.4.2.5)

Lift a presentation idempotent once and retain representatives of the compatible
edges and maps on these projectives. The error equations in `Step.Square` use the
order parameter `h^(s+1)` with zero-based indexing. They solve for the two corrections
simultaneously using the alternating complex of `homCech`. The limit on fixed
presentations gives existence, and `stratLimit_bc` detects equality on
both towers for fullness and faithfulness.
-/

public section
noncomputable section
namespace Masullo.ADII.Site.Lifting
open CategoryTheory ModuleCat Opposite Masullo.Complete.Crystals
open scoped Simplicial
local notation "Δ" => SimplexCategory
local notation "ℙ" => Polynomial ℤ

namespace Step
open Model

section
variable {B D E F : Δ ⥤ CommRingCat.{0}}
  {j : B ⟶ D} {p : B ⟶ E} {r : E ⟶ F} {g : D ⟶ F}
  (S : Square j p r g)

private def source (X : Strat B) (j : B ⟶ D) : Model j ((bc j).obj X) :=
  ofIso X (Iso.refl _)

private theorem edge_image (X : Strat B) :
    S.image (source X j) (source X j) 1 0 X.σ.ε.hom = ((bc p).obj X).σ.ε.hom :=
  change_edge p X

include S in
private theorem ess (he : (bc g).IsEquivalence) : (bc p).EssSurj where
  mem_essImage Y := by
    let M := (bc g).objPreimage ((bc r).obj Y)
    let α : (bc r).obj Y ≅ (bc g).obj M := ((bc g).objObjPreimageIso _).symm
    obtain ⟨P,hP,⟨i⟩⟩ := lift_vertex (S.src.quot 0) (S.src.complete 0) M.M ⟨M.fin,M.proj⟩
    let A : Model j M := ⟨P,hP,i⟩
    let T := ofIso Y α
    obtain ⟨e,a,ie,he',ia,ha⟩ := S.lift_obj A T Y.σ.ε.hom
      ((cocycle _).mp Y.σ.cocycle) (ofIso_residue Y α)
    let X : Strat B := ⟨A.V,A.fp.1,A.fp.2,asIso e,normalize (asIso e) he',
      (cocycle (asIso e)).mpr he'⟩
    let i := asIso a
    refine ⟨X, ⟨Strat.isoMk (X := (bc p).obj X) (Y := Y) i ?_⟩⟩
    exact (sub_eq_zero.mp ha).trans (congrArg (· ≫ pullMap (B := E) 0 a) (change_edge p X))

include S in
private theorem full
    (det : ∀ {X Y : Strat E} (a b : X ⟶ Y),
      (∀ n : ℕ, ∃ c : X.M ⟶ Y.M, S.tgt.x.val 0 ^ n • c = a.hom - b.hom) → a = b) :
    (bc p).Full where
  map_surjective {X Y} l := by
    let A := source X j
    let G := source Y j
    have hl : diff (S.image A A 1 0 X.σ.ε.hom) (S.image G G 1 0 Y.σ.ε.hom) l.hom = 0 := by
      rw [edge_image, edge_image]
      exact sub_eq_zero.mpr l.comm
    obtain ⟨a,ha,ha'⟩ := S.lift_map A G X.σ.ε.hom Y.σ.ε.hom
      (self_residue X j) (self_residue Y j) ((cocycle _).mp X.σ.cocycle)
      ((cocycle _).mp Y.σ.cocycle) l.hom hl
    refine ⟨⟨a,sub_eq_zero.mp ha⟩, (det l _ ?_).symm⟩
    intro n
    cases n with
    | zero => exact ⟨_, by rw [pow_zero, one_smul]⟩
    | succ n =>
      obtain ⟨y, hy⟩ := ha' n
      exact ⟨y, hy.trans (congrArg (l.hom - ·) (S.image₀_eq A G a))⟩

include S in
private theorem orders {X Y : Strat B} (a b : X ⟶ Y) (h : (bc p).map a = (bc p).map b)
    (n : ℕ) : ∃ c : X.M ⟶ Y.M, S.src.x.val 0 ^ n • c = a.hom - b.hom := by
  let A := source X j
  let G := source Y j
  have zero (l : X ⟶ Y) : diff X.σ.ε.hom Y.σ.ε.hom l.hom = 0 :=
    sub_eq_zero.mpr l.comm
  have hd : diff X.σ.ε.hom Y.σ.ε.hom (a.hom - b.hom) = 0 := by
    rw [Square.diff_sub, zero, zero, sub_self]
  have hz : S.image₀ A G (a.hom - b.hom) = 0 := by
    refine (map_sub (S.image₀ A G) a.hom b.hom).trans (sub_eq_zero.mpr ?_)
    exact (S.image₀_eq A G _).trans ((congrArg Strat.Hom.hom h).trans (S.image₀_eq A G _).symm)
  exact S.faith_orders A G _ _ (self_residue X j) (self_residue Y j) _ hd hz n

end

section
variable {C D : Δ ⥤ CommAlgCat.{0} ℙ}

private def reduceMap : forget₂ (CommAlgCat.{0} ℙ) CommRingCat ⟶ reduction where
  app A := CommRingCat.ofHom ((reduction_spec.choose A).inv.hom.comp
    (Ideal.Quotient.mk (Ideal.span {algebraMap ℙ A h})))
  naturality {A B} f := by
    apply (cancel_mono (reduction_spec.choose B).hom).mp
    ext x
    exact (CategoryTheory.congr_fun (reduction_spec.choose B).inv_hom_id
      (Ideal.Quotient.mk _ (f x))).trans (reduction_spec.choose_spec f x).symm

private theorem reduce_quot (A : CommAlgCat.{0} ℙ) :
    Quot (reduceMap.app A).hom (scalar ((CategoryTheory.Functor.const Δ).obj A) ⦋0⦌) := by
  let i := (reduction_spec.choose A).inv
  have hi := (ConcreteCategory.isIso_iff_bijective i).mp inferInstance
  refine ⟨hi.2.comp Ideal.Quotient.mk_surjective, fun x => ?_⟩
  change i (Ideal.Quotient.mk _ x) = 0 ↔ algebraMap ℙ A h ∣ x
  have hz (y : A ⧸ Ideal.span {algebraMap ℙ A h}) : i y = 0 ↔ y = 0 :=
    ⟨fun hy => hi.1 (hy.trans (map_zero i.hom).symm), fun hy => hy ▸ map_zero i.hom⟩
  exact (hz _).trans (Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton)

private def adic (hc : CompleteRegular C) : Adic (CategoryTheory.Functor.whiskerLeft C reduceMap) where
  x := {
    val n := scalar C ⦋n⦌
    natural θ := (C.map θ).hom.commutes h }
  quot n := reduce_quot (C.obj ⦋n⦌)
  reg n := (hc ⦋n⦌).2
  complete n := (hc ⦋n⦌).1

private def squareOf (f : C ⟶ D) (hc : CompleteRegular C) (hd : CompleteRegular D)
    (hh : H012 (red f 1)) : Square (CategoryTheory.Functor.whiskerLeft C reduceMap)
      (u f) (CategoryTheory.Functor.whiskerLeft D reduceMap) (red f 1) where
  src := adic hc
  tgt := adic hd
  comm := NatTrans.ext (funext fun i => (reduceMap.naturality (f.app i)).symm)
  param n := (f.app ⦋n⦌).hom.commutes h
  hh := hh

private theorem faithful (f : C ⟶ D) (hc : CompleteRegular C) (hd : CompleteRegular D)
    (hh : H012 (red f 1)) : (bc (u f)).Faithful where
  map_injective {_ _} {a b} hab := power_ext hc a b (orders (squareOf f hc hd hh) a b hab)

end
end Step

variable {C D : Δ ⥤ CommAlgCat.{0} ℙ} (f : C ⟶ D)

/-- Paper: Complete Lemma I.3.4.2.5, pp. 95–96. Extension of normalized
stratifications is an equivalence under the reduced equivalence and the three
cohomology tests. -/
theorem lift_strat (hc : CompleteRegular C) (hd : CompleteRegular D)
    (he : (bc (red f 1)).IsEquivalence) (hh : H012 (red f 1)) :
    (bc (u f)).IsEquivalence where
  faithful := Step.faithful f hc hd hh
  full := Step.full (Step.squareOf f hc hd hh) (fun a b h => Step.power_ext hd a b h)
  essSurj := Step.ess (Step.squareOf f hc hd hh) he

/-- Paper: Complete Lemma I.3.4.2.5, pp. 95–96. The cartesian-module
formulation, with the specified extensions from `DescentLifting`. -/
theorem lift_descent_of_strat (hc : CompleteRegular C) (hd : CompleteRegular D)
    (P : Extension (CategoryTheory.Functor.whiskerLeft (opOpEquivalence Δ).functor
      (CategoryTheory.Functor.whiskerRight f (forget₂ _ CommRingCat))))
    (P₀ : Extension (CategoryTheory.Functor.whiskerLeft (opOpEquivalence Δ).functor
      (CategoryTheory.Functor.whiskerRight f reduction)))
    (he : P₀.push.IsEquivalence) (hh : LowDegrees P₀) : P.push.IsEquivalence :=
  (bc_isEquivalence_iff (u f) P).mp (lift_strat f hc hd
    ((bc_isEquivalence_iff (red f 1) P₀).mpr he) ((lowDegrees_iff (red f 1) P₀).mp hh))

end Masullo.ADII.Site.Lifting
