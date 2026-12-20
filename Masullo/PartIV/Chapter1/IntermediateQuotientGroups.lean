module

public import Masullo.PartIV.Chapter1.IntermediateQuotientCovers
import Masullo.PartIV.Chapter1.IntermediateQuotientGroups_Imports

/-! Complete §IV.1.8 (2026-12-13), the two actions on the same disc, pp. 397–400.

For the comparison of loops we use maps of covers depending on a finite
global scalar parameter. On restrictions of continuous covers these maps
descend to a finite local parameter by density. Every discrete cover admitting
a lift on a finite-index subgroup is a retract, via such maps, of the
restriction of an induced continuous cover. This gives the inverse on loops
directly, keeping the valuation coordinate throughout.
-/

public section

noncomputable section

namespace Masullo.PartIV.Chapter1.IntermediateQuotient

open Masullo.ADIII NumberField IsDedekindDomain CategoryTheory LocalCompletion
open LocalGlobalComparison ScalarGlobalCFT
open scoped CategoryTheory.PreGaloisCategory

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
  {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c} {D : Place g}

local notation "E" => D.v.adicCompletion F
local notation "K" => D.w.w.adicCompletion H
local notation "V" => D.w.w.adicCompletionIntegers H
local notation "k" => IsLocalRing.ResidueField V
local notation "GE" => Gal(AlgebraicClosure E / E)
local notation "GK" => Gal(AlgebraicClosure K / K)
local notation "Gk" => Gal(AlgebraicClosure k / k)
local notation "Dhat" => ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of Fˣ)
local notation "Ehat" => Hat Eˣ

section Pullback

variable {P Q R : Type*} [Group P] [Group Q] [Group R]

/-- Paper: Complete (IV.1.8.1.2), p. 398. The subgroup of matching pairs.
It carries the subspace topology of the product whenever the factors are topological. -/
@[expose] def matching (f : P →* R) (h : Q →* R) : Subgroup (P × Q) :=
  (f.comp (MonoidHom.fst P Q)).eqLocus (h.comp (MonoidHom.snd P Q))

/-- Paper: Complete (IV.1.8.1.2), p. 398. Membership tests equality of the two images. -/
theorem mem_matching (f : P →* R) (h : Q →* R) (x : P × Q) :
    x ∈ matching f h ↔ f x.1 = h x.2 := Iff.rfl

end Pullback

/-- Paper: Complete (IV.1.8.1.1), p. 397, and Remark IV.1.8.4.2, p. 400.
The four bases in printed order, followed by the geometric closed base. -/
inductive Locus
  | geom
  | arith
  | disc
  | closed
  | bar

variable {A : ClosureData D} (p : Points M A)

/-- Paper: Complete (IV.1.8.1.1), p. 397. Y uses the chosen completed
coefficient rings, including the characteristic-p puncture on the special bases. -/
@[expose] def base (A : ClosureData D) : Locus → Base D
  | .geom => geometric A
  | .arith => generic D
  | .disc => integral D
  | .closed => special D
  | .bar => geometricSpecial D

/-- Paper: Complete Theorem IV.1.8.1.1, p. 398. Compatible base points for
Z(Y), used on W(Y) by forgetting continuity at that identical test. -/
@[expose] def point : (i : Locus) → Point M ⟨base A i, ⊤⟩
  | .geom => p.pc
  | .arith => p.pc.over (cToη A)
  | .disc => closedPoint p
  | .closed => p.pb.over (barToS D)
  | .bar => p.pb

/-- Paper: Complete IV.1.8.1, p. 397. Restriction of a local loop to
the integral quotient, including the path in Points for generic fibres. -/
@[expose] def toIntegral : (i : Locus) → Aut (point p i).fiber →ₜ* Aut p.integralFiber
  | .geom => p.fromη.comp p.fromC
  | .arith => p.fromη
  | .disc => ContinuousMonoidHom.id _
  | .closed => p.fromS
  | .bar => p.fromS.comp p.fromBar

variable (i : Locus)

/-- Paper: Complete IV.1.8.1, p. 397. θ_Y on P(Y) = Aut of the continuous
fibre functor, by the integral scalar torsors of §IV.1.7. -/
@[expose] def thetaY : Aut (point p i).fiber →ₜ* Ehat :=
  (theta p).comp (toIntegral p i)

/-- Paper: Complete (IV.1.8.1.2) (iv:intergroup), p. 398. Exactly the
pairs agreeing on every continuous finite quotient of Eˣ. -/
@[expose] def middle : Subgroup (Aut (point p i).fiber × Dhat) :=
  matching (thetaY p i).toMonoidHom (lambdaV F D.v).toMonoidHom

/-- Paper: Complete (IV.1.8.1.2), p. 398. The single compatibility equation on pairs. -/
theorem mem_middle (x : Aut (point p i).fiber × Dhat) :
    x ∈ middle p i ↔ thetaY p i x.1 = lambdaV F D.v x.2 :=
  mem_matching _ _ x

section

open ProfiniteGrp.ProfiniteCompletion

local notation "LocalIndex" => {N : OpenNormalSubgroup Eˣ // N.toSubgroup.FiniteIndex}
local notation "GlobalIndex" => FiniteIndexNormalSubgroup (GrpCat.of Fˣ)
local notation "incl" => (Units.map (algebraMap F E) : Fˣ →* Eˣ)

-- Density identifies a finite continuous quotient with the quotient by
-- the kernel of the same permutation action on the global scalars.
private def scalarIndex (N : LocalIndex) : GlobalIndex := by
  letI := N.property
  let f := (QuotientGroup.mk' N.val.toSubgroup).comp incl
  exact ⟨f.ker, inferInstance, Subgroup.finiteIndex_ker f⟩

private def scalarQuotient (N : LocalIndex) :
    (Fˣ ⧸ (scalarIndex N).toSubgroup) ≃* (Eˣ ⧸ N.val.toSubgroup) := by
  letI := QuotientGroup.discreteTopology N.val.isOpen'
  have hι : DenseRange incl := D.density.1
  let q := QuotientGroup.mk' N.val.toSubgroup
  have hd : DenseRange (q ∘ incl) :=
    (QuotientGroup.mk'_surjective _).denseRange.comp hι QuotientGroup.continuous_mk
  refine QuotientGroup.quotientKerEquivOfSurjective (φ := q.comp incl) (fun x ↦ ?_)
  obtain ⟨d, hd⟩ := hd.exists_mem_open (isOpen_discrete {x}) (Set.singleton_nonempty x)
  exact ⟨d, Set.mem_singleton_iff.mp hd⟩

private theorem scalarQuotient_mk (N : LocalIndex) (d : Fˣ) :
    scalarQuotient N (QuotientGroup.mk d) = QuotientGroup.mk (incl d) := rfl

private theorem lambdaV_coordinate (N : LocalIndex) (x : Dhat) :
    (lambdaV F D.v x).val N = scalarQuotient N (x.val (scalarIndex N)) := by
  let := QuotientGroup.discreteTopology N.val.isOpen'
  let instQuotient : TopologicalSpace (Fˣ ⧸ (scalarIndex N).toSubgroup) := ⊥
  let : DiscreteTopology (Fˣ ⧸ (scalarIndex N).toSubgroup) := ⟨rfl⟩
  have hc : Continuous (fun x : Ehat ↦ x.val N) :=
    (continuous_apply N).comp continuous_subtypeVal
  have he := (ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of Fˣ)).equalizer
    (hc.comp (lambdaV F D.v).continuous)
    ((continuous_of_discreteTopology (f := scalarQuotient N)).comp
      (TauCeti.ProfiniteCompletion.continuous_coordinateHom Fˣ (scalarIndex N)))
    (funext fun d ↦ by
      show (lambdaV F D.v (etaFn (GrpCat.of Fˣ) d)).val N =
        scalarQuotient N (TauCeti.ProfiniteCompletion.coordinateHom Fˣ (scalarIndex N)
          (etaFn (GrpCat.of Fˣ) d))
      rw [lambdaV_apply, TauCeti.ProfiniteCompletion.coordinateHom_etaFn, scalarQuotient_mk]
      rfl)
  exact (congrFun he x).trans
    (congrArg (scalarQuotient N) (TauCeti.ProfiniteCompletion.coordinateHom_apply Fˣ _ x))

-- Reindex before changing the coefficient test, so both function algebras
-- are constructed over the same test ring.
private def scalarSplit {N : LocalIndex} (R : ScalarCover M N) (T : X M (integral D)) :
    (R.Y.alg T).obj ≃ₐ[T.test.carrier] (Fˣ ⧸ (scalarIndex N).toSubgroup → T.test.carrier) :=
  (R.split T).trans (AlgEquiv.piCongrLeft' T.test.carrier
    (fun _ : Eˣ ⧸ N.val.toSubgroup ↦ T.test.carrier) (scalarQuotient N).symm.toEquiv)

private def restrictScalar {B : Base D} (j : Map ⟨B, ⊤⟩ (Z D)) {N : LocalIndex}
    (R : ScalarCover M N) : Regular M B (scalarIndex N) where
  Y := ((j.restrict M) ⋙ right M B).obj R.Y
  split U := scalarSplit R (j.onTest ((denseMap B).onTest U))
  diagonal := by
    intro U T a d hd t r
    have ha : incl d.d = a.a := congrArg LocalCompletion.Arrow.a hd
    show R.split _ (R.Y.pull (j.onArrow ((denseMap B).onArrow a)) t) (scalarQuotient N r) =
      a.φ.toRingHom (R.split _ t (scalarQuotient N (QuotientGroup.mk d.d * r)))
    rw [map_mul, scalarQuotient_mk, ha]
    exact R.diagonal (j.onArrow ((denseMap B).onArrow a)) t (scalarQuotient N r)

-- Right translations commute with the left diagonal action on the sheets.
private def scalarTranslation {N : LocalIndex} (R : ScalarCover M N)
    (a : Eˣ ⧸ N.val.toSubgroup) : R.Y ⟶ R.Y := by
  let app (U : X M (integral D)) :=
    (R.split U).symm.toAlgHom.comp (AlgHom.pi fun r ↦
      (Pi.evalAlgHom U.test.carrier (fun _ ↦ U.test.carrier) (r * a)).comp (R.split U).toAlgHom)
  have he (U : X M (integral D)) (t : (R.Y.alg U).obj) (r : Eˣ ⧸ N.val.toSubgroup) :
      R.split U (app U t) r = R.split U t (r * a) :=
    congrFun ((R.split U).apply_symm_apply _) r
  refine ⟨app, fun {U T} f t ↦ ?_⟩
  apply (R.split T).injective
  funext r
  calc
    _ = R.split T (R.Y.pull f t) (r * a) := he T _ r
    _ = f.φ.toRingHom (R.split U t (QuotientGroup.mk f.a * (r * a))) := R.diagonal f t _
    _ = f.φ.toRingHom (R.split U (app U t) (QuotientGroup.mk f.a * r)) := by
      rw [he U, mul_assoc]
    _ = _ := (R.diagonal f (app U t) r).symm

private theorem scalarTranslation_split {N : LocalIndex} (R : ScalarCover M N)
    (a r : Eˣ ⧸ N.val.toSubgroup) (U : X M (integral D)) (t : (R.Y.alg U).obj) :
    R.split U ((scalarTranslation R a).app U t) r = R.split U t (r * a) :=
  calc
    _ = R.split U ((R.split U).symm (fun s ↦ R.split U t (s * a))) r := rfl
    _ = _ := congrFun ((R.split U).apply_symm_apply _) r

private theorem has_sheet {B : Base D} (z : Point M ⟨B, ⊤⟩) {N : GlobalIndex}
    (R : Regular M B N) (x : (fiber z).obj R.Y) : ∃ r, Sheet z R x r := by
  let f : (R.Y.alg z.x).obj →ₐ[z.x.test.carrier] z.Ω := x
  let h := f.comp (R.split z.x).symm.toAlgHom
  let P : PrimeSpectrum (Fˣ ⧸ N.toSubgroup → z.x.test.carrier) :=
    ⟨RingHom.ker h, RingHom.ker_isPrime h⟩
  obtain ⟨r, Q, hQ⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq P
  refine ⟨r, fun t ↦ ?_⟩
  let v := R.split z.x t
  have hv : v - algebraMap z.x.test.carrier _ (v r) ∈ P.asIdeal := by
    rw [← hQ]
    show (Pi.evalRingHom (fun _ ↦ z.x.test.carrier) r)
      (v - algebraMap z.x.test.carrier _ (v r)) ∈ Q.asIdeal
    rw [map_sub]
    exact (sub_self (v r)).symm ▸ Q.asIdeal.zero_mem
  have hh : h (v - algebraMap z.x.test.carrier _ (v r)) = 0 := hv
  simp only [map_sub, h.commutes, sub_eq_zero] at hh
  simpa only [h, v, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    AlgEquiv.symm_apply_apply] using hh

private theorem sheet_label_injective {B : Base D} (z : Point M ⟨B, ⊤⟩)
    {N : GlobalIndex} (R : Regular M B N) {x : (fiber z).obj R.Y}
    {r s : Fˣ ⧸ N.toSubgroup} (hr : Sheet z R x r) (hs : Sheet z R x s) : r = s := by
  classical
  by_contra h
  let t := (R.split z.x).symm (Pi.single r 1)
  have he := (hr t).symm.trans (hs t)
  simp only [t, AlgEquiv.apply_symm_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm h),
    map_one, map_zero] at he
  exact one_ne_zero he

private theorem induced_through_path {J L : Type 1} [Category.{1} J] [Category.{1} L]
    {Φ : J ⥤ FintypeCat.{0}} {Ψ : L ⥤ FintypeCat.{0}} (T : J ⥤ L)
    (α : Φ ≅ T ⋙ Ψ) (γ : Aut Ψ) (Y : J) (x : Φ.obj Y) :
    α.hom.app Y ((induced T α γ).asIso.hom.app Y x) =
      γ.asIso.hom.app (T.obj Y) (α.hom.app Y x) := by
  have he : (induced T α γ).asIso.hom ≫ α.hom =
      α.hom ≫ (Functor.isoWhiskerLeft T γ.asIso).hom := by
    rw [induced_apply]
    show (α.hom ≫ (Functor.isoWhiskerLeft T γ.asIso).hom ≫ α.inv) ≫ α.hom = _
    simp only [Category.assoc, α.inv_hom_id, Category.comp_id]
  simpa only [NatTrans.comp_app, FintypeCat.comp_apply, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app] using congrArg (fun f : Φ ⟶ T ⋙ Ψ ↦ f.app Y x) he

-- On every point of the scalar torsor a local loop acts by the same
-- translation. This formulation also handles paths that move sheet 1.
private theorem path_translation {B : Base D} (j : Map ⟨B, ⊤⟩ (Z D))
    (z : Point M ⟨B, ⊤⟩) (α : p.integralFiber ≅ j.restrict M ⋙ z.fiber)
    (γ : Aut z.fiber) {N : LocalIndex} (R : ScalarCover M N)
    (y : z.fiber.obj ((j.restrict M).obj R.Y)) :
    γ.asIso.hom.app _ y = z.fiber.map ((j.restrict M).map
      (scalarTranslation R ((theta p (induced (j.restrict M) α γ)).val N))) y := by
  let δ := induced (j.restrict M) α γ
  let a := (theta p δ).val N
  let m := scalarTranslation R a
  let x := α.inv.app R.Y y
  let j₀ : Map (Z D) (Z D) := ⟨Change.refl _, le_rfl⟩
  obtain ⟨u, hu⟩ := has_sheet (closedPoint p) (restrictScalar j₀ R) x
  let r := scalarQuotient N u
  have hx : IsSheet p R x r := hu
  have hm : IsSheet p R (p.integralFiber.map m x) (a * r) := fun t ↦ by
    rw [mul_comm]
    exact (hx (m.app (closedPoint p).x t)).trans
      (congrArg (algebraMap _ _) (scalarTranslation_split R a r _ t))
  have hh : δ.asIso.hom.app R.Y x = p.integralFiber.map m x := by
    obtain ⟨_, _, hw⟩ := sheet_existsUnique p R (a * r)
    exact (hw _ (theta_apply p R δ x r hx)).trans (hw _ hm).symm
  have hy : α.hom.app R.Y x = y := ConcreteCategory.congr_hom (α.inv_hom_id_app R.Y) y
  have h := induced_through_path (j.restrict M) α γ R.Y x
  rw [hy, hh, α.hom.naturality_apply, hy] at h
  exact h.symm

private theorem compatibility_through_path {B : Base D} (j : Map ⟨B, ⊤⟩ (Z D))
    (z : Point M ⟨B, ⊤⟩) (α : p.integralFiber ≅ j.restrict M ⋙ z.fiber)
    (γ : Aut (fiber z)) :
    theta p (induced (j.restrict M) α (rightPi z γ)) = lambdaV F D.v (scalar z γ) := by
  apply Subtype.ext
  funext N
  let R : ScalarCover M N := (scalarCover_nonempty M N).some
  let S := restrictScalar j R
  let δ := induced (j.restrict M) α (rightPi z γ)
  let a := (theta p δ).val N
  obtain ⟨y, hr, -⟩ := sheet_unique z S 1
  let r : Fˣ ⧸ (scalarIndex N).toSubgroup := 1
  let m := scalarTranslation R a
  have hs : γ.asIso.hom.app S.Y y = (fiber z).map ((right M B).map ((j.restrict M).map m)) y :=
    (induced_through_path (right M B) (Iso.refl z.fiber) γ ((j.restrict M).obj R.Y) y).symm.trans
      (path_translation p j z α (rightPi z γ) R y)
  have hlabel : Sheet z S (γ.asIso.hom.app S.Y y) (r * (scalarQuotient N).symm a) := by
    rw [hs]
    intro t
    have h := hr (((right M B).map ((j.restrict M).map m)).app z.x t)
    refine h.trans (congrArg (algebraMap _ _) ?_)
    let T := j.onTest ((denseMap B).onTest z.x)
    show R.split T (m.app T t) (scalarQuotient N r) =
      R.split T t (scalarQuotient N (r * (scalarQuotient N).symm a))
    rw [map_mul, MulEquiv.apply_symm_apply]
    exact scalarTranslation_split R a (scalarQuotient N r) T t
  have he := sheet_label_injective z S hlabel (scalar_apply z S γ y r hr)
  have he' : (scalarQuotient N).symm a = (scalar z γ).val (scalarIndex N) :=
    mul_right_cancel ((mul_comm _ _).trans he)
  exact ((scalarQuotient N).apply_symm_apply a).symm.trans
    ((congrArg (scalarQuotient N) he').trans (lambdaV_coordinate N _).symm)

private def composeScalarMap {P Q R : Presentation D} (j : Map P Q) (l : Map Q R) :
    Map P R where
  coeff :=
    { hom := j.coeff.hom.comp l.coeff.hom
      cont := j.coeff.cont.comp l.coeff.cont
      bounded := fun b hb ↦ j.coeff.bounded _ (l.coeff.bounded b hb)
      comm := by rw [RingHom.comp_assoc, l.coeff.comm, j.coeff.comm] }
  le := j.le.trans l.le

private theorem induced_restrict_twice {J L C : Type 1}
    [Category.{1} J] [Category.{1} L] [Category.{1} C]
    {Φ : J ⥤ FintypeCat.{0}} {Ψ : C ⥤ FintypeCat.{0}}
    (T : J ⥤ L) (U : L ⥤ C) (α : Φ ≅ T ⋙ U ⋙ Ψ) (γ : Aut Ψ) :
    induced T α (induced U (Iso.refl _) γ) = induced (T ⋙ U) α γ := by
  rw [induced_apply, induced_apply, induced_apply, Iso.refl_symm, Iso.refl_trans, Iso.trans_refl]
  rfl

private theorem scalar_path (γ : Aut (point p i).fiber) :
    ∃ (j : Map ⟨base A i, ⊤⟩ (Z D)) (α : p.integralFiber ≅ j.restrict M ⋙ (point p i).fiber),
      thetaY p i γ = theta p (induced (j.restrict M) α γ) := by
  cases i
  · exact ⟨composeScalarMap (cToη A) (ηToV D), p.integralPath,
      congrArg (theta p) (induced_restrict_twice ((ηToV D).restrict M) ((cToη A).restrict M)
        p.integralPath γ)⟩
  · exact ⟨ηToV D, p.integralPath, rfl⟩
  · let j : Map (Z D) (Z D) := ⟨Change.refl _, le_rfl⟩
    have h (σ : Aut p.integralFiber) :
        induced (j.restrict M) (Iso.refl p.integralFiber) σ = σ := by
      apply Aut.ext
      apply Iso.ext
      apply NatTrans.ext
      funext Y
      exact FintypeCat.hom_ext _ _ (induced_through_path (j.restrict M)
        (Iso.refl p.integralFiber) σ Y)
    exact ⟨j, Iso.refl _, (congrArg (theta p) (h γ)).symm⟩
  · exact ⟨sToV D, Iso.refl _, rfl⟩
  · exact ⟨composeScalarMap (barToS D) (sToV D), Iso.refl _,
      congrArg (theta p) (induced_restrict_twice ((sToV D).restrict M) ((barToS D).restrict M)
        (Iso.refl p.integralFiber) γ)⟩

end

/-- Paper: Complete IV.1.8.1, p. 397. Pullback to the discrete quotient
allows the two readings of the scalar permutation. -/
theorem compatibility (γ : Aut (fiber (point p i))) :
    thetaY p i (rightPi (point p i) γ) = lambdaV F D.v (scalar (point p i) γ) := by
  obtain ⟨j, α, he⟩ := scalar_path p i (rightPi (point p i) γ)
  exact he.trans (compatibility_through_path p j _ α γ)

section

private def coordinateMap : Aut (fiber (point p i)) →ₜ* middle p i :=
  { toFun := fun γ ↦ ⟨(rightPi (point p i) γ, scalar (point p i) γ),
      (mem_middle p i _).2 (compatibility p i γ)⟩
    map_one' := Subtype.ext (Prod.ext (map_one _) (map_one _))
    map_mul' := fun x y ↦ Subtype.ext (Prod.ext (map_mul _ x y) (map_mul _ x y))
    continuous_toFun := ((rightPi (point p i)).continuous.prodMk
      (scalar (point p i)).continuous).subtype_mk _ }

private theorem intermediate_of_bijective (hf : Function.Bijective (coordinateMap p i)) :
    ∃! e : Aut (fiber (point p i)) ≃ₜ* middle p i, ∀ γ,
      (e γ).val = (rightPi (point p i) γ, scalar (point p i) γ) := by
  let f := coordinateMap p i
  let e := ContinuousMulEquiv.ofBijectiveOfCompact f.toMonoidHom f.continuous hf
  have he (γ) : (e γ).val = (rightPi (point p i) γ, scalar (point p i) γ) :=
    congrArg Subtype.val (congrFun (ContinuousMulEquiv.coe_ofBijectiveOfCompact
      f.toMonoidHom f.continuous hf) γ)
  exact ⟨e, he, fun e' he' ↦ ContinuousMulEquiv.ext fun γ ↦
    Subtype.ext ((he' γ).trans (he γ).symm)⟩

local notation "B" => base A i
local notation "z" => point p i
local notation "Φ" => fiber (point p i)
local notation "Ψ" => Point.fiber (point p i)
local notation "Index" => FiniteIndexNormalSubgroup (GrpCat.of Fˣ)
local notation "ZCov" => Cover M (Presentation.mk (base A i) ⊤)
local notation "WCov" => W M (base A i)

private theorem right_eval (γ : Aut Φ) (X : ZCov) (x : (Ψ).obj X) :
    (rightPi z γ).asIso.hom.app X x = γ.asIso.hom.app ((right M B).obj X) x := by
  exact congrArg (fun t : Aut Ψ ↦ t.asIso.hom.app X x)
    (induced_apply (right M B) (Iso.refl (Ψ)) γ)

private theorem translateOne {N : Index} (R : Regular M B N) (γ : Aut Φ)
    (x : (Φ).obj R.Y) (hx : Sheet z R x 1) :
    Sheet z R (γ.asIso.hom.app R.Y x) ((scalar z γ).val N) := by
  let d : Fˣ ⧸ N.toSubgroup := (scalar z γ).val N
  have ht : Sheet z R (γ.asIso.hom.app R.Y x) (d * 1) := scalar_apply z R γ x 1 hx
  exact (congrArg (Sheet z R (γ.asIso.hom.app R.Y x)) (mul_one d)).mp ht

local notation "Loc" => {N : OpenNormalSubgroup (D.v.adicCompletion F)ˣ // N.toSubgroup.FiniteIndex}

local notation "incl" => (Units.map (algebraMap F E) : Fˣ →* Eˣ)
local notation "Full" => LocalCompletion.Arrow (Presentation.mk (base A i) ⊤)
open scoped TensorProduct
local notation "ηD" => ProfiniteGrp.ProfiniteCompletion.etaFn (GrpCat.of Fˣ)
local notation "Arr" => LocalCompletion.Arrow (Zv (base A i))
local notation "Test" => X M (base A i)

private def globalLabel {U T : Test} (f : Arr U T) : Fˣ :=
  (discreteArrow_unique f).exists.choose.d

private theorem label_spec {U T : Test} (f : Arr U T) :
    Units.map (algebraMap F (D.v.adicCompletion F)).toMonoidHom (globalLabel i f) = f.a :=
  congrArg LocalCompletion.Arrow.a (discreteArrow_unique f).exists.choose_spec

-- Parameterized maps on the test algebras. The dependence on the profinite
-- scalar is uniformly through a finite quotient, possibly discontinuous at v.
private structure Param (Y Z' : WCov) where
  app : ∀ (_d : Dhat) (U : Test), (Z'.alg U).obj →ₐ[U.test.carrier] (Y.alg U).obj
  finite : ∃ N : Index, ∀ d e : Dhat, d.val N = e.val N → app d = app e
  natural : ∀ {U T : Test} (f : Arr U T) (d : Dhat) (x : (Z'.alg U).obj),
    app d T (Z'.pull f x) = Y.pull f (app (ηD (globalLabel i f) * d) U x)

private theorem refine_coord {N L : Index} (h : N ≤ L) {d e : Dhat}
    (he : d.val N = e.val N) : d.val L = e.val L :=
  (d.property (homOfLE h)).symm.trans
    ((congrArg (fun x ↦ (((ProfiniteGrp.ProfiniteCompletion.diagram (GrpCat.of Fˣ)).map
      (homOfLE h)).hom x)) he).trans (e.property (homOfLE h)))

variable {i}
variable {Y Z' R₀ : W M (base A i)}

private def Param.thenMap (f : Param i Y Z') (g : Param i Z' R₀) : Param i Y R₀ where
  app d U := (f.app d U).comp (g.app d U)
  finite := by
    obtain ⟨N, hn⟩ := f.finite
    obtain ⟨L, hl⟩ := g.finite
    refine ⟨N ⊓ L, fun d e he ↦ ?_⟩
    rw [hn d e (refine_coord inf_le_left he), hl d e (refine_coord inf_le_right he)]
  natural := by
    intro U T a d x
    rw [AlgHom.comp_apply, g.natural, f.natural, AlgHom.comp_apply]

private def Param.ordinary (f : Y ⟶ Z') : Param i Y Z' where
  app _ := f.app
  finite := ⟨.ofSubgroup ⊤, fun _ _ _ ↦ rfl⟩
  natural a _ x := f.natural a x

private def Param.act (f : Param i Y Z') (d : Dhat) (x : (Φ).obj Y) : (Φ).obj Z' :=
  (show (Y.alg (z).x).obj →ₐ[(z).x.test.carrier] (z).Ω from x).comp (f.app d (z).x)

private theorem Param.then_act (f : Param i Y Z') (g : Param i Z' R₀) (d : Dhat) (x : (Φ).obj Y) :
    (f.thenMap g).act p d x = g.act p d (f.act p d x) := rfl

-- Base change for both products with a finite scalar torsor. The arrow
-- acts on the label set by the permutation s.
private theorem cartesian_labels {Q : Presentation D} (Y : Family M Q)
    {U T : X M Q.base} (a : LocalCompletion.Arrow Q U T)
    (h : Cartesian (R := Y.alg U) (S := Y.alg T) a (Y.pull a))
    {I : Type} [Finite I] (s : I ≃ I) :
    Cartesian (R := CommAlgCat.FiniteEtale.of U.test.carrier (I → (Y.alg U).obj))
      (S := CommAlgCat.FiniteEtale.of T.test.carrier (I → (Y.alg T).obj)) a
      (RingHom.pi fun r ↦ (Y.pull a).comp (Pi.evalRingHom _ (s r))) := by
  classical
  let := Fintype.ofFinite I
  let := a.φ.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := h
  refine ⟨((Algebra.TensorProduct.piRight U.test.carrier T.test.carrier
    T.test.carrier (fun _ : I ↦ (Y.alg U).obj)).trans (AlgEquiv.piCongrRight
      (fun _ ↦ e))).trans (AlgEquiv.piCongrLeft' _ _ s.symm), ?_⟩
  exact fun t ↦ funext fun r ↦ he (t (s r))

private theorem pull_base {Q : Presentation D} (Y : Family M Q)
    {U T : X M Q.base} (a : LocalCompletion.Arrow Q U T)
    (h : Cartesian (R := Y.alg U) (S := Y.alg T) a (Y.pull a)) (r : U.test.carrier) :
    Y.pull a (algebraMap U.test.carrier (Y.alg U).obj r) =
      algebraMap T.test.carrier (Y.alg T).obj (a.φ.toRingHom r) := by
  let := a.φ.toRingHom.toAlgebra
  obtain ⟨e, he⟩ := h
  rw [← he, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
    Algebra.smul_def, mul_one, ← e.commutes]
  rfl

private def Param.select {N : Index} (R : Regular M B N) : Param i Y R.Y where
  app d U := (Algebra.ofId U.test.carrier (Y.alg U).obj).comp
    ((Pi.evalAlgHom U.test.carrier (fun _ ↦ U.test.carrier)
      (d.val N : Fˣ ⧸ N.toSubgroup)).comp (R.split U).toAlgHom)
  finite := ⟨N, fun _ _ h ↦ by rw [h]⟩
  natural := by
    intro U T a d x
    let r : Fˣ ⧸ N.toSubgroup := d.val N
    have h := R.diagonal a _ (discreteArrow_unique a).exists.choose_spec x r
    exact (congrArg (algebraMap T.test.carrier (Y.alg T).obj) h).trans
      (pull_base Y.toFamily a (Y.cartesian a) _).symm

private theorem select_sheet {N : Index} (R : Regular M B N) (d : Dhat) (x : (Φ).obj Y) :
    Sheet z R ((Param.select (Y := Y) R).act p d x) (d.val N) := fun t ↦
  (show (Y.alg (z).x).obj →ₐ[(z).x.test.carrier] (z).Ω from x).commutes (R.split _ t (d.val N))

-- A product with the finite regular cover, constructed on the actual site.
private def withLabels (Y : WCov) (N : Index) : WCov := by
  let I := Fˣ ⧸ N.toSubgroup
  let L : Family M (Zv B) :=
    { alg U := CommAlgCat.FiniteEtale.of U.test.carrier (I → (Y.alg U).obj)
      pull := fun {_ _} a ↦ RingHom.pi fun r ↦
        (Y.pull a).comp (Pi.evalRingHom _ (QuotientGroup.mk (globalLabel i a) * r)) }
  have hinj := Units.map_injective (RingHom.injective (algebraMap F (D.v.adicCompletion F)))
  refine ⟨L, ?_, ?_, ?_⟩
  · intro U T a
    exact cartesian_labels Y.toFamily a (Y.cartesian a)
      (Equiv.mulLeft (QuotientGroup.mk (globalLabel i a) : I))
  · intro U a ha hφ
    have h : globalLabel i a = 1 :=
      hinj ((label_spec i a).trans (ha.trans (map_one _).symm))
    apply RingHom.ext
    intro t
    funext r
    show Y.pull a (t (QuotientGroup.mk (globalLabel i a) * r)) = t r
    rw [h, QuotientGroup.mk_one, one_mul, Y.identity a ha hφ]
    rfl
  · intro U T V' a b j ha hφ
    have h : globalLabel i j = globalLabel i a * globalLabel i b := hinj (by
      rw [map_mul, label_spec, label_spec, label_spec, ha])
    apply RingHom.ext
    intro t
    funext r
    show Y.pull j (t (QuotientGroup.mk (globalLabel i j) * r)) =
      Y.pull b (Y.pull a (t (QuotientGroup.mk (globalLabel i a) *
        (QuotientGroup.mk (globalLabel i b) * r))))
    rw [h, QuotientGroup.mk_mul, mul_assoc, Y.composition a b j ha hφ]
    rfl

private def repD (N : Index) (r : Fˣ ⧸ N.toSubgroup) : Dhat :=
  ηD (QuotientGroup.mk_surjective r).choose

private theorem repD_eq (N : Index) (r : Fˣ ⧸ N.toSubgroup) : (repD N r).val N = r :=
  (QuotientGroup.mk_surjective r).choose_spec

private def liftParam (f : Param i Y Z') (N : Index)
    (hn : ∀ d e : Dhat, d.val N = e.val N → f.app d = f.app e) :
    withLabels Y N ⟶ Z' where
  app U := AlgHom.pi fun r ↦ f.app (repD N r) U
  natural := by
    intro U T a x
    funext r
    show f.app (repD N r) T (Z'.pull a x) =
      Y.pull a (f.app (repD N (QuotientGroup.mk (globalLabel i a) * r)) U x)
    rw [f.natural, hn (ηD (globalLabel i a) * repD N r)
      (repD N (QuotientGroup.mk (globalLabel i a) * r)) (by
        rw [repD_eq]
        exact congrArg (fun t : Fˣ ⧸ N.toSubgroup ↦ QuotientGroup.mk (globalLabel i a) * t)
          (repD_eq N r))]

-- Fibre of the product at a specified label, extracted using the idempotent.
private theorem eval_at {I R S Ω : Type} [CommRing R] [CommRing S] [Field Ω]
    [Algebra R S] [Algebra R Ω] (u : (I → S) →ₐ[R] Ω) (r : I)
    (h : ∀ t : I → R, u (fun j ↦ algebraMap R S (t j)) = algebraMap R Ω (t r))
    (x : I → S) : u x = u (fun _ ↦ x r) := by
  classical
  let t : I → R := Pi.single r 1
  let a := fun j ↦ algebraMap R S (t j)
  have ha : u a = 1 := (h t).trans (by simp only [t, Pi.single_eq_same, map_one])
  have he : a * x = a * (fun _ ↦ x r) := by
    funext j
    by_cases hj : j = r
    · subst j
      rfl
    · simp only [Pi.mul_apply, a, t, Pi.single_eq_of_ne hj, map_zero, zero_mul]
  simpa only [map_mul, ha, one_mul] using congrArg u he

private def forgetLabels (Y : WCov) (N : Index) : withLabels Y N ⟶ Y where
  app U := AlgHom.pi fun _ ↦ AlgHom.id U.test.carrier (Y.alg U).obj
  natural _ _ := rfl

private def readLabel (Y : WCov) {N : Index} (R : Regular M B N) : withLabels Y N ⟶ R.Y where
  app U := AlgHom.pi fun r ↦ (Algebra.ofId U.test.carrier (Y.alg U).obj).comp
    ((Pi.evalAlgHom U.test.carrier (fun _ ↦ U.test.carrier) r).comp (R.split U).toAlgHom)
  natural := by
    intro U T a x
    funext r
    have h := R.diagonal a _ (discreteArrow_unique a).exists.choose_spec x r
    exact (congrArg (algebraMap T.test.carrier (Y.alg T).obj) h).trans
      (pull_base Y.toFamily a (Y.cartesian a) _).symm

private theorem fibre_eval (f : Param i Y Z') (N : Index)
    (hn : ∀ d e : Dhat, d.val N = e.val N → f.app d = f.app e)
    (R : Regular M B N) (u : (Φ).obj (withLabels Y N)) (d : Dhat)
    (hs : Sheet z R ((Φ).map (readLabel Y R) u) (d.val N)) :
    (Φ).map (liftParam f N hn) u = f.act p d ((Φ).map (forgetLabels Y N) u) := by
  let h : ((Fˣ ⧸ N.toSubgroup) → (Y.alg (z).x).obj) →ₐ[(z).x.test.carrier] (z).Ω := u
  have he (t : Fˣ ⧸ N.toSubgroup → (z).x.test.carrier) :
      h (fun j ↦ algebraMap (z).x.test.carrier (Y.alg (z).x).obj (t j)) =
        algebraMap (z).x.test.carrier (z).Ω (t (d.val N)) := by
    have hh := hs ((R.split (z).x).symm t)
    let eval := fun v : Fˣ ⧸ N.toSubgroup → (z).x.test.carrier ↦
      h (fun j ↦ algebraMap (z).x.test.carrier (Y.alg (z).x).obj (v j))
    exact (congrArg eval ((R.split (z).x).apply_symm_apply t)).symm.trans
      (hh.trans (congrArg (fun v : Fˣ ⧸ N.toSubgroup → (z).x.test.carrier ↦
        algebraMap (z).x.test.carrier (z).Ω (v (d.val N)))
        ((R.split (z).x).apply_symm_apply t)))
  apply AlgHom.ext
  intro t
  have h1 := eval_at h (d.val N : Fˣ ⧸ N.toSubgroup) he
    (fun r ↦ f.app (repD N r) (z).x t)
  dsimp only at h1
  rw [hn (repD N (d.val N)) d (repD_eq N _)] at h1
  exact h1

private theorem discrete_transport (f : Param i Y Z') (γ : Aut Φ) (x : (Φ).obj Y) :
    f.act p (scalar z γ) (γ.asIso.hom.app Y x) = γ.asIso.hom.app Z' (f.act p 1 x) := by
  obtain ⟨N, hn⟩ := f.finite
  obtain ⟨R⟩ := regular_nonempty M B N
  let u : (Φ).obj (withLabels Y N) :=
    (show (Y.alg (z).x).obj →ₐ[(z).x.test.carrier] (z).Ω from x).comp
      (Pi.evalAlgHom (z).x.test.carrier (fun _ : Fˣ ⧸ N.toSubgroup ↦ (Y.alg (z).x).obj) 1)
  have hx : (Φ).map (forgetLabels Y N) u = x := rfl
  have hs : Sheet z R ((Φ).map (readLabel Y R) u) 1 := select_sheet p R 1 x
  have ht : Sheet z R ((Φ).map (readLabel Y R) (γ.asIso.hom.app (withLabels Y N) u))
      ((scalar z γ).val N) := by
    rw [← γ.asIso.hom.naturality_apply]
    exact translateOne p i R γ _ hs
  have h := fibre_eval p f N hn R _ (scalar z γ) ht
  rw [← γ.asIso.hom.naturality_apply, ← γ.asIso.hom.naturality_apply,
      fibre_eval p f N hn R u 1 hs, hx] at h
  exact h.symm

variable (i)

-- After marking by a global label the inclusion and projection need
-- only split on fibres. The two maps may vary with the label.
private structure Split (Y : WCov) where
  X : ZCov
  inc : Param i Y ((right M B).obj X)
  proj : Param i ((right M B).obj X) Y
  retract : ∀ (d : Dhat) (x : (Φ).obj Y), proj.act p d (inc.act p d x) = x

-- At each label, take sheet 1 of the induced cover and collapse all
-- sheets back to Y. These maps come from projection and the diagonal
-- respectively in the opposite direction on section algebras.
private theorem split_of_lift (Y : WCov) (N : Index) (L : Loc)
    (hN : N.toSubgroup ≤ L.val.toSubgroup.comap incl)
    (Z : Cover M ⟨B, L.val.toSubgroup⟩)
    (e : ∀ U : Test, (Z.alg U).obj ≃ₐ[U.test.carrier] (Y.alg U).obj)
    (he : Induction.Agrees Z Y e N.toSubgroup) : Nonempty (Split p i Y) := by
  let := L.property
  obtain ⟨T, w, hw⟩ := Induction.exists_induced Z Y e N.toSubgroup hN he
  let I := Eˣ ⧸ L.val.toSubgroup
  let inc : Param i Y ((right M B).obj T) :=
    { app := fun d U ↦ (Pi.evalAlgHom U.test.carrier (fun _ : I ↦ (Y.alg U).obj) 1).comp
        (w (d.val N) U).toAlgHom
      finite := ⟨N, fun d e h ↦ by rw [h]⟩
      natural := fun a d x ↦ hw a _ (label_spec i a).symm (d.val N) x 1 }
  let proj : Param i ((right M B).obj T) Y :=
    { app := fun d U ↦ (w (d.val N) U).symm.toAlgHom.comp
        (AlgHom.pi fun _ : I ↦ AlgHom.id U.test.carrier (Y.alg U).obj)
      finite := ⟨N, fun d e h ↦ by rw [h]⟩
      natural := by
        intro U W a d x
        apply (w (d.val N) W).injective
        funext r
        let b : Fˣ ⧸ N.toSubgroup := QuotientGroup.mk (globalLabel i a)
        let j : Fˣ ⧸ N.toSubgroup := d.val N
        show w j W ((w j W).symm (fun _ ↦ Y.pull a x)) r =
          w j W (T.pull ((denseMap B).onArrow a)
            ((w (b * j) U).symm (fun _ ↦ x))) r
        rw [AlgEquiv.apply_symm_apply]
        refine Eq.trans ?_ (hw a _ (label_spec i a).symm j _ r).symm
        exact congrArg (Y.pull a) (congrFun ((w (b * j) U).apply_symm_apply
          (fun _ ↦ x)) r).symm }
  refine ⟨⟨T, inc, proj, fun d x ↦ ?_⟩⟩
  apply AlgHom.ext
  intro t
  let h : (Y.alg (z).x).obj →ₐ[(z).x.test.carrier] (z).Ω := x
  exact congrArg h (congrFun ((w (d.val N) (z).x).apply_symm_apply (fun _ ↦ t)) 1)

-- The finite local quotient attached to a finite global level. Including
-- the powers of the uniformizer here keeps the valuation coordinate intact.
private theorem local_level (N : Index) :
    ∃ L : Loc, L.val.toSubgroup = (N.toSubgroup.map incl).topologicalClosure := by
  let P := (N.toSubgroup.map incl).topologicalClosure
  have hc : IsClosed (P : Set Eˣ) := (N.toSubgroup.map incl).isClosed_topologicalClosure
  have : T1Space (Eˣ ⧸ P) := QuotientGroup.t1Space_iff.mpr hc
  have hle : N.toSubgroup ≤ P.comap incl := fun b hb ↦
    (N.toSubgroup.map incl).le_topologicalClosure (Subgroup.mem_map_of_mem _ hb)
  let q := QuotientGroup.map N.toSubgroup P incl hle
  have hd : DenseRange (QuotientGroup.mk ∘ incl : Fˣ → Eˣ ⧸ P) :=
    QuotientGroup.mk_surjective.denseRange.comp D.density.1 QuotientGroup.continuous_mk
  have hf : (Set.range (QuotientGroup.mk ∘ incl : Fˣ → Eˣ ⧸ P)).Finite :=
    (Set.finite_range q).subset fun _ ⟨u, hu⟩ ↦ ⟨QuotientGroup.mk u, hu⟩
  have : Finite (Eˣ ⧸ P) :=
    Set.finite_univ_iff.mp ((hf.isClosed.closure_eq.symm.trans hd.closure_eq) ▸ hf)
  have hi : P.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact ⟨⟨⟨⟨P, P.isOpen_of_isClosed_of_finiteIndex hc⟩, inferInstance⟩, hi⟩, rfl⟩

private theorem local_value (N : Index) (L : Loc)
    (hL : L.val.toSubgroup = (N.toSubgroup.map incl).topologicalClosure)
    (d : Dhat) (b : Fˣ) (hb : QuotientGroup.mk b = d.val N) :
    (lambdaV F D.v d).val L = QuotientGroup.mk (incl b) := by
  have hle : N ≤ scalarIndex L := by
    intro x hx
    change (QuotientGroup.mk (incl x) : Eˣ ⧸ L.val.toSubgroup) = 1
    rw [QuotientGroup.eq_one_iff, hL]
    exact (N.toSubgroup.map incl).le_topologicalClosure (Subgroup.mem_map_of_mem _ hx)
  have hu := refine_coord (d := d) (e := ηD b) hle hb.symm
  rw [lambdaV_coordinate, hu]
  rfl

variable {i}
variable {C C' : Cover M ⟨base A i, ⊤⟩}

private def globalValue (N : Index) (d : Dhat) : Fˣ ⧸ N.toSubgroup := d.val N

private theorem Param.global_square
    (f : Param i ((right M B).obj C) ((right M B).obj C')) (N : Index)
    (hn : ∀ d e : Dhat, d.val N = e.val N → f.app d = f.app e)
    (d e : Dhat) {U T : Test} (a : Full U T) (b : Fˣ) (ha : a.a = incl b)
    (hb : (QuotientGroup.mk b : Fˣ ⧸ N.toSubgroup) * globalValue N d = globalValue N e)
    (x : (C'.alg U).obj) :
    f.app d T (C'.pull a x) = C.pull a (f.app e U x) := by
  let v : Arr U T := ⟨a.a, ⟨b, ha.symm⟩, a.φ, a.coeff, a.point⟩
  have hv : globalLabel i v = b := Units.map_injective
    (RingHom.injective (algebraMap F E)) ((label_spec i v).trans ha)
  have he := hn (ηD (globalLabel i v) * d) e (by rw [hv]; exact hb)
  rw [← he]
  exact f.natural v d x

-- A pair of labels prescribes a coset of N. Passing to its closure
-- gives the naturality square for local arrows, even on unstable tests.
private theorem Param.local_square
    (f : Param i ((right M B).obj C) ((right M B).obj C')) (N : Index)
    (hn : ∀ d e : Dhat, d.val N = e.val N → f.app d = f.app e)
    (L : Loc) (hL : L.val.toSubgroup = (N.toSubgroup.map incl).topologicalClosure)
    (d e : Dhat) {U T : Test} (a : Full U T)
    (ha : (QuotientGroup.mk a.a : Eˣ ⧸ L.val.toSubgroup) * (lambdaV F D.v d).val L =
      (lambdaV F D.v e).val L) (x : (C'.alg U).obj) :
    f.app d T (C'.pull a x) = C.pull a (f.app e U x) := by
  obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective
    (globalValue N e / globalValue N d)
  have hh : a.a / incl b ∈ closure (N.toSubgroup.map incl : Set Eˣ) := by
    have ht := local_value N L hL (e / d) b hb
    have hm : (lambdaV F D.v (e / d)).val L =
        (lambdaV F D.v e).val L / (lambdaV F D.v d).val L := by
      rw [map_div]; rfl
    rw [hm, ← ha, mul_div_cancel_right] at ht
    rw [← Subgroup.topologicalClosure_coe, ← hL]
    exact QuotientGroup.eq_iff_div_mem.mp ht
  refine Coset.square_of_closure (Y := C) (Y' := C') (f.app e) (N.toSubgroup.map incl)
    (f.app d) (incl b) ?_ ?_ a hh x
  · rintro V' W' u ⟨t, ht, he⟩
    exact f.global_square N hn e e u t he.symm (by
      rw [(QuotientGroup.eq_one_iff (N := N.toSubgroup) t).mpr ht, one_mul])
  · rintro V' W' u ⟨t, ht, he⟩
    refine f.global_square N hn d e u (t * b) ?_ ?_
    · rw [map_mul, he, div_mul_cancel]
    · rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (N := N.toSubgroup) t).mpr ht, one_mul, hb,
        div_mul_cancel]

-- Product with a continuous local torsor.
private def localProduct (C : ZCov) (L : Loc) : ZCov := by
  let := L.property
  let I := Eˣ ⧸ L.val.toSubgroup
  let T : Family M ⟨B, ⊤⟩ :=
    { alg U := CommAlgCat.FiniteEtale.of U.test.carrier (I → (C.alg U).obj)
      pull := fun {_ _} a ↦ RingHom.pi fun r ↦
        (C.pull a).comp (Pi.evalRingHom _ (QuotientGroup.mk a.a * r)) }
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro U W a
    exact cartesian_labels C.toFamily a (C.descent.cartesian a)
      (Equiv.mulLeft (QuotientGroup.mk a.a : I))
  · intro U a ha hφ
    apply RingHom.ext
    intro t
    funext r
    show C.pull a (t (QuotientGroup.mk a.a * r)) = t r
    rw [ha, QuotientGroup.mk_one, one_mul, C.descent.identity a ha hφ]
    rfl
  · intro U W W' a b j ha hφ
    apply RingHom.ext
    intro t
    funext r
    show C.pull j (t (QuotientGroup.mk j.a * r)) =
      C.pull b (C.pull a (t (QuotientGroup.mk a.a * (QuotientGroup.mk b.a * r))))
    rw [ha, QuotientGroup.mk_mul, mul_assoc, C.descent.composition a b j ha hφ]
    rfl
  · intro U S t
    let := moduleTopology U.test.carrier (C.alg U).obj
    let : DiscreteTopology I := QuotientGroup.discreteTopology L.val.isOpen'
    have hq : Continuous (fun a : S.group ↦ (QuotientGroup.mk (S.act a).a : I)) := by
      simp only [S.scalar]
      exact QuotientGroup.continuous_mk.comp (continuous_subtypeVal.comp continuous_subtypeVal)
    have hc : Continuous (fun a : S.group ↦ fun r : I ↦
        C.pull (S.act a) (t (QuotientGroup.mk (S.act a).a * r))) := by
      apply continuous_pi
      intro r
      apply continuous_iff_continuousAt.mpr
      intro a
      have h := C.descent.continuous U S (t (QuotientGroup.mk (S.act a).a * r))
      refine h.continuousAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_discrete ({QuotientGroup.mk (S.act a).a} : Set I)).preimage hq
        |>.mem_nhds (Set.mem_singleton _)] with b hb
      have he : (QuotientGroup.mk (S.act b).a : I) = QuotientGroup.mk (S.act a).a := hb
      rw [he]
    have ht := eq_moduleTopology U.test.carrier (I → (C.alg U).obj)
    exact ht ▸ hc

private def localFst (C : ZCov) (L : Loc) : localProduct C L ⟶ C where
  app U := AlgHom.pi fun _ ↦ AlgHom.id U.test.carrier (C.alg U).obj
  natural _ _ := rfl

private def locRep (L : Loc) (r : Eˣ ⧸ L.val.toSubgroup) : Dhat :=
  repD (scalarIndex L) ((scalarQuotient L).symm r)

private theorem locRep_eq (L : Loc) (r : Eˣ ⧸ L.val.toSubgroup) :
    (lambdaV F D.v (locRep L r)).val L = r := by
  rw [lambdaV_coordinate, locRep, repD_eq, MulEquiv.apply_symm_apply]

private def localLift
    (f : Param i ((right M B).obj C) ((right M B).obj C')) (N : Index)
    (hn : ∀ d e : Dhat, d.val N = e.val N → f.app d = f.app e)
    (L : Loc) (hL : L.val.toSubgroup = (N.toSubgroup.map incl).topologicalClosure) :
    localProduct C L ⟶ C' where
  app U := AlgHom.pi fun r ↦ f.app (locRep L r) U
  natural := by
    intro U T a x
    funext r
    exact f.local_square N hn L hL (locRep L r)
      (locRep L (QuotientGroup.mk a.a * r)) a (by rw [locRep_eq, locRep_eq]) x

private def localRead (C : ZCov) (j : Map ⟨B, ⊤⟩ (Z D)) {L : Loc}
    (R : ScalarCover M L) : localProduct C L ⟶ (j.restrict M).obj R.Y where
  app U := AlgHom.pi fun r ↦ (Algebra.ofId U.test.carrier (C.alg U).obj).comp
    ((Pi.evalAlgHom U.test.carrier (fun _ ↦ U.test.carrier) r).comp
      (R.split (j.onTest U)).toAlgHom)
  natural := by
    intro U T a x
    funext r
    exact (congrArg (algebraMap T.test.carrier (C.alg T).obj)
      (R.diagonal (j.onArrow a) x r)).trans
      (pull_base C.toFamily a (C.descent.cartesian a) _).symm

private theorem Param.local_eq
    (f : Param i ((right M B).obj C) ((right M B).obj C')) (N : Index)
    (hn : ∀ d e : Dhat, d.val N = e.val N → f.app d = f.app e)
    (L : Loc) (hL : L.val.toSubgroup = (N.toSubgroup.map incl).topologicalClosure)
    (d : Dhat) : f.app (locRep L ((lambdaV F D.v d).val L)) = f.app d := by
  funext U
  apply AlgHom.ext
  intro x
  obtain ⟨a, ha, hφ⟩ := (arrow_laws (Q := ⟨B, ⊤⟩) U).1
  have h := f.local_square N hn L hL (locRep L ((lambdaV F D.v d).val L)) d a
    (by rw [locRep_eq, ha, QuotientGroup.mk_one, one_mul]) x
  rw [C'.descent.identity a ha hφ, C.descent.identity a ha hφ] at h
  exact h

private def marked (C : ZCov) (L : Loc) (x : (Ψ).obj C) : (Ψ).obj (localProduct C L) :=
  (show (C.alg (z).x).obj →ₐ[(z).x.test.carrier] (z).Ω from x).comp
    (Pi.evalAlgHom (z).x.test.carrier (fun _ : Eˣ ⧸ L.val.toSubgroup ↦ (C.alg (z).x).obj) 1)

-- Read the parameter of a point of the product after applying a loop.
private theorem marked_label (C : ZCov) (L : Loc) (x : (Ψ).obj C) (γ : Aut Ψ)
    (t : Eˣ ⧸ L.val.toSubgroup → (z).x.test.carrier) :
    let v : ((Eˣ ⧸ L.val.toSubgroup) → (C.alg (z).x).obj) →ₐ[(z).x.test.carrier] (z).Ω :=
      γ.asIso.hom.app (localProduct C L) (marked p C L x)
    v (fun r ↦ algebraMap (z).x.test.carrier (C.alg (z).x).obj (t r)) =
      algebraMap (z).x.test.carrier (z).Ω (t ((thetaY p i γ).val L)) := by
  obtain ⟨j, α, hj⟩ := scalar_path p i γ
  obtain ⟨R⟩ := scalarCover_nonempty M L
  let U := j.onTest (z).x
  let w := (R.split U).symm t
  let a := (thetaY p i γ).val L
  let m := scalarTranslation R a
  let u := marked p C L x
  let v : ((Eˣ ⧸ L.val.toSubgroup) → (C.alg (z).x).obj) →ₐ[(z).x.test.carrier] (z).Ω :=
    γ.asIso.hom.app (localProduct C L) u
  have h : (Ψ).map (localRead C j R) (γ.asIso.hom.app (localProduct C L) u) =
      (Ψ).map ((j.restrict M).map m) ((Ψ).map (localRead C j R) u) := by
    rw [← γ.asIso.hom.naturality_apply]
    dsimp only [m, a]
    rw [hj]
    exact path_translation p j (z) α γ R _
  let l := fun t : Eˣ ⧸ L.val.toSubgroup → (z).x.test.carrier ↦
    v (fun r ↦ algebraMap (z).x.test.carrier (C.alg (z).x).obj (t r))
  have h₁ : l (R.split U w) =
      (show (C.alg (z).x).obj →ₐ[(z).x.test.carrier] (z).Ω from x)
        (algebraMap (z).x.test.carrier (C.alg (z).x).obj (R.split U (m.app U w) 1)) :=
    congrArg (fun y : (Ψ).obj ((j.restrict M).obj R.Y) ↦
      (show (((j.restrict M).obj R.Y).alg (z).x).obj →ₐ[(z).x.test.carrier] (z).Ω from y) w) h
  have he : R.split U (m.app U w) 1 = R.split U w a := by
    exact (scalarTranslation_split R a 1 U w).trans (congrArg (R.split U w) (one_mul a))
  rw [he] at h₁
  have h₂ := h₁.trans ((show (C.alg (z).x).obj →ₐ[(z).x.test.carrier] (z).Ω from x).commutes _)
  have hw : R.split U w = t := (R.split U).apply_symm_apply t
  rw [hw] at h₂
  exact h₂

private theorem local_transport
    (f : Param i ((right M B).obj C) ((right M B).obj C')) (m : middle p i) (x : (Ψ).obj C) :
    f.act p m.val.2 (m.val.1.asIso.hom.app C x) = m.val.1.asIso.hom.app C' (f.act p 1 x) := by
  obtain ⟨N, hn⟩ := f.finite
  obtain ⟨L, hL⟩ := local_level (D := D) N
  let u := marked p C L x
  let γ := m.val.1
  let v : ((Eˣ ⧸ L.val.toSubgroup) → (C.alg (z).x).obj) →ₐ[(z).x.test.carrier] (z).Ω :=
    γ.asIso.hom.app (localProduct C L) u
  let a := localLift f N hn L hL
  have hu : (Ψ).map a u = f.act p 1 x := by
    apply AlgHom.ext
    intro t
    have h := f.local_eq N hn L hL 1
    rw [map_one] at h
    exact congrArg (fun l ↦ (show (C.alg (z).x).obj →ₐ[(z).x.test.carrier] (z).Ω from x)
      (l (z).x t)) h
  have hv : (Ψ).map a (γ.asIso.hom.app (localProduct C L) u) =
      f.act p m.val.2 ((Ψ).map (localFst C L) (γ.asIso.hom.app (localProduct C L) u)) := by
    apply AlgHom.ext
    intro t
    have h := eval_at v ((thetaY p i γ).val L) (marked_label p C L x γ)
      (fun r ↦ f.app (locRep L r) (z).x t)
    dsimp only at h
    rw [show thetaY p i γ = lambdaV F D.v m.val.2 from (mem_middle p i m.val).1 m.prop,
      f.local_eq N hn L hL] at h
    exact h
  rw [← γ.asIso.hom.naturality_apply, ← γ.asIso.hom.naturality_apply, hu] at hv
  exact hv.symm

variable (i)

-- Recover a loop from a pair by embedding at sheet 1 and projecting
-- at its global scalar. Transport of the composite proves naturality.
private theorem split_inj (spl : ∀ Y : WCov, Split p i Y) (Y : WCov) (d : Dhat) :
    Function.Injective ((spl Y).inc.act p d) := by
  intro x y e
  exact ((spl Y).retract d x).symm.trans
    ((congrArg ((spl Y).proj.act p d) e).trans ((spl Y).retract d y))

private theorem detect (spl : ∀ Y : WCov, Split p i Y) :
    Function.Injective (coordinateMap p i) := by
  intro γ δ he
  have hg : rightPi z γ = rightPi z δ := congrArg (fun t : middle p i ↦ t.val.1) he
  have hd : scalar z γ = scalar z δ := congrArg (fun t : middle p i ↦ t.val.2) he
  apply Aut.ext
  apply Iso.ext
  apply NatTrans.ext
  funext Y
  apply FintypeCat.hom_ext
  intro x
  have enc (τ : Aut Φ) : (spl Y).inc.act p (scalar z τ) (τ.asIso.hom.app Y x) =
      (rightPi z τ).asIso.hom.app (spl Y).X ((spl Y).inc.act p 1 x) :=
    (discrete_transport p (spl Y).inc τ x).trans (right_eval p i τ _ _).symm
  apply split_inj p i spl Y (scalar z γ)
  rw [enc, hg, hd, enc]

private def move (spl : ∀ Y : WCov, Split p i Y) (m : middle p i) (Y : WCov)
    (x : (Φ).obj Y) : (Φ).obj Y :=
  (spl Y).proj.act p m.val.2 (m.val.1.asIso.hom.app (spl Y).X ((spl Y).inc.act p 1 x))

private theorem move_eq (spl : ∀ Y : WCov, Split p i Y) (m : middle p i) (Y : WCov)
    (x : (Φ).obj Y) :
    (spl Y).inc.act p m.val.2 (move p i spl m Y x) =
      m.val.1.asIso.hom.app (spl Y).X ((spl Y).inc.act p 1 x) := by
  have he := local_transport p ((spl Y).proj.thenMap (spl Y).inc) m ((spl Y).inc.act p 1 x)
  simp only [Param.then_act, (spl Y).retract] at he
  exact he

private theorem move_bijective (spl : ∀ Y : WCov, Split p i Y) (m : middle p i) (Y : WCov) :
    Function.Bijective (move p i spl m Y) := by
  apply Finite.injective_iff_bijective.mp
  intro x y he
  have hh := congrArg ((spl Y).inc.act p m.val.2) he
  rw [move_eq p i spl, move_eq p i spl] at hh
  apply split_inj p i spl Y 1
  exact (ConcreteCategory.congr_hom (m.val.1.asIso.hom_inv_id_app _) _).symm.trans
    ((congrArg (m.val.1.asIso.inv.app (spl Y).X ·) hh).trans
      (ConcreteCategory.congr_hom (m.val.1.asIso.hom_inv_id_app _) _))

private theorem move_natural (spl : ∀ Y : WCov, Split p i Y) (m : middle p i)
    {Y Y₁ : WCov} (f : Param i Y Y₁) (x : (Φ).obj Y) :
    move p i spl m Y₁ (f.act p 1 x) = f.act p m.val.2 (move p i spl m Y x) := by
  have he := local_transport p (((spl Y).proj.thenMap f).thenMap (spl Y₁).inc) m
    ((spl Y).inc.act p 1 x)
  simp only [Param.then_act, (spl Y).retract] at he
  apply split_inj p i spl Y₁ m.val.2
  rw [move_eq p i spl]
  exact he.symm

private def loop (spl : ∀ Y : WCov, Split p i Y) (m : middle p i) : Aut Φ :=
  Aut.of (NatIso.ofComponents
    (fun Y ↦ FintypeCat.equivEquivIso (Equiv.ofBijective _ (move_bijective p i spl m Y)))
    (fun {_Y _V} f ↦ FintypeCat.hom_ext _ _ fun x ↦
      move_natural p i spl m (Param.ordinary f) x))

private theorem loop_right (spl : ∀ Y : WCov, Split p i Y) (m : middle p i) :
    rightPi z (loop p i spl m) = m.val.1 := by
  apply Aut.ext
  apply Iso.ext
  apply NatTrans.ext
  funext X
  apply FintypeCat.hom_ext
  intro x
  rw [right_eval]
  let Y := (right M B).obj X
  have he := local_transport p (spl Y).inc m x
  exact (congrArg ((spl Y).proj.act p m.val.2) he.symm).trans ((spl Y).retract _ _)

private theorem loop_scalar (spl : ∀ Y : WCov, Split p i Y) (m : middle p i) :
    scalar z (loop p i spl m) = m.val.2 := by
  apply Subtype.ext
  funext N
  obtain ⟨R⟩ := regular_nonempty M B N
  obtain ⟨x, hx, -⟩ := sheet_unique z R 1
  let f : Param i R.Y R.Y := Param.select R
  have hs : Sheet z R (f.act p 1 x) 1 := select_sheet p R 1 x
  have ht := translateOne p i R (loop p i spl m) _ hs
  apply sheet_label_injective (z) R ht
  show Sheet z R (move p i spl m R.Y (f.act p 1 x)) _
  rw [move_natural p i spl]
  exact select_sheet p R _ _

private theorem intermediate_of_splits (spl : ∀ Y : WCov, Split p i Y) :
    ∃! e : Aut (fiber (point p i)) ≃ₜ* middle p i, ∀ γ,
      (e γ).val = (rightPi (point p i) γ, scalar (point p i) γ) := by
  apply intermediate_of_bijective p i
  exact ⟨detect p i spl, fun m ↦
    ⟨loop p i spl m, Subtype.ext (Prod.ext (loop_right p i spl m) (loop_scalar p i spl m))⟩⟩

/-- Paper: Complete Lemma IV.1.8.3.1, p. 399, with IV.1.8.2, p. 398, and
Remark IV.1.8.4.2, p. 400. On a finite-index subgroup of the global scalars
the algebraic descent maps of Y agree with continuous descent for an open
finite-index subgroup of the local scalars. Only the restriction of the
mixed action to the kernel of its finite label is needed. -/
private theorem exists_finite_lift (Y : WCov) :
    ∃ (N : Index) (L : Loc), N.toSubgroup ≤ L.val.toSubgroup.comap incl ∧
      ∃ (Z : Cover M ⟨B, L.val.toSubgroup⟩)
        (e : ∀ U : Test, (Z.alg U).obj ≃ₐ[U.test.carrier] (Y.alg U).obj),
        Induction.Agrees Z Y e N.toSubgroup := by
  obtain ⟨⟨T⟩, h⟩ := Spread.charts M A (base A i) (by cases i <;> simp only [base] <;> tauto)
  exact Spread.finite_lift Y T h (local_level (D := D))

end

/-- Paper: Complete Theorem IV.1.8.1.1 (iv:intermediate), p. 398,
and Remark IV.1.8.4.2, p. 400. The two specified maps induce a canonical
topological group isomorphism, independent of any choice of uniformizer. -/
theorem intermediate :
    ∃! e : Aut (fiber (point p i)) ≃ₜ* middle p i, ∀ γ,
      (e γ).val = (rightPi (point p i) γ, scalar (point p i) γ) := by
  have hs (Y : W M (base A i)) : Nonempty (Split p i Y) := by
    obtain ⟨N, L, hN, Z, e, he⟩ := exists_finite_lift i Y
    exact split_of_lift p i Y N L hN Z e he
  exact intermediate_of_splits p i fun Y ↦ (hs Y).some

/-- Paper: Complete (IV.1.8.1.2), p. 398. Coordinates of a discrete loop. -/
def intergroup : Aut (fiber (point p i)) ≃ₜ* middle p i :=
  (intermediate p i).exists.choose

/-- Paper: Complete (IV.1.8.1.2), p. 398. Components of the canonical identification. -/
theorem intergroup_apply (γ : Aut (fiber (point p i))) :
    (intergroup p i γ).val = (rightPi (point p i) γ, scalar (point p i) γ) :=
  (intermediate p i).exists.choose_spec γ

/-- Paper: Complete Theorem IV.1.8.1.1, p. 398. Simultaneous identifications
of P(Y) in printed order. The fourth is induced by restriction to S. -/
theorem four_groups :
    ∃ (e : Coordinates p)
      (a : Aut (point p .geom).fiber ≃ₜ* GE)
      (b : Aut (point p .arith).fiber ≃ₜ* GE × GK)
      (d : Aut (point p .disc).fiber ≃ₜ* GE × Gk)
      (s : Aut (point p .closed).fiber ≃ₜ* GE × Gk),
      a = e.overC ∧ b = e.overK ∧ d = e.overV ∧ s = e.overSpecial := by
  obtain ⟨e⟩ := localComparison p
  exact ⟨e, e.overC, e.overK, e.overV, e.overSpecial, rfl, rfl, rfl, rfl⟩

variable {p} (e : Coordinates p)

/-- Paper: Complete (IV.1.8.1.3) (iv:intergeom), p. 398. The geometric
character is the topological abelianization followed by (IV.1.7.1.5). -/
@[expose] def geometricCharacter : GE →ₜ* Ehat :=
  (thetaC p).comp e.overC.symm.toContinuousMonoidHom

/-- Paper: Complete (IV.1.8.1.3), p. 398. The geometric map factors through the scalar torsor. -/
theorem geometricCharacter_apply (σ : GE) :
    geometricCharacter e σ = thetaAb e (ab σ) := by
  calc
    geometricCharacter e σ = thetaC p (e.overC.symm σ) := rfl
    _ = thetaAb e (ab (e.overC (e.overC.symm σ))) := (thetaAb_apply e _).symm
    _ = thetaAb e (ab σ) := congrArg (fun τ ↦ thetaAb e (ab τ)) (e.overC.apply_symm_apply σ)

/-- Paper: Complete (IV.1.8.1.3), p. 398. The geometric fibre product. -/
@[expose] def geometricGroup : Subgroup (GE × Dhat) :=
  matching (geometricCharacter e).toMonoidHom (lambdaV F D.v).toMonoidHom

/-- Paper: Complete (IV.1.8.1.3), p. 398. Matching pairs on the geometric generic fibre. -/
theorem mem_geometricGroup (x : GE × Dhat) :
    x ∈ geometricGroup e ↔ thetaAb e (ab x.1) = lambdaV F D.v x.2 := by
  calc
    x ∈ geometricGroup e ↔ geometricCharacter e x.1 = lambdaV F D.v x.2 :=
      mem_matching _ _ x
    _ ↔ _ := by rw [geometricCharacter_apply]

/-- Paper: Complete (IV.1.8.1.3), p. 398. Geometric generic case, with
both coordinates fixed by the continuous quotient and the finite D-sets. -/
theorem intergeom :
    ∃! t : Aut (fiber p.pc) ≃ₜ* geometricGroup e, ∀ γ,
      (t γ).val = (e.overC (rightPi p.pc γ), scalar p.pc γ) := by
  let h := e.overC.toHomeomorph.prodCongr (Homeomorph.refl Dhat)
  have hm (x : Aut p.pc.fiber × Dhat) : x ∈ middle p .geom ↔ h x ∈ geometricGroup e := by
    calc
      x ∈ middle p .geom ↔ thetaC p x.1 = lambdaV F D.v x.2 := mem_middle p .geom x
      _ ↔ thetaC p (e.overC.symm (e.overC x.1)) = lambdaV F D.v x.2 := by
        rw [e.overC.symm_apply_apply]
      _ ↔ h x ∈ geometricGroup e := Iff.rfl
  let q : middle p .geom ≃ₜ* geometricGroup e :=
    ContinuousMulEquiv.mk' (h.subtype hm) fun x y ↦
      Subtype.ext (Prod.ext (map_mul e.overC x.val.1 y.val.1) rfl)
  let t := (intergroup p .geom).trans q
  have ht (γ : Aut (fiber p.pc)) : (t γ).val = (e.overC (rightPi p.pc γ), scalar p.pc γ) :=
    congrArg h (intergroup_apply p .geom γ)
  exact ⟨t, ht, fun s hs ↦ ContinuousMulEquiv.ext fun γ ↦
    Subtype.ext ((hs γ).trans (ht γ).symm)⟩

end Masullo.PartIV.Chapter1.IntermediateQuotient
