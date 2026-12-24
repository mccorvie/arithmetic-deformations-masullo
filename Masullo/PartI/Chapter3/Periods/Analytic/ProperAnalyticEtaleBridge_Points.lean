module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Points_Imports

/-!
# Lifting adic points through an étale scheme over an affinoid test

Paper: Complete Theorem I.3.5.3.2, p. 103. Localize a standard étale
presentation in a finite free algebra. Extend the valuation with prescribed
support through the finite algebra, then invert the denominator near it.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.ProperBeta

open CategoryTheory CategoryTheory.Limits TauCeti Huber ValuationSpectrum
open Masullo.Foundations.PrismaticSite.Analytification
open AlgebraicGeometry (Scheme Spec Etale)
open PreAdicSpace

section Algebra

variable {B : Test}

private theorem invertNear (x : B.space.obj) (s : B.R)
    (hs : s ∉ (B.valuations x).val.supp) :
    ∃ (C : Test) (u : C.space ⟶ B.space), IsOpenImmersion u.hom ∧
      x ∈ Set.range u.hom.base ∧ IsUnit ((Test.pull u).toRingHom s) := by
  obtain ⟨C, u, hu, hx, hr⟩ := Local.near B.space.property
    ((isOpen_setOf_notMem_supp B.pair.plus s).preimage B.valuations.continuous) (x := x) hs
  let f : C.space ⟶ B.space := ObjectProperty.homMk u
  refine ⟨C, f, hu, hx, (isUnit_iff_forall_mem_spa_notMem_supp C.pair.plus
    C.pair.isRingOfIntegralElements _).mpr ?_⟩
  intro v hv
  obtain ⟨y, hy⟩ := C.valuations.surjective ⟨v, hv⟩
  have hh : s ∉ (B.valuations (f.hom.base y)).val.supp := hr ⟨y, rfl⟩
  rw [Test.valuations_apply, hy, Pair.Hom.spaComap_val, supp_comap] at hh
  exact hh

private theorem finite_lift [IsTateRing B.R] [IsStronglyNoetherian B.R]
    (x : B.space.obj) (W : Type) [CommRing W] [Algebra B.R W] [Module.Finite B.R W]
    [Module.Free B.R W] (q : Ideal W) [q.IsPrime]
    (h : q.comap (algebraMap B.R W) = (B.valuations x).val.supp)
    (g : W) (hg : g ∉ q) :
    ∃ (C : Test) (u : C.space ⟶ B.space) (l : W →+* C.R),
      x ∈ Set.range u.hom.base ∧ l.comp (algebraMap B.R W) = (Test.pull u).toRingHom ∧
      IsUnit (l g) := by
  let _ : TopologicalSpace W := moduleTopology B.R W
  have : IsModuleTopology B.R W := ⟨rfl⟩
  have : IsTopologicalRing W := IsModuleTopology.isTopologicalRing B.R W
  have : IsTateRing W := IsTateRing.of_isModuleTopology (A := B.R)
  let _ : UniformSpace W := IsTopologicalAddGroup.rightUniformSpace W
  have : IsUniformAddGroup W := isUniformAddGroup_of_addCommGroup
  obtain ⟨_, _⟩ := isNaturallyComplete_iff.mp
    (IsNaturallyComplete.of_projective (A := B.R) (M := W))
  let a := Pair.finiteAlgebra.algebraHom B.pair W
  have he : a.toRingHom = algebraMap B.R W := Pair.finiteAlgebra.algebraHom_toRingHom _ _
  have ha : a.IsFinite := by
    apply Pair.Hom.isFinite_of_finite_of_isIntegral_plus
    · rw [he]
      exact RingHom.finite_algebraMap.mpr inferInstance
    · rw [he]
      exact fun _ hb => (Pair.mem_finiteAlgebra_plus _ _).mp hb
  have : IsStronglyNoetherian W :=
    ha.isTopologicallyFiniteType.isTopologicallyFiniteType_toRingHom.isStronglyNoetherian
  let D := Test.ofStrong (B.pair.finiteAlgebra W)
  let v : D.space ⟶ B.space := Test.map a
  obtain ⟨w, hw, hwq, hwv⟩ := exists_mem_spa_supp_eq_comap_eq (B.valuations x).property q h
  obtain ⟨z, hz⟩ := D.valuations.surjective ⟨w, (Pair.finiteAlgebra_plus B.pair W).symm ▸ hw⟩
  have hx : v.hom.base z = x := by
    apply B.valuations.injective
    rw [Test.valuations_apply, hz]
    apply Subtype.ext
    rw [Pair.Hom.spaComap_val, show Test.pull v = a from Test.pull_map (B := D) (C := B) a, he]
    exact hwv
  have hgz : g ∉ (D.valuations z).val.supp := by rw [hz]; exact hwq.symm ▸ hg
  obtain ⟨C, u, _, ⟨y, hy⟩, hu⟩ := invertNear z g hgz
  refine ⟨C, u ≫ v, (Test.pull u).toRingHom, ⟨y, ?_⟩, ?_, hu⟩
  · change v.hom.base (u.hom.base y) = x
    rw [hy, hx]
  · rw [Test.pull_comp, show Test.pull v = a from Test.pull_map (B := D) (C := B) a, ← he]
    erw [Pair.Hom.toRingHom_comp]
    rfl

private theorem standard_lift [IsTateRing B.R] [IsStronglyNoetherian B.R]
    (x : B.space.obj) {S : Type} [CommRing S] [Algebra B.R S]
    (P : StandardEtalePresentation B.R S) (q : Ideal S) [q.IsPrime]
    (h : q.comap (algebraMap B.R S) = (B.valuations x).val.supp) :
    ∃ (C : Test) (u : C.space ⟶ B.space) (l : S →+* C.R),
      x ∈ Set.range u.hom.base ∧ l.comp (algebraMap B.R S) = (Test.pull u).toRingHom := by
  let W := AdjoinRoot P.f
  let g := AdjoinRoot.mk P.f P.g
  let e := P.equivRing.trans P.P.equivAwayAdjoinRoot
  have : Module.Finite B.R W := P.monic_f.finite_adjoinRoot
  have : Module.Free B.R W := P.monic_f.free_adjoinRoot
  let j : W →+* S := e.symm.toAlgHom.toRingHom.comp (algebraMap W (Localization.Away g))
  have hj : j.comp (algebraMap B.R W) = algebraMap B.R S := by
    unfold j
    rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
    exact RingHom.ext fun x => e.symm.commutes x
  have hq : (q.comap j).comap (algebraMap B.R W) = (B.valuations x).val.supp := by
    rw [Ideal.comap_comap, hj, h]
  have hg : g ∉ q.comap j := fun hg => (inferInstance : q.IsPrime).ne_top
    (Ideal.eq_top_of_isUnit_mem _ hg ((IsLocalization.Away.algebraMap_isUnit g).map
      e.symm.toAlgHom.toRingHom))
  obtain ⟨C, u, l, hx, hl, hg'⟩ := finite_lift x W (q.comap j) hq g hg
  let m := Localization.awayLift l g hg'
  refine ⟨C, u, m.comp e.toAlgHom.toRingHom, hx, ?_⟩
  have hm : m.comp (algebraMap W (Localization.Away g)) = l :=
    IsLocalization.Away.lift_comp g hg'
  rw [RingHom.comp_assoc, show e.toAlgHom.toRingHom.comp (algebraMap B.R S) =
    algebraMap B.R (Localization.Away g) from RingHom.ext e.commutes,
    IsScalarTower.algebraMap_eq B.R W (Localization.Away g), ← RingHom.comp_assoc, hm, hl]

private theorem algebra_lift [IsTateRing B.R] [IsStronglyNoetherian B.R]
    (x : B.space.obj) {S : Type} [CommRing S] [Algebra B.R S] [Algebra.Etale B.R S]
    (q : Ideal S) [q.IsPrime] (h : q.comap (algebraMap B.R S) = (B.valuations x).val.supp) :
    ∃ (C : Test) (u : C.space ⟶ B.space) (l : S →+* C.R),
      x ∈ Set.range u.hom.base ∧ l.comp (algebraMap B.R S) = (Test.pull u).toRingHom := by
  obtain ⟨b, hb, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := B.R) q
  let S' := Localization.Away b
  let q' := q.map (algebraMap S S')
  have hd := (Ideal.disjoint_powers_iff_notMem_of_isPrime _).mpr hb
  have : q'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (.powers b) S' _ ‹_› hd
  have hq : q'.comap (algebraMap S S') = q :=
    IsLocalization.under_map_of_isPrime_disjoint (.powers b) S' ‹_› hd
  have h' : q'.comap (algebraMap B.R S') = (B.valuations x).val.supp := by
    rw [IsScalarTower.algebraMap_eq B.R S S', ← Ideal.comap_comap, hq, h]
  obtain ⟨P⟩ := hstd.nonempty_standardEtalePresentation
  obtain ⟨C, u, l, hx, hl⟩ := standard_lift x P q' h'
  refine ⟨C, u, l.comp (algebraMap S S'), hx, ?_⟩
  rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq, hl]

end Algebra

section Schemes

variable {B : Test} [IsTateRing B.R] [IsStronglyNoetherian B.R]

private theorem affine_lift (x : B.space.obj) {S : CommRingCat.{0}}
    (f : Spec S ⟶ Spec (CommRingCat.of B.R)) (hf : Etale f) (q : Spec S)
    (hq : f q = (⟨(B.valuations x).val.supp, inferInstance⟩ : PrimeSpectrum B.R)) :
    ∃ (C : Test) (u : C.space ⟶ B.space) (l : Spec (CommRingCat.of C.R) ⟶ Spec S),
      x ∈ Set.range u.hom.base ∧ l ≫ f = sp (Test.pull u).toRingHom := by
  obtain ⟨v, rfl⟩ := AlgebraicGeometry.Spec.map_surjective f
  let := v.hom.toAlgebra
  have : Algebra.Etale B.R S := RingHom.etale_algebraMap.mp
    ((AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @Etale.{0})).mp hf)
  have h : q.asIdeal.comap (algebraMap B.R S) = (B.valuations x).val.supp :=
    congrArg PrimeSpectrum.asIdeal hq
  have : q.asIdeal.IsPrime := q.isPrime
  obtain ⟨C, u, l, hx, hl⟩ := algebra_lift x q.asIdeal h
  exact ⟨C, u, sp l, hx, (sp_comp l v.hom).symm.trans (congrArg sp hl)⟩

/-- An algebraic lift of the support through an étale morphism can be
realized over an affinoid test mapping to the given adic point. -/
theorem etale_test_lift (x : B.space.obj) {X Y : Scheme.{0}}
    (m : Spec (CommRingCat.of B.R) ⟶ X) (f : Y ⟶ X) (hf : Etale f)
    (h : m (⟨(B.valuations x).val.supp, inferInstance⟩ : PrimeSpectrum B.R) ∈ Set.range f) :
    ∃ (C : Test) (u : C.space ⟶ B.space) (l : Spec (CommRingCat.of C.R) ⟶ Y),
      x ∈ Set.range u.hom.base ∧ l ≫ f = sp (Test.pull u).toRingHom ≫ m := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback _ _ hy.symm
  let c := (pullback m f).affineOpenCover
  obtain ⟨q, hq⟩ := c.covers z
  let i := c.f (c.idx z)
  have he : (i ≫ pullback.fst m f) q =
      (⟨(B.valuations x).val.supp, inferInstance⟩ : PrimeSpectrum B.R) :=
    (congrArg (pullback.fst m f) hq).trans hz
  obtain ⟨C, u, l, hx, hl⟩ := affine_lift x (i ≫ pullback.fst m f) inferInstance q he
  refine ⟨C, u, l ≫ i ≫ pullback.snd m f, hx, ?_⟩
  rw [← hl, Category.assoc, Category.assoc, Category.assoc, Category.assoc, pullback.condition]

end Schemes

section Charts

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {X Y : Scheme.{0}} {s : X ⟶ Spec (CommRingCat.of K)} {t : Y ⟶ Spec (CommRingCat.of K)}

private theorem lift_chart (D : SchemeCover s) (E : SchemeCover t)
    {B : Test} [IsTateRing B.R] [IsStronglyNoetherian B.R]
    (x : B.space.obj) {i : E.I} (a : B.space.obj ⟶ (E.atlas.U i).X)
    (f : X ⟶ Y) (hf : f ≫ t = s) (he : Etale f)
    (h : (E.atlas.U i).alg a (⟨(B.valuations x).val.supp, inferInstance⟩ : PrimeSpectrum B.R)
      ∈ Set.range f) :
    (a ≫ E.atlas.incl i).base x ∈ Set.range (D.map E f hf).hom.base := by
  obtain ⟨C, u, l, ⟨y, rfl⟩, hl⟩ := etale_test_lift x ((E.atlas.U i).alg a) f he h
  have e : l ≫ f = (E.atlas.U i).alg (u.hom ≫ a) :=
    hl.trans ((E.atlas.U i).res (B := B) (C := C) u.hom a).symm
  have k := point_of_lift D E f hf y (u.hom ≫ a) l e
  rw [Category.assoc, comp_base_apply] at k
  exact k

private theorem chart_tate {A : Type} [CommRing A] [Algebra K A]
    (P : Presentation K A) (n : ℕ) : IsTateRing (P.chart n).R ∧
      IsStronglyNoetherian (P.chart n).R :=
  ⟨inferInstanceAs (IsTateRing (_ ⧸ P.relations n)),
    IsStronglyNoetherian.quotient (P.relations n) (P.closed_relations n)⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The support of a chart valuation
is a scheme point which detects all étale arrows that lift the given adic point. -/
theorem point_lifting (E : SchemeCover t) (x : E.space.obj) :
    ∃ y : Y, ∀ {X : Scheme.{0}} {s : X ⟶ Spec (CommRingCat.of K)} (D : SchemeCover s)
      (f : X ⟶ Y) (hf : f ≫ t = s), Etale f → y ∈ Set.range f →
      x ∈ Set.range (D.map E f hf).hom.base := by
  obtain ⟨i, y, rfl⟩ := E.atlas.cover x
  let P := (E.U i).P
  obtain ⟨n, z, rfl⟩ := P.cover y
  let a : (P.chart n).space.obj ⟶ (E.atlas.U i).X := (P.incl n).hom
  let v := ((P.chart n).valuations z).val
  obtain ⟨ht, hn⟩ := chart_tate P n
  refine ⟨(E.atlas.U i).alg a (⟨v.supp, inferInstance⟩ : PrimeSpectrum (P.chart n).R), ?_⟩
  intro X s D f hf he h
  exact lift_chart D E z a f hf he h

end Charts

end Masullo.Complete.BettiLattices.ProperBeta
