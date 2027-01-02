module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_StageOpen
import TauCeti.RingTheory.Huber.ModuleTopology.FiniteEtale
import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.OpenMap
import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.OpenImmersion
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StronglyNoetherian
import TauCeti.RingTheory.Huber.ModuleTopology.EtaleCancellation
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Mono
import Mathlib.RingTheory.Ideal.IdempotentFG
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_StageRank
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_StageSplit
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_StageSheets
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_StageTensor
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_StageNeighborhood
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticLocalRootsLift_Approximation

/-!
# Ordinary étale descent by Laurent and finite étale covers

Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1 Lemmas 4.5 and 4.10.
The rank denominator is chosen before shrinking the target. Even after
a further restriction to an open chart, the splitting cover gives enough
sections to hit every point in the common open.
-/

public section

namespace Masullo.Foundations.PrismaticSite.AnalyticSite.Refinement

open CategoryTheory CategoryTheory.Limits TensorProduct
open TauCeti TauCeti.AdicSpace TauCeti.Huber
open TauCeti.PreAdicSpace (IsOpenImmersion)

section

variable {A B C : TateChart.{0}}

private theorem tensorChart [IsStronglyNoetherian B.R]
    (f : B.space ⟶ A.space) (g : C.space ⟶ A.space) (hg : FiniteChart g) :
    letI := (ringMap f).toAlgebra
    letI := (ringMap g).toAlgebra
    ∃ (D : TateChart.{0}) (p : D.space ⟶ B.space) (q : D.space ⟶ C.space),
      FiniteChart p ∧ IsPullback p q f g ∧
      (∀ (x : B.space.obj) (y : C.space.obj), f.hom.base x = g.hom.base y →
        ∃ z : D.space.obj, p.hom.base z = x ∧ q.hom.base z = y) ∧
      letI := (ringMap p).toAlgebra
      Nonempty (B.R ⊗[A.R] C.R ≃ₐ[B.R] D.R) := by
  let : Algebra A.R B.R := (ringMap f).toAlgebra
  let : Algebra A.R C.R := (ringMap g).toAlgebra
  obtain ⟨D, p, q, _, hp, sq, hit, _, e, he, _⟩ := stageTensor f g hg
  let : Algebra B.R D.R := (ringMap p).toAlgebra
  have w : D.R ≃ₐ[B.R] B.R ⊗[A.R] C.R :=
    AlgEquiv.ofCommutes (A₂ := B.R ⊗[A.R] C.R) e he
  exact ⟨D, p, q, hp, sq, hit, ⟨w.symm⟩⟩

end

section

open TopologicalSpace
open Masullo.Complete.BettiLattices.FormalGluing.AnalyticLocalRoots
  (pointAt pointAt_supp isUnit_of_forall_supp)

variable {X Y Z : AdicSpace.{0}}

/- Local form of the section argument in AnalyticEtaleSite_Geometry.
Here we need the open immersion itself to compare two sections on an
actual neighbourhood. Étale cancellation alone would lose that datum. -/
private theorem neighborhood (hX : X.IsLocallyNoetherianAnalytic) (x : X.obj)
    {O : Set X.obj} (ho : IsOpen O) (hx : x ∈ O) :
    ∃ (B : TateChart.{0}) (i : B.space ⟶ X), IsStronglyNoetherian B.R ∧
      IsOpenImmersion i.hom ∧ x ∈ Set.range i.hom.base ∧ Set.range i.hom.base ⊆ O := by
  obtain ⟨W, hW, hxW, hWO⟩ := Opens.isBasis_iff_nbhd.mp
    hX.isBasis_stronglyNoetherianAffinoidOpens (U := ⟨O, ho⟩) hx
  obtain ⟨R, _, _, _, _, _, _, _, _, T, P, hP, ⟨e⟩⟩ :=
    (PreAdicSpace.isStronglyNoetherianAffinoid_iff _).mp
      ((PreAdicSpace.mem_propOpens_iff _).mp hW)
  have hR : IsStablySheafyRing.{0,0} R := isStablySheafyRing_of_isStronglyNoetherian
  have hT := hR.isSheafyRing.isSheafyForEveryPresentation T.isRingOfIntegralElements
  let B : TateChart.{0} := { R := R, pair := T, sheaf := hT }
  let E : B.space ≅ X.restrict W := (ofPairIsoOfPresentation T hT P hP) ≪≫
    ObjectProperty.isoMk PreAdicSpace.isAdic e.symm
  refine ⟨B, E.hom ≫ X.ofRestrict W, inferInstance, inferInstance, ?_, ?_⟩
  · refine ⟨E.inv.hom.base ⟨x, hxW⟩, ?_⟩
    exact Eq.trans (congrArg (fun k : X.restrict W ⟶ X ↦ k.hom.base ⟨x, hxW⟩)
      (E.inv_hom_id_assoc (X.ofRestrict W))) (ofRestrict_base_apply X W _)
  · rintro _ ⟨z, rfl⟩
    rw [comp_hom_base_apply, ofRestrict_base_apply]
    exact hWO (E.hom.hom.base z).property


private theorem unit_of_range {A B T : TateChart.{0}} (s : B.space ⟶ A.space)
    (i : T.space ⟶ A.space) (hi : Set.range i.hom.base ⊆ Set.range s.hom.base)
    (t : A.R) (ht : ringMap s t = 1) : IsUnit (ringMap i t) := by
  apply isUnit_of_forall_supp
  intro x hx
  obtain ⟨y, hy⟩ := hi ⟨x, rfl⟩
  have h : t ∈ (pointAt A (i.hom.base x)).val.supp := by
    rw [← pointAt_supp]
    exact hx
  rw [← hy, ← pointAt_supp, Ideal.mem_comap, ht] at h
  exact (Ideal.IsPrime.ne_top inferInstance) ((Ideal.eq_top_iff_one _).mpr h)

private theorem sectionRing {R B T : Type} [CommRing R] [CommRing B] [CommRing T]
    (s : R →+* B) (g : B →+* R) (i : R →+* T) (hs : s.Etale)
    (h : s.comp g = RingHom.id B) (hu : ∀ t, s t = 1 → IsUnit (i t)) :
    (i.comp g).comp s = i := by
  let := s.toAlgebra
  have : Algebra.Etale R B := hs
  have inv (b : B) : s (g b) = b := DFunLike.congr_fun h b
  have surj : Function.Surjective (algebraMap R B) := fun b ↦ ⟨g b, inv b⟩
  have hfg : (RingHom.ker s).FG :=
    Algebra.FinitePresentation.ker_fG_of_surjective (Algebra.ofId R B) surj
  obtain ⟨e, he, hk⟩ := (Ideal.isIdempotentElem_iff_of_fg _ hfg).mp
    ((Algebra.FormallyEtale.iff_of_surjective surj).mp inferInstance)
  have hse : s e = 0 := RingHom.mem_ker.mp (hk.symm ▸ Ideal.subset_span (Set.mem_singleton e))
  have hunit := hu (1 - e) (by rw [map_sub, hse, map_one, sub_zero])
  have hie : i e = 0 := by
    apply hunit.mul_right_inj.mp
    rw [← map_mul, sub_mul, one_mul, he.eq, sub_self, map_zero, mul_zero]
  ext t
  have ht : g (s t) - t ∈ RingHom.ker s := by
    rw [RingHom.mem_ker, map_sub, inv, sub_self]
  rw [hk, Ideal.mem_span_singleton] at ht
  obtain ⟨a, ha⟩ := ht
  rw [RingHom.comp_apply, RingHom.comp_apply, ← sub_eq_zero, ← map_sub, ha, map_mul, hie, zero_mul]

private theorem openSection {A B : TateChart.{0}} {g : B.space ⟶ A.space} (hg : FiniteChart g)
    (hA : A.space.IsLocallyNoetherianAnalytic) (s : A.space ⟶ B.space) (hs : s ≫ g = 𝟙 _)
    (x : A.space.obj) :
    ∃ (T : AdicSpace.{0}) (u : T ⟶ A.space), IsOpenImmersion u.hom ∧
      x ∈ Set.range u.hom.base ∧ IsOpenImmersion (u ≫ s).hom := by
  let φ := ofPairHomEquiv B.sheaf A.sheaf s
  let ψ := ofPairHomEquiv A.sheaf B.sheaf g
  have he : φ.comp ψ = Pair.Hom.id _ := by
    erw [← ofPairHomEquiv_comp A.sheaf B.sheaf A.sheaf s g, hs, ofPairHomEquiv_id]
  have hφ : φ.IsFiniteEtale := Pair.Hom.IsFiniteEtale.of_comp
    (Pair.Hom.IsFiniteEtale.etale hg) (he.symm ▸ Pair.Hom.isFiniteEtale_id _)
  have ho := (FiniteChart.geom (f := s) hφ).isOpenMap.isOpen_range
  obtain ⟨T, i, _, hi, ⟨t, ht⟩, hr⟩ :=
    neighborhood (hg.geom.isLocallyNoetherianAnalytic_source hA) _ ho ⟨x, rfl⟩
  have comm : (i ≫ g) ≫ s = i := by
    apply (ofPairHomEquiv B.sheaf T.sheaf).injective
    erw [ofPairHomEquiv_comp B.sheaf A.sheaf T.sheaf (i ≫ g) s,
      ofPairHomEquiv_comp A.sheaf B.sheaf T.sheaf i g]
    apply Pair.Hom.ext
    rw [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_comp]
    exact sectionRing φ.toRingHom ψ.toRingHom
      (ofPairHomEquiv B.sheaf T.sheaf i).toRingHom hφ.etale
      (by rw [← Pair.Hom.toRingHom_comp, he, Pair.Hom.toRingHom_id]) (unit_of_range s i hr)
  have : Mono s := mono_of_mono_fac (show s ≫ g = 𝟙 _ from hs)
  have hp := IsPullback.of_id_snd_comp_mono (i ≫ g) s
  rw [comm] at hp
  refine ⟨T.space, i ≫ g, isOpenImmersion_fst_of_isPullback hp, ⟨t, ?_⟩, by rw [comm]; exact hi⟩
  rw [comp_hom_base_apply, ht, ← comp_hom_base_apply, hs]
  simp

private theorem cancelOpen (f : X ⟶ Y) (g : Y ⟶ Z) [IsOpenImmersion g.hom]
    (h : IsOpenImmersion (f ≫ g).hom) : IsOpenImmersion f.hom := by
  have hr := (exists_comp_eq_iff_of_isOpenImmersion g (f ≫ g)).mp ⟨f, rfl⟩
  rw [liftOfIsOpenImmersion_uniq g (f ≫ g) hr f rfl]
  infer_instance

private theorem sectionLocal {g : Y ⟶ X} (hg : IsEtaleLocalDescription g)
    (hX : X.IsLocallyNoetherianAnalytic) (s : X ⟶ Y) (hs : s ≫ g = 𝟙 _) (x : X.obj) :
    ∃ (T : AdicSpace.{0}) (u : T ⟶ X), IsOpenImmersion u.hom ∧
      x ∈ Set.range u.hom.base ∧ IsOpenImmersion (u ≫ s).hom := by
  obtain ⟨⟨A, C, V, i, v, j, c, hi, hv, hj, hc, w, hw, e⟩⟩ :=
    stageChart_nonempty hg (s.hom.base x)
  have hy : s.hom.base x ∈ Set.range v.hom.base := ⟨w, hw⟩
  obtain ⟨B, u, hB, hu, ⟨x₁, rfl⟩, hr⟩ := neighborhood hX x
    (v.hom.isOpenEmbedding.isOpen_range.preimage s.hom.base.hom.continuous) hy
  have hr₁ : Set.range (u ≫ s).hom.base ⊆ Set.range v.hom.base := by
    rintro _ ⟨b, rfl⟩
    rw [comp_hom_base_apply]
    exact hr ⟨b, rfl⟩
  let b := liftOfIsOpenImmersion v (u ≫ s) hr₁
  have hb : b ≫ v = u ≫ s := liftOfIsOpenImmersion_fac _ _ _
  let a := (b ≫ j) ≫ c
  have ha : a ≫ i = u := by
    dsimp only [a]
    rw [Category.assoc, Category.assoc, ← e, ← Category.assoc, hb, Category.assoc, hs,
      Category.comp_id]
  have hoa := cancelOpen a i (ha.symm ▸ hu)
  obtain ⟨D, l, k, hl, hd, _⟩ := tensorChart a c hc
  have hk := isOpenImmersion_snd_of_isPullback hd
  have comm : 𝟙 B.space ≫ a = (b ≫ j) ≫ c := Category.id_comp _
  let r := hd.lift _ _ comm
  obtain ⟨T, t, ht, ⟨z, hz⟩, hot⟩ := openSection hl (hX.of_isOpenImmersion u)
    r (hd.lift_fst _ _ comm) x₁
  have heq : (t ≫ r) ≫ k = (t ≫ b) ≫ j := by
    rw [Category.assoc, hd.lift_snd, Category.assoc]
  have ho : IsOpenImmersion ((t ≫ b) ≫ j).hom := by rw [← heq]; infer_instance
  have := cancelOpen _ _ ho
  refine ⟨T, t ≫ u, inferInstance, ⟨z, by rw [comp_hom_base_apply, hz]⟩, ?_⟩
  rw [Category.assoc, ← hb, ← Category.assoc]
  infer_instance

private theorem agreeNear {a : Y ⟶ X} (ha : IsEtaleLocalDescription a)
    (hZ : Z.IsLocallyNoetherianAnalytic) {f g : Z ⟶ Y} (e : f ≫ a = g ≫ a)
    {W : AdicSpace.{0}} (r : W ⟶ Z) (w : W.obj) (hr : r ≫ f = r ≫ g) :
    ∃ (V : AdicSpace.{0}) (i : V ⟶ Z), IsOpenImmersion i.hom ∧
      r.hom.base w ∈ Set.range i.hom.base ∧ i ≫ f = i ≫ g := by
  have := hasPullback_etale (f ≫ a) hZ ha
  let P := pullback (f ≫ a) a
  let p : P ⟶ Z := pullback.fst _ _
  let q : P ⟶ Y := pullback.snd _ _
  have sq : IsPullback p q (f ≫ a) a := .of_hasPullback _ _
  let s := sq.lift (𝟙 Z) f (Category.id_comp _)
  let t := sq.lift (𝟙 Z) g ((Category.id_comp _).trans e)
  have sp : s ≫ p = 𝟙 _ := sq.lift_fst _ _ _
  have tp : t ≫ p = 𝟙 _ := sq.lift_fst _ _ _
  have sf : s ≫ q = f := sq.lift_snd _ _ _
  have tg : t ≫ q = g := sq.lift_snd _ _ _
  have eq : r ≫ s = r ≫ t := by
    apply sq.hom_ext <;> simp only [Category.assoc, sp, tp, sf, tg, hr]
  obtain ⟨T, u, _, ⟨v, hv⟩, ho⟩ :=
    sectionLocal (etale_baseChange sq hZ ha) hZ s sp (r.hom.base w)
  let i := pullback.fst t (u ≫ s)
  let j := pullback.snd t (u ≫ s)
  refine ⟨_, i, inferInstanceAs (IsOpenImmersion (pullback.fst t (u ≫ s)).hom), ?_, ?_⟩
  · rw [show i = pullback.fst t (u ≫ s) from rfl, range_pullback_fst_of_isOpenImmersion_right]
    exact ⟨v, by rw [comp_hom_base_apply, hv, ← comp_hom_base_apply, eq, comp_hom_base_apply]⟩
  · have h : i ≫ t = j ≫ u ≫ s := pullback.condition
    have hi : i = j ≫ u := by
      simpa only [Category.assoc, sp, tp, Category.comp_id] using
        congrArg (fun k ↦ k ≫ p) h
    rw [← sf, ← tg, ← Category.assoc, ← Category.assoc, h, hi]
    simp only [Category.assoc]

end

section

open Masullo.Complete.BettiLattices.FormalGluing.AnalyticLocalRoots (chart_noetherian)

variable {X Y S : AdicSpace.{0}} {a : Y ⟶ X} {x : Y.obj}

/-- The splitting is on a neighbourhood in the original base. Retaining
the whole pullback allows tests by maps from other spaces, including
points with nontrivial residue field extensions. -/
private theorem absoluteSplit (D : StageChart a x) (hX : X.IsLocallyNoetherianAnalytic) :
    ∃ (B T E : TateChart.{0}) (i : B.space ⟶ D.A.space)
      (h : T.space ⟶ B.space) (p : E.space ⟶ T.space) (q : E.space ⟶ D.C.space),
      IsStronglyNoetherian B.R ∧ IsStronglyNoetherian T.R ∧
      IsOpenImmersion i.hom ∧ a.hom.base x ∈ Set.range (i ≫ D.k).hom.base ∧
      FiniteChart h ∧ Function.Surjective h.hom.base ∧ IsPullback p q (h ≫ i) D.g ∧
      ∀ d : E.space.obj, ∃ s : T.space ⟶ E.space,
        FiniteChart s ∧ s ≫ p = 𝟙 _ ∧ d ∈ Set.range s.hom.base := by
  let : Algebra D.A.R D.C.R := (ringMap D.g).toAlgebra
  obtain ⟨t, n, ht, hr⟩ := exists_stageRank.{0} D.finite D.point
  obtain ⟨N⟩ := D.neighborhood hX (t := t) ht
  have hB := N.strong
  let : Algebra D.A.R N.B.R := (ringMap N.i).toAlgebra
  obtain ⟨F, l, r, hl, sq, _, ⟨e⟩⟩ := tensorChart N.i D.g D.finite
  have rank := stageRank_of_algEquiv (hr N.B.R N.isUnit) (ringMap l) e
  obtain ⟨T, h, hT, hh, hs, m, ⟨w⟩⟩ := exists_stage_split hl rank
  obtain ⟨E, p, q, hp, sq₂, _, ⟨v⟩⟩ := tensorChart h l hl
  obtain ⟨b, hb⟩ := stage_split_of_tensor h l p w v
  have he : ∀ y j, b ((ofPairHomEquiv T.sheaf E.sheaf p).toRingHom y) j = y :=
    fun y j ↦ congrFun (hb y) j
  refine ⟨N.B, T, E, N.i, h, p, q ≫ r, hB, hT, N.openI, N.mem_base, hh, hs,
    sq₂.paste_vert sq, fun d ↦ ?_⟩
  obtain ⟨j, hj⟩ := stageSheet_cover hp b he d
  exact ⟨_, stageSheet_finite hp b he j, stageSheet_section hp b he j, hj⟩

private theorem matchSheet {C A E T W : AdicSpace.{0}}
    {p : E ⟶ T} {q : E ⟶ C} {h : T ⟶ A} {g : C ⟶ A}
    (sq : IsPullback p q h g)
    (cover : ∀ d : E.obj, ∃ s : T ⟶ E, IsEtaleLocalDescription s ∧
      s ≫ p = 𝟙 _ ∧ d ∈ Set.range s.hom.base)
    (hW : W.IsLocallyNoetherianAnalytic) {r : W ⟶ T} {j : W ⟶ C}
    (e : r ≫ h = j ≫ g) (w : W.obj) :
    ∃ (s : T ⟶ C) (V : AdicSpace.{0}) (v : V ⟶ W),
      s ≫ g = h ∧ w ∈ Set.range v.hom.base ∧ v ≫ r ≫ s = v ≫ j := by
  let l := sq.lift r j e
  have lp : l ≫ p = r := sq.lift_fst _ _ _
  have lq : l ≫ q = j := sq.lift_snd _ _ _
  obtain ⟨s, hs, hp, t, ht⟩ := cover (l.hom.base w)
  have := hasPullback_etale l hW hs
  let v := pullback.fst l s
  let b := pullback.snd l s
  have pb : IsPullback v b l s := .of_hasPullback _ _
  obtain ⟨z, hz, _⟩ := exists_pullback_point pb hW hs w t ht.symm
  have hv : v ≫ r = b := by
    rw [← lp, ← Category.assoc, pb.w, Category.assoc, hp, Category.comp_id]
  refine ⟨s ≫ q, _, v, ?_, ⟨z, hz⟩, ?_⟩
  · rw [Category.assoc, ← sq.w, ← Category.assoc, hp, Category.id_comp]
  · rw [← Category.assoc, hv, ← Category.assoc, ← pb.w, Category.assoc, lq]

end

section

variable {X Y S P U C T V : AdicSpace.{0}}

private theorem liftNear {m : S ⟶ X} (hm : IsEtaleLocalDescription m)
    (hP : P.IsLocallyNoetherianAnalytic) {j : U ⟶ C} (hj : IsOpenImmersion j.hom)
    {g : C ⟶ X} {d : U ⟶ S} (hd : d ≫ m = j ≫ g)
    {r : P ⟶ S} {s : P ⟶ C} (e : r ≫ m = s ≫ g)
    {v : V ⟶ P} {b : V ⟶ U} (hv : v ≫ r = b ≫ d) (hb : v ≫ s = b ≫ j)
    (z : V.obj) :
    ∃ (L : AdicSpace.{0}) (l : L ⟶ P) (k : L ⟶ U), IsOpenImmersion l.hom ∧
      v.hom.base z ∈ Set.range l.hom.base ∧ l ≫ r = k ≫ d := by
  let i := pullback.fst s j
  let u := pullback.snd s j
  have hi : IsOpenImmersion i.hom := inferInstanceAs (IsOpenImmersion (pullback.fst s j).hom)
  have sq : IsPullback i u s j := .of_hasPullback _ _
  let a := sq.lift v b hb
  have ai : a ≫ i = v := sq.lift_fst _ _ _
  have au : a ≫ u = b := sq.lift_snd _ _ _
  have he : (i ≫ r) ≫ m = (u ≫ d) ≫ m := by
    rw [Category.assoc, e, ← Category.assoc, sq.w, Category.assoc, Category.assoc, hd]
  obtain ⟨L, l, hl, ⟨w, hw⟩, h⟩ := agreeNear hm (hP.of_isOpenImmersion i) he a z
    (by rw [← Category.assoc, ai, hv, ← Category.assoc a, au])
  refine ⟨L, l ≫ i, l ≫ u, inferInstance, ⟨w, ?_⟩, ?_⟩
  · rw [comp_hom_base_apply, hw, ← comp_hom_base_apply, ai]
  · rw [Category.assoc, Category.assoc, h]

private theorem sheetLocal {m : S ⟶ X} (hm : IsEtaleLocalDescription m)
    (hP : P.IsLocallyNoetherianAnalytic) {j : U ⟶ C} (hj : IsOpenImmersion j.hom)
    {A E : AdicSpace.{0}} {k : A ⟶ X} [Mono k]
    {p : E ⟶ T} {q : E ⟶ C} {h : T ⟶ A} {g : C ⟶ A}
    (sq : IsPullback p q h g)
    (cover : ∀ e : E.obj, ∃ s : T ⟶ E, IsEtaleLocalDescription s ∧
      s ≫ p = 𝟙 _ ∧ e ∈ Set.range s.hom.base)
    {d : U ⟶ S} (hd : IsEtaleLocalDescription d) (fac : d ≫ m = j ≫ g ≫ k)
    {r : P ⟶ S} {t : P ⟶ T} (e : r ≫ m = t ≫ h ≫ k)
    (z : P.obj) (hz : r.hom.base z ∈ Set.range d.hom.base) :
    ∃ (L : AdicSpace.{0}) (l : L ⟶ P) (a : L ⟶ U), IsOpenImmersion l.hom ∧
      z ∈ Set.range l.hom.base ∧ l ≫ r = a ≫ d := by
  have := hasPullback_etale r hP hd
  let i := pullback.fst r d
  let b := pullback.snd r d
  have pb : IsPullback i b r d := .of_hasPullback _ _
  obtain ⟨y, hy⟩ := hz
  obtain ⟨w, hw, _⟩ := exists_pullback_point pb hP hd z y hy.symm
  have eq : (i ≫ t) ≫ h = (b ≫ j) ≫ g := by
    apply (cancel_mono k).mp
    simp only [Category.assoc, ← e, ← fac, ← Category.assoc i r, pb.w]
  have hW := (etale_baseChange pb hP hd).isLocallyNoetherianAnalytic_source hP
  obtain ⟨s, V, v, hs, ⟨x, hx⟩, hv⟩ := matchSheet sq cover hW eq w
  have he : r ≫ m = (t ≫ s) ≫ g ≫ k := by
    rw [e, Category.assoc, ← Category.assoc s, hs]
  have h₁ : (v ≫ i) ≫ r = (v ≫ b) ≫ d := by rw [Category.assoc, pb.w, Category.assoc]
  have h₂ : (v ≫ i) ≫ t ≫ s = (v ≫ b) ≫ j := by
    simpa only [Category.assoc] using hv
  have ans := liftNear hm hP hj fac he h₁ h₂ x
  rwa [comp_hom_base_apply, hx, hw] at ans

end

section

open Masullo.Complete.BettiLattices.FormalGluing.AnalyticLocalRoots (chart_noetherian)

variable {S : TateChart.{0}} {X Y : AdicSpace.{0}} {m : S.space ⟶ X}

private theorem localRefinement (hX : X.IsLocallyNoetherianAnalytic)
    (hm : IsEtaleLocalDescription m) {a : Y ⟶ S.space}
    (ha : IsEtaleLocalDescription a) (ham : IsEtaleLocalDescription (a ≫ m)) (x : Y.obj) :
    ∃ O : Set S.space.obj, IsOpen O ∧ a.hom.base x ∈ O ∧
    ∀ (B : TateChart.{0}) [IsStronglyNoetherian B.R] (i : B.space ⟶ S.space),
      IsOpenImmersion i.hom → Set.range i.hom.base ⊆ O →
      ∃ (P : TateChart.{0}) (l : P.space ⟶ B.space), IsStronglyNoetherian P.R ∧
        FiniteChart l ∧ Function.Surjective l.hom.base ∧
        IsEtaleLocalDescription (l ≫ i ≫ m) ∧
        ∀ z : P.space.obj, ∃ (L : AdicSpace.{0}) (b : L ⟶ P.space) (v : L ⟶ Y),
          IsOpenImmersion b.hom ∧ z ∈ Set.range b.hom.base ∧ b ≫ l ≫ i = v ≫ a := by
  obtain ⟨D⟩ := stageChart_nonempty ham x
  obtain ⟨A, T, E, j, h, p, q, _, _, hj, hx, hh, hs, sq, cov⟩ := absoluteSplit D hX
  have hk := D.openK
  have hu := D.openU
  have hd := ha.isOpenImmersion_comp D.u
  have ho := (j ≫ D.k).hom.isOpenEmbedding.isOpen_range.preimage m.hom.base.hom.continuous
  refine ⟨_, hd.isOpenMap.isOpen_range.inter ho, ⟨⟨D.w, ?_⟩, ?_⟩, ?_⟩
  · rw [comp_hom_base_apply, D.over]
  · rw [comp_hom_base_apply] at hx
    exact hx
  intro B hB i hi hr
  have hr₁ : Set.range (i ≫ m).hom.base ⊆ Set.range (j ≫ D.k).hom.base := by
    rintro _ ⟨z, rfl⟩
    rw [comp_hom_base_apply]
    exact (hr ⟨z, rfl⟩).2
  let f := liftOfIsOpenImmersion (j ≫ D.k) (i ≫ m) hr₁
  have hf : f ≫ j ≫ D.k = i ≫ m := liftOfIsOpenImmersion_fac _ _ _
  obtain ⟨P, l, t, hP, hl, pb, hit, _⟩ := stageTensor f h hh
  have hsurj : Function.Surjective l.hom.base := by
    intro z
    obtain ⟨w, hw⟩ := hs (f.hom.base z)
    obtain ⟨v, hv, _⟩ := hit z w hw.symm
    exact ⟨v, hv⟩
  have ht := (IsEtaleLocalDescription.of_isFiniteEtale hh.geom).comp_isOpenImmersion
    (j ≫ D.k) hX.isAnalytic
  have pbX := pb.comp_monoTC (j ≫ D.k)
  rw [hf] at pbX
  refine ⟨P, l, hP, hl, hsurj, etale_product pbX hX (hm.isOpenImmersion_comp i) ht, ?_⟩
  intro z
  have ef : (D.u ≫ a) ≫ m = D.j ≫ D.g ≫ D.k := by rw [Category.assoc, D.fac]
  have e : (l ≫ i) ≫ m = t ≫ (h ≫ j) ≫ D.k := by
    rw [Category.assoc, pbX.w, Category.assoc h]
  have hz : (l ≫ i).hom.base z ∈ Set.range (D.u ≫ a).hom.base := by
    rw [comp_hom_base_apply]
    exact (hr ⟨_, rfl⟩).1
  obtain ⟨L, b, v, hb, hy, he⟩ :=
    sheetLocal hm (chart_noetherian P) D.openJ sq (fun d ↦ by
      obtain ⟨s, h₁, h₂, h₃⟩ := cov d
      exact ⟨s, .of_isFiniteEtale h₁.geom, h₂, h₃⟩) hd ef e z hz
  exact ⟨L, b, v ≫ D.u, hb, hy, by rw [he, Category.assoc]⟩

variable [IsStronglyNoetherian S.R]

private theorem openInduction
    (P : ∀ B : TateChart.{0}, (B.space ⟶ S.space) → Prop)
    (empty : ∀ (B : TateChart.{0}) (g : B.space ⟶ S.space),
      IsStronglyNoetherian B.R → IsEtaleLocalDescription (g ≫ m) →
      IsEmpty B.space.obj → P B g)
    (cut : ∀ (B : TateChart.{0}) (g : B.space ⟶ S.space),
      IsStronglyNoetherian B.R → IsEtaleLocalDescription (g ≫ m) →
      ∀ (f : B.R) (D : Bool → TateChart.{0}) (i : ∀ b, (D b).space ⟶ B.space),
        (∀ b, IsLaurentSide f b (i b)) → (∀ b, P (D b) (i b ≫ g)) → P B g)
    {A : TateChart.{0}} [IsStronglyNoetherian A.R]
    (g : A.space ⟶ S.space) (hg : IsEtaleLocalDescription (g ≫ m))
    {ι : Type*} (U : ι → Set A.space.obj) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ x, ∃ i, x ∈ U i)
    (leaf : ∀ (B : TateChart.{0}) (i : B.space ⟶ A.space), IsStronglyNoetherian B.R →
      IsOpenImmersion i.hom → ∀ k, Set.range i.hom.base ⊆ U k → P B (i ≫ g)) :
    P A g := by
  have glue : ChartLaurentGluing (A := A) (fun B i ↦ P B (i ≫ g)) := by
    intro B i hB hi f D j hj ih
    apply cut B (i ≫ g) hB (by rw [Category.assoc]; exact hg.isOpenImmersion_comp i) f D j hj
    intro b
    rw [← Category.assoc]
    exact ih b
  have H := glue.of_open_cover_or_empty (𝟙 _) inferInstance U ho hc
  simp only [Category.id_comp, Category.comp_id] at H
  exact H (fun _ he ↦ empty _ _ inferInstance hg he) leaf

/-- Paper: Complete I.3.5.3.1, pp. 102–103, via Sch1 Lemma 4.10. Descent
for a jointly surjective family on the small étale site reduces to empty
charts, factorization, Laurent cuts and finite étale surjections. All
intermediate charts carry an étale structure map to the original base. -/
theorem etaleStageInduction (hX : X.IsLocallyNoetherianAnalytic)
    (hm : IsEtaleLocalDescription m) {ι : Type*} {Z : ι → AdicSpace.{0}}
    (a : ∀ j, Z j ⟶ S.space) (ha : ∀ j, IsEtaleLocalDescription (a j))
    (ham : ∀ j, IsEtaleLocalDescription (a j ≫ m))
    (hc : ∀ x : S.space.obj, ∃ j, x ∈ Set.range (a j).hom.base)
    (P : ∀ B : TateChart.{0}, (B.space ⟶ S.space) → Prop)
    (empty : ∀ (B : TateChart.{0}) (g : B.space ⟶ S.space),
      IsStronglyNoetherian B.R → IsEtaleLocalDescription (g ≫ m) →
      IsEmpty B.space.obj → P B g)
    (factor : ∀ (B : TateChart.{0}) (g : B.space ⟶ S.space),
      IsStronglyNoetherian B.R → IsEtaleLocalDescription (g ≫ m) →
      ∀ j (b : B.space ⟶ Z j), g = b ≫ a j → P B g)
    (cut : ∀ (B : TateChart.{0}) (g : B.space ⟶ S.space),
      IsStronglyNoetherian B.R → IsEtaleLocalDescription (g ≫ m) →
      ∀ (f : B.R) (D : Bool → TateChart.{0}) (i : ∀ b, (D b).space ⟶ B.space),
        (∀ b, IsLaurentSide f b (i b)) → (∀ b, P (D b) (i b ≫ g)) → P B g)
    (finite : ∀ (B : TateChart.{0}) (g : B.space ⟶ S.space),
      IsStronglyNoetherian B.R → IsEtaleLocalDescription (g ≫ m) →
      ∀ (T : TateChart.{0}) (l : T.space ⟶ B.space), IsStronglyNoetherian T.R →
        FiniteChart l → Function.Surjective l.hom.base → IsEtaleLocalDescription (l ≫ g ≫ m) →
        P T (l ≫ g) → P B g) :
    P S (𝟙 _) := by
  choose U ho hx H using fun j y ↦ localRefinement hX hm (ha j) (ham j) y
  refine openInduction P empty cut _ (by rw [Category.id_comp]; exact hm)
    (fun k : Σ j, (Z j).obj ↦ U k.1 k.2) (fun k ↦ ho _ _) ?_ ?_
  · intro x
    obtain ⟨j, y, rfl⟩ := hc x
    exact ⟨⟨j, y⟩, hx j y⟩
  intro B i hB hi k hr
  rw [Category.comp_id]
  obtain ⟨T, l, hT, hl, hs, he, H₁⟩ := H k.1 k.2 B i hi hr
  apply finite B i hB (hm.isOpenImmersion_comp i) T l hT hl hs he
  choose L b v hb hz hv using H₁
  have he₁ : IsEtaleLocalDescription ((l ≫ i) ≫ m) := by rw [Category.assoc]; exact he
  refine openInduction P empty cut _ he₁ (fun z ↦ Set.range (b z).hom.base)
    (fun z ↦ (b z).hom.isOpenEmbedding.isOpen_range) (fun z ↦ ⟨z, hz z⟩) ?_
  intro C c hC hc z hcz
  refine factor C _ hC (by rw [Category.assoc]; exact he₁.isOpenImmersion_comp c)
    k.1 (liftOfIsOpenImmersion (b z) c hcz ≫ v z) ?_
  rw [Category.assoc, ← hv, ← Category.assoc (liftOfIsOpenImmersion _ _ _), liftOfIsOpenImmersion_fac]

end

end Masullo.Foundations.PrismaticSite.AnalyticSite.Refinement
