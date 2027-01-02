module

public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.SmallResComparison_Reduction
import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.SmallResComparison_Adjoin_Imports

/-!
# Adjoining δ-constant lifts to an arbitrary pointed test

BS, Lemma 16.10 and Remark 16.16, pp. 110–113. To every pointed q-PD test we
adjoin universally one block of δ-constant lifts of the coordinates. The
receiving ideal is the smallest one allowed, so the residue of the given test
may have p-torsion and need not be separated. The unit of this construction
is split on coefficients, naturally in the tests under a fixed one.
-/

noncomputable section
namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits Opposite TauCeti DeltaRing SplitDescent
open Masullo.Foundations.ChartSite

variable {p : Nat.Primes} [Fact p.val.Prime] {b : QBase p}

namespace ToricSplit

section Arrows

variable {T U V : QTest b}

private theorem over (v : T ⟶ U) :
    v.map.right.hom.toRingHom.comp T.U.hom.hom.toRingHom = U.U.hom.hom.toRingHom :=
  (Prism.Hom.comp_toRingHom v.map.right.hom T.U.hom.hom).symm.trans
    (congrArg (fun k : b.P ⟶ U.U.right => k.hom.toRingHom) (Under.w v.map))

private theorem arrow_ext {v w : T ⟶ U}
    (he : v.map.right.hom.toRingHom = w.map.right.hom.toRingHom) : v = w := by
  apply QTest.Hom.ext
  apply Under.UnderMorphism.ext
  apply ObjectProperty.hom_ext
  exact Prism.Hom.ext he

private theorem arrow_comp (i : T ⟶ U) (v : U ⟶ V) :
    (i ≫ v).map.right.hom.toRingHom = v.map.right.hom.toRingHom.comp i.map.right.hom.toRingHom :=
  Prism.Hom.comp_toRingHom v.map.right.hom i.map.right.hom

private def arrow (T U : QTest b) (f : T.U.right.obj.carrier →+* U.U.right.obj.carrier)
    (hd : IsDeltaMap p.val f)
    (ha : f.comp T.U.hom.hom.toRingHom = U.U.hom.hom.toRingHom)
    (hJ : T.J ≤ U.J.comap f) : T ⟶ U := by
  have hi : T.U.right.obj.prism.ideal.map f ≤ U.U.right.obj.prism.ideal := by
    rw [T.pair.prismIdeal, U.pair.prismIdeal, Ideal.map_span, Set.image_singleton,
      QCrys.map_qInteger, ← RingHom.comp_apply, ha]
  let k : Prism.Hom T.U.right.obj.prism U.U.right.obj.prism := ⟨f, hd, hi⟩
  refine ⟨Under.homMk (ObjectProperty.homMk k) ?_, hJ⟩
  apply ObjectProperty.hom_ext
  apply Prism.Hom.ext
  exact (Prism.Hom.comp_toRingHom k T.U.hom.hom).trans ha

/-- Paper: BS Lemma 16.10(2), p. 110. Adjoin to a test universal elements
with δ = 0 congruent to prescribed elements. The residue of the test is
unrestricted, and the underlying δ-algebra represents all translated toric
evaluations. -/
private theorem exists_extension (T : QTest b) {d : ℕ} (a : Fin d → T.U.right.obj.carrier) :
    ∃ (U : QTest b) (i : T ⟶ U) (t : Fin d → U.U.right.obj.carrier),
      (∀ j, delta p.val (t j) = 0) ∧ (∀ j, t j - i.map.right.hom.toRingHom (a j) ∈ U.J) ∧
      Toric.Universal p.val (T.U.hom.hom.toRingHom b.q) a i.map.right.hom.toRingHom t ∧
      ∀ (V : QTest b) (v : T ⟶ V) (x : Fin d → V.U.right.obj.carrier),
        (∀ j, delta p.val (x j) = 0) → (∀ j, x j - v.map.right.hom.toRingHom (a j) ∈ V.J) →
        ∃! u : U ⟶ V, i ≫ u = v ∧ ∀ j, u.map.right.hom.toRingHom (t j) = x j := by
  obtain ⟨Z,f,t,hZ,fd,hu,ht,hm⟩ := Toric.exists_ring T.pair a
  let S := f '' (T.J : Set T.U.right.obj.carrier) ∪ Set.range fun j => t j - f (a j)
  have hS : S ⊆ QCrys.frobeniusPreimageIdeal p.val (f (T.U.hom.hom.toRingHom b.q)) := by
    rintro _ (⟨x,hx,rfl⟩ | ⟨j,rfl⟩)
    · rw [SetLike.mem_coe, QCrys.mem_frobeniusPreimageIdeal, ← fd.map_frobenius,
        ← QCrys.map_qInteger]
      exact map_dvd f (QCrys.mem_frobeniusPreimageIdeal.mp (T.pair.frobenius hx))
    · exact hm j
  obtain ⟨J,hJ,hSJ,least⟩ := exists_smallest hZ S hS
  have hf : T.J ≤ J.comap f := fun x hx => hSJ (Or.inl ⟨x,hx,rfl⟩)
  let k := f.comp T.U.hom.hom.toRingHom
  let φ : Prism.Hom b.P.obj.prism Z.obj.prism :=
    ⟨k,fd.comp T.U.hom.hom.isDeltaMap,by
      rw [b.pair.prismIdeal, hJ.prismIdeal, Ideal.map_span, Set.image_singleton,
        QCrys.map_qInteger]
      exact le_rfl⟩
  let U : QTest b :=
    { U := Under.mk (ObjectProperty.homMk (X := b.P) (Y := Z) φ)
      J := J
      pair := hJ
      over := fun _ hx => hf (T.over hx)
      scalar := (Ideal.quotientMap J f hf).comp T.scalar
      scalar_reduce := fun x => by
        rw [RingHom.comp_apply, T.scalar_reduce, Ideal.quotientMap_mk]
        rfl }
  let i : T ⟶ U := arrow T U f fd rfl hf
  refine ⟨U, i, t, ht, fun j => hSJ (Or.inr ⟨j,rfl⟩), hu, ?_⟩
  intro V v x hx hxm
  have hq : v.map.right.hom.toRingHom (T.U.hom.hom.toRingHom b.q) = V.U.hom.hom.toRingHom b.q :=
    RingHom.congr_fun (over v) b.q
  have hV : IsQPD V.U.right (v.map.right.hom.toRingHom (T.U.hom.hom.toRingHom b.q)) V.J :=
    hq ▸ V.pair
  obtain ⟨w,⟨wd,wf,wt⟩,wu⟩ := hu v.map.right.hom.toRingHom x v.map.right.hom.isDeltaMap
    hV.regular (Toric.complete hV) hx (fun j => hV.frobenius (hxm j))
  have hw : w (f (T.U.hom.hom.toRingHom b.q)) =
      v.map.right.hom.toRingHom (T.U.hom.hom.toRingHom b.q) :=
    RingHom.congr_fun wf _
  have hwJ : J ≤ V.J.comap w := by
    apply least w wd (hw.symm ▸ hV)
    rintro _ (⟨y,hy,rfl⟩ | ⟨j,rfl⟩)
    · rw [← RingHom.comp_apply, wf]
      exact v.ideal_le hy
    · rw [map_sub, wt, ← RingHom.comp_apply, wf]
      exact hxm j
  have ho : w.comp U.U.hom.hom.toRingHom = V.U.hom.hom.toRingHom := by
    change w.comp (f.comp T.U.hom.hom.toRingHom) = _
    rw [← RingHom.comp_assoc, wf, over v]
  refine ⟨arrow U V w wd ho hwJ, ⟨arrow_ext ((arrow_comp i _).trans wf), wt⟩, ?_⟩
  rintro u ⟨hiu,hut⟩
  apply arrow_ext
  refine wu _ ⟨u.map.right.hom.isDeltaMap, ?_, hut⟩
  exact (arrow_comp i u).symm.trans (congrArg (fun k : T ⟶ V => k.map.right.hom.toRingHom) hiu)

end Arrows

end ToricSplit

open ToricSplit

variable (b) (R : smoothZ.FullSubcategory) (t : QPresentation b R)
local notation "Tests" => Functor.Elements (CategoryTheory.Functor.obj (qPoints b) (op R))

/-- Paper: BS Lemma 16.10 and Remark 16.16, pp. 110–113. A block of
δ-constant lifts of the coordinates can be adjoined to every pointed test,
and the unit is split on coefficients, naturally in the tests under any fixed
one. The splitting is linear over the coefficient ring but not
multiplicative. -/
public theorem exists_adjoined_split :
    ∃ a : Adjoined (blockLift b R t), a.Splits (testValues b R) := by
  choose x hx using fun (E : Tests) (j : Fin t.n) =>
    Ideal.Quotient.mk_surjective (I := E.obj.J)
      (qPointHom b (R := R) (E := E.obj) E.val (t.coord b R j))
  choose U i z hz hm hu uniq using fun E : Tests => exists_extension E.obj (x E)
  let F := (qPoints b).obj (op R)
  let O (E : Tests) : Tests := F.elementsMk (U E) (F.map (i E) E.val)
  let ι (E : Tests) : E ⟶ O E := ⟨i E, rfl⟩
  let B (E : Tests) : (blockLift b R t).obj (O E) := fun j => ⟨z E j, hz E j,
    (Ideal.Quotient.eq.mpr (hm E j)).trans (point_map b R (ι E) _ (hx E j))⟩
  let a : Adjoined (blockLift b R t) :=
    { obj := O
      unit := ι
      block := B
      universal := by
        intro E V f y
        obtain ⟨g,⟨hg,hgz⟩,hgu⟩ := uniq E V.obj f.hom (fun j => (y j).val)
          (fun j => (y j).property.1) (fun j => Ideal.Quotient.eq.mp
            ((y j).property.2.trans (point_map b R f _ (hx E j)).symm))
        have hp : F.map g (F.map (i E) E.val) = V.val := by
          change (F.map (i E) ≫ F.map g) E.val = _
          rw [← F.map_comp, hg]
          exact f.map_val
        refine ⟨⟨g,hp⟩, ⟨Functor.Elements.Hom.ext hg,
          funext fun j => Subtype.ext (hgz j)⟩, ?_⟩
        rintro k ⟨hk,hkb⟩
        exact Functor.Elements.Hom.ext (hgu k.hom ⟨congrArg Functor.Elements.Hom.hom hk,
          fun j => congrArg Subtype.val (congrFun hkb j)⟩) }
  refine ⟨a, fun c => ?_⟩
  let qc := c.obj.U.hom.hom.toRingHom b.q
  let ic := (i c).map.right.hom.toRingHom
  obtain ⟨g,hg⟩ := exists_unit_point c.obj.pair (x c) (hu c)
  obtain ⟨ρ,hρ,hn⟩ := exists_natural_average c.obj.pair.delta_q
    ⟨_, c.obj.U.right.property, c.obj.pair.prismIdeal⟩ (x c) ic (i c).map.right.hom.isDeltaMap
    (z c) (hz c) (fun j => by
      have h := (U c).pair.frobenius (hm c j)
      rwa [← over (i c)] at h) g hg
  have hq (y : Under c) : y.hom.hom.map.right.hom.toRingHom qc =
      y.right.obj.U.hom.hom.toRingHom b.q := RingHom.congr_fun (over y.hom.hom) b.q
  let K (y : Under c) : Cover p.val qc (x c) :=
    { B := y.right.obj.U.right.obj.carrier
      f := y.hom.hom.map.right.hom.toRingHom
      isDelta := y.hom.hom.map.right.hom.isDeltaMap
      prism := ⟨_, y.right.obj.U.right.property, by rw [hq y]; exact y.right.obj.pair.prismIdeal⟩
      Z := (U y.right).U.right.obj.carrier
      i := (i y.right).map.right.hom.toRingHom
      t := z y.right
      universal := by
        rw [hq y]
        exact universal_congr (hu y.right) fun j => y.right.obj.pair.frobenius
          (Ideal.Quotient.eq.mp ((hx y.right j).trans (point_map b R y.hom _ (hx c j)).symm)) }
  let r (y : Under c) : (testValues b R).obj (a.obj y.right) ⟶ (testValues b R).obj y.right :=
    ModuleCat.ofHom
      { toFun := ρ (K y)
        map_add' := map_add (ρ (K y))
        map_smul' := fun s w => by
          let w₀ : (U y.right).U.right.obj.carrier := w
          have h := (hρ (K y)).1 (y.right.obj.U.hom.hom.toRingHom s) w₀
          have e : (i y.right).map.right.hom.toRingHom (y.right.obj.U.hom.hom.toRingHom s) =
            (U y.right).U.hom.hom.toRingHom s := RingHom.congr_fun (over (i y.right)) s
          exact (congrArg (fun k : (U y.right).U.right.obj.carrier => ρ (K y) (k * w₀))
            e.symm).trans h }
  refine ⟨r, fun {y y'} f => ?_, fun y => ?_⟩
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    have hf : f.right.hom.map.right.hom.toRingHom.comp (K y).f = (K y').f :=
      (arrow_comp y.hom.hom f.right.hom).symm.trans
        (congrArg (fun k : c ⟶ y'.right => k.hom.map.right.hom.toRingHom) (Under.w f))
    have hi : (a.map f.right).hom.map.right.hom.toRingHom.comp (K y).i =
        (K y').i.comp f.right.hom.map.right.hom.toRingHom :=
      (arrow_comp (i y.right) (a.map f.right).hom).symm.trans
        ((congrArg (fun k : y.right ⟶ a.obj y'.right => k.hom.map.right.hom.toRingHom)
          (a.unit_map f.right)).trans (arrow_comp f.right.hom (i y'.right)))
    exact hn (K y) (K y') f.right.hom.map.right.hom.toRingHom
      (a.map f.right).hom.map.right.hom.toRingHom f.right.hom.map.right.hom.isDeltaMap
      (a.map f.right).hom.map.right.hom.isDeltaMap hf hi
      (fun j => congrArg Subtype.val (congrFun (a.map_block f.right) j)) w
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    have h := (hρ (K y)).1 w 1
    rw [(hρ (K y)).2, mul_one] at h
    exact h.trans (mul_one (M := (K y).B) w)

/-- Paper: BS Remark 16.16, pp. 112–113. Restriction of derived sections of
the q-crystalline structure sheaf to the small nerve is an isomorphism, for
every base, every smooth ring, every presentation and every choice of small
envelopes. The proof does not pass through crystalline cohomology: instead
of the comparison with the free nerve at q = 1, it uses the linear splitting
of the unit that adjoins one block. -/
public theorem smallRes_isIso [SmallEnvelopes b R t] : IsIso (smallRes b R t) := by
  obtain ⟨a,ha⟩ := exists_adjoined_split b R t
  exact smallRes_isIso_of_splits b R t a ha

end Masullo.Foundations.PrismaticSite
