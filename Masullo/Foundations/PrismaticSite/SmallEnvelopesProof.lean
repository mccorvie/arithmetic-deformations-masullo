module

public import Masullo.Foundations.PrismaticSite.QCrystallineNerve
import Masullo.Foundations.PrismaticSite.SmallEnvelopesProof_Imports

/-!
# Small envelopes of the integer point

We first adjoin rank-one coordinates to a test, preserving its residue.
At the integer point this gives all blocks of any presentation. More
generally we construct every degree from degree zero and handle both
zero completed targets and presentations with surjective scalar map.
-/

noncomputable section
namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Opposite TauCeti DeltaRing

variable {p : Nat.Primes} [Fact p.val.Prime] {b : QBase p}
local notation "π(" T ")" => Ideal.Quotient.mk (QTest.J T)

namespace Toric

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

private theorem comp (i : T ⟶ U) (v : U ⟶ V) :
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

private theorem test_of_pair (T : QTest b) {Z : BP.{0} p.val}
    (f : T.U.right.obj.carrier →+* Z.obj.carrier)
    (g : Z.obj.carrier →+* (T.U.right.obj.carrier ⧸ T.J))
    (hz : IsQPD Z (f (T.U.hom.hom.toRingHom b.q)) (RingHom.ker g)) (fd : IsDeltaMap p.val f)
    (gc : g.comp f = π(T)) :
    ∃ (U : QTest b) (i : T ⟶ U), Function.Bijective (QTest.modJ b i) ∧
      U.U.right = Z ∧ HEq i.map.right.hom.toRingHom f ∧ HEq U.J (RingHom.ker g) := by
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨f a,RingHom.congr_fun gc a⟩
  let s := (RingHom.quotientKerEquivOfSurjective hg).symm
  have hs (a) : s (π(T) a) = Ideal.Quotient.mk (RingHom.ker g) (f a) := by
    rw [← gc, RingHom.comp_apply]
    exact RingHom.quotientKerEquivOfSurjective_symm_apply hg _
  have fi : T.J ≤ (RingHom.ker g).comap f := by
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker, ← RingHom.comp_apply, gc]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  let k := f.comp T.U.hom.hom.toRingHom
  let φ : Prism.Hom b.P.obj.prism Z.obj.prism :=
    ⟨k,fd.comp T.U.hom.hom.isDeltaMap,by
      rw [b.pair.prismIdeal, hz.prismIdeal, Ideal.map_span, Set.image_singleton, QCrys.map_qInteger]
      exact le_rfl⟩
  let U : QTest b :=
    { U := Under.mk (ObjectProperty.homMk (X := b.P) (Y := Z) φ)
      J := RingHom.ker g
      pair := hz
      over := fun _ hx => fi (T.over hx)
      scalar := s.toRingHom.comp T.scalar
      scalar_reduce := fun a => (congrArg s (T.scalar_reduce a)).trans (hs _) }
  let i := arrow T U f fd rfl fi
  have hi : QTest.modJ b i = s.toRingHom := by
    apply Ideal.Quotient.ringHom_ext
    exact RingHom.ext fun a => (QTest.modJ_mk b i a).trans (hs a).symm
  exact ⟨U,i,hi.symm ▸ s.bijective,rfl,HEq.rfl,HEq.rfl⟩

end Arrows

section Extension

variable {ι : Type} [Fintype ι]

private theorem extend (T : QTest b) (a : ι → T.U.right.obj.carrier)
    (hp : IsLeftRegular (p.val : T.U.right.obj.carrier ⧸ T.J))
    (hc : IsAdicComplete (Ideal.span {(p.val : T.U.right.obj.carrier ⧸ T.J)})
      (T.U.right.obj.carrier ⧸ T.J)) :
    ∃ (U : QTest b) (i : T ⟶ U) (t : ι → U.U.right.obj.carrier),
      Function.Bijective (QTest.modJ b i) ∧
      (∀ j, delta p.val (t j) = 0) ∧ (∀ j, t j - i.map.right.hom.toRingHom (a j) ∈ U.J) ∧
      ∀ (V : QTest b) (v : T ⟶ V) (x : ι → V.U.right.obj.carrier), (∀ j, delta p.val (x j) = 0) →
      (∀ j, x j - v.map.right.hom.toRingHom (a j) ∈ V.J) →
      ∃! u : U ⟶ V, i ≫ u = v ∧ ∀ j, u.map.right.hom.toRingHom (t j) = x j := by
  let e := Fintype.equivFin ι
  obtain ⟨Z,f,t,g,hZ,fd,gc,ht,gt,univ⟩ := exists_pair T.pair π(T) Ideal.mk_ker hp (a ∘ e.symm)
  obtain ⟨U,i,hi,rfl,hf,hJ⟩ := test_of_pair T f g hZ fd gc
  have eqf := eq_of_heq hf
  have eqJ := eq_of_heq hJ
  subst f
  refine ⟨U,i,fun j => t (e j),hi,fun j => ht _,fun j => ?_,?_⟩
  · rw [eqJ, RingHom.mem_ker, map_sub, gt, ← RingHom.comp_apply, gc, Function.comp_apply,
      e.symm_apply_apply, sub_self]
  intro V v x hx xm
  have hV : IsQPD V.U.right (v.map.right.hom.toRingHom (T.U.hom.hom.toRingHom b.q)) V.J := by
    rw [← RingHom.comp_apply, over v]
    exact V.pair
  obtain ⟨k,⟨kd,kc,ki,kx⟩,uniq⟩ :=
      univ v.map.right.hom.toRingHom v.map.right.hom.isDeltaMap hV v.ideal_le
    (x ∘ e.symm) (fun j => hx _) (fun j => xm _)
  have ko : k.comp U.U.hom.hom.toRingHom = V.U.hom.hom.toRingHom := by
    rw [← over i, ← RingHom.comp_assoc, kc, over v]
  let w := arrow U V k kd ko (eqJ.symm ▸ ki)
  have hw : w.map.right.hom.toRingHom = k := rfl
  refine ⟨w,⟨arrow_ext ((comp i w).trans kc),fun j => ?_⟩,?_⟩
  · rw [hw, kx, Function.comp_apply, e.symm_apply_apply]
  rintro u ⟨hu,ux⟩
  apply arrow_ext
  rw [hw]
  apply uniq
  refine ⟨u.map.right.hom.isDeltaMap, ?_, eqJ ▸ u.ideal_le, fun j => ?_⟩
  · rw [← comp i u, hu]
  · simpa only [Function.comp_apply, e.apply_symm_apply] using ux (e.symm j)

end Extension

section Initial

private def initial (T : QTest b) : b.selfTest ⟶ T :=
  ⟨Under.homMk T.U.hom (Category.id_comp _), T.over⟩

private theorem initial_unique (T : QTest b) (v w : b.selfTest ⟶ T) : v = w :=
  QTest.Hom.ext (Under.mkIdInitial.hom_ext _ _)

private theorem transport {A D : Type} [CommRing A] [CommRing D] (e : A ≃+* D) (n : ℕ)
    (hp : IsLeftRegular (n : A)) (hc : IsAdicComplete (Ideal.span {(n : A)}) A) :
    IsLeftRegular (n : D) ∧ IsAdicComplete (Ideal.span {(n : D)}) D := by
  refine ⟨?_,?_⟩
  · intro x y he
    apply e.symm.injective
    apply hp
    simpa only [map_mul, map_natCast] using congrArg e.symm he
  · have h := (IsAdicComplete.congr_ringEquiv _ e).mpr hc
    rwa [Ideal.map_span, Set.image_singleton, map_natCast] at h

private theorem initial_rank {ι : Type} [Fintype ι] (b : QBase p) (a : ι → b.P.obj.carrier)
    [IsAdicComplete (Ideal.span {(p.val : b.V)}) b.V] (hp : IsLeftRegular (p.val : b.V)) :
    ∃ (E : QTest b) (x : ι → E.U.right.obj.carrier), Function.Bijective E.scalar ∧
      (∀ i, delta p.val (x i) = 0) ∧ (∀ i, x i - E.U.hom.hom.toRingHom (a i) ∈ E.J) ∧
      ∀ (V : QTest b) (y : ι → V.U.right.obj.carrier), (∀ i, delta p.val (y i) = 0) →
      (∀ i, y i - V.U.hom.hom.toRingHom (a i) ∈ V.J) →
      ∃! u : E ⟶ V, ∀ i, u.map.right.hom.toRingHom (x i) = y i := by
  obtain ⟨hr,hc⟩ := transport b.quotient p.val hp inferInstance
  obtain ⟨U,i,t,hi,ht,hm,hu⟩ := extend b.selfTest a hr hc
  have he : (QTest.modJ b i).comp b.quotient.toRingHom = U.scalar :=
    RingHom.ext (QTest.modJ_scalar b i)
  have hs : Function.Bijective U.scalar := by rw [← he]; exact hi.comp b.quotient.bijective
  rw [initial_unique U i (initial U)] at hm hu
  refine ⟨U,t,hs,ht,hm,?_⟩
  intro V y hy ym
  obtain ⟨u,⟨_,ux⟩,uniq⟩ := hu V (initial V) y hy ym
  exact ⟨u,ux,fun w hw => uniq w ⟨initial_unique V _ _,hw⟩⟩

end Initial

end Toric

/-- Paper: Complete I.3.5.6.2, p. 110, BS Lemma 16.10(2), p. 110.
The relative degree-zero universal property used to build the pointed
envelope of the toric difference ring. -/
public theorem toric_universal_rank {d : ℕ} (b : QBase p) (a : Fin d → b.P.obj.carrier)
    [IsAdicComplete (Ideal.span {(p.val : b.V)}) b.V] (hp : IsLeftRegular (p.val : b.V)) :
    ∃ (E : QTest b) (x : Fin d → E.U.right.obj.carrier),
      Function.Bijective E.scalar ∧ (∀ i, DeltaRing.delta p.val (x i) = 0) ∧
      (∀ i, x i - E.U.hom.hom.toRingHom (a i) ∈ E.J) ∧
      ∀ (V : QTest b) (y : Fin d → V.U.right.obj.carrier),
      (∀ i, DeltaRing.delta p.val (y i) = 0) →
      (∀ i, y i - V.U.hom.hom.toRingHom (a i) ∈ V.J) →
      ∃! u : E ⟶ V, ∀ i, u.map.right.hom.toRingHom (x i) = y i :=
  Toric.initial_rank b a hp

section Integer

variable (b : QBase p) [IsAdicComplete (Ideal.span {(p.val : b.V)}) b.V]
    {R : smoothZ.FullSubcategory} (t : QPresentation b R) (e : (qTarget b).obj R ≃ₐ[b.V] b.V)
local notation "Pts" => Functor.Elements (Functor.obj (qPoints b) (op R))

include e in
private theorem scalar_point (E : QTest b) (x y : ((qPoints b).obj (op R)).obj E) :
    x = y := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro z
  obtain ⟨v,rfl⟩ := e.symm.surjective z
  rw [show e.symm v = algebraMap b.V _ v from e.symm.commutes v]
  exact ((qPointHom b (R := R) (E := E) x).commutes v).trans
    ((qPointHom b (R := R) (E := E) y).commutes v).symm

private theorem scalar_coord (E : Pts) (j : Fin t.n) (a : b.P.obj.carrier)
    (ha : b.reduce a = e (t.coord b R j)) :
    qPointHom b (R := R) (E := E.obj) E.val (t.coord b R j) =
      π(E.obj) (E.obj.U.hom.hom.toRingHom a) := by
  have he : t.coord b R j =
      algebraMap b.V ((qTarget b).obj R) (b.reduce a) := by
    apply e.injective
    rw [AlgEquiv.commutes, ha]
    rfl
  rw [he, AlgHom.commutes]
  exact E.obj.scalar_reduce _

include e in
private theorem scalar_degree (hp : IsLeftRegular (p.val : b.V)) (m : SimplexCategory) :
    Nonempty (SmallEnvelope b R t m) := by
  choose a ha using fun j => b.onto (e (t.coord b R j))
  obtain ⟨E,x,hs,hd,hm,hu⟩ := Toric.initial_rank b
    (fun ij : Fin (m.len + 1) × Fin t.n => a ij.2) hp
  let T : Pts := ((qPoints b).obj (op R)).elementsMk E
    (CommAlgCat.ofHom (X := (qTarget b).obj R) (Y := QTest.residue b E)
      ((Algebra.ofId b.V (QTest.residue b E)).comp e.toAlgHom))
  let l : QLifts b R t m T :=
    { x := fun i j => x (i,j)
      delta := fun i j => hd (i,j)
      reduce := fun i j => (Ideal.Quotient.eq.mpr (hm (i,j))).trans
        (scalar_coord b t e T j _ (ha j)).symm }
  refine ⟨T,hs.comp e.bijective,l,?_⟩
  intro V y
  obtain ⟨u,hx,uniq⟩ := hu V.obj (fun ij => y.x ij.1 ij.2) (fun ij => y.delta _ _)
    (fun ij => Ideal.Quotient.eq.mp ((y.reduce _ _).trans (scalar_coord b t e V ij.2 _ (ha _))))
  refine ⟨⟨u,scalar_point b e V.obj _ _⟩,fun i j => hx (i,j),?_⟩
  intro w hw
  exact Functor.Elements.Hom.ext (uniq w.hom (fun ij => hw ij.1 ij.2))

end Integer

/-- Paper: BS Lemma 16.10(2), p. 110, and Remark 16.16, p. 113. All
presentations of the integer point admit small envelopes in every degree. -/
public theorem bs_16_10_smallEnvelopes_integerPoint
    (b : QBase p) (hV_reg : IsLeftRegular (p.val : b.V))
    (hV_comp : IsAdicComplete (Ideal.span {(p.val : b.V)}) b.V)
    (t : QPresentation b integerPoint) : Nonempty (SmallEnvelopes b integerPoint t) :=
  ⟨⟨fun m => Classical.choice (scalar_degree b t (integerTargetEquiv b) hV_reg m)⟩⟩

namespace Toric

section Blocks

open scoped TensorProduct
open Masullo.ADII.Scholze.MixedTest

variable {R : smoothZ.FullSubcategory} {t : QPresentation b R}
local notation "Pts" => Functor.Elements (Functor.obj (qPoints b) (op R))

private theorem tensor_regular (R : smoothZ.FullSubcategory) (hp : IsLeftRegular (p.val : b.V)) :
    IsLeftRegular (p.val : b.V ⊗[ℤ] R.obj) := by
  have : Algebra.Smooth ℤ R.obj := R.property
  have h := Module.Flat.isSMulRegular_of_isRegular (M := b.V ⊗[ℤ] R.obj)
    (isLeftRegular_iff_isRegular.mp hp)
  intro x y hxy
  apply h
  simpa only [Algebra.smul_def, map_natCast] using hxy

private theorem point_regular (T : Pts)
    (hs : Function.Bijective (qPointHom b (R := R) (E := T.obj) T.val))
    (hp : IsLeftRegular (p.val : b.V)) :
    IsLeftRegular (p.val : T.obj.U.right.obj.carrier ⧸ T.obj.J) ∧
    IsAdicComplete (Ideal.span {(p.val : T.obj.U.right.obj.carrier ⧸ T.obj.J)})
      (T.obj.U.right.obj.carrier ⧸ T.obj.J) := by
  have hr := tensor_regular R hp
  let e := RingEquiv.ofBijective (qPointHom b (R := R) (E := T.obj) T.val).toRingHom hs
  exact transport e p.val (regular_p p.val (isLeftRegular_iff_isRegular.mp hr)).left
    (complete_p p.val _)

private theorem pointed_extend (T : Pts)
    (hs : Function.Bijective (qPointHom b (R := R) (E := T.obj) T.val))
    (hp : IsLeftRegular (p.val : b.V)) {ι : Type} [Fintype ι] (a : ι → T.obj.U.right.obj.carrier) :
    ∃ (U : Pts) (i : T ⟶ U) (z : ι → U.obj.U.right.obj.carrier),
      Function.Bijective (qPointHom b (R := R) (E := U.obj) U.val) ∧
      (∀ j, delta p.val (z j) = 0) ∧ (∀ j, z j - i.hom.map.right.hom.toRingHom (a j) ∈ U.obj.J) ∧
      ∀ (V : Pts) (v : T ⟶ V) (x : ι → V.obj.U.right.obj.carrier), (∀ j, delta p.val (x j) = 0) →
      (∀ j, x j - v.hom.map.right.hom.toRingHom (a j) ∈ V.obj.J) →
      ∃! u : U ⟶ V, i ≫ u = v ∧ ∀ j, u.hom.map.right.hom.toRingHom (z j) = x j := by
  obtain ⟨hr,hc⟩ := point_regular T hs hp
  obtain ⟨U,i,z,hi,hd,hm,hu⟩ := extend T.obj a hr hc
  let F := (qPoints b).obj (op R)
  let W := F.elementsMk U (F.map i T.val)
  let j : T ⟶ W := ⟨i,rfl⟩
  refine ⟨W,j,z,hi.comp hs,hd,hm,?_⟩
  intro V v x hx h
  obtain ⟨k,⟨hk,he⟩,uniq⟩ := hu V.obj v.hom x hx h
  have hpoint : F.map k (F.map i T.val) = V.val := by
    change (F.map i ≫ F.map k) T.val = _
    rw [← F.map_comp, hk]
    exact v.map_val
  refine ⟨⟨k,hpoint⟩,⟨Functor.Elements.Hom.ext hk,he⟩,?_⟩
  rintro u ⟨h1,h2⟩
  exact Functor.Elements.Hom.ext (uniq u.hom ⟨congrArg Functor.Elements.Hom.hom h1,h2⟩)

private theorem map_coord (D : SmallEnvelope b R t ⟨0⟩) {U : Pts}
    (i : D.test ⟶ U) (j : Fin t.n) :
    π(U.obj) (i.hom.map.right.hom.toRingHom (D.lift.x 0 j)) =
      qPointHom b (R := R) (E := U.obj) U.val (t.coord b R j) := by
  rw [← QTest.modJ_mk, D.lift.reduce]
  exact congrArg (fun y => qPointHom b (R := R) (E := U.obj) y (t.coord b R j)) i.map_val

private theorem small_degree (D : SmallEnvelope b R t ⟨0⟩)
    (hp : IsLeftRegular (p.val : b.V)) (m : SimplexCategory) :
    Nonempty (SmallEnvelope b R t m) := by
  -- Reuse the zeroth lift as the centre of each of the remaining blocks.
  obtain ⟨W,i,z,hs,hd,hm,hu⟩ := pointed_extend D.test D.residue hp
    (fun j : Fin m.len × Fin t.n => D.lift.x 0 j.2)
  let X : Fin (m.len+1) → Fin t.n → W.obj.U.right.obj.carrier :=
    Fin.cases (fun j => i.hom.map.right.hom.toRingHom (D.lift.x 0 j)) (fun k j => z (k,j))
  have xd (k j) : delta p.val (X k j) = 0 := by
    cases k using Fin.cases with
    | zero =>
      change delta p.val (i.hom.map.right.hom.toRingHom (D.lift.x 0 j)) = 0
      rw [← i.hom.map.right.hom.isDeltaMap.map_delta, D.lift.delta, map_zero]
    | succ k => exact hd (k,j)
  have xr (k j) : π(W.obj) (X k j) =
      qPointHom b (R := R) (E := W.obj) W.val (t.coord b R j) := by
    cases k using Fin.cases with
    | zero => exact map_coord D i j
    | succ k => exact (Ideal.Quotient.eq.mpr (hm (k,j))).trans (map_coord D i j)
  refine ⟨W,hs,⟨X,xd,xr⟩,?_⟩
  intro V y
  let l : QLifts b R t ⟨0⟩ V := ⟨fun _ => y.x 0,fun _ => y.delta 0,fun _ => y.reduce 0⟩
  obtain ⟨v,hv,unique₀⟩ := D.universal V l
  obtain ⟨u,⟨hi,he⟩,uniq⟩ := hu V v (fun j => y.x j.1.succ j.2)
    (fun j => y.delta _ _) (fun j => Ideal.Quotient.eq.mp
      ((y.reduce _ _).trans (map_coord D v j.2).symm))
  have head (w : W ⟶ V) (j : Fin t.n) :
      (i ≫ w).hom.map.right.hom.toRingHom (D.lift.x 0 j) = w.hom.map.right.hom.toRingHom (X 0 j) :=
    Prism.Hom.comp_apply w.hom.map.right.hom i.hom.map.right.hom _
  refine ⟨u,?_,?_⟩
  · intro k j
    cases k using Fin.cases with
    | zero =>
      change u.hom.map.right.hom.toRingHom (X 0 j) = _
      rw [← head, hi]
      exact hv 0 j
    | succ k => exact he (k,j)
  intro w hw
  apply uniq
  refine ⟨unique₀ _ ?_,fun j => hw j.1.succ j.2⟩
  intro k j
  rw [show k = 0 from Subsingleton.elim (α := Fin 1) k 0]
  exact (head w j).trans (hw 0 j)

end Blocks

end Toric

/-- Paper: BS Remark 16.16, p. 113. A single degree-zero envelope
suffices for the entire family. Each remaining block adjoins translated
rank-one lifts over the first block with no change to the residue. -/
public theorem bs_16_10_smallEnvelopes_of_degree_zero
    (b : QBase p) (hV_reg : IsLeftRegular (p.val : b.V))
    (R : smoothZ.FullSubcategory) (t : QPresentation b R)
    (h : Nonempty (SmallEnvelope b R t ⟨0⟩)) : Nonempty (SmallEnvelopes b R t) := by
  obtain ⟨D⟩ := h
  exact ⟨⟨fun m => Classical.choice (Toric.small_degree D hV_reg m)⟩⟩

namespace Toric

section Zero

private def to_zero (A D : Type) [CommRing A] [CommRing D] [Subsingleton D] : A →+* D where
  toFun _ := 0
  map_one' := Subsingleton.elim _ _
  map_mul' _ _ := Subsingleton.elim _ _
  map_zero' := rfl
  map_add' _ _ := Subsingleton.elim _ _

private theorem trivial_pair {n : ℕ} [Fact n.Prime] (D : Type) [CommRing D]
    [DeltaRing n D] [Subsingleton D] :
    ∃ Z : BP.{0} n, Subsingleton Z.obj.carrier ∧
      ∀ q : Z.obj.carrier, IsQPD Z q ⊤ := by
  have hr : IsRegular (n : D) :=
    isLeftRegular_iff_isRegular.mp (fun _ _ _ => Subsingleton.elim _ _)
  have hc : IsDerivedComplete (Ideal.span {(n : D)}) D := IsDerivedComplete.of_isAdicComplete
  let Z : BP.{0} n := ⟨PrismCat.of (Prism.crystalline hr hc), Prism.isBounded_crystalline hr hc⟩
  have : Subsingleton Z.obj.carrier := inferInstanceAs (Subsingleton D)
  refine ⟨Z,this,fun q => ?_⟩
  have h (I : Ideal Z.obj.carrier) : I = ⊤ :=
    (Ideal.eq_top_iff_one _).mpr (by rw [Subsingleton.elim (1 : Z.obj.carrier) 0]; exact zero_mem _)
  have : Subsingleton (Z.obj.carrier ⧸ Ideal.span {q - 1}) := Module.subsingleton Z.obj.carrier _
  refine ⟨Subsingleton.elim _ _, Submodule.mem_top, (h _).trans (h _).symm,
    isLeftRegular_iff_isRegular.mp (fun _ _ _ => Subsingleton.elim _ _),
    IsDerivedComplete.of_isAdicComplete, IsDerivedComplete.of_isAdicComplete,
    (h _).ge, fun _ _ => Submodule.mem_top, fun _ _ _ => Subsingleton.elim _ _, ?_⟩
  refine ⟨0,fun N _ i hi => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  exact isZero_Tor_succ_of_flat _ N k

private theorem zero_test (b : QBase p) :
    ∃ T : QTest b, Subsingleton T.U.right.obj.carrier := by
  let _ : DeltaRing p.val PUnit.{1} := default
  obtain ⟨Z,hs,hZ⟩ := trivial_pair (n := p.val) PUnit.{1}
  let k := to_zero b.P.obj.carrier Z.obj.carrier
  let φ : Prism.Hom b.P.obj.prism Z.obj.prism := ⟨k,⟨fun _ => Subsingleton.elim _ _⟩,by
    intro z _
    rw [Subsingleton.elim z 0]
    exact zero_mem _⟩
  have : Subsingleton (Z.obj.carrier ⧸ (⊤ : Ideal Z.obj.carrier)) :=
    Module.subsingleton Z.obj.carrier _
  exact ⟨{ U := Under.mk (ObjectProperty.homMk (X := b.P) (Y := Z) φ)
           J := ⊤
           pair := hZ _
           over := fun _ _ => Submodule.mem_top
           scalar := to_zero _ _
           scalar_reduce := fun _ => Subsingleton.elim _ _ },hs⟩

variable {R : smoothZ.FullSubcategory}
local notation "Pts" => Functor.Elements (Functor.obj (qPoints b) (op R))

private theorem point_zero [Subsingleton ((qTarget b).obj R)] (E : Pts) :
    Subsingleton E.obj.U.right.obj.carrier := by
  let := (qPointHom b (R := R) (E := E.obj) E.val).toRingHom.toAlgebra
  have hs : Subsingleton (E.obj.U.right.obj.carrier ⧸ E.obj.J) :=
    Module.subsingleton ((qTarget b).obj R) ((QTest.residues b).obj E.obj)
  have h : (1 : E.obj.U.right.obj.carrier) ∈ E.obj.J :=
    Ideal.Quotient.eq_zero_iff_mem.mp (Subsingleton.elim _ _)
  have hf := QCrys.mem_frobeniusPreimageIdeal.mp (E.obj.pair.frobenius h)
  rw [map_one] at hf
  have hc := complete E.obj.pair
  have ht := (Ideal.eq_top_iff_one _).mpr (Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr hf) :
    (1 : E.obj.U.right.obj.carrier) ∈ Ideal.span {(p.val : E.obj.U.right.obj.carrier)} ⊔
      Ideal.span {QCrys.qInteger (E.obj.U.hom.hom.toRingHom b.q) p.val})
  rw [Ideal.span_insert, ht] at hc
  exact hc.subsingleton

private theorem unique_point {E : QTest b} [Subsingleton (E.U.right.obj.carrier ⧸ E.J)]
    (x y : ((qPoints b).obj (op R)).obj E) : x = y :=
  CommAlgCat.hom_ext (AlgHom.ext fun _ => Subsingleton.elim (α := E.U.right.obj.carrier ⧸ E.J) _ _)

private theorem zero_degree (t : QPresentation b R) [Subsingleton ((qTarget b).obj R)]
    (m : SimplexCategory) : Nonempty (SmallEnvelope b R t m) := by
  obtain ⟨T,hT⟩ := zero_test b
  have : Subsingleton (T.U.right.obj.carrier ⧸ T.J) := Module.subsingleton T.U.right.obj.carrier _
  let f : ((qTarget b).obj R) →ₐ[b.V] (QTest.residue b T) :=
    { to_zero _ (T.U.right.obj.carrier ⧸ T.J) with
      commutes' := fun _ => Subsingleton.elim (α := T.U.right.obj.carrier ⧸ T.J) _ _ }
  let W : Pts := ((qPoints b).obj (op R)).elementsMk T
    (CommAlgCat.ofHom (X := (qTarget b).obj R) (Y := QTest.residue b T) f)
  have hs : Subsingleton (QTest.residue b T) := ‹Subsingleton (T.U.right.obj.carrier ⧸ T.J)›
  let l : QLifts b R t m W := ⟨fun _ _ => 0,fun _ _ => delta_zero,fun _ _ =>
    Subsingleton.elim (α := T.U.right.obj.carrier ⧸ T.J) _ _⟩
  refine ⟨W, Function.bijective_of_subsingleton' f,l,?_⟩
  intro E _
  have := point_zero E
  have : Subsingleton (E.obj.U.right.obj.carrier ⧸ E.obj.J) :=
    Module.subsingleton E.obj.U.right.obj.carrier _
  let k := to_zero T.U.right.obj.carrier E.obj.U.right.obj.carrier
  let v := arrow T E.obj k ⟨fun _ => Subsingleton.elim _ _⟩
    (RingHom.ext fun _ => Subsingleton.elim _ _) (by
      intro z _
      rw [Ideal.mem_comap,Subsingleton.elim (k z) 0]
      exact zero_mem _)
  refine ⟨⟨v,unique_point (R := R) (E := E.obj) _ _⟩,fun _ _ => Subsingleton.elim _ _,?_⟩
  intro w _
  exact Functor.Elements.Hom.ext (arrow_ext (RingHom.ext fun _ => Subsingleton.elim _ _))

end Zero

end Toric

/-- A zero completed target forces every pointed test to be zero. In
particular this covers the zero base and the zero smooth algebra. -/
public theorem bs_16_10_smallEnvelopes_subsingleton
    (b : QBase p) (R : smoothZ.FullSubcategory) (t : QPresentation b R)
    [Subsingleton ((qTarget b).obj R)] : Nonempty (SmallEnvelopes b R t) :=
  ⟨⟨fun m => Classical.choice (Toric.zero_degree t m)⟩⟩

namespace Toric

section Scalars

open scoped TensorProduct

variable {A R : Type} [CommRing A] [CommRing R] {n : ℕ} [Fact n.Prime]
local notation "I(" D ")" => Ideal.span {(n : D)}
local notation "red(" D ")" => D ⧸ I(D)
local notation "S" => (A ⊗[ℤ] R)

private theorem quotient_char (A : Type) [CommRing A] [Nontrivial (red(A))] :
    CharP (red(A)) n :=
  (CharP.charP_iff_prime_eq_zero (Fact.out : n.Prime)).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk (I(A))), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _)

-- If the fibre at p is nonempty, a linear functional taking 1 to 1
-- splits the inclusion of scalars after reduction modulo p.
private theorem scalar_kernel [Nontrivial (red(S))] (x : A)
    (hx : algebraMap A S x = 0) : x ∈ I(A) := by
  let π := Ideal.Quotient.mk (I(S))
  have hl : I(A) ≤ RingHom.ker (π.comp (algebraMap A S)) := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, RingHom.comp_apply, map_natCast]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have : Nontrivial (red(A)) :=
    (Ideal.Quotient.lift _ _ (fun _ h => hl h)).domain_nontrivial
  have : CharP (red(A)) n := quotient_char A
  have : CharP (red(S)) n := quotient_char S
  let := ZMod.algebra (red(S)) n
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one (ZMod n) (one_ne_zero (α := red(S)))
  let u : R →+* (red(S)) := π.comp Algebra.TensorProduct.includeRight.toRingHom
  let g := ZMod.castHom (dvd_refl n) (red(A))
  let f : R →ₗ[ℤ] (red(A)) :=
    (g.toAddMonoidHom.comp (l.toAddMonoidHom.comp u.toAddMonoidHom)).toIntLinearMap
  have hf : f 1 = 1 := by
    change g (l (u 1)) = 1
    rw [map_one, hl, map_one]
  have h := congrArg (f.liftBaseChange A) hx
  rw [Algebra.TensorProduct.algebraMap_apply, LinearMap.liftBaseChange_tmul, hf,
    Algebra.smul_def, mul_one, map_zero] at h
  exact Ideal.Quotient.eq_zero_iff_mem.mp h

private theorem scalar_injective [Nontrivial (red(S))] [IsAdicComplete (I(A)) A]
    (hs : IsLeftRegular (n : S)) : Function.Injective (algebraMap A S) := by
  have h (k : ℕ) (x : A) (hx : algebraMap A S x = 0) : x ∈ I(A) ^ k := by
    induction k generalizing x with
    | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ k ih =>
      obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp (scalar_kernel (n := n) x hx)
      rw [map_mul,map_natCast] at hx
      rw [pow_succ']
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
        (ih y (hs (hx.trans (mul_zero _).symm)))
  intro x y hxy
  apply sub_eq_zero.mp
  apply IsHausdorff.haus (I := I(A)) inferInstance
  intro k
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  exact h k _ (by rw [map_sub,hxy,sub_self])

end Scalars

end Toric

section Constant

open scoped TensorProduct

/-- Paper: BS Remark 16.16, p. 113. If the scalar map is surjective,
the completed target is either zero or the complete coefficient ring.
No choice of equations for the kernel of the presentation is required. -/
public theorem bs_16_10_smallEnvelopes_of_scalar_surjective
    (b : QBase p) (hV_reg : IsLeftRegular (p.val : b.V))
    (hV_comp : IsAdicComplete (Ideal.span {(p.val : b.V)}) b.V)
    (R : smoothZ.FullSubcategory) (t : QPresentation b R)
    (h : Function.Surjective (algebraMap b.V (b.V ⊗[ℤ] R.obj))) :
    Nonempty (SmallEnvelopes b R t) := by
  let I := Ideal.span {(p.val : b.V ⊗[ℤ] R.obj)}
  cases subsingleton_or_nontrivial ((b.V ⊗[ℤ] R.obj) ⧸ I) with
  | inl hs =>
    have ht : I = ⊤ := (Ideal.eq_top_iff_one _).mpr
      (Ideal.Quotient.eq_zero_iff_mem.mp (Subsingleton.elim _ _))
    have hc : IsAdicComplete I (AdicCompletion I (b.V ⊗[ℤ] R.obj)) :=
      AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)
    have : Subsingleton ((qTarget b).obj R) := by
      change Subsingleton (AdicCompletion I (b.V ⊗[ℤ] R.obj))
      rw [ht] at hc ⊢
      exact hc.subsingleton
    exact bs_16_10_smallEnvelopes_subsingleton b R t
  | inr hn =>
    have inj := Toric.scalar_injective (Toric.tensor_regular R hV_reg)
    let e := (AlgEquiv.ofBijective (Algebra.ofId b.V (b.V ⊗[ℤ] R.obj)) ⟨inj,h⟩).symm
    let E : (qTarget b).obj R ≃ₐ[b.V] b.V :=
      (AdicCompletion.congrₐ (I := I) (I' := Ideal.span {(p.val : b.V)}) e
        (by dsimp only [I]; rw [Ideal.map_span, Set.image_singleton, map_natCast])).trans
          (AdicCompletion.ofAlgEquiv _).symm
    exact ⟨⟨fun m => Classical.choice (scalar_degree b t E hV_reg m)⟩⟩

/-- In particular, a presentation by zero variables works for an
arbitrary smooth ℤ-algebra. -/
public theorem bs_16_10_smallEnvelopes_no_variables
    (b : QBase p) (hV_reg : IsLeftRegular (p.val : b.V))
    (hV_comp : IsAdicComplete (Ideal.span {(p.val : b.V)}) b.V)
    (R : smoothZ.FullSubcategory) (t : QPresentation b R) (hn : t.n = 0) :
    Nonempty (SmallEnvelopes b R t) := by
  have : IsEmpty (Fin t.n) := by rw [hn]; infer_instance
  apply bs_16_10_smallEnvelopes_of_scalar_surjective b hV_reg hV_comp R t
  intro x
  obtain ⟨w,rfl⟩ := t.onto x
  obtain ⟨a,rfl⟩ := (MvPolynomial.isEmptyAlgEquiv b.V (Fin t.n)).symm.surjective w
  refine ⟨a,?_⟩
  rw [MvPolynomial.isEmptyAlgEquiv_symm_apply]
  exact (t.π.commutes a).symm

end Constant

end Masullo.Foundations.PrismaticSite
