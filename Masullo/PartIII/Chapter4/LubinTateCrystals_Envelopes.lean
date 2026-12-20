module

public import Masullo.PartIII.Chapter4.LubinTateCrystals_Affine

/-! Complete III.4.3.5.1, pp. 334–335. Assemble individual affine divided
envelopes into the comparison diagram. The upper and lower bounds of
(III.4.3.5.4) give respectively the quotient maps and the kernel estimate. -/

public section
noncomputable section
namespace Masullo.ADIII.LTCrystals.Points

open CategoryTheory Opposite AlgebraicGeometry NumberField IsDedekindDomain ChartLimit

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
    {X : (smoothBSchemes H).FullSubcategory}
    {D : Lifts M X.obj (chartRings M X)}

local notation "Ch" => (DeformationChart X)ᵒᵖ
local notation "B₀" => 𝓞 H
local notation "S" => PowerSeries B₀
local notation "K[" i "]" => RingHom.ker (presentationMap H (chartVariables i))
local notation "E[" m "," i "]" => adamsEnvelope m K[i]

/-- An affine divided quotient with the mapping property for bounded pairs. -/
structure AffineEnvelope (M : IntegralModel c) (i : Ch) extends AffineQuotient M i where
  represents (U : RamifiedCrisObj M X.obj) (_ : IsAffine U.T.left)
      (_ : Bounded (X := X) U i.unop.r) (a : U.U.left ⟶ Scheme.Spec.obj i.unop.Y.left)
      (_ : a ≫ i.unop.Y.hom = U.U.hom)
      (v : Fin (i.unop.a.len + 1) → i.unop.U → Γ(U.T.left, ⊤))
      (_ : Reduces (T := U) i a v) :
    ∃! f : U ⟶ T, ∀ k b, res f (q (coordinate M i k b)) = v k b

namespace AffineEnvelope

variable {i j : (DeformationChart X)ᵒᵖ}

private theorem factor (A : AffineEnvelope M i) (h : Algebra.Smooth B₀ (pres i).ring)
    (hu : Function.Surjective (presentationMap H (chartVariables i))) :
    ∃ p : (chartRings M X).obj i →+* Γ(A.T.T.left, ⊤),
      ∀ z, p ((pres i).toRing M i.unop.a.len i.unop.r z) = A.q z := by
  let r := (pres i).toRing M i.unop.a.len i.unop.r
  obtain ⟨ho, hk⟩ := (pres i).toRing_surjective_ker M i.unop.a.len i.unop.r
  have hc := (hFactorialFiltration_cofinal M h (chartVariables i) hu i.unop.r.val i.unop.r.pos).2
  have hl : RingHom.ker r ≤ RingHom.ker A.q :=
    fun z hz ↦ (A.ker z).mpr (hc (Ideal.mem_map_of_mem _ (hk.le hz)))
  exact ⟨r.liftOfSurjective ho ⟨A.q, hl⟩, fun z ↦ r.liftOfSurjective_comp_apply _ _ z⟩

private theorem scalar_eq (i : Ch) (s : S) :
    (pres i).toRing M i.unop.a.len i.unop.r (algebraMap S _ s) = scalar M i s := by
  rw [Presentation.toRing_def]
  exact (deformationChartRingEquiv M ((idx i).chart i.unop.a)).commutes s

private theorem dvd_image {R A : Type} [CommRing R] [CommRing A] (t : R →+* A) (w z h : R)
    (hw : t w = 0) (hm : h ∣ w - z) : t h ∣ t z := by
  have hd := map_dvd t hm
  rwa [map_sub, hw, zero_sub, dvd_neg] at hd

private theorem lower_kernel (i : Index X) (n : ℕ)
    (h : Algebra.Smooth B₀ i.P.ring)
    (hu : Function.Surjective (presentationMap H (chartVariables ((level X n).obj i))))
    (z : E[M,(level X n).obj i])
    (hz : toSpecialFibreEnvelope M K[(level X n).obj i] z ∈
      (specialFactorialSystem M K[(level X n).obj i]).level (3*n+1)) :
    scalar M ((level X n).obj i) PowerSeries.X ∣ i.P.toRing M i.a.len n.succPNat z := by
  let j := (level X n).obj i
  have hc := (hFactorialFiltration_cofinal M h (chartVariables j) hu (n+1) (Nat.succ_pos _)).1
  rw [show 3 * (n+1) - 2 = 3*n+1 by omega] at hc
  obtain ⟨w, hw, he⟩ := (Ideal.mem_map_iff_of_surjective (toSpecialFibreEnvelope M K[j])
    Ideal.Quotient.mk_surjective).mp (hc hz)
  have hm : w - z ∈ Ideal.span {algebraMap S E[M,j] PowerSeries.X} := Ideal.Quotient.eq.mp he
  let t := i.P.toRing M i.a.len n.succPNat
  have hw0 : t w = 0 := (i.P.toRing_surjective_ker M i.a.len n.succPNat).2.ge hw
  have hd := dvd_image t w z _ hw0 (Ideal.mem_span_singleton.mp hm)
  exact (congrArg (· ∣ t z) (scalar_eq (M := M) j PowerSeries.X)).mp hd

private theorem compatible_y (A : AffineEnvelope M j) (a : i ⟶ j) :
    (A.y ≫ Scheme.Spec.map a.unop.y.left) ≫ i.unop.Y.hom = A.T.U.hom := by
  exact (Category.assoc _ _ _).trans ((congrArg (A.y ≫ ·)
    (a.unop.y.w.trans (Category.comp_id _))).trans A.over)

private theorem reduces (A : AffineEnvelope M j) (a : i ⟶ j) :
    Reduces (T := A.T) i (A.y ≫ Scheme.Spec.map a.unop.y.left)
      (fun k b ↦ A.q (coordinate M j (a.unop.θ.toOrderHom k) ((subst a).onVariables b))) := by
  intro k b
  apply (A.coord _ _).trans
  have h : a.unop.y.left.unop ≫ (Scheme.ΓSpecIso _).inv ≫ A.y.appTop =
      (Scheme.ΓSpecIso _).inv ≫ (A.y ≫ Scheme.Spec.map a.unop.y.left).appTop := by
    rw [← Category.assoc, Scheme.ΓSpecIso_inv_naturality, Category.assoc, Scheme.Hom.comp_appTop]
    rfl
  exact ConcreteCategory.congr_hom h b.val

private theorem arrow_exists (A : AffineEnvelope M i) (B : AffineEnvelope M j) (a : i ⟶ j) :
    ∃! f : B.T ⟶ A.T, ∀ k b, res f (A.q (coordinate M i k b)) =
      B.q (coordinate M j (a.unop.θ.toOrderHom k) ((subst a).onVariables b)) :=
  A.represents B.T B.affine (increasing a.unop.levelLE B.bound) _ (B.compatible_y a) _
    (B.reduces a)

private def arrow (A : ∀ i : (DeformationChart X)ᵒᵖ, AffineEnvelope M i) (a : i ⟶ j) : (A j).T ⟶ (A i).T :=
  ((A i).arrow_exists (A j) a).exists.choose

private theorem arrow_coord (A : ∀ i : (DeformationChart X)ᵒᵖ, AffineEnvelope M i) (a : i ⟶ j) (k b) :
    res (arrow A a) ((A i).q (coordinate M i k b)) =
      (A j).q (coordinate M j (a.unop.θ.toOrderHom k) ((subst a).onVariables b)) :=
  ((A i).arrow_exists (A j) a).exists.choose_spec k b

private def diagram (A : ∀ i : (DeformationChart X)ᵒᵖ, AffineEnvelope M i) : Ch ⥤ (RamifiedCrisObj M X.obj)ᵒᵖ where
  obj i := op (A i).T
  map a := (arrow A a).op
  map_id i := congrArg Quiver.Hom.op (((A i).arrow_exists (A i) (𝟙 i)).unique
    (arrow_coord A _) (fun _ _ ↦ res_id _ _))
  map_comp {i j l} a b := by
    apply congrArg Quiver.Hom.op
    apply ((A i).arrow_exists (A l) (a ≫ b)).unique (arrow_coord A _)
    exact fun k u ↦ (res_comp (arrow A a) (arrow A b) _).trans
      ((congrArg (res (arrow A b)) (arrow_coord A a k u)).trans (arrow_coord A b _ _))

private theorem compatible (A : ∀ i : (DeformationChart X)ᵒᵖ, AffineEnvelope M i)
    (p : ∀ i, (chartRings M X).obj i →+* Γ((A i).T.T.left, ⊤))
    (hp : ∀ i z, p i ((pres i).toRing M i.unop.a.len i.unop.r z) = (A i).q z)
    (ho : ∀ i, D.ok (A i).T i (p i))
    (detect : ∀ {T : RamifiedCrisObj M X.obj} (x y : D.Point T) (a : x.i ⟶ y.i),
      (∀ k b, coords x k b = coords y (a.unop.θ.toOrderHom k) ((subst a).onVariables b)) →
        ∀ z, x.p z = y.p (((chartRings M X).map a).hom z))
    (a : i ⟶ j) (x : (chartRings M X).obj i) :
    res (arrow A a) (p i x) = p j (((chartRings M X).map a).hom x) := by
  refine detect ⟨_, _, D.stable (arrow A a) (ho i)⟩ ⟨_, _, ho j⟩ a ?_ x
  exact fun k b ↦ (congrArg (res (arrow A a)) (hp i _)).trans
    ((arrow_coord A a k b).trans (hp j _).symm)

/-- Assemble the quotient maps and the diagram, using detection on coordinates
to deduce naturality on the full divided rings. -/
theorem assemble (A : ∀ i : (DeformationChart X)ᵒᵖ, AffineEnvelope M i)
    (h : ∀ i : Ch, Algebra.Smooth B₀ (pres i).ring)
    (hu : ∀ i : Ch, Function.Surjective (presentationMap H (chartVariables i)))
    (lift : ∀ i (p : (chartRings M X).obj i →+* Γ((A i).T.T.left, ⊤)),
      (∀ s, p (scalar M i s) = overSpecBAlgMap (T := (A i).T.T) ⊤ s.constantCoeff) →
      (∀ k b, p (variableAt M i k b) = (A i).q (coordinate M i k b)) →
      DividedAt (A i).T i p → D.ok (A i).T i p)
    (detect : ∀ {T : RamifiedCrisObj M X.obj} (x y : D.Point T) (a : x.i ⟶ y.i),
      (∀ k b, coords x k b = coords y (a.unop.θ.toOrderHom k) ((subst a).onVariables b)) →
        ∀ z, x.p z = y.p (((chartRings M X).map a).hom z)) :
    ∃ E : DividedCharts M X, Nonempty (Universal E D) := by
  choose p hp using fun i ↦ (A i).factor (h i) (hu i)
  have hb (i : Ch) (s : S) :
      p i (scalar M i s) = overSpecBAlgMap (T := (A i).T.T) ⊤ s.constantCoeff :=
    (congrArg (p i) (scalar_eq i s).symm).trans ((hp i _).trans ((A i).base _))
  have hq (i : Ch) (k b) : p i (variableAt M i k b) = (A i).q (coordinate M i k b) := hp i _
  have ho (i : Ch) : D.ok (A i).T i (p i) := by
    let : Algebra B₀ Γ((A i).T.T.left, ⊤) := (overSpecBAlgMap (T := (A i).T.T) ⊤).toAlgebra
    have e : (p i).comp ((pres i).toRing M i.unop.a.len i.unop.r) = (A i).q := RingHom.ext (hp i)
    exact lift i _ (hb i) (hq i) ((congrArg (Taylor.Respects (chartVariables i)
      ((A i).T.dpow ⊤)) e).mpr (A i).divided)
  have hs (i : Ch) : Function.Surjective (p i) := by
    intro z
    obtain ⟨w, rfl⟩ := (A i).onto z
    exact ⟨_, hp i w⟩
  have hk (i : Index X) (n : ℕ) (x : (chartRings M X).obj ((level X (3*n)).obj i))
      (hx : p _ x = 0) :
      scalar M ((level X n).obj i) PowerSeries.X ∣ ((chartRings M X).map (lower i (three n))).hom x := by
    let j := (level X (3*n)).obj i
    obtain ⟨z, hz⟩ := (i.P.toRing_surjective_ker M i.a.len (3*n).succPNat).1 x
    have he : (A j).q z = 0 := (hp j z).symm.trans ((congrArg (p j) hz).trans hx)
    have hd := lower_kernel (M := M) i n (h ((level X n).obj i)) (hu ((level X n).obj i)) z (((A j).ker z).mp he)
    have eq : ((chartRings M X).map (lower i (three n))).hom x = i.P.toRing M i.a.len n.succPNat z :=
      (congrArg ((chartRings M X).map (lower i (three n))).hom hz.symm).trans
        (i.P.toRing_compatible M i.a.len z (show n.succPNat ≤ (3*n).succPNat from
          Nat.succ_le_succ (three n)))
    exact eq.symm ▸ hd
  let E : DividedCharts M X := ⟨diagram A, fun i ↦ (A i).affine, p, compatible A p hp ho detect,
    hs, hb, hk⟩
  refine ⟨E, ⟨⟨ho, fun i ↦ (A i).bound, ?_⟩⟩⟩
  intro i T hT ht y hy v hv
  refine (existsUnique_congr ?_).mp ((A i).represents T hT ht y hy v hv)
  intro f
  exact forall_congr' fun k ↦ forall_congr' fun b ↦
    iff_of_eq (congrArg (fun z ↦ res f z = v k b) (hq i k b).symm)

end AffineEnvelope
end Masullo.ADIII.LTCrystals.Points
