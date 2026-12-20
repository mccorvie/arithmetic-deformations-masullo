module

public import Masullo.PartIII.Chapter4.LubinTateCrystals_Universal
public import Masullo.PartIII.Chapter4.LubinTateCrystals_Coordinates

import Masullo.PartIII.Chapter4.LubinTateCrystals_Affine_Imports

/-! Complete III.4.3.5.1, pp. 334–335. The affine quotient represents lifts on
bounded affines. A Taylor map factors through the quotient, respects all powers,
and is determined by the prescribed coordinates. -/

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

/-- A coordinate before taking either filtration quotient. -/
@[expose] def coordinate (M : IntegralModel c) (i : Ch) (k : Fin (i.unop.a.len + 1))
    (b : i.unop.U) : E[M,i] :=
  algebraMap (MvPolynomial (Fin (i.unop.a.len + 1) × (pres i).U) S) E[M,i] (MvPolynomial.X (k, b))

/-- One affine divided envelope modulo cᵣ Jᵣ. Its quotient map is specified on
the unfiltered envelope. The closed subscheme is the affine étale chart. -/
structure AffineQuotient (M : IntegralModel c) (i : Ch) where
  T : RamifiedCrisObj M X.obj
  affine : IsAffine T.T.left
  bound : Bounded (X := X) T i.unop.r
  q : E[M,i] →+* Γ(T.T.left, ⊤)
  onto : Function.Surjective q
  ker (z : E[M,i]) : q z = 0 ↔
    toSpecialFibreEnvelope M K[i] z ∈ (specialFactorialSystem M K[i]).level i.unop.r.val
  base (s : S) : q (algebraMap S _ s) = overSpecBAlgMap (T := T.T) ⊤ s.constantCoeff
  divided :
    letI : Algebra B₀ Γ(T.T.left, ⊤) := (overSpecBAlgMap (T := T.T) ⊤).toAlgebra
    Taylor.Respects (chartVariables i) (T.dpow ⊤) q
  y : T.U.left ⟶ Scheme.Spec.obj i.unop.Y.left
  over : y ≫ i.unop.Y.hom = T.U.hom
  coord : Reduces (T := T) i y (fun k b ↦ q (coordinate M i k b))
  iso : IsIso y

namespace AffineQuotient

variable {i : (DeformationChart X)ᵒᵖ} (A : AffineQuotient M i)
    {U : RamifiedCrisObj M X.obj}
local notation "PS" => MvPolynomial (Fin (i.unop.a.len + 1) × Presentation.U (pres i)) S
local notation "ιE" => algebraMap PS E[M,i]
@[expose] def embed (i : Ch) : (pres i).ring →+* Γ(Scheme.Spec.obj i.unop.Y.left, ⊤) :=
  (Scheme.ΓSpecIso i.unop.Y.left.unop).inv.hom

local notation "ιY" => embed i

private theorem eval_C (s : S) :
    presentationMap H (chartVariables i) (MvPolynomial.C s) =
      algebraMap B₀ (pres i).ring s.constantCoeff := MvPolynomial.eval₂Hom_C _ _ _

private theorem eval_X (j : Fin (i.unop.a.len + 1) × (pres i).U) :
    presentationMap H (chartVariables i) (MvPolynomial.X j) = (pres i).coord j.2 :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem reduces_poly (l : E[M,i] →+* Γ(U.T.left, ⊤))
    (y : U.U.left ⟶ Scheme.Spec.obj i.unop.Y.left)
    (hbase : ∀ s, l (algebraMap S _ s) = overSpecBAlgMap (T := U.T) ⊤ s.constantCoeff)
    (hy : ∀ b : B₀, y.appTop.hom (ιY (algebraMap B₀ (pres i).ring b)) =
      U.i.appTop.hom (overSpecBAlgMap (T := U.T) ⊤ b))
    (hc : Reduces (T := U) i y (fun k b ↦ l (coordinate M i k b))) (z : PS) :
    U.i.appTop.hom (l (ιE z)) = y.appTop.hom (ιY (presentationMap H (chartVariables i) z)) := by
  have e : U.i.appTop.hom.comp (l.comp (ιE)) =
      y.appTop.hom.comp ((ιY).comp (presentationMap H (chartVariables i))) := by
    apply MvPolynomial.ringHom_ext
    · intro s
      exact (congrArg U.i.appTop.hom (hbase s)).trans ((hy s.constantCoeff).symm.trans
        (congrArg (fun b ↦ y.appTop.hom (ιY b)) (eval_C (i := i) s).symm))
    intro j
    exact (hc j.1 j.2).trans
      (congrArg (fun b ↦ y.appTop.hom (ιY b)) (eval_X j).symm)
  exact DFunLike.congr_fun e z

private theorem ker_poly
    (hy : ∀ b : B₀, A.y.appTop.hom (ιY (algebraMap B₀ (pres i).ring b)) =
      A.T.i.appTop.hom (overSpecBAlgMap (T := A.T.T) ⊤ b))
    (z : PS) (hz : A.q (ιE z) ∈ RingHom.ker A.T.i.appTop.hom) : z ∈ K[i] := by
  have := A.iso
  have hinj : Function.Injective A.y.appTop := by
    have : IsIso A.y.appTop :=
      ⟨(inv A.y).appTop, by rw [← Scheme.Hom.comp_appTop, IsIso.inv_hom_id, Scheme.Hom.id_appTop],
        by rw [← Scheme.Hom.comp_appTop, IsIso.hom_inv_id, Scheme.Hom.id_appTop]⟩
    exact (ConcreteCategory.bijective_of_isIso _).1
  have hi : Function.Injective (Scheme.ΓSpecIso i.unop.Y.left.unop).inv :=
    (ConcreteCategory.bijective_of_isIso _).1
  apply RingHom.mem_ker.mpr
  apply hi
  apply hinj
  exact (reduces_poly A.q A.y A.base hy A.coord z).symm.trans
    ((RingHom.mem_ker.mp hz).trans ((map_zero A.y.appTop.hom).symm.trans
      (congrArg A.y.appTop.hom (map_zero (ιY)).symm)))

private theorem divides_mem (l : E[M,i] →+* Γ(U.T.left, ⊤)) :
    letI : Algebra B₀ Γ(U.T.left, ⊤) := (overSpecBAlgMap (T := U.T) ⊤).toAlgebra
    Taylor.Respects (chartVariables i) (U.dpow ⊤) l → ∀ z ∈ K[i],
      l (ιE z) ∈ RingHom.ker U.i.appTop.hom := by
  let : Algebra B₀ Γ(U.T.left, ⊤) := (overSpecBAlgMap (T := U.T) ⊤).toAlgebra
  intro h z hz
  have he := h 1 z hz (ιE z) 0 (by
    rw [scalarFactorial_one, map_one, map_one, one_mul, pow_one, mul_zero, add_zero])
  by_contra hn
  exact hn ((he.trans ((U.dpow ⊤).dpow_null hn)).symm ▸ Ideal.zero_mem _)

private theorem commutes (h : Algebra.Smooth B₀ (pres i).ring)
    (hu : Function.Surjective (presentationMap H (chartVariables i)))
    (l : E[M,i] →+* Γ(U.T.left, ⊤))
    (hl : letI : Algebra B₀ Γ(U.T.left, ⊤) := (overSpecBAlgMap (T := U.T) ⊤).toAlgebra
      Taylor.Respects (chartVariables i) (U.dpow ⊤) l)
    (a : U.U ⟶ A.T.U) (hp : ∀ z, U.i.appTop.hom (l (ιE z)) =
      a.left.appTop.hom (A.T.i.appTop.hom (A.q (ιE z)))) (x : E[M,i]) :
    U.i.appTop.hom (l x) = a.left.appTop.hom (A.T.i.appTop.hom (A.q x)) := by
  let : Algebra B₀ Γ(U.T.left, ⊤) := (overSpecBAlgMap (T := U.T) ⊤).toAlgebra
  let : Algebra B₀ Γ(A.T.T.left, ⊤) := (overSpecBAlgMap (T := A.T.T) ⊤).toAlgebra
  let f := U.i.appTop.hom.comp l
  let g := a.left.appTop.hom.comp (A.T.i.appTop.hom.comp A.q)
  have hg : g (algebraMap S _ PowerSeries.X) = 0 := by
    simp only [g, RingHom.comp_apply, A.base, PowerSeries.constantCoeff_X, map_zero]
  have hf : f (algebraMap S _ PowerSeries.X) = 0 := (hp (MvPolynomial.C PowerSeries.X)).trans hg
  refine Taylor.envelope_induction (chartVariables i) hu (C := fun x ↦ f x = g x) hp ?_ ?_ ?_ ?_ x
  · intro n hn z hz w w' hw
    have he : l w ∈ RingHom.ker U.i.appTop.hom := by
      rw [hl _ z hz w w' hw]
      exact (U.dpow ⊤).dpow_mem (Nat.ne_of_gt hn) (divides_mem l hl z hz)
    have he' : A.q w ∈ RingHom.ker A.T.i.appTop.hom := by
      rw [A.divided _ z hz w w' hw]
      exact (A.T.dpow ⊤).dpow_mem (Nat.ne_of_gt hn) (divides_mem A.q A.divided z hz)
    exact (RingHom.mem_ker.mp he).trans
      ((congrArg a.left.appTop.hom (RingHom.mem_ker.mp he')).trans (map_zero _)).symm
  · intro x y hx hy
    exact (f.map_add' x y).trans ((congrArg₂ (· + ·) hx hy).trans (g.map_add' x y).symm)
  · intro x y hx hy
    rw [map_mul, map_mul, hx, hy]
  intro x y hx
  refine (f.map_add' _ _).trans ((congrArg₂ (· + ·) hx ?_).trans (g.map_add' _ _).symm)
  change f (algebraMap S _ PowerSeries.X * y) = g (algebraMap S _ PowerSeries.X * y)
  rw [map_mul, map_mul, hf, hg, zero_mul, zero_mul]

private theorem post_respects (f : U ⟶ A.T) :
    letI : Algebra B₀ Γ(U.T.left, ⊤) := (overSpecBAlgMap (T := U.T) ⊤).toAlgebra
    Taylor.Respects (chartVariables i) (U.dpow ⊤) ((res f).comp A.q) := by
  let : Algebra B₀ Γ(U.T.left, ⊤) := (overSpecBAlgMap (T := U.T) ⊤).toAlgebra
  let : Algebra B₀ Γ(A.T.T.left, ⊤) := (overSpecBAlgMap (T := A.T.T) ⊤).toAlgebra
  have he (x) : overSpecBAlgHom f.t ⊤ x = res f x :=
    DFunLike.congr_fun (overSpecBAlgHom_toRingHom f.t ⊤) x
  intro n z hz w w' hw
  exact (congrArg (res f) (A.divided n z hz w w' hw)).trans
    ((he _).symm.trans (((f.dp_compat ⊤).2 n _ (divides_mem A.q A.divided z hz)).trans
      (congrArg ((U.dpow ⊤).dpow n) (he _))))

private theorem unique (h : Algebra.Smooth B₀ (pres i).ring)
    (hu : Function.Surjective (presentationMap H (chartVariables i)))
    (f g : U ⟶ A.T)
    (he : ∀ k b, res f (A.q (coordinate M i k b)) = res g (A.q (coordinate M i k b))) :
    f = g := by
  let : Algebra B₀ Γ(U.T.left, ⊤) := (overSpecBAlgMap (T := U.T) ⊤).toAlgebra
  have hb (a : U ⟶ A.T) (s : S) : res a (A.q (algebraMap S _ s)) =
      overSpecBAlgMap (T := U.T) ⊤ s.constantCoeff :=
    (congrArg (res a) (A.base s)).trans (res_scalar a _)
  have hp : ((res f).comp A.q).comp (ιE) = ((res g).comp A.q).comp (ιE) := by
    apply MvPolynomial.ringHom_ext
    · exact fun s ↦ (hb f s).trans (hb g s).symm
    exact fun j ↦ he j.1 j.2
  have eq := Taylor.ext (chartVariables i) hu (U.dpow ⊤) _ _
    (A.post_respects f) (A.post_respects g) (DFunLike.congr_fun hp)
    ((hb f _).trans ((congrArg (overSpecBAlgMap (T := U.T) ⊤) PowerSeries.constantCoeff_X).trans
      (map_zero _)))
  have := A.affine
  have := A.T.isClosed
  have ht : f.t.left = g.t.left := by
    apply ext_of_isAffine
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    obtain ⟨w, rfl⟩ := A.onto z
    exact DFunLike.congr_fun eq w
  refine RamifiedCrisHom.ext (MorphismProperty.Over.Hom.ext ?_) (Over.OverMorphism.ext ht)
  rw [← cancel_mono A.T.i]
  exact f.comm.symm.trans ((congrArg (U.i ≫ ·) ht).trans g.comm)

private theorem factor (h : Algebra.Smooth B₀ (pres i).ring)
    (hu : Function.Surjective (presentationMap H (chartVariables i)))
    (hy : ∀ b : B₀, A.y.appTop.hom (ιY (algebraMap B₀ (pres i).ring b)) =
      A.T.i.appTop.hom (overSpecBAlgMap (T := A.T.T) ⊤ b))
    (l : E[M,i] →+* Γ(U.T.left, ⊤)) (hl : letI : Algebra B₀ Γ(U.T.left, ⊤) :=
        (overSpecBAlgMap (T := U.T) ⊤).toAlgebra
      Taylor.Respects (chartVariables i) (U.dpow ⊤) l)
    (hb : ∀ s, l (algebraMap S _ s) = overSpecBAlgMap (T := U.T) ⊤ s.constantCoeff)
    (hk : RingHom.ker A.q ≤ RingHom.ker l)
    (a : U.U ⟶ A.T.U) (hp : ∀ z, U.i.appTop.hom (l (ιE z)) =
      a.left.appTop.hom (A.T.i.appTop.hom (A.q (ιE z)))) [IsAffine U.T.left] :
    ∃ f : U ⟶ A.T, ∀ w, res f (A.q w) = l w := by
  let : Algebra B₀ Γ(U.T.left, ⊤) := (overSpecBAlgMap (T := U.T) ⊤).toAlgebra
  let : Algebra B₀ Γ(A.T.T.left, ⊤) := (overSpecBAlgMap (T := A.T.T) ⊤).toAlgebra
  let t := A.q.liftOfSurjective A.onto ⟨l, hk⟩
  have ht (w) : t (A.q w) = l w := A.q.liftOfSurjective_comp_apply _ _ w
  have hs (b : B₀) : t (overSpecBAlgMap (T := A.T.T) ⊤ b) = overSpecBAlgMap (T := U.T) ⊤ b := by
    have e := ht (algebraMap S _ (PowerSeries.C b))
    rwa [A.base, hb, PowerSeries.constantCoeff_C] at e
  let b : Γ(A.T.T.left, ⊤) →ₐ[B₀] Γ(U.T.left, ⊤) := { __ := t, commutes' := hs }
  have hd : (A.T.dpow ⊤).IsDPMorphism (U.dpow ⊤) b := by
    refine Taylor.morphism _ _ b (chartVariables i) hu A.q A.onto (A.ker_poly hy) ?_ A.divided ?_
    · rw [A.base, PowerSeries.constantCoeff_X, map_zero]
    exact (congrArg (Taylor.Respects (chartVariables i) (U.dpow ⊤))
      (show b.toRingHom.comp A.q = l from RingHom.ext ht)).mpr hl
  have hc (z) : U.i.appTop.hom (b z) = a.left.appTop.hom (A.T.i.appTop.hom z) := by
    obtain ⟨w, rfl⟩ := A.onto z
    exact (congrArg U.i.appTop.hom (ht w)).trans (A.commutes h hu l hl a hp w)
  have := A.affine
  obtain ⟨f, hf⟩ := AffineMaps.realize (D := U) (A := A.T) a b hd hc
  exact ⟨f, fun w ↦ (DFunLike.congr_fun hf _).trans (ht w)⟩

/-- A list lifting the closed subscheme map determines one morphism into the
affine divided quotient. The section s is used only for existence. -/
theorem represents (h : Algebra.Smooth B₀ (pres i).ring)
    (hu : Function.Surjective (presentationMap H (chartVariables i)))
    (hy : ∀ b : B₀, A.y.appTop.hom (ιY (algebraMap B₀ (pres i).ring b)) =
      A.T.i.appTop.hom (overSpecBAlgMap (T := A.T.T) ⊤ b))
    (hU : IsAffine U.T.left) (hr : Bounded (X := X) U i.unop.r)
    (y : U.U.left ⟶ Scheme.Spec.obj i.unop.Y.left) (ha : y ≫ i.unop.Y.hom = U.U.hom)
    (hs : ∀ b : B₀, y.appTop.hom (ιY (algebraMap B₀ (pres i).ring b)) =
      U.i.appTop.hom (overSpecBAlgMap (T := U.T) ⊤ b))
    (v : Fin (i.unop.a.len + 1) → i.unop.U → Γ(U.T.left, ⊤))
    (hv : Reduces (T := U) i y v) :
    letI : Algebra B₀ Γ(U.T.left, ⊤) := (overSpecBAlgMap (T := U.T) ⊤).toAlgebra
    ∀ s : (pres i).ring →ₐ[B₀] Γ(U.T.left, ⊤), (∀ z, U.i.appTop.hom (s z) = y.appTop.hom (ιY z)) →
      ∃! f : U ⟶ A.T, ∀ k b, res f (A.q (coordinate M i k b)) = v k b := by
  let : Algebra B₀ Γ(U.T.left, ⊤) := (overSpecBAlgMap (T := U.T) ⊤).toAlgebra
  intro s hσ
  let t := fun z : Fin (i.unop.a.len + 1) × (pres i).U ↦ v z.1 z.2
  have ht (z) : t z - s (chartVariables i z) ∈ RingHom.ker U.i.appTop.hom := by
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    exact (hv _ _).trans (hσ _).symm
  obtain ⟨l, hl, _, hk, hd⟩ := Taylor.evaluate (chartVariables i) hu (U.dpow ⊤) i.unop.r hr s t ht
  have hb (s : S) : l (algebraMap S _ s) = overSpecBAlgMap (T := U.T) ⊤ s.constantCoeff :=
    (DFunLike.congr_fun hl (MvPolynomial.C s)).trans (MvPolynomial.eval₂Hom_C _ _ _)
  have hc (k b) : l (coordinate M i k b) = v k b :=
    (DFunLike.congr_fun hl (MvPolynomial.X (k,b))).trans (MvPolynomial.eval₂Hom_X' _ _ _)
  have := A.iso
  have hw : (y ≫ inv A.y) ≫ A.T.U.hom = U.U.hom := by
    rw [← A.over, Category.assoc, IsIso.inv_hom_id_assoc, ha]
  let a : U.U ⟶ A.T.U := MorphismProperty.Over.homMk _ hw
  have he : a.left ≫ A.y = y := by
    change (y ≫ inv A.y) ≫ A.y = y
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hp (z) : U.i.appTop.hom (l (ιE z)) = a.left.appTop.hom (A.T.i.appTop.hom (A.q (ιE z))) := by
    have hv' : Reduces (T := U) i y (fun k b ↦ l (coordinate M i k b)) :=
      fun k b ↦ (congrArg U.i.appTop.hom (hc k b)).trans (hv k b)
    refine (reduces_poly l y hb hs hv' z).trans ?_
    rw [reduces_poly A.q A.y A.base hy A.coord z, ← he, Scheme.Hom.comp_appTop]
    rfl
  obtain ⟨f, hf⟩ := A.factor h hu hy l hd hb
    (fun w hw ↦ hk w ((A.ker w).mp hw)) a hp
  have hf' (k b) := (hf (coordinate M i k b)).trans (hc k b)
  exact ⟨f, hf', fun g hg ↦ A.unique h hu g f (fun k b ↦ (hg k b).trans (hf' k b).symm)⟩

end AffineQuotient
end Masullo.ADIII.LTCrystals.Points
