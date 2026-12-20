module

public import Masullo.PartIII.Chapter4.LubinTateCrystals_Taylor
public import Masullo.PartIII.Chapter4.LubinTateCrystals_Lists

/-! Complete III.4.3.5.1, p. 334. Two maps satisfying the divided relations
agree as soon as they agree on the lifted coordinates. This criterion is
compatible with all substitutions of generators and simplices. -/

public section
noncomputable section
namespace Masullo.ADIII.LTCrystals.Points

open CategoryTheory Opposite AlgebraicGeometry NumberField IsDedekindDomain
open scoped Simplicial

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
    {X : (smoothBSchemes H).FullSubcategory}
    {T : RamifiedCrisObj M X.obj} {D : Lifts M X.obj (chartRings M X)}

local notation "Ch" => (DeformationChart X)ᵒᵖ
local notation "B₀" => 𝓞 H
local notation "S" => PowerSeries B₀
local notation "Poly[" ι "]" => MvPolynomial ι S

section Rename

variable {R R' ι κ V : Type} [CommRing R] [CommRing R'] [CommRing V]
    [Algebra (𝓞 H) R] [Algebra (𝓞 H) R'] [Algebra (𝓞 H) V]
    (u : ι → R) (v : κ → R') (φ : ι → κ)
local notation "K" => RingHom.ker (presentationMap H u)
local notation "K'" => RingHom.ker (presentationMap H v)

private theorem rename_divided {I : Ideal V} (η : RamifiedDividedPowers M I)
    (h : (K).map (MvPolynomial.rename φ).toRingHom ≤ K')
    (l : adamsEnvelope M K' →+* V) (hl : Taylor.Respects v η l) :
    Taylor.Respects u η (l.comp (envelopeMap M φ h)) := by
  let a := envelopeMap M φ h
  have he (s : S) :
      a (algebraMap S _ s) = algebraMap S (adamsEnvelope M K') s :=
    (envelopeMap_algebraMap M φ h (MvPolynomial.C s)).trans
      (congrArg (algebraMap Poly[κ] _) (MvPolynomial.rename_C _ _))
  intro n z hz w w' hw
  have hz' : MvPolynomial.rename φ z ∈ K' := h (Ideal.mem_map_of_mem _ hz)
  have e := congrArg a hw
  have ha (m n) : a (m+n) = a m + a n := a.map_add' _ _
  rw [map_mul, he, ha, map_mul, he, map_pow, show a (algebraMap Poly[ι] _ z) = _
    from envelopeMap_algebraMap M φ h z] at e
  refine (hl n _ hz' _ _ e).trans ?_
  exact congrArg (η.dpow n) (congrArg l (envelopeMap_algebraMap M φ h z).symm)

end Rename

/-- Coordinates of the product presentation for a simplex. -/
@[expose] def chartVariables (i : Ch) : Fin (i.unop.a.len + 1) × (pres i).U → (pres i).ring :=
  fun v ↦ (pres i).coord v.2

/-- Relations imposed on ring maps by divided powers. -/
@[expose] def DividedAt (T : RamifiedCrisObj M X.obj) (i : Ch)
    (p : (chartRings M X).obj i →+* Γ(T.T.left, ⊤)) : Prop :=
  letI : Algebra B₀ Γ(T.T.left, ⊤) := (overSpecBAlgMap (T := T.T) ⊤).toAlgebra
  Taylor.Respects (chartVariables i) (T.dpow ⊤) (p.comp ((pres i).toRing M i.unop.a.len i.unop.r))

theorem DividedAt.comp {i j : Ch} (a : i ⟶ j)
    (p : (chartRings M X).obj j →+* Γ(T.T.left, ⊤)) (hp : DividedAt T j p) :
    DividedAt T i (p.comp ((chartRings M X).map a).hom) := by
  let : Algebra B₀ Γ(T.T.left, ⊤) := (overSpecBAlgMap (T := T.T) ⊤).toAlgebra
  let q := p.comp ((pres j).toRing M j.unop.a.len j.unop.r)
  let b := subst a
  let θ := a.unop.θ.toOrderHom
  let φ := fun z : Fin (i.unop.a.len + 1) × (pres i).U ↦ (θ z.1, b.onVariables z.2)
  have he : (p.comp ((chartRings M X).map a).hom).comp
      ((pres i).toRing M i.unop.a.len i.unop.r) = q.comp (envelopeMap M φ (b.vertexIdeal_le θ)) :=
    RingHom.ext fun z ↦ congrArg p (Presentation.ringMap_toRing M b a.unop.levelLE a.unop.θ z)
  exact (congrArg (Taylor.Respects (chartVariables i) (T.dpow ⊤)) he).mpr
    (rename_divided (chartVariables i) (chartVariables j) φ (T.dpow ⊤) (b.vertexIdeal_le θ) q hp)

theorem coordinate_ext (i : Ch) (h : Algebra.Smooth B₀ (pres i).ring)
    (hu : Function.Surjective (presentationMap H (chartVariables i)))
    (p q : (chartRings M X).obj i →+* Γ(T.T.left, ⊤))
    (hp : DividedAt T i p) (hq : DividedAt T i q)
    (bp : ∀ s, p (scalar M i s) = overSpecBAlgMap (T := T.T) ⊤ s.constantCoeff)
    (bq : ∀ s, q (scalar M i s) = overSpecBAlgMap (T := T.T) ⊤ s.constantCoeff)
    (he : ∀ k b, p (variableAt M i k b) = q (variableAt M i k b)) : p = q := by
  let : Algebra B₀ Γ(T.T.left, ⊤) := (overSpecBAlgMap (T := T.T) ⊤).toAlgebra
  let I := Fin (i.unop.a.len + 1) × (pres i).U
  let r := (pres i).toRing M i.unop.a.len i.unop.r
  have hr (s : S) : r (algebraMap S _ s) = scalar M i s := by
    unfold r
    rw [Presentation.toRing_def]
    exact (deformationChartRingEquiv M ((idx i).chart i.unop.a)).commutes s
  have ha : (p.comp r).comp (algebraMap Poly[I] _) = (q.comp r).comp (algebraMap Poly[I] _) := by
    apply MvPolynomial.ringHom_ext
    · intro s
      exact (congrArg p (hr s)).trans ((bp s).trans ((bq s).symm.trans
        (congrArg q (hr s).symm)))
    · exact fun j ↦ he j.1 j.2
  have h0 : p (r (algebraMap S _ PowerSeries.X)) = 0 :=
    (congrArg p (hr _)).trans ((bp _).trans
      ((congrArg (overSpecBAlgMap (T := T.T) ⊤) PowerSeries.constantCoeff_X).trans (map_zero _)))
  have ht := Taylor.ext (chartVariables i) hu (T.dpow ⊤) (p.comp r) (q.comp r) hp hq
    (DFunLike.congr_fun ha) h0
  apply RingHom.ext
  intro z
  obtain ⟨w, hw⟩ := ((pres i).toRing_surjective_ker M i.unop.a.len i.unop.r).1 z
  exact (congrArg p hw.symm).trans ((DFunLike.congr_fun ht w).trans (congrArg q hw))

/-- The Taylor map factors through the finite level and has the prescribed
coordinates, base map and divided powers. -/
theorem realize (i : Ch) (h : Algebra.Smooth B₀ (pres i).ring)
    (hu : Function.Surjective (presentationMap H (chartVariables i)))
    (v : Fin (i.unop.a.len + 1) → i.unop.U → Γ(T.T.left, ⊤)) :
    letI : Algebra B₀ Γ(T.T.left, ⊤) := (overSpecBAlgMap (T := T.T) ⊤).toAlgebra
    (T.dpow ⊤).factorialFiltration i.unop.r.val = ⊥ →
    ∀ s : (pres i).ring →ₐ[B₀] Γ(T.T.left, ⊤),
      (∀ k b, T.i.appTop.hom (v k b) = T.i.appTop.hom (s ((pres i).coord b))) →
      ∃ p : (chartRings M X).obj i →+* Γ(T.T.left, ⊤),
        (∀ a, p (scalar M i a) = overSpecBAlgMap (T := T.T) ⊤ a.constantCoeff) ∧
        DividedAt T i p ∧ ∀ k b, p (variableAt M i k b) = v k b := by
  let : Algebra B₀ Γ(T.T.left, ⊤) := (overSpecBAlgMap (T := T.T) ⊤).toAlgebra
  intro hr s hs
  let I := Fin (i.unop.a.len + 1) × (pres i).U
  let z : I → Γ(T.T.left, ⊤) := fun x ↦ v x.1 x.2
  have hz (x : I) : z x - s (chartVariables i x) ∈ RingHom.ker T.i.appTop.hom := by
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    exact hs _ _
  obtain ⟨l, hl, hd, _, hdv⟩ := Taylor.evaluate (chartVariables i) hu (T.dpow ⊤) i.unop.r hr s z hz
  let r := (pres i).toRing M i.unop.a.len i.unop.r
  obtain ⟨ho, hk⟩ := (pres i).toRing_surjective_ker M i.unop.a.len i.unop.r
  let p := r.liftOfSurjective ho ⟨l, hk.le.trans hd⟩
  have he (w) : p (r w) = l w := r.liftOfSurjective_comp_apply _ _ w
  have hp (w) : p (r (algebraMap Poly[I] _ w)) = presentationMap H z w :=
    (he _).trans (DFunLike.congr_fun hl w)
  refine ⟨p, fun a ↦ ?_, ?_, fun k b ↦ ?_⟩
  · have hb : r (algebraMap S _ a) = scalar M i a := by
      unfold r
      rw [Presentation.toRing_def]
      exact (deformationChartRingEquiv M ((idx i).chart i.unop.a)).commutes a
    exact (congrArg p hb.symm).trans
      ((hp (MvPolynomial.C a)).trans (MvPolynomial.eval₂Hom_C _ _ _))
  · have hpr : p.comp r = l := RingHom.ext he
    exact (congrArg (Taylor.Respects (chartVariables i) (T.dpow ⊤)) hpr).mpr hdv
  · exact (hp (MvPolynomial.X (k,b))).trans (MvPolynomial.eval₂Hom_X' _ _ _)

end Masullo.ADIII.LTCrystals.Points
