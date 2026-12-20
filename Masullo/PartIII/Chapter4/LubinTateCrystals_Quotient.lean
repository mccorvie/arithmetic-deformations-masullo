module

public import Masullo.PartIII.Chapter4.LubinTateCrystals_Affine
import Masullo.PartIII.Chapter4.LubinTateCrystals_Quotient_Imports

/-! Complete Theorem III.4.3.5.1, p. 335. Construction of each affine
crystalline thickening from the special fibre of its Adams envelope. -/

public section
noncomputable section
namespace Masullo.ADIII.LTCrystals.Points.AffineQuotient

open CategoryTheory Opposite AlgebraicGeometry NumberField IsDedekindDomain ChartLimit

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
    {X : (smoothBSchemes H).FullSubcategory}

local notation "B₀" => 𝓞 H

private theorem spec_quotient {V : Type} [CommRing V] [Algebra (𝓞 H) V]
    {R : CommRingCat.{0}} (f : CommRingCat.of B₀ ⟶ R) (e : V →+* R)
    (he : Function.Surjective e) (hb : ∀ b, e (algebraMap B₀ V b) = f.hom b)
    (L : Ideal V) (hl : L ≤ RingHom.ker e) :
    ∃ (T : Over (specB H)) (i : Spec R ⟶ T.left) (q : V →+* Γ(T.left, ⊤)),
      IsAffine T.left ∧ IsClosedImmersion i ∧ i ≫ T.hom = Spec.map f ∧
      Function.Surjective q ∧ RingHom.ker q = L ∧
      (∀ b, q (algebraMap B₀ V b) = overSpecBAlgMap (T := T) ⊤ b) ∧
      (∀ x, i.appTop.hom (q x) = (Scheme.ΓSpecIso R).inv.hom (e x)) ∧
      (RingHom.ker e).map q = RingHom.ker i.appTop.hom := by
  let W := CommRingCat.of (V ⧸ L)
  let a : CommRingCat.of B₀ ⟶ W := CommRingCat.ofHom ((Ideal.Quotient.mk L).comp (algebraMap B₀ V))
  let j : W ⟶ R := CommRingCat.ofHom (Ideal.Quotient.lift L e (fun x hx ↦ hl hx))
  have hj (x : V) : j.hom (Ideal.Quotient.mk L x) = e x := rfl
  have hs : Function.Surjective j := by
    intro y
    obtain ⟨x, rfl⟩ := he y
    exact ⟨_, hj x⟩
  let T : Over (specB H) := Over.mk (Spec.map a)
  let i : Spec R ⟶ T.left := Spec.map j
  let q := (Scheme.ΓSpecIso W).inv.hom.comp (Ideal.Quotient.mk L)
  have ho : Function.Surjective q :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso W).inv).2.comp Ideal.Quotient.mk_surjective
  have hc (x) : i.appTop.hom (q x) = (Scheme.ΓSpecIso R).inv.hom (e x) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality j).symm
      (Ideal.Quotient.mk L x)).trans (congrArg (Scheme.ΓSpecIso R).inv.hom (hj x))
  refine ⟨T, i, q, inferInstanceAs (IsAffine (Spec W)), IsClosedImmersion.spec_of_surjective j hs,
    ?_, ho, ?_, ?_, hc, ?_⟩
  · have ha : a ≫ j = f := CommRingCat.hom_ext (RingHom.ext hb)
    change Spec.map j ≫ Spec.map a = Spec.map f
    rw [← Spec.map_comp, ha]
  · have hin : Function.Injective (Scheme.ΓSpecIso W).inv.hom :=
      (ConcreteCategory.bijective_of_isIso _).1
    apply Ideal.ext
    intro x
    rw [RingHom.mem_ker, show q x = _ from RingHom.comp_apply _ _ _, ← map_zero
      (Scheme.ΓSpecIso W).inv.hom, hin.eq_iff]
    exact Ideal.Quotient.eq_zero_iff_mem
  · intro b
    have ht : T.hom.appLE ⊤ ⊤ le_rfl = T.hom.appTop := Scheme.Hom.appLE_eq_app _
    rw [overSpecBAlgMap, ht]
    exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality a) b
  · apply Ideal.ext
    intro x
    rw [Ideal.mem_map_iff_of_surjective _ ho]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [RingHom.mem_ker, hc, RingHom.mem_ker.mp hy, map_zero]
    intro hx
    obtain ⟨y, rfl⟩ := ho x
    refine ⟨y, RingHom.mem_ker.mpr ?_, rfl⟩
    have hin : Function.Injective (Scheme.ΓSpecIso R).inv.hom :=
      (ConcreteCategory.bijective_of_isIso _).1
    exact hin ((hc y).symm.trans ((RingHom.mem_ker.mp hx).trans (map_zero _).symm))

local notation "Ch" => (DeformationChart X)ᵒᵖ
local notation "S" => PowerSeries B₀

variable (i : (DeformationChart X)ᵒᵖ)
local notation "u" => chartVariables i
local notation "K" => RingHom.ker (presentationMap H u)
local notation "D" => specialFibreEnvelope M K
local notation "E" => adamsEnvelope M K
local notation "N" => specialOrderIdeal M K 1
local notation "ρ" => toSpecialFibreEnvelope M K
local notation "PS" => MvPolynomial (Fin (i.unop.a.len + 1) × Presentation.U (pres i)) S

private theorem of_powers (T : Over (specB H)) [IsAffine T.left]
    (j : Scheme.Spec.obj i.unop.Y.left ⟶ T.left) [hj : IsClosedImmersion j]
    (hw : j ≫ T.hom = i.unop.Y.hom ≫ X.obj.hom) (q : D →+* Γ(T.left, ⊤))
    (ho : Function.Surjective q) (hk : RingHom.ker q = (specialFactorialSystem M K).level i.unop.r.val)
    (hb : ∀ b, q (algebraMap B₀ _ b) = overSpecBAlgMap (T := T) ⊤ b)
    (hc : ∀ z : PS, j.appTop.hom (q (ρ (algebraMap PS (E) z))) =
      (Scheme.ΓSpecIso i.unop.Y.left.unop).inv.hom (presentationMap H u z)) :
    letI : Algebra B₀ Γ(T.left, ⊤) := (overSpecBAlgMap (T := T) ⊤).toAlgebra
    ∀ δ : RamifiedDividedPowers M (RingHom.ker j.appTop.hom),
      δ.factorialFiltration i.unop.r.val = ⊥ → Taylor.Respects u δ (q.comp (ρ)) →
        Nonempty (AffineQuotient M i) := by
  intro δ hr hd
  let : ∀ V : T.left.Opens, Algebra B₀ Γ(T.left,V) := fun V ↦ (overSpecBAlgMap (T := T) V).toAlgebra
  obtain ⟨γ, hγ, htop⟩ := AffineMaps.sheaf_powers T j δ
  have hr' : (γ ⊤).factorialFiltration i.unop.r.val = ⊥ := by rw [htop]; exact hr
  let A : RamifiedCrisObj M X.obj :=
    { U := (Scheme.AffineEtale.Spec X.obj.left).obj i.unop.Y
      T := T
      i := j
      isClosed := hj
      overBase := hw
      dpow := γ
      dpow_restrict := hγ
      local_bound := fun x ↦ ⟨⊤, trivial, isAffineOpen_top _, i.unop.r, hr'⟩ }
  refine ⟨⟨A, inferInstanceAs (IsAffine T.left), hr', q.comp (ρ),
    ho.comp (show Function.Surjective (ρ) from Ideal.Quotient.mk_surjective), ?_, ?_,
    ?_, 𝟙 (Scheme.Spec.obj i.unop.Y.left), Category.id_comp _, ?_,
    inferInstanceAs (IsIso (𝟙 (Scheme.Spec.obj i.unop.Y.left)))⟩⟩
  · intro z
    exact (RingHom.mem_ker (f := q)).symm.trans (show ρ z ∈ RingHom.ker q ↔ ρ z ∈ (specialFactorialSystem M K).level i.unop.r.val by rw [hk])
  · intro s
    exact (congrArg q (Taylor.red_scalar u s)).trans (hb _)
  · change Taylor.Respects u (γ ⊤) (q.comp (ρ))
    rw [htop]
    exact hd
  · intro k b
    have he : presentationMap H u (MvPolynomial.X (k,b)) = b.val :=
      MvPolynomial.eval₂Hom_X' _ _ _
    rw [Scheme.Hom.id_appTop]
    exact (hc (MvPolynomial.X (k,b))).trans
      (congrArg (Scheme.ΓSpecIso i.unop.Y.left.unop).inv.hom he)

/-- Realize the special-fibre quotient as a crystalline object at order r. -/
theorem construct (hs : Algebra.Smooth B₀ (pres i).ring)
    (hu : Function.Surjective (presentationMap H u)) (f : E →+* (pres i).ring)
    (hf : f.comp (algebraMap PS (E)) = presentationMap H u)
    (hk : hFactorialFiltration M K (presentationMap_ker_mem_h (H := H) u) 1 ≤ RingHom.ker f) :
    Nonempty (AffineQuotient M i) := by
  obtain ⟨e, he, heker, ⟨γ⟩⟩ := Taylor.special_augmentation u hu f hf hk
  have ho : Function.Surjective e := by
    intro y
    obtain ⟨z, rfl⟩ := hu y
    exact ⟨_, he z⟩
  have hl : (specialFactorialSystem M K).level i.unop.r.val ≤ RingHom.ker e := by
    rw [heker, specialFactorialSystem_level]
    exact Ideal.mul_le_right.trans (Ideal.comap_mono (Ideal.map_mono
      (Ideal.pow_le_pow_right i.unop.r.pos)))
  let a : CommRingCat.of B₀ ⟶ i.unop.Y.left.unop :=
    (Scheme.Spec.preimage (i.unop.Y.hom ≫ X.obj.hom)).unop
  have ha : Spec.map a = i.unop.Y.hom ≫ X.obj.hom :=
    Functor.map_preimage Scheme.Spec _
  have hb (b : B₀) : e (algebraMap B₀ _ b) = a.hom b := by
    have h : presentationMap H u (MvPolynomial.C (PowerSeries.C b)) = a.hom b := by
      rw [presentationMap, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, PowerSeries.constantCoeff_C]
      rfl
    exact (he _).trans h
  obtain ⟨T, j, q, hT, hj, hw, hq, hqk, hqb, hc, hi⟩ := spec_quotient a e ho hb
    ((specialFactorialSystem M K).level i.unop.r.val) hl
  have hi' : (N).map q = RingHom.ker j.appTop.hom :=
    (congrArg (Ideal.map q) heker.symm).trans hi
  let : Algebra B₀ Γ(T.left, ⊤) := (overSpecBAlgMap (T := T) ⊤).toAlgebra
  let q' : D →ₐ[B₀] Γ(T.left, ⊤) := { q with commutes' := hqb }
  obtain ⟨δ, hr, hd⟩ := Taylor.special_powers u hu γ i.unop.r q' hq hqk _ hi'
  exact of_powers i T j (hw.trans ha) q hq hqk hqb (fun z ↦
    (hc _).trans (congrArg (Scheme.ΓSpecIso i.unop.Y.left.unop).inv.hom (he z))) δ hr hd

end Masullo.ADIII.LTCrystals.Points.AffineQuotient
