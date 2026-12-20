module

public import Masullo.PartI.Chapter3.CompletedCrystals.NewtonDiagonalExact
import Mathlib.RingTheory.RingHom.Etale

/-! The two assertions about the parameter in Complete Lemma I.3.4.2.2.

The exact completed diagonal of equation (I.3.4.2.3) is
`F.completedDiagonal.obj a`. Its inner limit at fixed precision `s`
uses the actual ideals `G_r Bᵃ + hˢ Bᵃ` of the polynomial envelope,
extended along the first position to the étale chart.
-/

public section
noncomputable section

namespace Masullo.ADII.Site.Frame

open CategoryTheory Limits Opposite
open scoped Simplicial

variable (F : Frame)

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. The image of the base parameter
`h = q - 1` in the completed diagonal `D_xᵃ`. -/
def completedDiagonalParameter (a : SimplexCategory) : F.completedDiagonal.obj a :=
  F.completedPolynomial a (polyCoeff F.dim a (algebraMap (Polynomial ℤ) _ h))

/-- The parameter is the image of `h` under the polynomial and completion maps. -/
theorem completedDiagonalParameter_def (a : SimplexCategory) :
    F.completedDiagonalParameter a =
      F.completedPolynomial a (polyCoeff F.dim a (algebraMap (Polynomial ℤ) _ h)) := by
  rfl

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Projection from the completed diagonal
to the inverse limit in factorial precision at the fixed parameter precision `s`. -/
def completedPrecisionProjection (a : SimplexCategory) (s : ℕ+) :
    F.completedDiagonal.obj a →+*
      (limit ((Functor.curry.obj ((Functor.curry.obj F.diagonalDiagram).obj a)).obj (op s)) :
        CommRingCat) :=
  (limit.π (Functor.curry.obj ((Functor.curry.obj F.diagonalDiagram).obj a) ⋙ lim) (op s)).hom

/-- The projection at parameter precision `s` is the outer inverse limit projection. -/
theorem completedPrecisionProjection_def (a : SimplexCategory) (s : ℕ+) :
    F.completedPrecisionProjection a s =
      (limit.π (Functor.curry.obj ((Functor.curry.obj F.diagonalDiagram).obj a) ⋙ lim) (op s)).hom := by
  rfl

section

open scoped TensorProduct

local notation "Shape" => SimplexCategory × (ℕ+)ᵒᵖ × (ℕ+)ᵒᵖ
local notation "S" => Polynomial ℤ
local notation "P(" e ", " a ")" =>
  MvPolynomial (Fin ((SimplexCategory.len a + 1) *
    Finset.card (Finset.univ.image (MvPolynomial.X (R := ℤ) (σ := Fin e))))) S

/-- Flat base change preserves the inclusion of the multiplication kernel in the transition kernel. -/
private theorem flat_kernel_transfer {A R B C : Type} [CommRing A] [CommRing R]
    [CommRing B] [CommRing C] [Algebra A R] [Algebra A B] [Algebra A C] [Module.Flat A R]
    (g : B →ₐ[A] C) (t : B) (hg : ∀ x, t * x = 0 → g x = 0)
    (z : R ⊗[A] B) (hz : (1 ⊗ₜ t) * z = 0) :
    g.toLinearMap.lTensor R z = 0 := by
  let f := LinearMap.mulLeft A t
  have hf : f.lTensor R z = (1 ⊗ₜ t) * z := by
    refine TensorProduct.inductionOn (motive := fun z => f.lTensor R z = (1 ⊗ₜ t) * z) z ?_ ?_
    · intro x y
      rw [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul]
    · intro x y hx hy
      rw [map_add, mul_add, hx, hy]
  obtain ⟨w, hw⟩ := (Module.Flat.lTensor_exact R (LinearMap.exact_subtype_ker_map f) z).mp
    (hf.trans hz)
  have hg' : g.toLinearMap.comp (LinearMap.ker f).subtype = 0 := by
    ext b
    exact hg b.val b.property
  rw [← hw, ← LinearMap.lTensor_comp_apply, hg', LinearMap.lTensor_zero, LinearMap.zero_apply]

private def polyParameter (e : ℕ) (a : SimplexCategory) : polyEnvelope e a :=
  polyCoeff e a (algebraMap S P(e, a) h)

/-- The factorial colon bound also controls the colon after adding powers of the parameter. -/
private theorem colon_add_pow {B : Type} [CommRing B] (I J : Ideal B) (t : B) (s m : ℕ)
    (hc : ∀ b : B, t ^ m * b ∈ I → b ∈ J) (b : B)
    (hb : t ^ m * b ∈ I ⊔ Ideal.span {t} ^ (s + m)) :
    b ∈ J ⊔ Ideal.span {t} ^ s := by
  rw [Ideal.span_singleton_pow] at hb ⊢
  obtain ⟨g, hg, v, hv, he⟩ := Submodule.mem_sup.mp hb
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hv
  have hg' : t ^ m * (b - t ^ s * w) ∈ I := by
    rw [mul_sub, ← mul_assoc, ← pow_add, add_comm m s, ← he, add_sub_cancel_right]
    exact hg
  exact Submodule.mem_sup.mpr ⟨_, hc _ hg', _, Ideal.mem_span_singleton.mpr ⟨w, rfl⟩,
    sub_add_cancel _ _⟩

private theorem poly_cancel (e : ℕ) (a : SimplexCategory) (s r m : ℕ+) (b : polyEnvelope e a)
    (hb : polyParameter e a ^ (m : ℕ) * b ∈ diagonalIdeal e a (s + m) (r + m)) :
    b ∈ diagonalIdeal e a s r := by
  let X := (diagonalPresentation e a).fractional
  exact colon_add_pow (X.G ((r : ℕ) + (m : ℕ))) (X.G r)
    (parameter ((diagonalPresentation e a).toAmbient.Bf (diagonalPresentation e a).J)) s m
    (fun x hx => X.G_colon_pow r m (Submodule.mem_colon_singleton.mpr
      (by simpa only [smul_eq_mul, mul_comm] using hx))) b hb

private theorem advance_le (s m : ℕ+) : s ≤ s + m := by
  exact Nat.le_add_right (s : ℕ) (m : ℕ)

private def precisionMap (F : Frame) (a : SimplexCategory) {s s' r r' : ℕ+}
    (hs : s' ≤ s) (hr : r' ≤ r) :
    F.diagonalRing (a, op s, op r) →+* F.diagonalRing (a, op s', op r') :=
  F.simplexMap (𝟙 a, (homOfLE hs).op, (homOfLE hr).op)

private def finiteParameter (F : Frame) (a : SimplexCategory) (s r : ℕ+) :
    F.diagonalRing (a, op s, op r) :=
  F.fromPoly _ (polyResidue F.dim _ (polyParameter F.dim a))

private theorem finiteParameter_proj (F : Frame) (a : SimplexCategory) (s r : ℕ+) :
    F.completedProj a s r (F.completedDiagonalParameter a) = finiteParameter F a s r := by
  rw [completedDiagonalParameter_def, completedPolynomial_proj]
  rfl

/-- A class annihilated by `h^m` at precision `(s + m, r + m)` vanishes at `(s, r)`. -/
private theorem precision_cancel (F : Frame) (a : SimplexCategory) (s r m : ℕ+)
    (z : F.diagonalRing (a, op (s + m), op (r + m)))
    (hz : finiteParameter F a (s + m) (r + m) ^ (m : ℕ) * z = 0) :
    precisionMap F a (advance_le s m) (advance_le r m) z = 0 := by
  let t : Shape := (a, op (s + m), op (r + m))
  let u : Shape := (a, op s, op r)
  let f : t ⟶ u := (𝟙 a, (homOfLE (advance_le s m)).op, (homOfLE (advance_le r m)).op)
  let A := MvPolynomial (Fin F.dim) ℤ
  let : Algebra A F.R.obj := F.coord.toAlgebra
  let : Algebra A (polyQuotient F.dim t) := (position F.dim t 0).toAlgebra
  let : Algebra A (polyQuotient F.dim u) := (position F.dim u 0).toAlgebra
  let : Algebra.Etale A F.R.obj := F.etale.toAlgebra
  let : Module.Flat A F.R.obj := inferInstance
  let g : polyQuotient F.dim t →ₐ[A] polyQuotient F.dim u :=
    { polyQuotientMap F.dim f with
      commutes' := fun p => by
        refine RingHom.congr_fun (f := (polyQuotientMap F.dim f).comp (position F.dim t 0))
          (g := position F.dim u 0) (MvPolynomial.ringHom_ext ?_ ?_) p
        · intro n
          exact RingHom.congr_fun (RingHom.ext_int
            (((polyQuotientMap F.dim f).comp (position F.dim t 0)).comp MvPolynomial.C)
            ((position F.dim u 0).comp MvPolynomial.C)) n
        · intro i
          rw [RingHom.comp_apply, position_X, polyQuotientMap_residue, position_X]
          exact congrArg (polyResidue F.dim u) (polySimplexMap_id F.dim a _) }
  let c := polyResidue F.dim t (polyParameter F.dim a ^ (m : ℕ))
  have hg (b : polyQuotient F.dim t) (hb : c * b = 0) : g b = 0 := by
    obtain ⟨x, rfl⟩ := polyResidue_surjective F.dim t b
    have hmem : polyParameter F.dim a ^ (m : ℕ) * x ∈ diagonalIdeal F.dim a (s + m) (r + m) :=
      (polyResidue_eq_zero_iff F.dim t _).mp ((map_mul _ _ _).trans hb)
    have hzero := (polyResidue_eq_zero_iff F.dim u x).mpr (poly_cancel F.dim a s r m x hmem)
    calc
      g (polyResidue F.dim t x) = polyResidue F.dim u (polySimplexMap F.dim (𝟙 a) x) :=
        polyQuotientMap_residue F.dim f x
      _ = 0 := by rw [polySimplexMap_id, hzero]
  have hk : (1 ⊗ₜ[A] c : F.R.obj ⊗[A] polyQuotient F.dim t) =
      finiteParameter F a (s + m) (r + m) ^ (m : ℕ) := by
    rw [← F.fromChart_mul_fromPoly t 1 c, map_one, one_mul, show c = _ from map_pow _ _ _]
    exact map_pow _ _ _
  let z' : F.R.obj ⊗[A] polyQuotient F.dim t := z
  have hz' : (1 ⊗ₜ[A] c) * z' = 0 := by
    have h := congrArg (fun b : F.diagonalRing t => b * z) hk
    exact h.trans hz
  let L : F.diagonalRing t →+ F.diagonalRing u :=
    (g.toLinearMap.lTensor F.R.obj).toAddMonoidHom
  have hzero : L z = 0 := flat_kernel_transfer g c hg z' hz'
  have hmap : precisionMap F a (advance_le s m) (advance_le r m) z =
      L z := by
    refine F.diagonalRing_induction t (p := fun z => precisionMap F a (advance_le s m)
      (advance_le r m) z = L z) ?_ ?_ z
    · intro x y
      obtain ⟨b, rfl⟩ := polyResidue_surjective F.dim t y
      rw [map_mul, precisionMap, F.simplexMap_precision_chart, F.simplexMap_precision_poly]
      have hsource := F.fromChart_mul_fromPoly t x (polyResidue F.dim t b)
      have htarget := F.fromChart_mul_fromPoly u x (polyResidue F.dim u b)
      have hpoly : g (polyResidue F.dim t b) = polyResidue F.dim u b :=
        (polyQuotientMap_residue F.dim f b).trans
          (congrArg (polyResidue F.dim u) (polySimplexMap_id F.dim a b))
      have hlin : L (x ⊗ₜ[A] polyResidue F.dim t b) =
          (x ⊗ₜ[A] g (polyResidue F.dim t b) : F.R.obj ⊗[A] polyQuotient F.dim u) :=
        LinearMap.lTensor_tmul F.R.obj g.toLinearMap x (polyResidue F.dim t b)
      exact htarget.trans ((congrArg (fun b => x ⊗ₜ[A] b) hpoly.symm).trans
        (hlin.symm.trans (congrArg L hsource.symm)))
    · intro x y hx hy
      rw [map_add, map_add, hx, hy]
  exact hmap.trans hzero

end

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Clause c5. The complete rings
`D_xᵃ` are `h`-torsion-free in every simplex degree. -/
theorem completedDiagonal_h_regular (a : SimplexCategory) :
    IsRegular (F.completedDiagonalParameter a) := by
  apply (Commute.isRegular_iff (Commute.all _)).mpr
  apply isLeftRegular_iff_right_eq_zero_of_mul.mpr
  intro z hz
  apply F.completed_ext
  intro s r
  have hzero := congrArg (F.completedProj a (s + 1) (r + 1)) hz
  rw [map_mul, map_zero, finiteParameter_proj] at hzero
  have h := precision_cancel F a s r 1 (F.completedProj a (s + 1) (r + 1) z)
    (by simpa only [PNat.val_ofNat, pow_one] using hzero)
  rw [precisionMap, F.completedProj_transition] at h
  exact h.trans (map_zero _).symm

section

local notation "Shape" => SimplexCategory × (ℕ+)ᵒᵖ × (ℕ+)ᵒᵖ

private theorem precisionMap_comp (F : Frame) (a : SimplexCategory)
    {s₀ s₁ s₂ r₀ r₁ r₂ : ℕ+} (hs₁ : s₁ ≤ s₂) (hs₀ : s₀ ≤ s₁)
    (hr₁ : r₁ ≤ r₂) (hr₀ : r₀ ≤ r₁) (z : F.diagonalRing (a, op s₂, op r₂)) :
    precisionMap F a hs₀ hr₀ (precisionMap F a hs₁ hr₁ z) =
      precisionMap F a (hs₀.trans hs₁) (hr₀.trans hr₁) z := by
  rw [precisionMap, precisionMap, precisionMap, ← RingHom.comp_apply, ← F.simplexMap_comp]
  congr 1

private theorem precisionMap_self (F : Frame) (a : SimplexCategory) (s r : ℕ+)
    (z : F.diagonalRing (a, op s, op r)) : precisionMap F a (le_refl s) (le_refl r) z = z := by
  rw [precisionMap]
  have h : (𝟙 a, (homOfLE (le_refl s)).op, (homOfLE (le_refl r)).op) =
      𝟙 (a, op s, op r) := Prod.ext rfl (Subsingleton.elim _ _)
  rw [h, F.simplexMap_id, RingHom.id_apply]

private theorem precisionMap_parameter (F : Frame) (a : SimplexCategory)
    {s t r k : ℕ+} (hs : s ≤ t) (hr : r ≤ k) :
    precisionMap F a hs hr (finiteParameter F a t k) = finiteParameter F a s r := by
  rw [precisionMap, finiteParameter, finiteParameter, F.simplexMap_precision_poly]

private theorem precisionMap_surjective (F : Frame) (a : SimplexCategory)
    {s t r k : ℕ+} (hs : s ≤ t) (hr : r ≤ k) :
    Function.Surjective (precisionMap F a hs hr) := by
  intro z
  refine F.diagonalRing_induction (a, op s, op r) (p := fun z => ∃ w, precisionMap F a hs hr w = z)
    ?_ ?_ z
  · intro x y
    obtain ⟨b, rfl⟩ := polyResidue_surjective F.dim (a, op s, op r) y
    refine ⟨F.fromChart _ x * F.fromPoly _ (polyResidue F.dim (a, op t, op k) b), ?_⟩
    rw [map_mul, precisionMap, F.simplexMap_precision_chart, F.simplexMap_precision_poly]
  · rintro x y ⟨w, hw⟩ ⟨v, hv⟩
    exact ⟨w + v, by rw [map_add, hw, hv]⟩

/-- At fixed factorial precision, reduction in parameter precision is the ordinary quotient. -/
private theorem precisionMap_kernel (F : Frame) (a : SimplexCategory)
    {s t : ℕ+} (hs : s ≤ t) (r : ℕ+) (z : F.diagonalRing (a, op t, op r)) :
    precisionMap F a hs (le_refl r) z = 0 ↔
      ∃ w : F.diagonalRing (a, op t, op r), finiteParameter F a t r ^ (s : ℕ) * w = z := by
  let p : Shape := (a, op t, op r)
  let q : Shape := (a, op s, op r)
  let J := Ideal.span {finiteParameter F a t r ^ (s : ℕ)}
  let m : F.diagonalRing p →+* (F.diagonalRing p ⧸ J) := Ideal.Quotient.mk J
  let b := (m.comp (F.fromPoly p)).comp (polyResidue F.dim p)
  let G : Ideal (polyEnvelope F.dim a) := (diagonalPresentation F.dim a).fractional.G r
  have hI (v : ℕ+) : diagonalIdeal F.dim a v r = G ⊔ Ideal.span {polyParameter F.dim a} ^ (v : ℕ) := by
    rfl
  have hb : diagonalIdeal F.dim a s r ≤ RingHom.ker b := by
    rw [hI, sup_le_iff, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
    constructor
    · intro x hx
      have he : polyResidue F.dim p x = 0 := (polyResidue_eq_zero_iff _ _ _).mpr
        (by rw [hI]; exact Ideal.mem_sup_left hx)
      exact RingHom.mem_ker.mpr (by rw [RingHom.comp_apply, he, map_zero])
    · exact RingHom.mem_ker.mpr (by
        rw [map_pow, show b (polyParameter F.dim a) = m (finiteParameter F a t r) from rfl,
          ← map_pow]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))
  let l : polyQuotient F.dim q →+* (F.diagonalRing p ⧸ J) := Ideal.Quotient.lift _ b hb
  have hl (x : polyEnvelope F.dim a) : l (polyResidue F.dim q x) = b x := by
    rw [polyResidue_def]
    exact Ideal.Quotient.lift_mk _ _ _
  have hcompat : (m.comp (F.fromChart p)).comp F.coord = l.comp (position F.dim q 0) := by
    refine MvPolynomial.ringHom_ext ?_ ?_
    · exact RingHom.congr_fun (RingHom.ext_int
        (((m.comp (F.fromChart p)).comp F.coord).comp MvPolynomial.C)
        ((l.comp (position F.dim q 0)).comp MvPolynomial.C))
    · intro i
      simp only [RingHom.comp_apply]
      rw [position_X, hl]
      simp only [b, RingHom.comp_apply]
      rw [← position_X]
      exact congrArg m (CategoryTheory.congr_fun (F.diagonalRing_isPushout p).w (MvPolynomial.X i))
  let P := F.diagonalRing_isPushout q
  let k := P.desc (CommRingCat.ofHom (m.comp (F.fromChart p))) (CommRingCat.ofHom l)
    (CommRingCat.hom_ext hcompat)
  have hk (v : F.diagonalRing p) : k (precisionMap F a hs (le_refl r) v) = m v := by
    refine F.diagonalRing_induction p (p := fun v => k (precisionMap F a hs (le_refl r) v) = m v)
      ?_ ?_ v
    · intro x y
      obtain ⟨c, rfl⟩ := polyResidue_surjective F.dim p y
      rw [map_mul, precisionMap, F.simplexMap_precision_chart, F.simplexMap_precision_poly,
        map_mul, map_mul]
      refine congrArg₂ (· * ·) ?_ ?_
      · exact CategoryTheory.congr_fun (P.inl_desc _ _ _) x
      · exact (CategoryTheory.congr_fun (P.inr_desc _ _ _) (polyResidue F.dim q c)).trans (hl c)
    · intro x y hx hy
      rw [map_add, map_add, map_add, hx, hy]
  have hnil : finiteParameter F a s r ^ (s : ℕ) = 0 := by
    rw [finiteParameter, ← map_pow, ← map_pow]
    have hzero : polyResidue F.dim q (polyParameter F.dim a ^ (s : ℕ)) = 0 :=
      (polyResidue_eq_zero_iff _ _ _).mpr (by
        rw [hI, Ideal.span_singleton_pow]
        exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    exact (congrArg (F.fromPoly q) hzero).trans (map_zero _)
  constructor
  · intro h
    have hm : m z = 0 := by rw [← hk, h, map_zero]
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hm)
    exact ⟨w, hw.symm⟩
  · rintro ⟨w, rfl⟩
    rw [map_mul, map_pow, precisionMap_parameter, hnil, zero_mul]

private theorem ring_limit_element {ι : Type} [Category ι] (D : ι ⥤ CommRingCat.{0})
    (z : ∀ i, D.obj i) (hz : ∀ {i j} (f : i ⟶ j), D.map f (z i) = z j) :
    ∃ x : (limit D : CommRingCat), ∀ i, (limit.π D i) x = z i := by
  let h := isLimitOfPreserves (forget CommRingCat) (limit.isLimit D)
  let w : (D ⋙ forget CommRingCat).sections := ⟨z, fun f => hz f⟩
  refine ⟨(Types.isLimitEquivSections h).symm w, fun i => ?_⟩
  exact Types.isLimitEquivSections_symm_apply h w i

/-- Compatible finite residues determine an element of the iterated inverse limit. -/
private theorem completed_element (F : Frame) (a : SimplexCategory)
    (z : ∀ s r : ℕ+, F.diagonalRing (a, op s, op r))
    (hz : ∀ {s s' r r' : ℕ+} (hs : s' ≤ s) (hr : r' ≤ r),
      precisionMap F a hs hr (z s r) = z s' r') :
    ∃ x : F.completedDiagonal.obj a, ∀ s r, F.completedProj a s r x = z s r := by
  let K := Functor.curry.obj ((Functor.curry.obj F.diagonalDiagram).obj a)
  have hs (s : (ℕ+)ᵒᵖ) : ∃ x : (limit (K.obj s) : CommRingCat),
      ∀ r : (ℕ+)ᵒᵖ, (limit.π (K.obj s) r) x = z s.unop r.unop := by
    apply ring_limit_element
    intro i j f
    exact hz (le_refl s.unop) (leOfHom f.unop)
  choose x hx using hs
  have hcompat {s t : (ℕ+)ᵒᵖ} (f : s ⟶ t) : (K ⋙ lim).map f (x s) = x t := by
    apply Concrete.limit_ext (K.obj t)
    intro r
    have h := CategoryTheory.congr_fun (limMap_π (K.map f) r) (x s)
    refine h.trans ?_
    rw [CommRingCat.comp_apply, hx]
    exact (hz (leOfHom f.unop) (le_refl r.unop)).trans (hx t r).symm
  obtain ⟨w, hw⟩ := ring_limit_element (K ⋙ lim) x (fun f => hcompat f)
  refine ⟨w, fun s r => ?_⟩
  rw [completedProj_def]
  exact (congrArg (limit.π (K.obj (op s)) (op r)) (hw (op s))).trans (hx _ _)

private theorem completedPrecision_proj (F : Frame) (a : SimplexCategory) (s r : ℕ+)
    (z : F.completedDiagonal.obj a) :
    (limit.π ((Functor.curry.obj ((Functor.curry.obj F.diagonalDiagram).obj a)).obj (op s)) (op r))
      (F.completedPrecisionProjection a s z) = F.completedProj a s r z := by
  rw [completedPrecisionProjection_def, completedProj_def]
  rfl

private theorem completedPrecision_zero_iff (F : Frame) (a : SimplexCategory) (s : ℕ+)
    (z : F.completedDiagonal.obj a) : F.completedPrecisionProjection a s z = 0 ↔
      ∀ r, F.completedProj a s r z = 0 := by
  constructor
  · intro hz r
    rw [← completedPrecision_proj, hz, map_zero]
    rfl
  · intro hz
    apply Concrete.limit_ext
    intro r
    exact (completedPrecision_proj F a s r.unop z).trans ((hz _).trans (map_zero _).symm)

/-- Divide a kernel element at each deeper precision. The colon bound makes the resulting
residues independent of the choices of quotients and compatible. -/
private theorem completedPrecision_ker (F : Frame) (a : SimplexCategory) (m : ℕ+)
    (z : F.completedDiagonal.obj a) : F.completedPrecisionProjection a m z = 0 ↔
      ∃ w, F.completedDiagonalParameter a ^ (m : ℕ) * w = z := by
  rw [completedPrecision_zero_iff]
  constructor
  · intro hz
    have hdiv (s r : ℕ+) : ∃ w, finiteParameter F a (s + m) (r + m) ^ (m : ℕ) * w =
        F.completedProj a (s + m) (r + m) z := by
      apply (precisionMap_kernel F a (show m ≤ s + m from Nat.le_add_left _ _) (r + m) _).mp
      rw [precisionMap, F.completedProj_transition, hz]
    choose w hw using hdiv
    let y (s r : ℕ+) := precisionMap F a (advance_le s m) (advance_le r m) (w s r)
    have hc {s s' r r' : ℕ+} (hs : s' ≤ s) (hr : r' ≤ r) :
        precisionMap F a hs hr (y s r) = y s' r' := by
      have hs' : s' + m ≤ s + m := add_le_add_left hs m
      have hr' : r' + m ≤ r + m := add_le_add_left hr m
      have h := congrArg (precisionMap F a hs' hr') (hw s r)
      rw [map_mul, map_pow, precisionMap_parameter, precisionMap, F.completedProj_transition, ← hw s' r'] at h
      have hz' : finiteParameter F a (s' + m) (r' + m) ^ (m : ℕ) *
          (precisionMap F a hs' hr' (w s r) - w s' r') = 0 := by
        rw [mul_sub, precisionMap, h, sub_self]
      have H := precision_cancel F a s' r' m _ hz'
      rw [map_sub, sub_eq_zero] at H
      dsimp only [y]
      rw [precisionMap_comp, ← H, precisionMap_comp]
    obtain ⟨v, hv⟩ := completed_element F a y (fun hs hr => hc hs hr)
    refine ⟨v, F.completed_ext fun s r => ?_⟩
    rw [map_mul, map_pow, finiteParameter_proj, hv]
    have h := congrArg (precisionMap F a (advance_le s m) (advance_le r m)) (hw s r)
    rw [map_mul, map_pow, precisionMap_parameter, precisionMap, F.completedProj_transition] at h
    exact h
  · rintro ⟨w, rfl⟩ r
    rw [map_mul, map_pow, finiteParameter_proj]
    have hz : precisionMap F a (le_refl m) (le_refl r)
        (finiteParameter F a m r ^ (m : ℕ) * F.completedProj a m r w) = 0 :=
      (precisionMap_kernel F a (le_refl m) r _).mpr ⟨_, rfl⟩
    rw [precisionMap_self] at hz
    exact hz

/-- Lift a fixed-precision family along the cofinal tower `(m + n, m + n)`. Correct each
lift by a multiple of `h^m` to preserve the preceding residue. -/
private theorem completedPrecision_surjective (F : Frame) (a : SimplexCategory) (m : ℕ+) :
    Function.Surjective (F.completedPrecisionProjection a m) := by
  intro y
  let K := Functor.curry.obj ((Functor.curry.obj F.diagonalDiagram).obj a)
  let ys (r : ℕ+) : F.diagonalRing (a, op m, op r) := limit.π (K.obj (op m)) (op r) y
  have hys {r k : ℕ+} (h : r ≤ k) : precisionMap F a (le_refl m) h (ys k) = ys r :=
    CategoryTheory.congr_fun (limit.w (K.obj (op m)) (homOfLE h).op) y
  let p (n : ℕ) : ℕ+ := ⟨m.val + n, Nat.add_pos_left m.pos n⟩
  have hm (n : ℕ) : m ≤ p n := Nat.le_add_right _ _
  have hp {i j : ℕ} (h : i ≤ j) : p i ≤ p j := Nat.add_le_add_left h _
  have lift (n : ℕ) (w : F.diagonalRing (a, op (p n), op (p n)))
      (hw : precisionMap F a (hm n) (le_refl (p n)) w = ys (p n)) :
      ∃ v : F.diagonalRing (a, op (p (n + 1)), op (p (n + 1))),
        precisionMap F a (hm (n + 1)) (le_refl (p (n + 1))) v = ys (p (n + 1)) ∧
        precisionMap F a (hp (Nat.le_succ n)) (hp (Nat.le_succ n)) v = w := by
    obtain ⟨v, hv⟩ := precisionMap_surjective F a (hm (n + 1)) (le_refl (p (n + 1))) (ys (p (n + 1)))
    have he : precisionMap F a (hm n) (le_refl (p n))
        (precisionMap F a (hp (Nat.le_succ n)) (hp (Nat.le_succ n)) v - w) = 0 := by
      rw [map_sub, hw, precisionMap_comp, ← precisionMap_comp F a (hm (n + 1)) (le_refl m)
        (le_refl (p (n + 1))) (hp (Nat.le_succ n)), hv, hys, sub_self]
    obtain ⟨c, hc⟩ := (precisionMap_kernel F a (hm n) (p n) _).mp he
    obtain ⟨d, hd⟩ := precisionMap_surjective F a (hp (Nat.le_succ n)) (hp (Nat.le_succ n)) c
    refine ⟨v - finiteParameter F a (p (n + 1)) (p (n + 1)) ^ (m : ℕ) * d, ?_, ?_⟩
    · rw [map_sub, hv, (precisionMap_kernel F a (hm (n + 1)) (p (n + 1)) _).mpr ⟨d, rfl⟩, sub_zero]
    · rw [map_sub, map_mul, map_pow, precisionMap_parameter, hd, hc, sub_sub_cancel]
  let v : ∀ n, {w : F.diagonalRing (a, op (p n), op (p n)) //
      precisionMap F a (hm n) (le_refl (p n)) w = ys (p n)} :=
    Nat.rec ⟨(precisionMap_surjective F a (hm 0) (le_refl (p 0)) (ys (p 0))).choose,
      (precisionMap_surjective F a (hm 0) (le_refl (p 0)) (ys (p 0))).choose_spec⟩
      (fun n w => ⟨(lift n w.val w.property).choose, (lift n w.val w.property).choose_spec.1⟩)
  have hstep (n : ℕ) : precisionMap F a (hp (Nat.le_succ n)) (hp (Nat.le_succ n))
      (v (n + 1)).val = (v n).val := (lift n (v n).val (v n).property).choose_spec.2
  have hall {i j : ℕ} (h : i ≤ j) : precisionMap F a (hp h) (hp h) (v j).val = (v i).val := by
    induction h with
    | refl => exact precisionMap_self F a _ _ _
    | @step j h ih =>
      rw [← precisionMap_comp F a (hp (Nat.le_succ j)) (hp h) (hp (Nat.le_succ j)) (hp h), hstep, ih]
  let n (s r : ℕ+) := max s.val r.val
  have hleft (s r : ℕ+) : s ≤ p (n s r) :=
    (le_max_left s.val r.val).trans (Nat.le_add_left _ _)
  have hright (s r : ℕ+) : r ≤ p (n s r) :=
    (le_max_right s.val r.val).trans (Nat.le_add_left _ _)
  let z (s r : ℕ+) := precisionMap F a (hleft s r) (hright s r) (v (n s r)).val
  have hz {s s' r r' : ℕ+} (hs : s' ≤ s) (hr : r' ≤ r) :
      precisionMap F a hs hr (z s r) = z s' r' := by
    have h : n s' r' ≤ n s r := max_le_max hs hr
    dsimp only [z]
    rw [precisionMap_comp, ← hall h, precisionMap_comp]
  obtain ⟨w, hw⟩ := completed_element F a z (fun hs hr => hz hs hr)
  refine ⟨w, Concrete.limit_ext _ _ _ fun r => ?_⟩
  have h : z m r.unop = ys r.unop := by
    dsimp only [z]
    rw [← precisionMap_comp F a (hm (n m r.unop)) (le_refl m)
      (le_refl (p (n m r.unop))) (hright m r.unop), (v _).property, hys]
  exact (completedPrecision_proj F a m r.unop w).trans ((hw m r.unop).trans h)

end

/-- Paper: Complete Lemma I.3.4.2.2, p. 93. Clause c6. For every positive `s`,
the projection to the inverse limit in factorial precision induces an isomorphism
from the ordinary quotient `D_xᵃ / hˢ D_xᵃ` to the precision-`s` ring.
The isomorphism commutes with the quotient map and the outer limit projection. -/
theorem completedDiagonal_quotient (a : SimplexCategory) (s : ℕ+) :
    ∃! e : (F.completedDiagonal.obj a ⧸
        (Ideal.span {F.completedDiagonalParameter a}) ^ s.val) ≃+*
        (limit ((Functor.curry.obj ((Functor.curry.obj F.diagonalDiagram).obj a)).obj (op s)) :
          CommRingCat),
      e.toRingHom.comp (Ideal.Quotient.mk _) = F.completedPrecisionProjection a s := by
  have hk : RingHom.ker (F.completedPrecisionProjection a s) =
      (Ideal.span {F.completedDiagonalParameter a}) ^ s.val := by
    rw [Ideal.span_singleton_pow]
    ext z
    rw [RingHom.mem_ker, completedPrecision_ker, Ideal.mem_span_singleton]
    exact ⟨fun ⟨w, hw⟩ => ⟨w, hw.symm⟩, fun ⟨w, hw⟩ => ⟨w, hw.symm⟩⟩
  let e := (Ideal.quotEquivOfEq hk.symm).trans
    (RingHom.quotientKerEquivOfSurjective (completedPrecision_surjective F a s))
  have he : e.toRingHom.comp (Ideal.Quotient.mk _) = F.completedPrecisionProjection a s := by
    ext z
    let e₁ := Ideal.quotEquivOfEq hk.symm
    let e₂ := RingHom.quotientKerEquivOfSurjective (completedPrecision_surjective F a s)
    exact (RingEquiv.trans_apply e₁ e₂ (Ideal.Quotient.mk _ z)).trans
      ((congrArg e₂ (Ideal.quotEquivOfEq_mk hk.symm z)).trans
        (RingHom.quotientKerEquivOfSurjective_apply_mk (completedPrecision_surjective F a s) z))
  refine ⟨e, he, fun g hg => ?_⟩
  apply RingEquiv.ext
  intro x
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact (RingHom.congr_fun hg z).trans (RingHom.congr_fun he z).symm

/-- On the punctured line the double diagonal has distinct endpoints.
The base parameter vanishes at precision one and survives at precision two,
where the projection therefore has nonzero image of the parameter. -/
theorem puncturedLine_completed_diagonal_precision_witness :
    ¬ Function.Surjective puncturedLine.coord ∧
    puncturedLine.completedDiagonalParameter ⦋1⦌ ≠ 0 ∧
    puncturedLine.completedPrecisionProjection ⦋1⦌ 1
      (puncturedLine.completedDiagonalParameter ⦋1⦌) = 0 ∧
    puncturedLine.completedPrecisionProjection ⦋1⦌ 2
      (puncturedLine.completedDiagonalParameter ⦋1⦌) ≠ 0 ∧
    puncturedLine.completedEndpoint ⦋1⦌ 0
      (puncturedLine.coord (MvPolynomial.X (0 : Fin 1))) ≠
    puncturedLine.completedEndpoint ⦋1⦌ 1
      (puncturedLine.coord (MvPolynomial.X (0 : Fin 1))) := by
  let F := puncturedLine
  let t := F.completedDiagonalParameter ⦋1⦌
  have h₁ : F.completedPrecisionProjection ⦋1⦌ 1 t = 0 :=
    (completedPrecision_ker F ⦋1⦌ 1 t).mpr ⟨1, by rw [PNat.val_ofNat, pow_one, mul_one]⟩
  have h₂ : F.completedPrecisionProjection ⦋1⦌ 2 t ≠ 0 := by
    intro hz
    obtain ⟨w, hw⟩ := (completedPrecision_ker F ⦋1⦌ 2 t).mp hz
    have hreg : IsLeftRegular t := (F.completedDiagonal_h_regular ⦋1⦌).left
    have he : t * w = 1 := hreg (calc
      t * (t * w) = t ^ 2 * w := by rw [pow_two, mul_assoc]
      _ = t := hw
      _ = t * 1 := (mul_one _).symm)
    have hzero : F.completedProj ⦋1⦌ 1 1 t = 0 :=
      (completedPrecision_zero_iff F ⦋1⦌ 1 t).mp h₁ 1
    have h := congrArg (F.completedProj ⦋1⦌ 1 1) he
    rw [map_mul, hzero, zero_mul, map_one] at h
    have h' := congrArg (F.diagonalAugmentation (⦋1⦌, op 1, op 1)) h
    rw [map_zero, map_one] at h'
    let x : MvPolynomial (Fin 1) ℤ := MvPolynomial.X 0
    let ι := algebraMap (MvPolynomial (Fin 1) ℤ) (Localization.Away x)
    have hinj : Function.Injective ι := IsLocalization.injective _
      (powers_le_nonZeroDivisors_of_noZeroDivisors (MvPolynomial.X_ne_zero 0))
    apply (zero_ne_one : (0 : MvPolynomial (Fin 1) ℤ) ≠ 1)
    apply hinj
    rw [map_zero, map_one]
    exact h'
  have ht : t ≠ 0 := fun hz => h₂ (by rw [hz, map_zero])
  exact ⟨puncturedLine_not_surjective, ht, h₁, h₂, puncturedLine_endpoint_ne⟩

end Masullo.ADII.Site.Frame
