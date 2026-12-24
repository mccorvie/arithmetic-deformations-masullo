module

public import Masullo.PartI.Chapter3.CompletedCrystals.ReducedPDNerveComparison_Fraction
public import Masullo.PartI.Chapter3.CompletedCrystals.ReducedPDNerveComparison_Flat

/-! # The finite-order comparison for a frame -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.PDFrame
open CategoryTheory Opposite Masullo.ADII Masullo.ADII.Affine ClassicalCech
open Masullo.ADII.Site (Frame)
open Masullo.ADII.Site.Frame
local notation "Δ" => SimplexCategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "S" => Polynomial ℤ

/-- The smooth polynomial algebra of the frame. -/
@[expose] def base (e : ℕ) : Sm := ⟨_, (polynomial_labels e).1⟩

/-- Its list of coordinate variables. -/
@[expose] def coords (e : ℕ) : generatingSets (base e).obj := ⟨_, (polynomial_labels e).2⟩

/-- Position of the indicated coordinate in the polynomial label set. -/
@[expose] def idx {e : ℕ} (i : Fin e) : Fin (coords e).val.card :=
  (coords e).val.equivFin ⟨MvPolynomial.X i, Finset.mem_image_of_mem (MvPolynomial.X (R := ℤ)) (Finset.mem_univ i)⟩

theorem idx_surj (e : ℕ) : Function.Surjective (idx (e := e)) := by
  intro l
  obtain ⟨i, _, hi⟩ := (Finset.mem_image (β := MvPolynomial (Fin e) ℤ)).mp
    ((coords e).val.equivFin.symm l).property
  exact ⟨i,(congrArg (coords e).val.equivFin (Subtype.ext hi)).trans
    ((coords e).val.equivFin.apply_symm_apply l)⟩

variable (F : Frame) (a : Δ)
local notation "P" => diagonalPresentation F.dim a
local notation "D" => stageRing (base F.dim) (coords F.dim) a.len
local notation "A" => MvPolynomial (Fin F.dim) ℤ
local notation "X" => polyEnvelope F.dim a

/-- The PD morphism induced by restriction to the polynomial coordinates. -/
@[expose] def restrict : D ⟶ (envelope F.R a.len).object :=
  stagePD (base F.dim) (coords F.dim) a.len ≫
    reindex (show base F.dim ⟶ F.R from ObjectProperty.homMk (CommRingCat.ofHom F.coord))
      (n := a.len) id

/-- The polynomial ring at the indicated position of the ordinary envelope. -/
def point (j : Fin (a.len+1)) : A →+* D :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) (fun i => stageVariable
    (base F.dim) (coords F.dim) j (idx i))

theorem point_X (j : Fin (a.len+1)) (i : Fin F.dim) :
    point F a j (MvPolynomial.X i) = (diagonalPresentation F.dim a).fractional.rho (polyPoint F.dim a j i) :=
  (MvPolynomial.eval₂Hom_X' _ _ _).trans (rho_coeff (P).fractional
    (MvPolynomial.X (coordinateIndex F.dim a j i))).symm

theorem restrict_point (j : Fin (a.len+1)) (x : A) :
    restrict F a (point F a j x) = vertex F.R j (F.coord x) := by
  suffices h : (restrict F a).toRingHom.comp (point F a j) = (vertex F.R j).comp F.coord from
    RingHom.congr_fun h x
  apply polyExt
  intro i
  let f : base F.dim ⟶ F.R := ObjectProperty.homMk (CommRingCat.ofHom F.coord)
  let L := coords F.dim
  change reindex f (n := a.len) id (stagePD (base F.dim) L a.len
    (point F a j (MvPolynomial.X i))) = _
  have h : point F a j (MvPolynomial.X i) =
      stageVariable (base F.dim) L j (idx i) := MvPolynomial.eval₂Hom_X' _ _ _
  erw [h, stagePD_variable, reindex_vertex]
  exact congrArg (fun r => vertex F.R j (F.coord r))
    (congrArg Subtype.val (L.val.equivFin.symm_apply_apply _))

theorem point_mod (j k : Fin (a.len+1)) (x : A) :
    Ideal.Quotient.mk (D).ideal (point F a j x) =
    Ideal.Quotient.mk _ (point F a k x) := by
  let q := Ideal.Quotient.mk (D).ideal
  suffices h : q.comp (point F a j) = q.comp (point F a k) from RingHom.congr_fun h x
  apply polyExt
  intro i
  simp only [RingHom.comp_apply, point, MvPolynomial.eval₂Hom_X']
  exact stageVariable_mod (base F.dim) (coords F.dim) j k (idx i)

theorem point_ext {B : DividedPowerRing.{0}} (f g : D ⟶ B)
    (h : ∀ j x, f (point F a j x) = g (point F a j x)) : f = g := by
  apply stageRing_ext (base F.dim) (coords F.dim)
  intro j l
  obtain ⟨i,rfl⟩ := idx_surj F.dim l
  have u := h j (MvPolynomial.X i)
  simp only [point, MvPolynomial.eval₂Hom_X'] at u
  exact u

variable (n : ℕ+)
local notation "t" => (a,op (1 : ℕ+),op n)
local notation "Y" => F.diagonalRing (a,op (1 : ℕ+),op n)
/-- Factorial order ideal of the ordinary diagonal. -/
@[expose] def order (n : ℕ+) := (pdSystem (envelope F.R a.len).object.dividedPowers).level n.val

local notation "q" => Ideal.Quotient.mk (order F a n)

/-- The two types of algebra generators of the frame quotient. -/
theorem levelExt {T : Type} [CommRing T] {f g : Y →+* T}
    (h : ∀ j x, f (F.endpointLift t j x) = g (F.endpointLift t j x))
    (p : ∀ x, f (F.fromPoly t (polyResidue F.dim t x)) =
      g (F.fromPoly t (polyResidue F.dim t x))) : f = g := by
  apply RingHom.ext
  intro z
  refine F.diagonalRing_induction t (p := fun x => f x = g x) ?_ ?_ z
  · intro r b
    obtain ⟨x,rfl⟩ := polyResidue_surjective F.dim t b
    rw [map_mul, map_mul, ← F.endpointLift_zero, h, p]
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]

private theorem existsForward :
    ∃ f : Y →+* ((envelope F.R a.len).object ⧸ order F a n), (∀ j x, f (F.endpointLift t j x) = q (vertex F.R j x)) ∧
      ∀ x : X, f (F.fromPoly t (polyResidue F.dim t x)) = q (restrict F a ((diagonalPresentation F.dim a).fractional.rho x)) := by
  obtain ⟨b,hb⟩ := polyForward F.dim a n (restrict F a)
  let k := (q).comp (vertex F.R (n := a.len) 0)
  have hc : k.comp F.coord = b.comp (position F.dim t 0) := by
    apply polyExt
    intro i
    change q (vertex F.R (n := a.len) 0 (F.coord (MvPolynomial.X i))) = b (position F.dim t 0 (MvPolynomial.X i))
    erw [position_X, hb, ← point_X, restrict_point]
    rfl
  let u := F.diagonalRing_isPushout t
  let f := (u.desc (CommRingCat.ofHom k) (CommRingCat.ofHom b) (CommRingCat.hom_ext hc)).hom
  have hk (x) : f (F.fromChart t x) = q (vertex F.R (n := a.len) 0 x) :=
    CategoryTheory.congr_fun (u.inl_desc _ _ (CommRingCat.hom_ext hc)) x
  have hp (x) : f (F.fromPoly t (polyResidue F.dim t x)) = q (restrict F a ((diagonalPresentation F.dim a).fractional.rho x)) :=
    (CategoryTheory.congr_fun (u.inr_desc _ _ (CommRingCat.hom_ext hc)) _).trans (hb x)
  refine ⟨f, fun j x => RingHom.congr_fun (etaleExt F.coord F.etale
    (f.comp (F.endpointLift t j)) ((q).comp (vertex F.R j)) ?_ ?_) x, hp⟩
  · apply polyExt
    intro i
    erw [RingHom.comp_apply, RingHom.comp_apply, endpointLift_coordinate, hp, ← point_X,
      restrict_point]
    rfl
  · intro y
    have h₁ := (F.diagonalAugmentation_nil t (F.endpointLift t j y - F.fromChart t y)
      (by rw [map_sub, endpointLift_augmentation, diagonalAugmentation_chart, sub_self])).map f
    rw [map_sub, hk] at h₁
    have h₂ : IsNilpotent (q (vertex F.R (n := a.len) 0 y) - q (vertex F.R j y)) := by
      obtain ⟨δ, _, _, hz⟩ := pdProjection_dividedPowers (envelope F.R a.len).object n.val
      rw [← map_sub]
      exact @nil (DividedPowerRing.of _ _ δ) n.val hz _
        (Ideal.mem_map_of_mem _ (Ideal.Quotient.eq.mp (vertex_mod 0 j y)))
    have h₃ := (Commute.all _ _).isNilpotent_add h₁ h₂
    rw [sub_add_sub_cancel] at h₃
    exact h₃

/-- The evaluation at order n of the diagonal quotient at h = 0. -/
def forward : Y →+* ((envelope F.R a.len).object ⧸ order F a n) := (existsForward F a n).choose

theorem forward_endpoint (j : Fin (a.len+1)) (x : F.R.obj) :
    forward F a n (F.endpointLift t j x) = q (vertex F.R j x) :=
  (existsForward F a n).choose_spec.1 j x

theorem forward_poly (x : X) :
    forward F a n (F.fromPoly t (polyResidue F.dim t x)) = q (restrict F a ((diagonalPresentation F.dim a).fractional.rho x)) :=
  (existsForward F a n).choose_spec.2 x
end Masullo.Complete.Crystals.PDFrame
