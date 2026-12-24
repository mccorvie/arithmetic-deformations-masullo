module

public import Masullo.PartI.Chapter3.CompletedCrystals.ReducedPDNerveComparison_Level

/-! # The inverse to the frame comparison at cofinal precision -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.PDFrame
open CategoryTheory Opposite Masullo.ADII Masullo.ADII.Affine ClassicalCech
open Masullo.ADII.Site (Frame)
open Masullo.ADII.Site.Frame
local notation "Δ" => SimplexCategory

variable (F : Frame) (a : Δ)
local notation "D" => stageRing (base F.dim) (coords F.dim) a.len
local notation "X" => polyEnvelope F.dim a

private theorem vertexLift {B : DividedPowerRing.{0}} (f : D ⟶ B)
    (g : F.R.obj →+* B) (w : f.toRingHom.comp (point F a 0) = g.comp F.coord)
    (hn : ∀ x, x ∈ B.ideal → IsNilpotent x) :
    ∃ r : (envelope F.R a.len).object ⟶ B, restrict F a ≫ r = f ∧
      ∀ j x, r (vertex F.R j x) - g x ∈ B.ideal := by
  have h (j : Fin (a.len+1)) := liftEtale F.coord F.etale B hn g
    (f.toRingHom.comp (point F a j)) (by
      intro x
      refine (congrArg (Ideal.Quotient.mk _) (RingHom.congr_fun w.symm x)).trans ?_
      apply Ideal.Quotient.eq.mpr
      rw [RingHom.comp_apply, RingHom.comp_apply, ← map_sub]
      exact f.ideal_comp (Ideal.mem_map_of_mem _ (Ideal.Quotient.eq.mp (point_mod F a 0 j x))))
  choose u hu hv using h
  obtain ⟨r,hr⟩ := exists_vertexLift F.R (vertex_eq_tensorInclusion F.R) B u
    (fun i j x => (hv i x).trans (hv j x).symm)
  refine ⟨r, point_ext F a _ _ ?_, fun j x => Ideal.Quotient.eq.mp
    ((congrArg (Ideal.Quotient.mk _) (hr j x)).trans (hv j x))⟩
  intro j x
  exact (congrArg r (restrict_point F a j x)).trans
    ((hr j _).trans (RingHom.congr_fun (hu j) x))

variable (n : ℕ+)
local notation "t" => (a,op (1 : ℕ+),op n)
local notation "Y" => F.diagonalRing (a,op (1 : ℕ+),op n)
local notation "q" => Ideal.Quotient.mk (order F a n)

private theorem inverse_endpoint (u : (envelope F.R a.len).object →+* Y)
    (hp : ∀ x : X, u (restrict F a ((diagonalPresentation F.dim a).fractional.rho x)) =
        F.fromPoly t (polyResidue F.dim t x))
    (hn : ∀ j x, IsNilpotent (u (vertex F.R j x) - F.fromChart t x))
    (j : Fin (a.len+1)) (x : F.R.obj) : u (vertex F.R j x) = F.endpointLift t j x := by
  refine RingHom.congr_fun (etaleExt F.coord F.etale (u.comp (vertex F.R j))
    (F.endpointLift t j) ?_ ?_) x
  · apply polyExt
    intro i
    erw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, endpointLift_coordinate,
      ← restrict_point, point_X, hp]
  · intro y
    have h := (Commute.all _ _).isNilpotent_add (hn j y)
      (F.diagonalAugmentation_nil t (F.fromChart t y - F.endpointLift t j y)
        (by rw [map_sub, diagonalAugmentation_chart, endpointLift_augmentation, sub_self]))
    rw [sub_add_sub_cancel] at h
    exact h

/-- The comparison in the other direction preserves the vertices and
fractions and kills the level 3n. Its composite with forward is the quotient map. -/
theorem inverse :
    ∃ u : (envelope F.R a.len).object →+* Y, order F a (3*n) ≤ RingHom.ker u ∧
      (∀ j x, u (vertex F.R j x) = F.endpointLift t j x) ∧
      (∀ x : X, u (restrict F a ((diagonalPresentation F.dim a).fractional.rho x)) =
        F.fromPoly t (polyResidue F.dim t x)) ∧
      ∀ x, forward F a n (u x) = q x := by
  obtain ⟨p,hp,ep⟩ := polyBack F.dim a n
  let b := (F.fromPoly t).comp p
  have hb : (pdSystem (D).dividedPowers).level (3*n.val) ≤ RingHom.ker b := by
    intro x hx
    exact (congrArg (F.fromPoly t) (RingHom.mem_ker.mp (hp hx))).trans (map_zero _)
  have w : b.comp (point F a 0) = (F.fromChart t).comp F.coord := by
    apply polyExt
    intro i
    change F.fromPoly t (p (point F a 0 (MvPolynomial.X i))) = F.fromChart t (F.coord (MvPolynomial.X i))
    erw [point_X, ep, ← F.endpointLift_zero, endpointLift_coordinate]
  obtain ⟨B,f,g,l,hz,hw,hl,hg,he⟩ := flatLift D (3*n.val) F.coord F.etale
    (point F a 0) b hb (F.fromChart t) w
  obtain ⟨r,hr,hn⟩ := vertexLift F a f g hw (nil hz)
  let u := l.comp r.toRingHom
  have hu (x : X) : u (restrict F a ((diagonalPresentation F.dim a).fractional.rho x)) =
        F.fromPoly t (polyResidue F.dim t x) :=
    (congrArg l (ConcreteCategory.congr_hom hr _)).trans
      ((hl _).trans (congrArg (F.fromPoly t) (ep x)))
  have hv := inverse_endpoint F a n u hu (by
    intro j x
    have h := (nil hz _ (hn j x)).map l
    rw [map_sub, hg] at h
    exact h)
  refine ⟨u, ?_, hv, hu, ?_⟩
  · intro x hx
    have h := pd_le r.isDPMorphism (3*n.val) hx
    erw [Ideal.mem_comap, hz, Ideal.mem_bot] at h
    exact (congrArg l h).trans (map_zero _)
  · obtain ⟨δ,hδ,_,_⟩ := pdProjection_dividedPowers (envelope F.R a.len).object n.val
    let Z := DividedPowerRing.of _ _ δ
    have hd : (D).dividedPowers.IsDPMorphism Z.dividedPowers ((forward F a n).comp b) := by
      have hh : (forward F a n).comp b = (q).comp (restrict F a).toRingHom := by
        apply RingHom.ext
        intro x
        obtain ⟨z,rfl⟩ := polyRho_surj F.dim a x
        exact (congrArg (forward F a n) (congrArg (F.fromPoly t) (ep z))).trans
          (forward_poly F a n z)
      erw [hh]
      exact hδ.comp _ (restrict F a).isDPMorphism
    let v : B ⟶ Z := DividedPowers.DPMorphism.mk' (he Z (forward F a n) hd)
    let d : (envelope F.R a.len).object ⟶ Z := DividedPowers.DPMorphism.mk' hδ
    have h : r ≫ v = d := vertex_ext _ _ (fun j x =>
      (congrArg (forward F a n) (hv j x)).trans (forward_endpoint F a n j x))
    exact fun x => ConcreteCategory.congr_hom h x

end Masullo.Complete.Crystals.PDFrame
