module

public import Masullo.PartI.Chapter3.CompletedCrystals.ReducedPDNerveComparison_Frame
public import Masullo.PartI.Chapter3.CompletedCrystals.ReducedPDNerveComparison_Read
import Masullo.PartI.Chapter3.CompletedCrystals.ReducedPDNerveComparison_Substitution_Imports

/-! # Identification of the reduced frame map

Extend the actual lifts on the R factors by the PD universal property.
On the polynomial factor the comparison of fractions is checked separately,
then the coordinate formula identifies the two PD extensions.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals.PDFrame
open CategoryTheory Opposite Masullo.ADII Masullo.ADII.Affine ClassicalCech
open Masullo.ADII.Site (Frame)
open Masullo.ADII.Site.Frame Masullo.ADII.Site.Lifting Masullo.ADII.Site.ChartLabels
local notation "Δ" => SimplexCategory
local notation "S" => Polynomial ℤ
variable (F : Frame) (V : generatingSets F.R.obj) (a : Δ)
local notation "L" => listLabel F.R V
local notation "D" => stageRing F.R V a.len
local notation "P" => diagonalPresentation F.dim a
local notation "X" => polyEnvelope F.dim a

/-- The lifted copy of R in the completed list envelope. -/
def copy (hV : HasCoords F V) (j : Fin (a.len+1)) : F.R.obj →+* pdCompletion D :=
  (listSpecialEquiv F.R V a).toRingHom.comp ((modOne _).comp
    (((frameMap F V hV).app a).hom.toRingHom.comp (F.completedEndpoint a j)))

theorem copy_val (hV : HasCoords F V) (j : Fin (a.len+1)) (x : F.R.obj) (n : ℕ+) :
    (copy F V a hV j x).val n.val =
      read F.R V a n (listLift F V hV (a,op 1,op n) j x) :=
  (read_proj F.R V a n _).trans (congrArg (read F.R V a n) (frameMap_R F V hV a 1 n j x))

theorem copy_label (hV : HasCoords F V) (j : Fin (a.len+1)) (i : Fin V.val.card) :
    copy F V a hV j (V.val.equivFin.symm i).val -
      toPDCompletion D (stageVariable F.R V j i) ∈ (pdCompletion D).ideal := by
  let x := (V.val.equivFin.symm i).val
  let y := (frameMap F V hV).app a (F.completedEndpoint a j x)
  have he := residue_point F.R V a y j (V.val.equivFin.symm i)
    ((congrArg (chartAug L _) (frameMap_R F V hV a 1 1 j x)).trans
      (listLift_aug F V hV (a,op 1,op 1) j x))
  rw [Equiv.apply_symm_apply] at he
  exact he

private theorem existsExtension (hV : HasCoords F V) :
    ∃ f : (envelope F.R a.len).object ⟶ pdCompletion D,
      ∀ j x, f (vertex F.R j x) = copy F V a hV j x := by
  refine exists_vertexLift F.R (vertex_eq_tensorInclusion F.R) _ (copy F V a hV) ?_
  intro i j x
  let y (k) := (frameMap F V hV).app a (F.completedEndpoint a k x)
  have hy (k) : chartAug L (a,op 1,op 1) (listProj F.R V a 1 1 (y k)) = x :=
    (congrArg (chartAug L _) (frameMap_R F V hV a 1 1 k x)).trans (listLift_aug F V hV (a,op 1,op 1) k x)
  exact residue_eq F.R V a (y i) (y j) ((hy i).trans (hy j).symm)

/-- PD extension of the actual lifts on the R factors. -/
def extension (hV : HasCoords F V) : (envelope F.R a.len).object ⟶ pdCompletion D :=
  (existsExtension F V a hV).choose

theorem extension_vertex (hV : HasCoords F V) (j : Fin (a.len+1)) (x : F.R.obj) :
    extension F V a hV (vertex F.R j x) = copy F V a hV j x :=
  (existsExtension F V a hV).choose_spec j x

private theorem polySubstitution (hV : HasCoords F V) :
    ∃ r : (P).specialEnvelope.object ⟶ D,
      ∀ (n : ℕ+) (x : X), let t := (a,op (1 : ℕ+),op n)
        read F.R V a n (substPoly F V hV t (polyResidue F.dim t x)) =
          Ideal.Quotient.mk _ (r ((P).fractional.rho x)) := by
  let t (n : ℕ+) := (a,op (1 : ℕ+),op n)
  let g (n : ℕ+) : listIndex L (t n) ⟶ listIndex (coordLabel F) (t n) :=
    ⟨⟨coordArrow F V hV, le_rfl⟩, 𝟙 a⟩
  obtain ⟨p,hp,_⟩ := Index.ringMap_spec (g 1)
  obtain ⟨r,hr,_⟩ := specialize_natural P (listPresentation L a) p
  refine ⟨r,fun n x => ?_⟩
  obtain ⟨q,hq,he⟩ := Index.ringMap_spec (g n)
  have hh : substPoly F V hV (t n) (polyResidue F.dim (t n) x) =
      chartRes L (t n) (ToricPresentation.fractionalMap q x) :=
    (substPoly_res F V hV (t n) x).trans (congrArg (modRes (listIndex L (t n)) 1) (he x))
  refine (congrArg (read F.R V a n) hh).trans ((read_res F.R V a n _).trans ?_)
  symm
  refine fractional_rename P (listPresentation L a) q _ hq r (fun k => ?_) x n.val
  refine (hr (MvPolynomial.X k)).trans ?_
  rw [hp]
  exact congrArg (algebraMap _ (listPresentation L a).C) (MvPolynomial.rename_X _ _)

theorem extension_poly (hV : HasCoords F V) (n : ℕ+) (x : X) :
    let t := (a,op (1 : ℕ+),op n)
    (extension F V a hV (restrict F a ((P).fractional.rho x))).val n.val =
      read F.R V a n (substPoly F V hV t (polyResidue F.dim t x)) := by
  obtain ⟨r,hr⟩ := polySubstitution F V a hV
  have h : restrict F a ≫ extension F V a hV = r ≫ toPDCompletion D := by
    apply point_ext F a
    intro j
    suffices he : ((extension F V a hV).toRingHom.comp (restrict F a).toRingHom).comp
        (point F a j) = ((toPDCompletion D).toRingHom.comp r.toRingHom).comp (point F a j) from
      fun y => RingHom.congr_fun he y
    apply polyExt
    intro i
    change extension F V a hV (restrict F a (point F a j (MvPolynomial.X i))) =
      toPDCompletion D (r (point F a j (MvPolynomial.X i)))
    erw [restrict_point, extension_vertex, point_X]
    apply pdExt
    intro m
    let t := (a,op (1 : ℕ+),op m)
    have hw := frameMap_symbol F V hV a 1 m j i
    rw [← F.completedEndpoint_coordinate, frameMap_R] at hw
    exact (copy_val F V a hV j _ m).trans ((congrArg (read F.R V a m)
      (hw.trans (substPoly_point F V hV t j i).symm)).trans (hr m _))
  let y : stageRing (base F.dim) (coords F.dim) a.len := (P).fractional.rho x
  have hy : extension F V a hV (restrict F a y) = toPDCompletion D (r y) :=
    ConcreteCategory.congr_hom h y
  exact (congrArg (fun z : pdCompletion D => z.val n.val) hy).trans
    ((toPDCompletion_val D (r y) n.val).trans (hr n x).symm)

private theorem level_square (hV : HasCoords F V) (n : ℕ+) :
    let t := (a,op (1 : ℕ+),op n)
    let f := extension F V a hV
    ∃ b : ((envelope F.R a.len).object ⧸ order F a n) →+*
        (D ⧸ (pdSystem (D).dividedPowers).level n.val),
      (∀ x, b (Ideal.Quotient.mk _ x) = (f x).val n.val) ∧
      (read F.R V a n).comp (substAndLift F V hV t).hom = b.comp (forward F a n) := by
  intro t f
  let p := (pdProjection D n.val).comp f.toRingHom
  have hk : order F a n ≤ RingHom.ker p :=
    fun x hx => pdProjection_map_eq_zero f n.val x hx
  let b := Ideal.Quotient.lift _ p hk
  have hb (x) : b (Ideal.Quotient.mk _ x) = (f x).val n.val :=
    (Ideal.Quotient.lift_mk _ _ _).trans (pdProjection_apply _ _ _)
  refine ⟨b,hb,levelExt F a n ?_ ?_⟩
  · intro j x
    exact (congrArg (read F.R V a n) (substAndLift_endpoint F V hV t j x)).trans
      ((copy_val F V a hV j x n).symm.trans
      (((congrArg b (forward_endpoint F a n j x)).trans ((hb _).trans
        (congrArg (fun z : pdCompletion D => z.val n.val) (extension_vertex F V a hV j x)))).symm))
  · intro x
    exact (congrArg (read F.R V a n) (substAndLift_poly F V hV t _)).trans
      ((extension_poly F V a hV n x).symm.trans
        ((congrArg b (forward_poly F a n x)).trans (hb _)).symm)

/-- The comparison square for the actual scalar map on representatives. -/
theorem frame_square (hV : HasCoords F V) (x : (DXalg F).obj a) :
    listSpecialEquiv F.R V a (modOne _ ((frameMap F V hV).app a x)) =
      liftPD (extension F V a hV) (frameEquiv F a (modOne _ x)) := by
  apply pdExt
  intro n
  obtain ⟨b,hb,he⟩ := level_square F V a hV n
  obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (forward F a n (F.completedProj a 1 n x))
  exact (read_proj F.R V a n _).trans ((congrArg (read F.R V a n)
    (CategoryTheory.congr_fun (frameMap_poly F V hV a 1 n) x)).trans
      ((RingHom.congr_fun he _).trans ((congrArg b hy.symm).trans ((hb y).trans
        (liftPD_val (extension F V a hV) _ n.val y
          (hy.trans (frameEquiv_proj F a x n).symm)).symm))))

/-- Paper: Complete Theorem I.3.4.2.1, p. 96. Under the two reduction isomorphisms
the actual frame comparison is the continuous extension of the PD map. -/
theorem reduced_frame (hV : HasCoords F V) (x : pdCompletion (envelope F.R a.len).object) :
    ((redFrameIso F).inv ≫ red (frameMap F V hV) 1 ≫ (redListIso F.R V).hom).app a x =
      liftPD (extension F V a hV) x := by
  obtain ⟨z,hz⟩ := modOne_surjective ((DXalg F).obj a) ((redFrameIso F).inv.app a x)
  have hx : frameEquiv F a (modOne _ z) = x :=
    (congrArg (frameEquiv F a) hz).trans
      (CategoryTheory.congr_fun ((redFrameIso F).inv_hom_id_app a) x)
  change listSpecialEquiv F.R V a (reduction.map ((frameMap F V hV).app a)
    ((redFrameIso F).inv.app a x)) = _
  rw [← hz, modOne_map, frame_square, hx]

end Masullo.Complete.Crystals.PDFrame
