module

public import Masullo.PartI.Chapter3.CompletedCrystals.EtaleCrystalDescent_Local
public import Masullo.PartI.Chapter3.CompletedCrystals.EtaleCrystalDescent_Systems
public import Mathlib.RingTheory.RingHom.Etale
import Masullo.PartI.Chapter3.CompletedCrystals.FramedEtaleGluing_Rings_Imports

/-! # Étale change of coordinates in the finite framed nerves

Complete, Theorem I.3.4.2.1, pp. 92–97. All the maps below are over a fixed
framed affine. The first vertex gives pushouts objectwise. It does not give
a natural transformation from the constant diagram of the chart ring.
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals.FramedEtale
open CategoryTheory Limits Opposite Masullo.ADII.Affine Masullo.ADII.Site
open Frame EtaleDescent
open scoped TensorProduct
local notation "Sm" => smoothRings.FullSubcategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => SimplexCategory × J × J

/-- An affine étale chart with the specified map to the framed base. -/
structure Patch (F : Frame) where
  ring : Sm
  base : F.R ⟶ ring
  etale : base.hom.hom.Etale

namespace Patch
variable {F : Frame}

/-- Coordinates on the patch are always pulled back from the same base. -/
@[expose] def frame (A : Patch F) : Frame := inherited F A.base A.etale

/-- The original framed affine as a patch. -/
@[expose] def root (F : Frame) : Patch F :=
  ⟨F.R, 𝟙 F.R, RingHom.Etale.of_bijective Function.bijective_id⟩

variable {A B C : Patch F} (g : A.ring ⟶ B.ring)


private theorem coord (w : A.base ≫ g = B.base) (t : Shape) :
    CommRingCat.ofHom A.frame.coord ≫ g.hom ≫ CommRingCat.ofHom (B.frame.fromChart t) =
      CommRingCat.ofHom (position F.dim t 0) ≫ CommRingCat.ofHom (B.frame.fromPoly t) := by
  refine Eq.trans ?_ (B.frame.diagonalRing_isPushout t).w
  erw [← Category.assoc]
  exact congrArg (· ≫ CommRingCat.ofHom (B.frame.fromChart t))
    (congrArg (fun f : F.R ⟶ B.ring => CommRingCat.ofHom (f.hom.hom.comp F.coord)) w)

/-- The ring map out of the first-position pushout. -/
def stage (w : A.base ≫ g = B.base) (t : Shape) : A.frame.diagonalRing t ⟶ B.frame.diagonalRing t :=
  (A.frame.diagonalRing_isPushout t).desc (g.hom ≫ CommRingCat.ofHom (B.frame.fromChart t))
    (CommRingCat.ofHom (B.frame.fromPoly t)) (coord g w t)

theorem stage_chart (w : A.base ≫ g = B.base) (t : Shape) :
    CommRingCat.ofHom (A.frame.fromChart t) ≫ stage g w t =
      g.hom ≫ CommRingCat.ofHom (B.frame.fromChart t) :=
  (A.frame.diagonalRing_isPushout t).inl_desc _ _ _

theorem stage_poly (w : A.base ≫ g = B.base) (t : Shape) :
    CommRingCat.ofHom (A.frame.fromPoly t) ≫ stage g w t =
      CommRingCat.ofHom (B.frame.fromPoly t) :=
  (A.frame.diagonalRing_isPushout t).inr_desc _ _ _

theorem stage_augmentation (w : A.base ≫ g = B.base) (t : Shape) (x : A.frame.diagonalRing t) :
    B.frame.diagonalAugmentation t (stage g w t x) = g.hom (A.frame.diagonalAugmentation t x) := by
  induction x using A.frame.diagonalRing_induction t with
  | tmul a b =>
    erw [map_mul, map_mul, map_mul, map_mul, A.frame.diagonalAugmentation_chart,
      A.frame.diagonalAugmentation_poly]
    refine congrArg₂ (· * ·) ?_ ?_
    · exact (congrArg (B.frame.diagonalAugmentation t)
        (CategoryTheory.congr_fun (stage_chart g w t) a)).trans
        (B.frame.diagonalAugmentation_chart t _)
    · exact (congrArg (B.frame.diagonalAugmentation t)
        (CategoryTheory.congr_fun (stage_poly g w t) b)).trans
        ((B.frame.diagonalAugmentation_poly t b).trans
          (CategoryTheory.congr_fun (congrArg (fun u => u.hom) w.symm)
            (F.coord (polyAugmentation F.dim t b))))
  | add x y hx hy =>
    erw [map_add, map_add, map_add, map_add, hx, hy]
    rfl

/-- Uniqueness across an elementwise nil kernel for étale algebras. -/
theorem etaleExt {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
    (c : A →+* B) (hc : c.Etale) (f g : B →+* D) (he : f.comp c = g.comp c)
    (hn : ∀ b, IsNilpotent (f b - g b)) : f = g := by
  algebraize [c]
  let _ : Algebra A D := (f.comp c).toAlgebra
  let φ : B →ₐ[A] D := { f with commutes' := fun _ => rfl }
  let ψ : B →ₐ[A] D := { g with commutes' := fun a => (RingHom.congr_fun he a).symm }
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := A) (A := B)
  let I := Ideal.span ((fun b => f b - g b) '' (s : Set B))
  have hi : IsNilpotent I := by
    refine isNilpotent_of_fg (I := nilradical D) (fun _ h => mem_nilradical.mp h)
      (Ideal.span_le.mpr ?_) (Submodule.fg_span (s.finite_toSet.image _))
    rintro _ ⟨b, _, rfl⟩
    exact mem_nilradical.mpr (hn b)
  have eq : φ = ψ := by
    refine Algebra.FormallyUnramified.lift_unique I hi φ ψ
      (AlgHom.ext_of_adjoin_eq_top hs fun b hb => ?_)
    exact Ideal.Quotient.eq.mpr (show f b - g b ∈ I from
      Ideal.subset_span (Set.mem_image_of_mem _ hb))
  exact RingHom.ext fun b => AlgHom.congr_fun eq b

private theorem polyExt {ι D : Type} [CommRing D] {f g : MvPolynomial ι ℤ →+* D}
    (hx : ∀ i, f (MvPolynomial.X i) = g (MvPolynomial.X i)) : f = g :=
  MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun
    (RingHom.ext_int (f.comp MvPolynomial.C) (g.comp MvPolynomial.C)) n) hx

/-- Paper: Complete Theorem I.3.4.2.1, p. 97. At every position the two
lifts have the same polynomial parameters and the same augmentation. -/
theorem stage_endpoint (w : A.base ≫ g = B.base) (t : Shape) (j : Fin (t.1.len + 1))
    (x : A.ring.obj) :
    stage g w t (A.frame.endpointLift t j x) = B.frame.endpointLift t j (g.hom x) := by
  refine RingHom.congr_fun (etaleExt A.frame.coord A.frame.etale
    ((stage g w t).hom.comp (A.frame.endpointLift t j))
    ((B.frame.endpointLift t j).comp g.hom.hom) ?_ ?_) x
  · apply polyExt
    intro i
    have eq : g.hom.hom (A.frame.coord (MvPolynomial.X i)) =
        B.frame.coord (MvPolynomial.X i) :=
      CategoryTheory.congr_fun (congrArg (fun u => u.hom) w) (F.coord (MvPolynomial.X i))
    exact (congrArg (stage g w t) (A.frame.endpointLift_coordinate t j i)).trans
      ((CategoryTheory.congr_fun (stage_poly g w t) _).trans
        ((B.frame.endpointLift_coordinate t j i).symm.trans
          (congrArg (B.frame.endpointLift t j) eq.symm)))
  · intro a
    apply B.frame.diagonalAugmentation_nil t
    change B.frame.diagonalAugmentation t
      (stage g w t (A.frame.endpointLift t j a) - B.frame.endpointLift t j (g.hom a)) = 0
    erw [map_sub, stage_augmentation, endpointLift_augmentation, endpointLift_augmentation, sub_self]

/-- Paper: Complete Theorem I.3.4.2.1, p. 97. Change of chart commutes
with every simplex operator and with both reductions. -/
@[expose] def changeChart (w : A.base ≫ g = B.base) :
    A.frame.diagonalDiagram ⟶ B.frame.diagonalDiagram where
  app := stage g w
  naturality {t u} θ := by
    apply (A.frame.diagonalRing_isPushout t).hom_ext
    · refine ConcreteCategory.hom_ext _ _ fun a => ?_
      change stage g w u (A.frame.simplexMap θ (A.frame.fromChart t a)) =
        B.frame.simplexMap θ (stage g w t (A.frame.fromChart t a))
      erw [← endpointLift_zero, simplexMap_endpoint, stage_endpoint, stage_endpoint,
        simplexMap_endpoint]
    · refine ConcreteCategory.hom_ext _ _ fun b => ?_
      have hp (v : Shape) (z : polyQuotient F.dim v) :
          stage g w v (A.frame.fromPoly v z) = B.frame.fromPoly v z :=
        CategoryTheory.congr_fun (stage_poly g w v) z
      change stage g w u (A.frame.simplexMap θ (A.frame.fromPoly t b)) =
        B.frame.simplexMap θ (stage g w t (A.frame.fromPoly t b))
      erw [simplexMap_poly, hp, hp, simplexMap_poly]
      rfl

theorem stage_pushout (w : A.base ≫ g = B.base) (t : Shape) :
    IsPushout g.hom (CommRingCat.ofHom (A.frame.fromChart t))
      (CommRingCat.ofHom (B.frame.fromChart t)) (stage g w t) := by
  refine IsPushout.of_left ?_ (stage_chart g w t).symm (A.frame.diagonalRing_isPushout t)
  have he : CommRingCat.ofHom A.frame.coord ≫ g.hom = CommRingCat.ofHom B.frame.coord :=
    congrArg (fun u : F.R ⟶ B.ring => CommRingCat.ofHom (u.hom.hom.comp F.coord)) w
  erw [stage_poly, he]
  exact B.frame.diagonalRing_isPushout t

theorem stage_ff (w : A.base ≫ g = B.base) (hg : g.hom.hom.FaithfullyFlat) (t : Shape) :
    (stage g w t).hom.FaithfullyFlat :=
  (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
    RingHom.FaithfullyFlat.isStableUnderBaseChange).of_isPushout (stage_pushout g w t).flip hg

theorem stage_etale (w : A.base ≫ g = B.base) (hg : g.hom.hom.Etale) (t : Shape) :
    (stage g w t).hom.Etale :=
  (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
    RingHom.Etale.isStableUnderBaseChange).of_isPushout (stage_pushout g w t).flip hg

/-- Tensor model for the pushout of a span of ring maps. -/
def tensorIso {R S T U : CommRingCat.{0}} {p : R ⟶ S} {q : R ⟶ T}
    {i : S ⟶ U} {j : T ⟶ U} (h : IsPushout p q i j) :
    letI := p.hom.toAlgebra
    letI := q.hom.toAlgebra
    U ≅ CommRingCat.of (S ⊗[R] T) := by
  letI := p.hom.toAlgebra
  letI := q.hom.toAlgebra
  exact h.isoIsPushout _ _ (CommRingCat.isPushout_tensorProduct R S T)

theorem tensorIso_left {R S T U : CommRingCat.{0}} {p : R ⟶ S} {q : R ⟶ T}
    {i : S ⟶ U} {j : T ⟶ U} (h : IsPushout p q i j) (x : S) :
    letI := p.hom.toAlgebra
    letI := q.hom.toAlgebra
    (tensorIso h).hom (i x) = x ⊗ₜ[R] (1 : T) := by
  let := p.hom.toAlgebra
  let := q.hom.toAlgebra
  exact CategoryTheory.congr_fun
    (h.inl_isoIsPushout_hom _ _ (CommRingCat.isPushout_tensorProduct R S T)) x

theorem tensorIso_right {R S T U : CommRingCat.{0}} {p : R ⟶ S} {q : R ⟶ T}
    {i : S ⟶ U} {j : T ⟶ U} (h : IsPushout p q i j) (y : T) :
    letI := p.hom.toAlgebra
    letI := q.hom.toAlgebra
    (tensorIso h).hom (j y) = (1 : S) ⊗ₜ[R] y := by
  let := p.hom.toAlgebra
  let := q.hom.toAlgebra
  exact CategoryTheory.congr_fun
    (h.inr_isoIsPushout_hom _ _ (CommRingCat.isPushout_tensorProduct R S T)) y

/-- Paper: Complete Theorem I.3.4.2.1, p. 97. Tensor reassociation through
vertex zero. The two inclusions are computed by the preceding formulas. -/
@[expose] def reassociate (w : A.base ≫ g = B.base) (t : Shape) :
    letI := g.hom.hom.toAlgebra
    letI : Algebra A.ring.obj (A.frame.diagonalRing t) := (A.frame.fromChart t).toAlgebra
    B.frame.diagonalRing t ≅ CommRingCat.of (B.ring.obj ⊗[A.ring.obj] A.frame.diagonalRing t) :=
  tensorIso (stage_pushout g w t)

theorem stage_comp (w : A.base ≫ g = B.base) (k : B.ring ⟶ C.ring)
    (v : B.base ≫ k = C.base) (l : A.ring ⟶ C.ring) (u : A.base ≫ l = C.base)
    (e : g ≫ k = l) (t : Shape) : stage g w t ≫ stage k v t = stage l u t := by
  apply (A.frame.diagonalRing_isPushout t).hom_ext
  · erw [← Category.assoc, stage_chart, Category.assoc, stage_chart, stage_chart,
      ← Category.assoc]
    exact congrArg (· ≫ CommRingCat.ofHom (C.frame.fromChart t))
      (congrArg (fun x => x.hom) e)
  · erw [← Category.assoc, stage_poly, stage_poly, stage_poly]

theorem stage_id (A : Patch F) (t : Shape) :
    stage (𝟙 A.ring) (Category.comp_id A.base) t = 𝟙 _ := by
  apply (A.frame.diagonalRing_isPushout t).hom_ext
  · exact (stage_chart _ _ _).trans ((Category.id_comp _).trans (Category.comp_id _).symm)
  · exact (stage_poly _ _ _).trans (Category.comp_id _).symm

/-- Restriction from the base to a patch. -/
@[expose] def restrict (B : Patch F) : F.diagonalDiagram ⟶ B.frame.diagonalDiagram :=
  changeChart (A := root F) (B := B) B.base (Category.id_comp _)

theorem restrict_comp (w : A.base ≫ g = B.base) (t : Shape) :
    A.restrict.app t ≫ stage g w t = B.restrict.app t :=
  stage_comp (A := root F) A.base (Category.id_comp _) g w B.base (Category.id_comp _) w t

theorem restrict_ff (B : Patch F) (h : B.base.hom.hom.FaithfullyFlat) (t : Shape) :
    (B.restrict.app t).hom.FaithfullyFlat :=
  stage_ff (A := root F) (B := B) B.base (Category.id_comp _) h t

/-- Base change preserves the actual affine overlap, with its two projections.
Apply again with a double overlap as the first input for triples. -/
theorem overlap {X Y Z : Patch F} (i : X.ring ⟶ Z.ring) (j : Y.ring ⟶ Z.ring)
    (hi : X.base ≫ i = Z.base) (hj : Y.base ≫ j = Z.base)
    (h : IsPushout X.base.hom Y.base.hom i.hom j.hom) (t : Shape) :
    IsPushout (X.restrict.app t) (Y.restrict.app t) (stage i hi t) (stage j hj t) := by
  have a := stage_pushout (A := root F) (B := X) X.base (Category.id_comp _) t
  have b := stage_pushout (A := root F) (B := Y) Y.base (Category.id_comp _) t
  have c := h.paste_vert (stage_pushout j hj t)
  refine IsPushout.of_top ?_ ((restrict_comp i hi t).trans (restrict_comp j hj t).symm) a
  have d : Y.base.hom ≫ CommRingCat.ofHom (Y.frame.fromChart t) =
      CommRingCat.ofHom (F.fromChart t) ≫ Y.restrict.app t := b.w
  have e := stage_chart i hi t
  erw [← d, e]
  exact c


section

/-- The tensor factors are taken over the first-position chart map. -/
@[expose] def tensorStage (t : Shape) : CommRingCat.{0} :=
  letI := g.hom.hom.toAlgebra
  letI : Algebra A.ring.obj (A.frame.diagonalRing t) := (A.frame.fromChart t).toAlgebra
  CommRingCat.of (B.ring.obj ⊗[A.ring.obj] A.frame.diagonalRing t)

section
variable (M : Shape ⥤ CommRingCat.{0}) (T : Shape → CommRingCat.{0})
  (e : ∀ s, M.obj s ≅ T s)

@[expose] def conjugate : Shape ⥤ CommRingCat.{0} where
  obj := T
  map {t u} f := (e t).inv ≫ M.map f ≫ (e u).hom
  map_id t := by
    rw [M.map_id, Category.id_comp, Iso.inv_hom_id]
  map_comp f k := by
    simp only [M.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

private def conjugation : M ≅ conjugate M T e :=
  NatIso.ofComponents e (fun {t u} f => by
    change _ = (e t).hom ≫ (e t).inv ≫ M.map f ≫ (e u).hom
    rw [Iso.hom_inv_id_assoc]
    rfl)

private theorem conjugate_unique {t u} (f : t ⟶ u) (p : T t ⟶ T u)
    (h : (e t).hom ≫ p ≫ (e u).inv = M.map f) :
    p = (conjugate M T e).map f := by
  change p = (e t).inv ≫ M.map f ≫ (e u).hom
  rw [← h, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Iso.inv_hom_id_assoc]

end

/-- The simplex maps on the tensor description transport vertex zero too. -/
@[expose] def tensorDiagram (w : A.base ≫ g = B.base) : Shape ⥤ CommRingCat.{0} :=
  conjugate B.frame.diagonalDiagram (tensorStage g) (reassociate g w)

/-- Paper: Complete Theorem I.3.4.2.1, p. 97. Tensor reassociation
as an isomorphism of diagrams in the simplex and both precisions. -/
def tensorEquiv (w : A.base ≫ g = B.base) :
    B.frame.diagonalDiagram ≅ tensorDiagram g w :=
  conjugation B.frame.diagonalDiagram (tensorStage g) (reassociate g w)

theorem tensorEquiv_app (w : A.base ≫ g = B.base) (t : Shape) :
    (tensorEquiv g w).hom.app t = (reassociate g w t).hom := by rfl

theorem tensorMap_right (w : A.base ≫ g = B.base) {t u : Shape} (f : t ⟶ u)
    (x : A.frame.diagonalRing t) :
    letI := g.hom.hom.toAlgebra
    letI : Algebra A.ring.obj (A.frame.diagonalRing t) := (A.frame.fromChart t).toAlgebra
    letI : Algebra A.ring.obj (A.frame.diagonalRing u) := (A.frame.fromChart u).toAlgebra
    (tensorDiagram g w).map f ((1 : B.ring.obj) ⊗ₜ[A.ring.obj] x) =
      (1 : B.ring.obj) ⊗ₜ[A.ring.obj] A.frame.simplexMap f x := by
  let e := changeChart g w ≫ (tensorEquiv g w).hom
  exact (congrArg ((tensorDiagram g w).map f)
    (tensorIso_right (stage_pushout g w t) x).symm).trans
      ((CategoryTheory.congr_fun (e.naturality f).symm x).trans
        (tensorIso_right (stage_pushout g w u) _))

theorem tensorMap_left (w : A.base ≫ g = B.base) {t u : Shape} (f : t ⟶ u)
    (b : B.ring.obj) :
    letI := g.hom.hom.toAlgebra
    letI : Algebra A.ring.obj (A.frame.diagonalRing t) := (A.frame.fromChart t).toAlgebra
    (tensorDiagram g w).map f (b ⊗ₜ[A.ring.obj] (1 : A.frame.diagonalRing t)) =
      (reassociate g w u).hom (B.frame.endpointLift u (f.1.toOrderHom 0) b) := by
  refine (congrArg ((tensorDiagram g w).map f)
    (tensorIso_left (stage_pushout g w t) b).symm).trans ?_
  refine (CategoryTheory.congr_fun ((tensorEquiv g w).hom.naturality f).symm
    (B.frame.fromChart t b)).trans ?_
  apply congrArg (reassociate g w u).hom
  exact (congrArg (B.frame.simplexMap f) (RingHom.congr_fun (B.frame.endpointLift_zero t) b).symm).trans
    (B.frame.simplexMap_endpoint f 0 b)

/-- The tensor transition is forced by its polynomial part and augmentation
when conjugated back to the receiving framed ring. -/
theorem tensorMap_unique (w : A.base ≫ g = B.base) {t u : Shape} (f : t ⟶ u)
    (p : tensorStage g t ⟶ tensorStage g u)
    (d : B.frame.diagonalRing t →+* B.frame.diagonalRing u)
    (hd : (reassociate g w t).hom ≫ p ≫ (reassociate g w u).inv = CommRingCat.ofHom d)
    (hp : ∀ b, d (B.frame.fromPoly t b) = B.frame.fromPoly u (polyQuotientMap F.dim f b))
    (ha : ∀ z, B.frame.diagonalAugmentation u (d z) = B.frame.diagonalAugmentation t z) :
    p = (tensorDiagram g w).map f := by
  have e := (B.frame.existsUnique_simplexMap_augmentation f).unique ⟨hp,ha⟩
    ⟨B.frame.simplexMap_poly f,B.frame.simplexMap_augmentation f⟩
  have h : (reassociate g w t).hom ≫ p ≫ (reassociate g w u).inv =
      B.frame.diagonalDiagram.map f := hd.trans (congrArg CommRingCat.ofHom e)
  exact conjugate_unique B.frame.diagonalDiagram (tensorStage g) (reassociate g w) f p h

end

end Patch
end Masullo.Complete.Crystals.FramedEtale
