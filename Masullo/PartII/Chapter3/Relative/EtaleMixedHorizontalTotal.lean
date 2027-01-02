module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedHorizontalTotal_Projection
public import Masullo.PartII.Chapter3.Relative.EtaleMixedVerticalForms
public import Masullo.PartII.Chapter3.Relative.EtaleMixedHorizontalForms

/-! # Horizontal comparison for the mixed crystalline complex

For Complete II.3.5.2.2, pp. 188–189, apply the projection of GB §6.2
to the affine Čech–Alexander model. The form degree is the outer index.
At positive form degree the substitution formula identifies the horizontal
complex with the acyclic one of GB Corollary 5.2.2.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.HorizontalTotal

open CategoryTheory CategoryTheory.Limits AffineCris HomologicalComplex₂
open scoped Simplicial
universe u
local notation "Idx" => SimplexCategory × ℕᵒᵖ
local notation "upN" => ComplexShape.up ℕ
attribute [local instance] ModuleCat.hasLimitsOfShape AffineCris.cochainSigns

variable {A : DividedPowerRing.{u}} {S : CrisBase A} [Algebra.FiniteType A S.R]
  (N : Idx ⥤ Cris S)

/-- Paper: GB (3.1.1), p. 10. Form the complex of diagrams before taking
precision limits, using the actual differential on each thickening. -/
@[expose] def K : CochainComplex (Idx ⥤ ModuleCat.{u} A) ℕ where
  X k := N ⋙ VerticalForms.D S ⋙ HomologicalComplex.eval (ModuleCat.{u} A) upN k
  d i j := Functor.whiskerLeft (N ⋙ VerticalForms.D S)
    (HomologicalComplex.dNatTrans (ModuleCat.{u} A) upN i j)
  shape i j h := by
    apply NatTrans.ext
    funext x
    exact ((VerticalForms.D S).obj (N.obj x)).shape i j h
  d_comp_d' i j k _ _ := by
    apply NatTrans.ext
    funext x
    exact ((VerticalForms.D S).obj (N.obj x)).d_comp_d i j k

/-- Apply the Čech–Alexander construction separately in each form degree. -/
@[expose] def bicomplex : HomologicalComplex₂ (ModuleCat.{u} A) upN upN :=
  ((cechAlexander (ModuleCat.{u} A)).mapHomologicalComplex upN).obj (K N)

/-- Degree zero at every finite level is the underlying ring. -/
@[expose] def zeroIso : (K N).X 0 ≅ N ⋙ VerticalForms.rings S :=
  Functor.isoWhiskerLeft N (VerticalForms.degreeZero S)

/-- The finite-level identification is exactly evaluation of forms. -/
theorem zeroIso_apply (i : Idx) :
    (zeroIso N).hom.app i = ((VerticalForms.evaluation S).app (N.obj i)).f 0 :=
  (VerticalForms.evaluation_f_zero (N.obj i)).symm

/-- Paper: GB Proposition 5.2.1, p. 28. The degree-zero column is the
Čech–Alexander complex of the ring diagram, with its alternating differential. -/
@[expose] def zeroComplexIso :
    (bicomplex N).X 0 ≅ (cechAlexander (ModuleCat.{u} A)).obj (N ⋙ VerticalForms.rings S) :=
  (cechAlexander (ModuleCat.{u} A)).mapIso (zeroIso N)

/-- Paper: GB (6.2.3), p. 33. The affine projection from the total
complex to the Čech–Alexander complex of the structure crystal. -/
@[expose] def projection :
    (totalAlexander (ModuleCat.{u} A)).obj (K N) ⟶
      (cechAlexander (ModuleCat.{u} A)).obj (N ⋙ VerticalForms.rings S) :=
  edge (bicomplex N) (zeroComplexIso N).hom

/-- The projection in form degree zero is induced by evaluation at every precision. -/
theorem projection_zero (q : ℕ) :
    (bicomplex N).ιTotal upN 0 q q (Nat.zero_add q) ≫ (projection N).f q =
      (zeroComplexIso N).hom.f q :=
  edge_zero (zeroComplexIso N).hom q

/-- At each precision the retained summand evaluates by the original
chain map of vertical forms on the corresponding thickening. -/
theorem projection_zero_π (q : ℕ) (m : ℕᵒᵖ) :
    (bicomplex N).ιTotal upN 0 q q (Nat.zero_add q) ≫ (projection N).f q ≫
        limit.π ((Functor.curry.obj (N ⋙ VerticalForms.rings S)).obj ⦋q⦌) m =
      limit.π ((Functor.curry.obj ((K N).X 0)).obj ⦋q⦌) m ≫
        ((VerticalForms.evaluation S).app (N.obj (⦋q⦌, m))).f 0 := by
  erw [← Category.assoc, projection_zero]
  exact (limit.map_π ((Functor.curry.map (zeroIso N).hom).app ⦋q⦌) m).trans
    (congrArg (_ ≫ ·) (zeroIso_apply N (⦋q⦌, m)))

/-- All positive form degrees have zero image. -/
theorem projection_succ (k q n : ℕ) (h : k + 1 + q = n) :
    (bicomplex N).ιTotal upN (k+1) q n h ≫ (projection N).f n = 0 :=
  edge_succ (zeroComplexIso N).hom k q n h

/-- A compatible square in degree zero induces a square on total complexes. -/
theorem projection_natural {T : CrisBase A} [Algebra.FiniteType A T.R]
    (M : Idx ⥤ Cris T) (f : bicomplex N ⟶ bicomplex M)
    (g : (cechAlexander (ModuleCat.{u} A)).obj (N ⋙ VerticalForms.rings S) ⟶
      (cechAlexander (ModuleCat.{u} A)).obj (M ⋙ VerticalForms.rings T))
    (h : f.f 0 ≫ (zeroComplexIso M).hom = (zeroComplexIso N).hom ≫ g) :
    total.map f upN ≫ projection M = projection N ≫ g :=
  edge_natural (zeroComplexIso N).hom (zeroComplexIso M).hom f g h

section Maps

variable {N} {M : Idx ⥤ Cris S} (f : N ⟶ M)

/-- A change of thickening diagrams acts by the de Rham maps in every degree. -/
@[expose] def mapK : K N ⟶ K M where
  f k := Functor.whiskerRight f (VerticalForms.D S ⋙ HomologicalComplex.eval _ _ k)
  comm' i j _ := by
    apply NatTrans.ext
    funext x
    exact ((VerticalForms.D S).map (f.app x)).comm i j

/-- For changes of diagrams the compatibility with evaluation is automatic. -/
theorem projection_map :
    (totalAlexander _).map (mapK f) ≫ projection M =
      projection N ≫ (cechAlexander _).map (Functor.whiskerRight f (VerticalForms.rings S)) := by
  apply projection_natural N M (((cechAlexander _).mapHomologicalComplex upN).map (mapK f))
  have h : (mapK f).f 0 ≫ (zeroIso M).hom =
      (zeroIso N).hom ≫ Functor.whiskerRight f (VerticalForms.rings S) := by
    apply NatTrans.ext
    funext x
    exact (VerticalForms.degreeZero S).hom.naturality (f.app x)
  let C := cechAlexander (ModuleCat.{u} A)
  exact (C.map_comp _ _).symm.trans ((congrArg C.map h).trans (C.map_comp _ _))

end Maps

section

private theorem wordModel (X : Cris S) (k : ℕ) :
    ∃ e : (HorizontalForms.formsFunctor S k).obj X ≃ₗ[A] ((VerticalForms.D S).obj X).X k,
      ∀ r b, e (HorizontalForms.word X k r b) = VerticalForms.word X r b := by
  obtain ⟨e, he⟩ := HorizontalForms.wedgeEquiv X k X.d X.d_universal
  let t : Crystalline.dividedPowerDifferentialForms (A := A) X.B.dividedPowers k ≃ₗ[A]
      RestrictScalars A X.B (⋀[X.B]^k X.Omega) :=
    { toAddEquiv := e.toAddEquiv
      map_smul' := fun a x ↦ by
        change e (a • x) = (algebraMap A X.B a) • e x
        rw [← IsScalarTower.algebraMap_smul X.B a x, map_smul] }
  refine ⟨t.trans (VerticalForms.exterior X k).symm, fun r b ↦ ?_⟩
  apply (VerticalForms.exterior X k).symm_apply_eq.mpr
  rw [VerticalForms.exterior_word]
  change e (HorizontalForms.word X k r b) = _
  rw [HorizontalForms.word, map_smul, he]

private theorem wordMap {X Y : Cris S} (f : X ⟶ Y) (k : ℕ) (r : X.B) (b : Fin k → X.B) :
    ((VerticalForms.D S).map f).f k (VerticalForms.word X r b) =
      VerticalForms.word Y (f.hom r) (f.hom ∘ b) := by
  apply (VerticalForms.exterior Y k).injective
  rw [VerticalForms.exterior_map_word, VerticalForms.exterior_word]
  rfl

end

variable {P : Type u} [CommRing P] [Algebra A P] [Algebra.Smooth A P] (π : P →ₐ[A] S.R)

/-- Paper: GB Corollary 5.2.2, p. 30. The Čech complex of actual tensor
forms is acyclic in every positive form degree. -/
theorem positive_acyclic (hπ : Function.Surjective π) (k : ℕ) (hk : 0 < k) :
    ((bicomplex (HorizontalForms.levels π hπ)).X k).Acyclic :=
  HorizontalForms.acyclic_of_words π hπ k hk ((K (HorizontalForms.levels π hπ)).X k)
    (fun i ↦ VerticalForms.word ((HorizontalForms.levels π hπ).obj i))
    (fun _ ↦ wordModel _ k) (fun f ↦ wordMap ((HorizontalForms.levels π hπ).map f) k)

/-- Paper: Complete II.3.5.2.2, p. 189, via GB Corollary 5.2.2 and (6.2.3).
The underlying-ring projection is a quasi-isomorphism for a smooth presentation. -/
theorem projection_quasiIso (hπ : Function.Surjective π) :
    QuasiIso (projection (HorizontalForms.levels π hπ)) :=
  edge_quasiIso (zeroComplexIso (HorizontalForms.levels π hπ)).hom
    (fun k ↦ positive_acyclic π hπ (k+1) (Nat.succ_pos k))

end Masullo.PartII.Chapter3.EtaleMixed.HorizontalTotal
