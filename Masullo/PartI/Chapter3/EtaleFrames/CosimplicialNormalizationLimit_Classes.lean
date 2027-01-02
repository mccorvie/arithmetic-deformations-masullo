module

public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Strings
public import TauCeti.AlgebraicTopology.DGNerve.HomotopyCategory

/-!
# Classes of chain maps in the homotopy category of the nerve

Paper: Complete I.1.6.4.3, p. 46.
A chain map between K-injective complexes has a class in the homotopy category of the differential
graded nerve. The class is determined by the restriction along any quasi-isomorphism.
-/

public section
noncomputable section

open CategoryTheory TauCeti TauCeti.DGNerve Opposite Simplicial SSet
open CochainComplex CochainComplex.HomComplex

namespace Masullo.Complete.EInfinity.Holim

variable {R : Type} [CommRing R]

/-- A K-injective complex as an object of the homotopy category. -/
abbrev point (X : KInj R) : (dgNerve R (KInj R)).HomotopyCategory :=
  HomotopyCategory.mk ((dgNerveEquiv R (KInj R)).symm X)

/-- The class of a chain map between K-injective complexes. -/
@[expose] def classOf (X Y : KInj R) (f : X.obj ⟶ Y.obj) : point X ⟶ point Y :=
  HomotopyCategory.homMk (dgNerve.edgeMk R (KInj R) ⟨_, ofHom_mem X Y f⟩)

section Cast

variable {E : Type*} [Category* E]

private theorem cast_cancel {a a' b b' : E} (ha : a' = a) (hb : b' = b) (f : a ⟶ b') :
    eqToHom ha.symm ≫ (eqToHom ha ≫ f ≫ eqToHom hb) ≫ eqToHom hb.symm = f := by
  subst ha hb
  simp

private theorem comp_cast {a a' b b' c c' : E} (ha : a' = a) (hb : b = b') (hc : c = c')
    (f : a ⟶ b) (g : b ⟶ c) : eqToHom ha ≫ (f ≫ g) ≫ eqToHom hc =
      (eqToHom ha ≫ f ≫ eqToHom hb) ≫ (eqToHom hb.symm ≫ g ≫ eqToHom hc) := by
  subst ha hb hc
  simp

private theorem isIso_cast {a a' b b' : E} (ha : a' = a) (hb : b = b') (f : a ⟶ b)
    (hf : IsIso f) : IsIso (eqToHom ha ≫ f ≫ eqToHom hb) := by
  subst ha hb
  simpa using hf

end Cast

private theorem classOf_eq (X Y : KInj R) (f : X.obj ⟶ Y.obj) : classOf X Y f =
    eqToHom (dgNerve.toHomotopyCategory_obj R (KInj R) (DGHomotopyCategory.of R X)).symm ≫
      (dgNerve.toHomotopyCategory R (KInj R)).map
        (DGHomotopyCategory.homOf R _ (ofHom_mem X Y f)) ≫
      eqToHom (dgNerve.toHomotopyCategory_obj R (KInj R) (DGHomotopyCategory.of R Y)) := by
  exact (cast_cancel _ _ _).symm.trans (congrArg (fun φ ↦ _ ≫ φ ≫ _)
    (dgNerve.toHomotopyCategory_map_homOf R (KInj R) _ (ofHom_mem X Y f)).symm)

theorem classOf_comp (X Y Z : KInj R) (f : X.obj ⟶ Y.obj) (g : Y.obj ⟶ Z.obj) :
    classOf X Z (f ≫ g) = classOf X Y f ≫ classOf Y Z g := by
  simp only [classOf_eq]
  refine Eq.trans ?_ (comp_cast _ (dgNerve.toHomotopyCategory_obj R (KInj R) _) _ _ _)
  exact congrArg (fun φ ↦ _ ≫ φ ≫ _) ((congrArg _ (homOf_ofHom_comp X Y Z f g)).trans
    (CategoryTheory.Functor.map_comp _ _ _))

theorem isIso_classOf (X Y : KInj R) (f : X.obj ⟶ Y.obj) (hf : QuasiIso f) :
    IsIso (classOf X Y f) := by
  have := isIso_homOf X Y f hf
  rw [classOf_eq]
  exact isIso_cast _ _ _ inferInstance

/-- The class of a map to a K-injective complex is determined by its restriction along a
quasi-isomorphism. -/
theorem classOf_eq_of_comp_eq (X Y : KInj R) {K : CochainComplex (ModuleCat.{0} R) ℤ}
    (i : K ⟶ X.obj) (hi : QuasiIso i) {f g : X.obj ⟶ Y.obj} (h : i ≫ f = i ≫ g) :
    classOf X Y f = classOf X Y g := by
  let := HasDerivedCategory.standard (ModuleCat.{0} R)
  have := Y.property
  let Q := HomotopyCategory.quotient (ModuleCat.{0} R) (ComplexShape.up ℤ)
  have h₁ : IsIso (DerivedCategory.Qh.map (Q.map i)) :=
    (DerivedCategory.isIso_Qh_map_iff _).2 ((HomotopyCategory.quotient_map_mem_quasiIso_iff i).2
      ((HomologicalComplex.mem_quasiIso_iff i).2 hi))
  have e : Q.map f = Q.map g :=
    (CochainComplex.IsKInjective.Qh_map_bijective _ Y.obj).injective (by
      rw [← cancel_epi (DerivedCategory.Qh.map (Q.map i)), ← CategoryTheory.Functor.map_comp,
        ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
        ← CategoryTheory.Functor.map_comp, h])
  simp only [classOf_eq]
  rw [homOf_ofHom_eq X Y (HomotopyCategory.homotopyOfEq _ _ e)]

/-- Replacing the unit of the replacement agrees with the unit at the replacement. -/
theorem classOf_unit (K : CochainComplex (ModuleCat.{0} R) ℤ) :
    classOf (replacement K) (replacement (replacement K).obj)
        ((ιInjectiveReplacement (ModuleCat.{0} R)).app (replacement K).obj) =
      classOf (replacement K) (replacement (replacement K).obj)
        ((injectiveReplacement (ModuleCat.{0} R)).map
          ((ιInjectiveReplacement (ModuleCat.{0} R)).app K)) :=
  classOf_eq_of_comp_eq _ _ ((ιInjectiveReplacement (ModuleCat.{0} R)).app K)
    (inferInstanceAs (QuasiIso ((ιInjectiveReplacement (ModuleCat.{0} R)).app K)))
    ((ιInjectiveReplacement (ModuleCat.{0} R)).naturality
      ((ιInjectiveReplacement (ModuleCat.{0} R)).app K))

/-- **Maps out of a K-injective model.** Let `ν : K ⟶ T` be a quasi-isomorphism to a K-injective
complex. The class of `T` is that of the replacement of `K`, and a map `T ⟶ (replacement L)`
which restricts to `f : K ⟶ L` has the class of the replacement of `f`. -/
theorem exists_classOf_eq (T : KInj R) {K : CochainComplex (ModuleCat.{0} R) ℤ} (ν : K ⟶ T.obj)
    (hν : QuasiIso ν) : ∃ ψ : point T ⟶ point (replacement K), IsIso ψ ∧
      ∀ (L : CochainComplex (ModuleCat.{0} R) ℤ) (f : K ⟶ L) (g : T.obj ⟶ (replacement L).obj),
        ν ≫ g = f ≫ (ιInjectiveReplacement (ModuleCat.{0} R)).app L →
          classOf T (replacement L) g = ψ ≫ classOf (replacement K) (replacement L)
            ((injectiveReplacement (ModuleCat.{0} R)).map f) := by
  let ι := ιInjectiveReplacement (ModuleCat.{0} R)
  let P := injectiveReplacement (ModuleCat.{0} R)
  have hP : QuasiIso (P.map ν) := (quasiIso_injectiveReplacement_map_iff ν).2 hν
  have h₁ := isIso_classOf (replacement K) (replacement T.obj) (P.map ν) hP
  have h₂ := isIso_classOf T (replacement T.obj) (ι.app T.obj)
    (inferInstanceAs (QuasiIso (ι.app T.obj)))
  refine ⟨classOf T (replacement T.obj) (ι.app T.obj) ≫
    inv (classOf (replacement K) (replacement T.obj) (P.map ν)), inferInstance, fun L f g hg ↦ ?_⟩
  have h₃ := isIso_classOf (replacement L) (replacement (replacement L).obj) (P.map (ι.app L))
    ((quasiIso_injectiveReplacement_map_iff _).2 (inferInstanceAs (QuasiIso (ι.app L))))
  have e₁ : classOf T (replacement L) g ≫ classOf (replacement L)
      (replacement (replacement L).obj) (P.map (ι.app L)) =
        classOf T (replacement T.obj) (ι.app T.obj) ≫
          classOf (replacement T.obj) (replacement (replacement L).obj) (P.map g) := by
    rw [← classOf_unit L, ← classOf_comp, ← classOf_comp]
    exact congrArg (classOf T (replacement (replacement L).obj)) (ι.naturality g)
  have e₂ : classOf (replacement K) (replacement L) (P.map f) ≫ classOf (replacement L)
      (replacement (replacement L).obj) (P.map (ι.app L)) =
        classOf (replacement K) (replacement T.obj) (P.map ν) ≫
          classOf (replacement T.obj) (replacement (replacement L).obj) (P.map g) := by
    rw [← classOf_comp, ← classOf_comp]
    exact congrArg (classOf (replacement K) (replacement (replacement L).obj))
      ((P.map_comp _ _).symm.trans ((congrArg P.map hg.symm).trans (P.map_comp _ _)))
  rw [← cancel_mono (classOf (replacement L) (replacement (replacement L).obj) (P.map (ι.app L))),
    e₁, Category.assoc, Category.assoc]
  refine congrArg _ ?_
  rw [IsIso.eq_inv_comp]
  exact e₂.symm

/-- The edges of the replacement functor are the classes of the replaced maps. -/
theorem replaced_edge {K L : CochainComplex (ModuleCat.{0} R) ℤ} (f : K ⟶ L) :
    (replaced R).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      (dgNerve.edgeMk R (KInj R) ⟨_, ofHom_mem (replacement K) (replacement L)
        ((injectiveReplacement (ModuleCat.{0} R)).map f)⟩).edge := by
  refine Eq.trans ?_ (dgNerve.edgeMk_edge R (KInj R) _).symm
  refine (Simplex.eq_edge _).trans (congrArg Simplex.edge (Subtype.ext ?_))
  exact (Simplex.ofComposableArrows_coh_empty _ _).trans (dgClosedHom_replacementFunctor_map f)

end Masullo.Complete.EInfinity.Holim
