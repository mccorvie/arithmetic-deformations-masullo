module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison_SmallComplex
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Algebra.Algebra.Shrink
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex

/-!
# Small models of cosimplicial commutative algebras

Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The cochains on all prism tests form a
cosimplicial commutative algebra one universe above the scheme. We choose cosimplicial
*subalgebras* in the universe of the scheme with the same totalization. The product is that of the
given cochains. Any small family of such models maps to a common one.
-/

public section
noncomputable section

namespace Masullo.ADIV.SmallModel

open CategoryTheory AlgebraicTopology
open scoped Simplicial

universe u v

variable {R : Type u} [CommRing R]

/-- The alternating coface complex of a cosimplicial algebra, before extension to all integers. -/
@[expose] def cochains (R : Type u) [CommRing R] :
    CosimplicialObject (CommAlgCat.{v} R) ⥤ CochainComplex (ModuleCat.{v} R) ℕ :=
  (Functor.whiskeringRight _ _ _).obj (forget₂ (CommAlgCat.{v} R) (AlgCat.{v} R) ⋙
    forget₂ _ (ModuleCat.{v} R)) ⋙ alternatingCofaceMapComplex _

/-- The universe lift of ordinary commutative algebras. -/
@[expose] def upAlg (R : Type u) [CommRing R] : CommAlgCat.{u} R ⥤ CommAlgCat.{u+1} R :=
  CommAlgCat.uliftFunctor.{u+1} R

section Closure

variable (C : CosimplicialObject (CommAlgCat.{u+1} R)) {G : SimplexCategory → Type u}
  (g : ∀ a, G a → C.obj a)

/-- Algebraic expressions in given cochains, the simplex operators, and a symbol for a primitive. -/
inductive AlgTerm (R : Type u) (G : SimplexCategory → Type u) : SimplexCategory → Type u
  | gen (a : SimplexCategory) (x : G a) : AlgTerm R G a
  | scalar (a : SimplexCategory) (r : R) : AlgTerm R G a
  | add {a : SimplexCategory} (s t : AlgTerm R G a) : AlgTerm R G a
  | mul {a : SimplexCategory} (s t : AlgTerm R G a) : AlgTerm R G a
  | map {a b : SimplexCategory} (φ : a ⟶ b) (t : AlgTerm R G a) : AlgTerm R G b
  | prim (i j : ℕ) (t : AlgTerm R G ⦋j⦌) : AlgTerm R G ⦋i⦌

open Classical in
/-- The value of an expression. A primitive is chosen where one exists. -/
@[expose] def AlgTerm.eval : {a : SimplexCategory} → AlgTerm R G a → C.obj a
  | _, .gen a x => g a x
  | a, .scalar _ r => algebraMap R (C.obj a) r
  | _, .add s t => s.eval + t.eval
  | _, .mul s t => s.eval * t.eval
  | _, .map φ t => (C.map φ).hom t.eval
  | _, .prim i j t => if h : ∃ y : C.obj ⦋i⦌, (((cochains R).obj C).d i j).hom y = t.eval
      then h.choose else (0 : C.obj ⦋i⦌)

/-- The subalgebra of values in one degree. -/
@[expose] def algClosure (a : SimplexCategory) : Subalgebra R (C.obj a) where
  carrier := Set.range (AlgTerm.eval C g (a := a))
  add_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨.add s t, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨.mul s t, rfl⟩
  algebraMap_mem' r := ⟨.scalar a r, rfl⟩

theorem algGen_mem (a : SimplexCategory) (x : G a) : g a x ∈ algClosure C g a := ⟨.gen a x, rfl⟩

theorem algMap_mem {a b : SimplexCategory} (φ : a ⟶ b) (x : C.obj a) (hx : x ∈ algClosure C g a) :
    (C.map φ).hom x ∈ algClosure C g b := by
  obtain ⟨t, rfl⟩ := hx
  exact ⟨.map φ t, rfl⟩

theorem algPrim_mem (i j : ℕ) (x : C.obj ⦋j⦌) (hx : x ∈ algClosure C g ⦋j⦌)
    (h : ∃ y : C.obj ⦋i⦌, (((cochains R).obj C).d i j).hom y = x) :
    ∃ y ∈ algClosure C g ⦋i⦌, (((cochains R).obj C).d i j).hom y = x := by
  obtain ⟨t, rfl⟩ := hx
  refine ⟨_, ⟨.prim i j t, rfl⟩, ?_⟩
  rw [AlgTerm.eval, dite_eq_left h]
  exact h.choose_spec

instance algClosure_small (a : SimplexCategory) : Small.{u} (algClosure C g a) :=
  inferInstanceAs (Small.{u} (Set.range (AlgTerm.eval C g (a := a))))

/-- A small copy of the subalgebra in one degree. -/
@[expose] def shrinkEquiv (a : SimplexCategory) : Shrink.{u} (algClosure C g a) ≃ₐ[R] algClosure C g a :=
  Shrink.algEquiv R _

/-- The closure as a cosimplicial algebra in the small universe. -/
@[expose] def smallAlgebra : CosimplicialObject (CommAlgCat.{u} R) where
  obj a := CommAlgCat.of R (Shrink.{u} (algClosure C g a))
  map {a b} φ := CommAlgCat.ofHom ((shrinkEquiv C g b).symm.toAlgHom.comp
    ((((C.map φ).hom.comp (algClosure C g a).val).codRestrict (algClosure C g b)
      fun x => algMap_mem C g φ x.val x.property).comp (shrinkEquiv C g a).toAlgHom))
  map_id a := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => (shrinkEquiv C g a).injective ?_)
    refine ((shrinkEquiv C g a).apply_symm_apply _).trans (Subtype.ext ?_)
    change (C.map (𝟙 a)).hom _ = _
    rw [C.map_id]
    rfl
  map_comp {a b c} φ ψ := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => (shrinkEquiv C g c).injective ?_)
    refine ((shrinkEquiv C g c).apply_symm_apply _).trans
      (Eq.trans (Subtype.ext ?_) ((shrinkEquiv C g c).apply_symm_apply _).symm)
    change (C.map (φ ≫ ψ)).hom _ = (C.map ψ).hom ((shrinkEquiv C g b
      ((shrinkEquiv C g b).symm _)).val)
    rw [C.map_comp, AlgEquiv.apply_symm_apply]
    rfl

/-- The inclusion of the closure in the given cosimplicial algebra. -/
@[expose] def algInclusion : smallAlgebra C g ⋙ upAlg R ⟶ C where
  app a := CommAlgCat.ofHom ((algClosure C g a).val.comp
    ((shrinkEquiv C g a).toAlgHom.comp ULift.algEquiv.toAlgHom))
  naturality {a b} φ := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun (x : ULift.{u+1} (Shrink.{u} (algClosure C g a))) => ?_)
    exact congrArg Subtype.val ((shrinkEquiv C g b).apply_symm_apply
      ⟨(C.map φ).hom (shrinkEquiv C g a x.down).val, algMap_mem C g φ _ (Subtype.property _)⟩)

theorem algInclusion_apply (a : SimplexCategory) (x : ULift.{u+1} (Shrink.{u} (algClosure C g a))) :
    ((algInclusion C g).app a).hom x = (shrinkEquiv C g a x.down).val := rfl

theorem algInclusion_injective (a : SimplexCategory) :
    Function.Injective ((algInclusion C g).app a).hom :=
  fun (_x _y : ULift.{u+1} (Shrink.{u} (algClosure C g a))) h =>
    ULift.ext ((shrinkEquiv C g a).injective (Subtype.ext h))

theorem algInclusion_surj (a : SimplexCategory) {x : C.obj a} (hx : x ∈ algClosure C g a) :
    ∃ y, ((algInclusion C g).app a).hom y = x :=
  ⟨ULift.up.{u+1} ((shrinkEquiv C g a).symm ⟨x, hx⟩),
    congrArg Subtype.val ((shrinkEquiv C g a).apply_symm_apply ⟨x, hx⟩)⟩

theorem algInclusion_quasiIso (h : ∀ (i : ℕ) (y : ((cochains R).obj C).X i),
    (((cochains R).obj C).d i ((ComplexShape.up ℕ).next i)).hom y = 0 →
      ∃ x : ((cochains R).obj C).X i, x ∈ algClosure C g ⦋i⦌ ∧
        ∃ z : ((cochains R).obj C).X ((ComplexShape.up ℕ).prev i),
        (((cochains R).obj C).d i ((ComplexShape.up ℕ).next i)).hom x = 0 ∧
          x + (((cochains R).obj C).d ((ComplexShape.up ℕ).prev i) i).hom z = y) :
    QuasiIso ((cochains R).map (algInclusion C g)) := by
  let f := (cochains R).map (algInclusion C g)
  have hf (i : ℕ) (x) : (f.f i).hom x = ((algInclusion C g).app ⦋i⦌).hom x := rfl
  have comm (i j : ℕ) (x) : (f.f j).hom ((((cochains R).obj (smallAlgebra C g ⋙
      upAlg R)).d i j).hom x) =
        (((cochains R).obj C).d i j).hom ((f.f i).hom x) :=
    (ConcreteCategory.congr_hom (f.comm i j) x).symm
  have inj (i : ℕ) : Function.Injective (f.f i).hom := algInclusion_injective C g ⦋i⦌
  refine quasiIso_of_lifts _ (fun j x _ y hy => ?_) fun j y hy => ?_
  · obtain ⟨z, hz, hz'⟩ := algPrim_mem C g ((ComplexShape.up ℕ).prev j) j _
      (Subtype.property (shrinkEquiv C g ⦋j⦌
        (show ULift.{u+1} (Shrink.{u} (algClosure C g ⦋j⦌)) from x).down)) ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := algInclusion_surj C g _ hz
    exact ⟨z, inj j ((comm _ _ z).trans hz')⟩
  · obtain ⟨x, hx, z, hdx, hxz⟩ := h j y hy
    obtain ⟨x, rfl⟩ := algInclusion_surj C g _ hx
    exact ⟨x, z, inj _ ((comm _ _ x).trans (hdx.trans (map_zero _).symm)), hxz⟩

end Closure

end Masullo.ADIV.SmallModel
