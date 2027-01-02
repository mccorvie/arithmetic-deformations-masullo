module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison_Raise
public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison_SmallAlgebra
public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_Diagrams
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import StacksFrontier.Algebra.Homology.Resolution.NatIntBridge

/-!
# Small models of cosimplicial commutative algebras

Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The cochains on all prism tests form a
cosimplicial commutative algebra one universe above the scheme. A small model is a cosimplicial
*subalgebra* in the universe of the scheme with the same totalization. The product is that of the
given cochains. Models exist as soon as the cohomology is small, and any small family of small
subalgebras maps to a common model.
-/

public section
noncomputable section

namespace Masullo.ADIV.SmallModel

open CategoryTheory AlgebraicTopology CategoryTheory.Limits
open Masullo.ADIV.PrimewiseComparisonUncompleted Masullo.ADIV.CompletedSupplements
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard

universe u v

variable {R : Type u} [CommRing R]

/-- The totalization of a cosimplicial algebra in the derived category of its own universe. -/
@[expose] def smallTotal (R : Type u) [CommRing R] :
    CosimplicialObject (CommAlgCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R) :=
  cochains R ⋙ ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q

/-- The universe lift of a cosimplicial algebra. -/
@[expose] def lift (R : Type u) [CommRing R] :
    CosimplicialObject (CommAlgCat.{u} R) ⥤ CosimplicialObject (CommAlgCat.{u+1} R) :=
  (Functor.whiskeringRight _ _ _).obj (upAlg R)

theorem total_isIso_iff {C D : CosimplicialObject (CommAlgCat.{u+1} R)} (f : C ⟶ D) :
    IsIso ((total R).map f) ↔ QuasiIso ((cochains R).map f) :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).trans
    (HomologicalComplex.quasiIso_extendMap_iff _ _)

theorem smallTotal_isIso_iff {C D : CosimplicialObject (CommAlgCat.{u} R)} (f : C ⟶ D) :
    IsIso ((smallTotal R).map f) ↔ QuasiIso ((cochains R).map f) :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).trans
    (HomologicalComplex.quasiIso_extendMap_iff _ _)

section Lift

private theorem alternating_d {A : Type*} [Category* A] [Preadditive A] (X : SimplexCategory ⥤ A)
    (n : ℕ) : ((alternatingCofaceMapComplex A).obj X).d n (n+1) =
      AlternatingCofaceMapComplex.objD X n := by
  exact CochainComplex.of_d (fun k => X.obj ⦋k⦌) _ n

private theorem map_cofaces {A B : Type*} [Category* A] [Category* B] [Preadditive A]
    [Preadditive B] (F : A ⥤ B) [F.Additive] (X : SimplexCategory ⥤ A) (n : ℕ) :
    F.map (AlternatingCofaceMapComplex.objD X n) =
      AlternatingCofaceMapComplex.objD (X ⋙ F) n := by
  simp only [AlternatingCofaceMapComplex.objD, Functor.map_sum, Functor.map_zsmul]
  rfl

private def liftCochains (C : CosimplicialObject (CommAlgCat.{u} R)) :
    ((ModuleCat.uliftFunctor.{u+1,u} R).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      ((cochains R).obj C) ≅ (cochains R).obj ((lift R).obj C) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro n m h
    obtain rfl : n + 1 = m := h
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    have h := congrArg (ModuleCat.uliftFunctor.{u+1,u} R).map (alternating_d (C ⋙ forget₂
      (CommAlgCat.{u} R) (AlgCat.{u} R) ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) n)
    refine (alternating_d _ n).trans (Eq.trans ?_ h.symm)
    exact (map_cofaces (ModuleCat.uliftFunctor.{u+1,u} R) (C ⋙ forget₂ (CommAlgCat.{u} R)
      (AlgCat.{u} R) ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) n).symm)

private theorem liftCochains_natural {C D : CosimplicialObject (CommAlgCat.{u} R)} (f : C ⟶ D) :
    ((ModuleCat.uliftFunctor.{u+1,u} R).mapHomologicalComplex (ComplexShape.up ℕ)).map
        ((cochains R).map f) ≫ (liftCochains D).hom =
      (liftCochains C).hom ≫ (cochains R).map ((lift R).map f) := by
  ext n : 1
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). Totalization commutes with the universe lift,
by the identity on each cochain. -/
def raiseTotal (R : Type u) [CommRing R] : smallTotal R ⋙ raise R ≅ lift R ⋙ total R :=
  NatIso.ofComponents (fun C =>
    (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategoryFactors.app _ ≪≫
      DerivedCategory.Q.mapIso ((ModuleCat.uliftFunctor.{u+1,u} R).mapExtendIso _ _ ≪≫
        (ComplexShape.embeddingUpNat.extendFunctor _).mapIso (liftCochains C))) fun {C D} f => by
    have h₁ := (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategoryFactors.hom.naturality
      (((ComplexShape.embeddingUpNat).extendFunctor _).map ((cochains R).map f))
    have h₂ := (ModuleCat.uliftFunctor.{u+1,u} R).mapExtendIso_hom_naturality
      ((cochains R).map f) ComplexShape.embeddingUpNat
    have h₃ := congrArg ((ComplexShape.embeddingUpNat).extendFunctor _).map (liftCochains_natural f)
    rw [Functor.map_comp, Functor.map_comp] at h₃
    change (ModuleCat.uliftFunctor.{u+1,u} R).mapDerivedCategory.map (DerivedCategory.Q.map _) ≫
      _ ≫ DerivedCategory.Q.map (_ ≫ _) = (_ ≫ DerivedCategory.Q.map (_ ≫ _)) ≫
        DerivedCategory.Q.map _
    rw [← Category.assoc]
    refine (congrArg (· ≫ _) h₁).trans ?_
    rw [Category.assoc, Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    refine (DerivedCategory.Q.map_comp _ _).symm.trans (Eq.trans ?_ (DerivedCategory.Q.map_comp _ _))
    apply congrArg DerivedCategory.Q.map
    rw [← Category.assoc]
    refine (congrArg (· ≫ _) h₂).trans ?_
    rw [Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) h₃

end Lift

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). A model of a large cosimplicial algebra in the
universe of the scheme: a cosimplicial subalgebra with the same totalization. -/
structure Model (C : CosimplicialObject (CommAlgCat.{u+1} R)) where
  /-- The small cosimplicial algebra. -/
  alg : CosimplicialObject (CommAlgCat.{u} R)
  /-- The inclusion after the universe lift. -/
  map : (lift R).obj alg ⟶ C
  injective (a : SimplexCategory) : Function.Injective (map.app a).hom
  isIso : IsIso ((total R).map map)

namespace Model

variable {C : CosimplicialObject (CommAlgCat.{u+1} R)}

/-- The totalization of a model computes that of the given algebra. -/
def iso (M : Model C) : (raise R).obj ((smallTotal R).obj M.alg) ≅ (total R).obj C :=
  (raiseTotal R).app M.alg ≪≫ @asIso _ _ _ _ ((total R).map M.map) M.isIso

theorem iso_hom (M : Model C) :
    M.iso.hom = (raiseTotal R).hom.app M.alg ≫ (total R).map M.map := by rfl

/-- The comparison of totalizations is natural in maps of models over a map of the given algebras. -/
theorem iso_natural {D : CosimplicialObject (CommAlgCat.{u+1} R)} (M : Model C) (N : Model D)
    (f : C ⟶ D) (g : M.alg ⟶ N.alg) (h : (lift R).map g ≫ N.map = M.map ≫ f) :
    (raise R).map ((smallTotal R).map g) ≫ N.iso.hom = M.iso.hom ≫ (total R).map f := by
  have h' := (raiseTotal R).hom.naturality g
  rw [iso_hom, iso_hom, Category.assoc, ← Functor.map_comp, ← h, Functor.map_comp]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (total R).map N.map) h').trans (Category.assoc _ _ _))

end Model

/-- Smallness of the cohomology, read on the complex in nonnegative degrees. -/
theorem small_homology {C : CosimplicialObject (CommAlgCat.{u+1} R)}
    (h : HasSmallCohomology ((total R).obj C)) (n : ℕ) :
    Small.{u} (((cochains R).obj C).homology n) := by
  have h' := (hasSmallCohomology_Q (((cochains R).obj C).extend ComplexShape.embeddingUpNat)).mp h n
  exact @small_map _ _ h' ((((cochains R).obj C).extendHomologyIso ComplexShape.embeddingUpNat
    (ComplexShape.embeddingUpNat_f n)).symm.toLinearEquiv.toEquiv)

/-- An algebra and its universe lift have the same elements. -/
private def upHom (A : CommAlgCat.{u} R) : A →ₐ[R] (upAlg R).obj A := AlgEquiv.toAlgHom ULift.algEquiv.symm

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). Any small family of cosimplicial algebras over
`C` maps to one model of `C`, if the cohomology of `C` is small. -/
theorem exists_model {C : CosimplicialObject (CommAlgCat.{u+1} R)}
    (h : HasSmallCohomology ((total R).obj C)) {I : Type u}
    (M : I → CosimplicialObject (CommAlgCat.{u} R)) (m : ∀ i, (lift R).obj (M i) ⟶ C) :
    ∃ (N : Model C) (j : ∀ i, M i ⟶ N.alg), ∀ i, (lift R).map (j i) ≫ N.map = m i := by
  have hs := small_homology h
  choose r hr hr' using exists_representatives ((cochains R).obj C)
  let G (a : SimplexCategory) : Type u :=
    (Σ i, (M i).obj a) ⊕ Shrink.{u} (((cochains R).obj C).homology a.len)
  let g (a : SimplexCategory) : G a → C.obj a := Sum.elim (fun x => ((m x.1).app a).hom (ULift.up x.2))
    (fun x => r a.len ((equivShrink _).symm x))
  have hN : QuasiIso ((cochains R).map (algInclusion C g)) := by
    refine algInclusion_quasiIso C g fun i y hy => ?_
    obtain ⟨a, z, hz⟩ := hr' i y hy
    refine ⟨r i a, ?_, z, hr i a, hz⟩
    have ha : g ⦋i⦌ (Sum.inr (equivShrink _ a)) = r i a :=
      congrArg (r i) (Equiv.symm_apply_apply _ _)
    exact ha ▸ algGen_mem C g ⦋i⦌ _
  let N : Model C := ⟨smallAlgebra C g, algInclusion C g, algInclusion_injective C g,
    (total_isIso_iff _).mpr hN⟩
  have mem (i : I) (a : SimplexCategory) (x : (M i).obj a) :
      ((m i).app a).hom (ULift.up x) ∈ algClosure C g a := algGen_mem C g a (Sum.inl ⟨i, x⟩)
  let j (i : I) : M i ⟶ smallAlgebra C g :=
    { app := fun a => CommAlgCat.ofHom ((shrinkEquiv C g a).symm.toAlgHom.comp
        ((((m i).app a).hom.comp (upHom ((M i).obj a))).codRestrict (algClosure C g a) (mem i a)))
      naturality := fun a b φ => by
        refine CommAlgCat.hom_ext (AlgHom.ext fun x => (shrinkEquiv C g b).injective ?_)
        refine ((shrinkEquiv C g b).apply_symm_apply _).trans
          (Eq.trans (Subtype.ext ?_) ((shrinkEquiv C g b).apply_symm_apply _).symm)
        refine (congrArg (fun t => t.hom (ULift.up x)) ((m i).naturality φ)).trans ?_
        exact congrArg (fun t => (C.map φ).hom t.val) ((shrinkEquiv C g a).apply_symm_apply
          ⟨((m i).app a).hom (ULift.up x), mem i a x⟩).symm }
  refine ⟨N, j, fun i => ?_⟩
  refine NatTrans.ext (funext fun a => CommAlgCat.hom_ext (AlgHom.ext fun
    (x : ULift.{u+1} ((M i).obj a)) => ?_))
  exact congrArg Subtype.val ((shrinkEquiv C g a).apply_symm_apply
    ⟨((m i).app a).hom (ULift.up x.down), mem i a x.down⟩)

/-- Every cosimplicial algebra with small cohomology has a model. -/
theorem model_nonempty {C : CosimplicialObject (CommAlgCat.{u+1} R)}
    (h : HasSmallCohomology ((total R).obj C)) : Nonempty (Model C) := by
  obtain ⟨N, -⟩ := exists_model h (I := PEmpty) (fun i => i.elim) (fun i => i.elim)
  exact ⟨N⟩

section
local notation "emb" => ComplexShape.embeddingUpNat

/-- The comparison on totals uses the identity on every original cochain
under the extension-by-zero identifications. -/
theorem raiseTotal_coordinates (C : CosimplicialObject (CommAlgCat.{u} R)) :
    let U := ModuleCat.uliftFunctor.{u+1,u} R
    let X := (cochains R).obj C
    let Y := (cochains R).obj ((lift R).obj C)
    ∃ g : (U.mapHomologicalComplex (.up ℤ)).obj (X.extend emb) ≅ Y.extend emb,
      (∀ n : ℕ, g.hom.f n ≫ (Y.extendXIso emb (i := n) rfl).hom =
        U.map (X.extendXIso emb (i := n) rfl).hom) ∧
      (raiseTotal R).hom.app C =
        U.mapDerivedCategoryFactors.hom.app (X.extend emb) ≫ DerivedCategory.Q.map g.hom := by
  intro U X Y
  refine ⟨U.mapExtendIso X emb ≪≫ ((emb).extendFunctor _).mapIso (liftCochains C), ?_, rfl⟩
  intro n
  exact (U.mapExtendIso_hom_comp_extendFunctor_map_f X emb (liftCochains C).hom
    (i := n) rfl).trans (Category.comp_id _)

end

end Masullo.ADIV.SmallModel
