module

public import Masullo.Foundations.PrismaticSite.SectionDiagram
import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineFrobeniusDiagram_Extension_Imports

/-!
# Derived extension of scalars on diagrams of modules

Complete, Theorem II.3.8.2.1, p. 208, equation (II.3.8.2.4) (TeX 17233-17261).
BS, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, Construction 4.4, p. 37.

For a ring map `σ : R → S` the restriction of scalars on diagrams of `S`-modules has a derived
left adjoint `extDiagram` on `DerivedCategory (D₀ ⥤ ModuleCat R)`. Its value at an index is the
derived extension of scalars of the value: `extEval` is the canonical comparison, defined as a
mate, and `extEval_isIso` proves that it is invertible.

The proof uses neither flatness of `σ` nor flat resolutions of diagrams. Evaluation at an index
has an exact right adjoint, given by products over the arrows into the index. Restriction of
scalars preserves those products, so the comparison has an invertible conjugate.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.DiagramExtension

open CategoryTheory CategoryTheory.Limits
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

section Square
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]

/-- The derived form of a square of exact functors. -/
@[expose] def square {T : A ⥤ B} {R : B ⥤ D} {L : A ⥤ C} {S : C ⥤ D}
    [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [S.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
    (a : T ⋙ R ⟶ L ⋙ S) :
    T.mapDerivedCategory ⋙ R.mapDerivedCategory ⟶
      L.mapDerivedCategory ⋙ S.mapDerivedCategory :=
  (Functor.mapDerivedCategoryCompIso T R).hom ≫ NatTrans.mapDerivedCategory a ≫
    (Functor.mapDerivedCategoryCompIso L S).inv

private theorem compIso_app_Q (T : A ⥤ B) (R : B ⥤ D)
    [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    (K : CochainComplex A ℤ) :
    (Functor.mapDerivedCategoryCompIso T R).hom.app (DerivedCategory.Q.obj K) =
      R.mapDerivedCategory.map (T.mapDerivedCategoryFactors.hom.app K) ≫
        R.mapDerivedCategoryFactors.hom.app ((T.mapHomologicalComplex (.up ℤ)).obj K) ≫
        (T ⋙ R).mapDerivedCategoryFactors.inv.app K := by
  have hi : (Functor.mapHomologicalComplexCompIso (Iso.refl (T ⋙ R)) (.up ℤ)).hom.app K =
      𝟙 _ := by
    ext n : 1
    rfl
  rw [Functor.mapDerivedCategoryCompIso_hom_app_Q_obj]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ((congrArg (· ≫ _)
    ((congrArg DerivedCategory.Q.map hi).trans (DerivedCategory.Q.map_id _))).trans
      (Category.id_comp _)))

private theorem compIso_inv_app_Q (T : A ⥤ B) (R : B ⥤ D)
    [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    (K : CochainComplex A ℤ) :
    (Functor.mapDerivedCategoryCompIso T R).inv.app (DerivedCategory.Q.obj K) =
      (T ⋙ R).mapDerivedCategoryFactors.hom.app K ≫
        R.mapDerivedCategoryFactors.inv.app ((T.mapHomologicalComplex (.up ℤ)).obj K) ≫
        R.mapDerivedCategory.map (T.mapDerivedCategoryFactors.inv.app K) := by
  rw [← cancel_epi ((Functor.mapDerivedCategoryCompIso T R).hom.app (DerivedCategory.Q.obj K)),
    Iso.hom_inv_id_app, compIso_app_Q]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc]
  erw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
  rfl

private theorem square_app_Q {T : A ⥤ B} {R : B ⥤ D} {L : A ⥤ C} {S : C ⥤ D}
    [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [S.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
    (a : T ⋙ R ⟶ L ⋙ S) (K : CochainComplex A ℤ) :
    (square a).app (DerivedCategory.Q.obj K) =
      R.mapDerivedCategory.map (T.mapDerivedCategoryFactors.hom.app K) ≫
        R.mapDerivedCategoryFactors.hom.app ((T.mapHomologicalComplex (.up ℤ)).obj K) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex a (.up ℤ)).app K) ≫
        S.mapDerivedCategoryFactors.inv.app ((L.mapHomologicalComplex (.up ℤ)).obj K) ≫
        S.mapDerivedCategory.map (L.mapDerivedCategoryFactors.inv.app K) := by
  unfold square
  rw [NatTrans.comp_app, NatTrans.comp_app, compIso_app_Q, compIso_inv_app_Q,
    NatTrans.mapDerivedCategory_app_Q_obj]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]

/-- The counit of the derived adjunction on a complex. -/
private theorem derivedCounit_app_Q {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (adj : F ⊣ G)
    (X : CochainComplex B ℤ) :
    adj.mapDerivedCategory.counit.app (DerivedCategory.Q.obj X) =
      F.mapDerivedCategory.map (G.mapDerivedCategoryFactors.hom.app X) ≫
        F.mapDerivedCategoryFactors.hom.app ((G.mapHomologicalComplex (.up ℤ)).obj X) ≫
        DerivedCategory.Q.map ((adj.mapHomologicalComplex (.up ℤ)).counit.app X) := by
  simp only [Adjunction.mapDerivedCategory, Adjunction.localization_counit_app]
  rfl

/-- The mate of a derived square is the derived form of its mate. The argument on complexes
follows `StacksFrontier.CategoryTheory.Localization.MateLocalization`. -/
private theorem mate_square {R : B ⥤ A} {S : D ⥤ C} {G : A ⥤ C} {H : B ⥤ D} {U : C ⥤ A}
    {V : D ⥤ B}
    [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    [S.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V]
    (g : G ⊣ U) (h : H ⊣ V) (a : R ⋙ G ⟶ H ⋙ S) :
    mateEquiv h.mapDerivedCategory g.mapDerivedCategory (square a) =
      square (mateEquiv h g a) := by
  symm
  have key (K : CochainComplex D ℤ) :
      G.mapDerivedCategory.map ((square (mateEquiv h g a)).app (DerivedCategory.Q.obj K)) ≫
          g.mapDerivedCategory.counit.app (S.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) =
        (square a).app (V.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) ≫
          S.mapDerivedCategory.map (h.mapDerivedCategory.counit.app (DerivedCategory.Q.obj K)) := by
    have n₁ := g.mapDerivedCategory.counit_naturality (S.mapDerivedCategoryFactors.inv.app K)
    have n₂ := G.mapDerivedCategoryFactors.hom.naturality
      ((NatTrans.mapHomologicalComplex (mateEquiv h g a) (.up ℤ)).app K)
    have n₃ := (square a).naturality (V.mapDerivedCategoryFactors.hom.app K)
    have n₄ := S.mapDerivedCategoryFactors.inv.naturality
      ((h.mapHomologicalComplex (.up ℤ)).counit.app K)
    have m : (G.mapHomologicalComplex (.up ℤ)).map
          ((NatTrans.mapHomologicalComplex (mateEquiv h g a) (.up ℤ)).app K) ≫
          (g.mapHomologicalComplex (.up ℤ)).counit.app ((S.mapHomologicalComplex (.up ℤ)).obj K) =
        (NatTrans.mapHomologicalComplex a (.up ℤ)).app ((V.mapHomologicalComplex (.up ℤ)).obj K) ≫
          (S.mapHomologicalComplex (.up ℤ)).map
            ((h.mapHomologicalComplex (.up ℤ)).counit.app K) := by
      ext n : 1
      exact mateEquiv_counit h g a (K.X n)
    dsimp only [Functor.comp_obj, Functor.comp_map] at n₁ n₂ n₃ n₄
    have e₁ : G.mapDerivedCategory.map ((square (mateEquiv h g a)).app (DerivedCategory.Q.obj K)) ≫
          g.mapDerivedCategory.counit.app (S.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) =
        G.mapDerivedCategory.map
          (R.mapDerivedCategory.map (V.mapDerivedCategoryFactors.hom.app K)) ≫
        G.mapDerivedCategory.map (R.mapDerivedCategoryFactors.hom.app _) ≫
        G.mapDerivedCategoryFactors.hom.app _ ≫
        DerivedCategory.Q.map ((G.mapHomologicalComplex (.up ℤ)).map
          ((NatTrans.mapHomologicalComplex (mateEquiv h g a) (.up ℤ)).app K) ≫
          (g.mapHomologicalComplex (.up ℤ)).counit.app ((S.mapHomologicalComplex (.up ℤ)).obj K)) ≫
        S.mapDerivedCategoryFactors.inv.app K := by
      rw [square_app_Q]
      simp only [Functor.map_comp, Category.assoc]
      erw [n₁, derivedCounit_app_Q g]
      simp only [Category.assoc]
      erw [← Functor.map_comp_assoc G.mapDerivedCategory (U.mapDerivedCategoryFactors.inv.app _),
        Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp, reassoc_of% n₂]
      rfl
    have e₂ : (square a).app (V.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) ≫
          S.mapDerivedCategory.map (h.mapDerivedCategory.counit.app (DerivedCategory.Q.obj K)) =
        G.mapDerivedCategory.map
          (R.mapDerivedCategory.map (V.mapDerivedCategoryFactors.hom.app K)) ≫
        G.mapDerivedCategory.map (R.mapDerivedCategoryFactors.hom.app _) ≫
        G.mapDerivedCategoryFactors.hom.app _ ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex a (.up ℤ)).app
            ((V.mapHomologicalComplex (.up ℤ)).obj K) ≫
          (S.mapHomologicalComplex (.up ℤ)).map ((h.mapHomologicalComplex (.up ℤ)).counit.app K)) ≫
        S.mapDerivedCategoryFactors.inv.app K := by
      rw [derivedCounit_app_Q h]
      simp only [Functor.map_comp, Category.assoc]
      erw [← reassoc_of% n₃, square_app_Q]
      simp only [Category.assoc]
      erw [← Functor.map_comp_assoc S.mapDerivedCategory (H.mapDerivedCategoryFactors.inv.app _),
        Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp, ← n₄]
      rfl
    exact e₁.trans ((congrArg (fun x => _ ≫ _ ≫ _ ≫ DerivedCategory.Q.map x ≫ _) m).trans e₂.symm)
  have kn : (Functor.associator V.mapDerivedCategory R.mapDerivedCategory
        G.mapDerivedCategory).hom ≫
        (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (square (mateEquiv h g a)) G.mapDerivedCategory ≫
        (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft S.mapDerivedCategory g.mapDerivedCategory.counit ≫
        (Functor.rightUnitor _).hom =
      Functor.whiskerLeft V.mapDerivedCategory (square a) ≫ (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight h.mapDerivedCategory.counit S.mapDerivedCategory ≫
        (Functor.leftUnitor _).hom := by
    refine Localization.natTrans_ext DerivedCategory.Q
      (HomologicalComplex.quasiIso D (.up ℤ)) fun K => ?_
    simpa using key K
  refine NatTrans.ext (funext fun Y => (g.mapDerivedCategory.homEquiv _ _).symm.injective ?_)
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  refine Eq.trans ?_ (mateEquiv_counit h.mapDerivedCategory g.mapDerivedCategory (square a) Y).symm
  simpa using NatTrans.congr_app kn Y

/-- The derived mate is invertible when the mate is. -/
private theorem mate_square_isIso {R : B ⥤ A} {S : D ⥤ C} {G : A ⥤ C} {H : B ⥤ D} {U : C ⥤ A}
    {V : D ⥤ B}
    [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    [S.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V]
    (g : G ⊣ U) (h : H ⊣ V) (a : R ⋙ G ⟶ H ⋙ S) [IsIso (mateEquiv h g a)] :
    IsIso (mateEquiv h.mapDerivedCategory g.mapDerivedCategory (square a)) := by
  rw [mate_square]
  have : IsIso (NatTrans.mapDerivedCategory (mateEquiv h g a)) :=
    NatTrans.isIso_mapDerivedCategory _
  unfold square
  infer_instance

/-- A square of exact functors is natural in the two functors it compares. -/
private theorem square_natural {T : A ⥤ B} {R R₁ : B ⥤ D} {L L₁ : A ⥤ C} {S : C ⥤ D}
    [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    [R₁.Additive] [PreservesFiniteLimits R₁] [PreservesFiniteColimits R₁]
    [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [L₁.Additive] [PreservesFiniteLimits L₁] [PreservesFiniteColimits L₁]
    [S.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
    (a : T ⋙ R ⟶ L ⋙ S) (b : T ⋙ R₁ ⟶ L₁ ⋙ S) (r : R ⟶ R₁) (t : L ⟶ L₁)
    (h : ∀ M, r.app (T.obj M) ≫ b.app M = a.app M ≫ S.map (t.app M))
    (X : DerivedCategory A) :
    (NatTrans.mapDerivedCategory r).app (T.mapDerivedCategory.obj X) ≫ (square b).app X =
      (square a).app X ≫ S.mapDerivedCategory.map ((NatTrans.mapDerivedCategory t).app X) := by
  have key : Functor.whiskerLeft T.mapDerivedCategory (NatTrans.mapDerivedCategory r) ≫
        square b =
      square a ≫ Functor.whiskerRight (NatTrans.mapDerivedCategory t) S.mapDerivedCategory := by
    refine Localization.natTrans_ext DerivedCategory.Q
      (HomologicalComplex.quasiIso A (.up ℤ)) fun K => ?_
    have hc : (NatTrans.mapHomologicalComplex r (.up ℤ)).app
          ((T.mapHomologicalComplex (.up ℤ)).obj K) ≫
          (NatTrans.mapHomologicalComplex b (.up ℤ)).app K =
        (NatTrans.mapHomologicalComplex a (.up ℤ)).app K ≫
          (S.mapHomologicalComplex (.up ℤ)).map
            ((NatTrans.mapHomologicalComplex t (.up ℤ)).app K) := by
      ext n : 1
      exact h (K.X n)
    have n₁ := (NatTrans.mapDerivedCategory r).naturality (T.mapDerivedCategoryFactors.hom.app K)
    have n₂ := S.mapDerivedCategoryFactors.inv.naturality
      ((NatTrans.mapHomologicalComplex t (.up ℤ)).app K)
    have r₁ (N : CochainComplex B ℤ) :
        (NatTrans.mapDerivedCategory r).app (DerivedCategory.Q.obj N) ≫
            R₁.mapDerivedCategoryFactors.hom.app N =
          R.mapDerivedCategoryFactors.hom.app N ≫
            DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex r (.up ℤ)).app N) := by
      rw [NatTrans.mapDerivedCategory_app_Q_obj]
      simp only [Category.assoc, Iso.inv_hom_id_app]
      exact congrArg (_ ≫ ·) (Category.comp_id _)
    have t₁ : L.mapDerivedCategoryFactors.inv.app K ≫
          (NatTrans.mapDerivedCategory t).app (DerivedCategory.Q.obj K) =
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex t (.up ℤ)).app K) ≫
          L₁.mapDerivedCategoryFactors.inv.app K := by
      rw [NatTrans.mapDerivedCategory_app_Q_obj]
      exact Iso.inv_hom_id_app_assoc L.mapDerivedCategoryFactors K _
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
    rw [square_app_Q, square_app_Q]
    dsimp only [Functor.comp_obj, Functor.comp_map] at n₁ n₂ r₁ t₁ ⊢
    simp only [Category.assoc]
    erw [← reassoc_of% n₁, reassoc_of% (r₁ ((T.mapHomologicalComplex (.up ℤ)).obj K)),
      ← Functor.map_comp S.mapDerivedCategory, t₁, ← Functor.map_comp_assoc DerivedCategory.Q,
      hc, Functor.map_comp S.mapDerivedCategory, Functor.map_comp DerivedCategory.Q,
      Category.assoc, ← reassoc_of% n₂]
  exact NatTrans.congr_app key X
end Square

section Transpose
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  {G : A ⥤ C} {H : B ⥤ D} {L : A ⥤ B} {R : B ⥤ A} {L' : C ⥤ D} {R' : D ⥤ C}
  (f : L ⊣ R) (g : L' ⊣ R')

/-- Transposition is compatible with a square of right adjoints and its mate. -/
theorem mate_transpose (b : R ⋙ G ⟶ H ⋙ R') {X : A} {Y : B} (x : X ⟶ R.obj Y) :
    ((mateEquiv f g).symm b).app X ≫ H.map ((f.homEquiv X Y).symm x) =
      (g.homEquiv (G.obj X) (H.obj Y)).symm (G.map x ≫ b.app Y) := by
  apply (g.homEquiv _ _).injective
  rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit, R'.map_comp, ← Category.assoc]
  erw [← unit_mateEquiv_symm f g b X]
  have h := b.naturality ((f.homEquiv X Y).symm x)
  dsimp only [Functor.comp_map] at h
  erw [Category.assoc, ← h, ← G.map_comp_assoc, ← Adjunction.homEquiv_unit,
    Equiv.apply_symm_apply]

/-- The mate is natural in the square. -/
theorem mate_natural {G₁ : A ⥤ C} {H₁ : B ⥤ D} (b : R ⋙ G ⟶ H ⋙ R') (b₁ : R ⋙ G₁ ⟶ H₁ ⋙ R')
    (s : G ⟶ G₁) (t : H ⟶ H₁)
    (h : ∀ Y, s.app (R.obj Y) ≫ b₁.app Y = b.app Y ≫ R'.map (t.app Y)) (X : A) :
    L'.map (s.app X) ≫ ((mateEquiv f g).symm b₁).app X =
      ((mateEquiv f g).symm b).app X ≫ t.app (L.obj X) := by
  apply (g.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  erw [← unit_mateEquiv_symm f g b₁ X, ← unit_mateEquiv_symm f g b X, Category.assoc, ← h,
    ← s.naturality_assoc]
  rfl

/-- The mate of a square of right adjoints is invertible as soon as the mate for the other pair
of adjunctions is. -/
private theorem mate_isIso {U : C ⥤ A} {V : D ⥤ B} (p : G ⊣ U) (q : H ⊣ V) (b : R ⋙ G ⟶ H ⋙ R')
    [IsIso (mateEquiv q p b)] : IsIso ((mateEquiv f g).symm b) := by
  have h := iterated_mateEquiv_conjugateEquiv f g p q ((mateEquiv f g).symm b)
  rw [Equiv.apply_symm_apply] at h
  have : IsIso (conjugateEquiv (f.comp q) (p.comp g) ((mateEquiv f g).symm b)) := by
    rw [← h]; infer_instance
  exact conjugateEquiv_of_iso (f.comp q) (p.comp g) _

end Transpose

section RightAdjoint
variable {I C : Type*} [Category* I] [Category* C] [Abelian C]
  [∀ a b : I, HasProductsOfShape (a ⟶ b) C]

/-- Products of epimorphisms being epimorphisms, the right adjoint of evaluation is exact. -/
private theorem ran_colimits (i : I)
    (h : ∀ (j : I) {X Y : C} (f : X ⟶ Y) [Epi f], Epi (Limits.Pi.map fun _ : j ⟶ i => f)) :
    PreservesFiniteColimits (evaluationRightAdjoint C i) := by
  let F := evaluationRightAdjoint C i
  have adj := evaluationAdjunctionLeft C i
  have : F.Additive := adj.right_adjoint_additive
  have : PreservesFiniteLimits F :=
    ⟨fun _ _ _ => adj.rightAdjoint_preservesLimits.preservesLimitsOfShape⟩
  have he : F.PreservesEpimorphisms := ⟨fun f _ => by
    rw [NatTrans.epi_iff_epi_app]
    intro j
    have e : (F.map f).app j = Limits.Pi.map fun _ : j ⟶ i => f := by
      refine Limits.Pi.hom_ext _ _ fun g => ?_
      exact (Limits.limit.lift_π _ _).trans (Limits.Pi.map_π (fun _ : j ⟶ i => f) g).symm
    rw [e]
    exact h j f⟩
  have key : ∀ s : ShortComplex C, s.ShortExact → (s.map F).ShortExact := fun s hs => by
    have := hs.mono_f
    have := hs.epi_g
    exact { exact := hs.exact.map_of_mono_of_preservesKernel F inferInstance inferInstance
            mono_f := by dsimp; infer_instance
            epi_g := by dsimp; infer_instance }
  have iff : (∀ s : ShortComplex C, s.ShortExact → (s.map F).ShortExact) ↔
      PreservesFiniteLimits F ∧ PreservesFiniteColimits F := (Functor.exact_tfae F).out 1 4
  exact (iff.mp key).2

/-- The adjoint of a map out of an evaluation, in one coordinate. -/
private theorem ran_homEquiv (i j : I) (F : I ⥤ C) (d : C) (f : F.obj i ⟶ d) (g : j ⟶ i) :
    ((evaluationAdjunctionLeft C i).homEquiv F d f).app j ≫ Pi.π (fun _ : j ⟶ i => d) g =
      F.map g ≫ f := by
  simp only [evaluationAdjunctionLeft, Adjunction.mkOfHomEquiv_homEquiv]
  exact limit.lift_π _ _

/-- The mate of evaluation of a functor applied to a diagram is the product comparison. -/
private theorem ran_mate {B : Type*} [Category* B] [Abelian B]
    [∀ a b : I, HasProductsOfShape (a ⟶ b) B]
    (r : C ⥤ B) (i j : I)
    (a : (Functor.whiskeringRight I C B).obj r ⋙ (evaluation I B).obj i ⟶
      (evaluation I C).obj i ⋙ r) (ha : ∀ F : I ⥤ C, a.app F = 𝟙 (r.obj (F.obj i))) (M : C) :
    ((mateEquiv (evaluationAdjunctionLeft C i) (evaluationAdjunctionLeft B i) a).app M).app j =
      piComparison r fun _ : j ⟶ i => M := by
  refine Limits.Pi.hom_ext _ _ fun g => ?_
  refine Eq.trans ?_ (piComparison_comp_π r (fun _ : j ⟶ i => M) g).symm
  have e : (mateEquiv (evaluationAdjunctionLeft C i) (evaluationAdjunctionLeft B i) a).app M =
      (evaluationAdjunctionLeft B i).homEquiv
        (((Functor.whiskeringRight I C B).obj r).obj ((evaluationRightAdjoint C i).obj M)) (r.obj M)
        (a.app _ ≫ r.map ((evaluationAdjunctionLeft C i).counit.app M)) := by
    rw [Adjunction.homEquiv_unit, mateEquiv_apply]
    simp
    rfl
  rw [e]
  refine (ran_homEquiv i j _ _ _ g).trans ?_
  rw [ha]
  refine (congrArg (r.map (((evaluationRightAdjoint C i).obj M).map g) ≫ ·)
    (Category.id_comp _)).trans ((r.map_comp _ _).symm.trans (congrArg r.map ?_))
  refine (congrArg (_ ≫ ·) (evaluationAdjunctionLeft_counit_app C i M)).trans ?_
  exact (limit.lift_π _ _).trans (by simp)
end RightAdjoint

section Modules
universe u
attribute [local instance] HasDerivedCategory.standard
variable {D₀ : Type (u + 1)} [SmallCategory D₀] {R S : Type u} [CommRing R] [CommRing S]

private theorem module_limits (R : Type u) [CommRing R] :
    HasLimitsOfSize.{u+1,u+1} (ModuleCat.{u+1} R) := ModuleCat.hasLimitsOfSize.{u+1,u+1,u+1}

attribute [local instance] module_limits

private theorem module_pi_epi (R : Type u) [CommRing R] {T : Type (u+1)} {X Y : ModuleCat.{u+1} R}
    (f : X ⟶ Y) [Epi f] : Epi (Limits.Pi.map fun _ : T => f) := by
  have : HasExactLimitsOfShape (Discrete T) (ModuleCat.{u+1} R) :=
    have : PreservesLimitsOfShape (Discrete T) (forget₂ (ModuleCat.{u+1} R) AddCommGrpCat.{u+1}) :=
      (ModuleCat.forget₂AddCommGroup_preservesLimitsOfSize.{u+1,u+1,u+1}
        (R := R)).preservesLimitsOfShape
    HasExactLimitsOfShape.domain_of_functor (Discrete T)
      (forget₂ (ModuleCat.{u+1} R) AddCommGrpCat.{u+1})
  let t : Discrete.functor (fun _ : T => X) ⟶ Discrete.functor (fun _ : T => Y) :=
    Discrete.natTrans fun _ => f
  have ht (i) : Epi (t.app i) := inferInstanceAs (Epi f)
  have : Epi t := NatTrans.epi_of_epi_app t
  have := HasExactLimitsOfShape.preservesFiniteColimits (J := Discrete T) (C := ModuleCat.{u+1} R)
  exact inferInstanceAs (Epi (lim.map t))

variable (D₀) (σ : R →+* S)

private theorem diagram_enoughProjectives : EnoughProjectives (D₀ ⥤ ModuleCat.{u+1} R) := by
  have h : EnoughProjectives (ModuleCat.{u+1} R) := ModuleCat.enoughProjectives.{u+1,u}
  exact Stacks.CategoryHomology.diagramsEnoughProjectives D₀ (ModuleCat.{u+1} R)

private theorem module_exactColimits : HasExactColimitsOfShape ℕ (ModuleCat.{u+1} R) :=
  Stacks.CategoryHomology.hasExactColimitsOfShapeNatModuleCat.{u,u+1} R

/-- Extension of scalars on each value of a diagram. -/
private def extDiagFunctor : (D₀ ⥤ ModuleCat.{u+1} R) ⥤ (D₀ ⥤ ModuleCat.{u+1} S) :=
  (Functor.whiskeringRight D₀ _ _).obj (ModuleCat.extendScalars.{u,u,u+1} σ)

private def extDiagAdj : extDiagFunctor D₀ σ ⊣ resDiagFunctor (D₀ := D₀) σ :=
  (ModuleCat.extendRestrictScalarsAdj.{u+1} σ).whiskerRight D₀

private instance extDiag_additive : (extDiagFunctor D₀ σ).Additive :=
  (extDiagAdj D₀ σ).left_adjoint_additive

private def extDiagData : Σ' L : DerivedCategory (D₀ ⥤ ModuleCat.{u+1} R) ⥤
    DerivedCategory (D₀ ⥤ ModuleCat.{u+1} S),
      L ⊣ (resDiagFunctor (D₀ := D₀) σ).mapDerivedCategory := by
  have := diagram_enoughProjectives D₀ (R := R)
  have := module_exactColimits (R := R)
  have := module_exactColimits (R := S)
  have h := (extDiagAdj D₀ σ).leftAdjoint_preservesColimits
  have : PreservesColimitsOfShape ℕ (extDiagFunctor D₀ σ) := h.preservesColimitsOfShape
  have : PreservesFiniteColimits (extDiagFunctor D₀ σ) :=
    ⟨fun _ _ _ => h.preservesColimitsOfShape⟩
  exact ⟨Stacks.CategoryHomology.totalDerivedLeftAdjoint (extDiagFunctor D₀ σ),
    Stacks.CategoryHomology.totalDerivedLeftAdjointAdjunction _ (extDiagAdj D₀ σ)⟩

/-- Derived extension of scalars of a coherent diagram. -/
def extDiagram : DerivedCategory (D₀ ⥤ ModuleCat.{u+1} R) ⥤
    DerivedCategory (D₀ ⥤ ModuleCat.{u+1} S) := (extDiagData D₀ σ).1

/-- The derived extension of scalars of diagrams is left adjoint to restriction. -/
def extDiagramAdj : extDiagram D₀ σ ⊣ (resDiagFunctor (D₀ := D₀) σ).mapDerivedCategory :=
  (extDiagData D₀ σ).2

private instance ran_additive (i : D₀) : (evaluationRightAdjoint (ModuleCat.{u+1} R) i).Additive :=
  (evaluationAdjunctionLeft (ModuleCat.{u+1} R) i).right_adjoint_additive

private instance ran_limits (i : D₀) :
    PreservesFiniteLimits (evaluationRightAdjoint (ModuleCat.{u+1} R) i) where
  preservesFiniteLimits _ _ _ :=
    (evaluationAdjunctionLeft (ModuleCat.{u+1} R)
      i).rightAdjoint_preservesLimits.preservesLimitsOfShape

private instance ran_col (i : D₀) :
    PreservesFiniteColimits (evaluationRightAdjoint (ModuleCat.{u+1} R) i) :=
  ran_colimits i fun _ _ _ f _ => module_pi_epi R f

private theorem product_mate (i : D₀) :
    IsIso (mateEquiv (evaluationAdjunctionLeft (ModuleCat.{u+1} S) i)
    (evaluationAdjunctionLeft (ModuleCat.{u+1} R) i) (evalResIso σ i).hom) := by
  have h (M : ModuleCat.{u+1} S) (j : D₀) :
      IsIso (((mateEquiv (evaluationAdjunctionLeft (ModuleCat.{u+1} S) i)
        (evaluationAdjunctionLeft (ModuleCat.{u+1} R) i) (evalResIso σ i).hom).app M).app j) := by
    have hp : PreservesLimitsOfSize.{u+1,u+1} (ModuleCat.restrictScalars.{u+1} σ) :=
      (ModuleCat.extendRestrictScalarsAdj.{u+1} σ).rightAdjoint_preservesLimits
    have e := ran_mate (ModuleCat.restrictScalars.{u+1} σ) i j (evalResIso σ i).hom
      (fun _ => rfl) M
    refine (congrArg IsIso e).mpr ?_
    have : PreservesLimitsOfShape (Discrete (j ⟶ i)) (ModuleCat.restrictScalars.{u+1} σ) :=
      hp.preservesLimitsOfShape
    exact (PreservesProduct.iso (ModuleCat.restrictScalars.{u+1} σ)
      fun _ : j ⟶ i => M).isIso_hom
  have (M : ModuleCat.{u+1} S) := NatIso.isIso_of_isIso_app
    ((mateEquiv (evaluationAdjunctionLeft (ModuleCat.{u+1} S) i)
        (evaluationAdjunctionLeft (ModuleCat.{u+1} R) i) (evalResIso σ i).hom).app M)
  exact NatIso.isIso_of_isIso_app _

/-- Scalar restriction and evaluation commute on the derived categories. -/
@[expose] def evalSquare (i : D₀) :
    (resDiagFunctor (D₀ := D₀) σ).mapDerivedCategory ⋙ evalDerived i ⟶
    evalDerived i ⋙ (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory :=
  square (evalResIso σ i).hom

/-- The mate of evaluation of scalar restriction. -/
@[expose] def extEval (i : D₀) :
    evalDerived i ⋙ (totalDerivedExtensionScalars.{u,u,u+1} σ).functor ⟶
      extDiagram D₀ σ ⋙ evalDerived i :=
  (mateEquiv (extDiagramAdj D₀ σ)
    (totalDerivedExtensionScalars.{u,u,u+1} σ).adjunction).symm (evalSquare D₀ σ i)

/-- Derived extension of scalars of a diagram is computed on its values. The ring map is
arbitrary. -/
instance extEval_isIso (i : D₀) : IsIso (extEval D₀ σ i) := by
  have := product_mate D₀ σ i
  have h := mate_square_isIso (evaluationAdjunctionLeft (ModuleCat.{u+1} R) i)
    (evaluationAdjunctionLeft (ModuleCat.{u+1} S) i) (evalResIso σ i).hom
  exact @mate_isIso _ _ _ _ _ _ _ _ _ _ _ _ _ _ (extDiagramAdj D₀ σ)
    (totalDerivedExtensionScalars.{u,u,u+1} σ).adjunction _ _
    (evaluationAdjunctionLeft (ModuleCat.{u+1} R) i).mapDerivedCategory
    (evaluationAdjunctionLeft (ModuleCat.{u+1} S) i).mapDerivedCategory _ h

/-- The comparisons of values respect the arrows of the indexing category. -/
theorem extEval_natural {i j : D₀} (g : i ⟶ j)
    (X : DerivedCategory (D₀ ⥤ ModuleCat.{u+1} R)) :
    (totalDerivedExtensionScalars.{u,u,u+1} σ).functor.map
        ((NatTrans.mapDerivedCategory
          ((evaluation D₀ (ModuleCat.{u+1} R)).map g)).app X) ≫ (extEval D₀ σ j).app X =
      (extEval D₀ σ i).app X ≫ (NatTrans.mapDerivedCategory
        ((evaluation D₀ (ModuleCat.{u+1} S)).map g)).app ((extDiagram D₀ σ).obj X) := by
  refine mate_natural (extDiagramAdj D₀ σ) _ (evalSquare D₀ σ i) (evalSquare D₀ σ j)
    (NatTrans.mapDerivedCategory ((evaluation D₀ (ModuleCat.{u+1} R)).map g))
    (NatTrans.mapDerivedCategory ((evaluation D₀ (ModuleCat.{u+1} S)).map g)) ?_ X
  exact square_natural (evalResIso σ i).hom (evalResIso σ j).hom _ _ fun M =>
    (Category.comp_id _).trans (Category.id_comp _).symm
end Modules

end Masullo.Foundations.PrismaticSite.DiagramExtension

end
end
