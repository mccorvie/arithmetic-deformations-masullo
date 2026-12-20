module

public import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
public import StacksFrontier.Algebra.Homology.Resolution.NatIntBridge
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusComparisons
import StacksFrontier.Algebra.Homology.DerivedCategory.CompositionOfRightDerivedFunctors
import StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-!
# Nonnegative complexes and right derived functors

The comparison of a termwise image with the right derived functor is
invertible for a complex of acyclics. A model obtained from two compatible
quasi-isomorphisms computes the right derived functor naturally on objects.
-/

noncomputable section
namespace Masullo.ADIV.UncompletedCoefficientComparison.Extension
open CategoryTheory Limits HomologicalComplex
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
local notation "emb" => ComplexShape.embeddingUpNat
local notation "upN" => ComplexShape.up ℕ

variable {B C : Type*} [Category* B] [Category* C] [Abelian B] [Abelian C]

/-- Extend a nonnegative complex by zero. -/
@[expose] public def positive (B : Type*) [Category* B] [Abelian B] :
    CochainComplex B ℕ ⥤ CochainComplex.Plus B :=
  (CochainComplex.plus B).lift (ComplexShape.embeddingUpNat.extendFunctor _)
    (fun K => ⟨0, (inferInstance :
      CochainComplex.IsStrictlyGE (K.extend emb) 0)⟩)

/-- Localize a nonnegative complex in the bounded below derived category. -/
@[expose] public def localize (B : Type*) [Category* B] [Abelian B] :
    CochainComplex B ℕ ⥤ DerivedCategory.Plus B :=
  positive B ⋙ DerivedCategory.Plus.Q

public theorem inverts {K L : CochainComplex B ℕ} (g : K ⟶ L) (hg : QuasiIso g) :
    IsIso ((localize B).map g) := by
  have : IsIso (DerivedCategory.Plus.ι.map ((localize B).map g)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ (extendMap g emb)).mpr
      ((quasiIso_extendMap_iff g emb).mpr hg)
  exact isIso_of_reflects_iso _ DerivedCategory.Plus.ι

private def atZero : CochainComplex.single₀ B ⋙ ComplexShape.embeddingUpNat.extendFunctor _ ≅ CochainComplex.singleFunctor B 0 :=
  NatIso.ofComponents (fun X => extendSingleIso emb X 0 0 rfl) (by
    intro X Y g
    apply HomologicalComplex.hom_ext
    intro n
    by_cases h : n = 0
    · subst n
      erw [comp_f, comp_f, extendSingleIso_hom_f, extendSingleIso_hom_f,
        extendMap_f _ emb (i := 0) rfl, Category.assoc, Category.assoc,
        Iso.inv_hom_id_assoc]
      simp
      erw [single_map_f_self, Iso.inv_hom_id_assoc]
    · exact (isZero_single_obj_X (.up ℤ) 0 Y n h).eq_of_tgt _ _)

/-- Extension by zero and localization of an object placed in degree zero. -/
public def single : DerivedCategory.Plus.singleFunctor B 0 ≅ CochainComplex.single₀ B ⋙ localize B :=
  (Functor.whiskeringRight _ _ _ |>.obj DerivedCategory.Plus.ι).preimageIso
    (DerivedCategory.Plus.singleFunctorιIso B 0 ≪≫
      Functor.isoWhiskerRight atZero.symm DerivedCategory.Q)

variable (W : B ⥤ C) [W.Additive] [EnoughInjectives B]

private def extendMapIso :
    positive B ⋙ W.mapCochainComplexPlus ≅ W.mapHomologicalComplex upN ⋙ positive C :=
  (Functor.whiskeringRight _ _ _ |>.obj (ObjectProperty.ι (CochainComplex.plus C))).preimageIso
    (W.mapExtendNatIso emb)

/-- The canonical comparison of the image complex with the derived image. -/
public def unit :
    W.mapHomologicalComplex upN ⋙ localize C ⟶ localize B ⋙ W.rightDerivedFunctorPlus :=
  Functor.whiskerRight (extendMapIso W).inv DerivedCategory.Plus.Q ≫
    Functor.whiskerLeft (positive B)
      (Functor.whiskerLeft W.mapCochainComplexPlus (DerivedCategory.Plus.quotientCompQhIso C).inv ≫
        Functor.whiskerRight W.quotientCompMapHomotopyCategoryPlusIso.inv DerivedCategory.Plus.Qh ≫
        Functor.whiskerLeft (HomotopyCategory.Plus.quotient B) W.rightDerivedFunctorPlusUnith ≫
        Functor.whiskerRight (DerivedCategory.Plus.quotientCompQhIso B).hom _)

public theorem unit_iso (K : CochainComplex B ℕ) (h : ∀ n, W.rightAcyclic (K.X n)) :
    IsIso ((unit W).app K) := by
  have h₀ : IsIso (W.rightDerivedFunctorPlusUnith.app
      ((HomotopyCategory.Plus.quotient B).obj ((positive B).obj K))) := by
    apply W.isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic
    rintro (n|n)
    · exact W.rightAcyclic.prop_of_iso (K.extendXIso emb (i := n) rfl).symm (h n)
    · have := (K.isZero_extend_X emb (.negSucc n)
        (fun i => by simp only [ComplexShape.embeddingUpNat_f]; omega)).injective
      exact W.rightAcyclic_of_injective ((K.extend emb).X (.negSucc n))
  let L := (positive B).obj K
  exact inferInstanceAs (IsIso
    (DerivedCategory.Plus.Q.map ((extendMapIso W).inv.app K) ≫
      (DerivedCategory.Plus.quotientCompQhIso C).inv.app (W.mapCochainComplexPlus.obj L) ≫
      DerivedCategory.Plus.Qh.map (W.quotientCompMapHomotopyCategoryPlusIso.inv.app L) ≫
      W.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.quotient B).obj L) ≫
      W.rightDerivedFunctorPlus.map ((DerivedCategory.Plus.quotientCompQhIso B).hom.app L)))

section
variable {D : Type*} [Category* D]
  {P Q R S T : D} {P' Q' R' S' T' : D}

private theorem ladder (i : P ≅ Q) (j : R ≅ Q) (k : R ≅ S) (l : T ≅ S)
    (i' : P' ≅ Q') (j' : R' ≅ Q') (k' : R' ≅ S') (l' : T' ≅ S')
    (a : P ⟶ P') (b : Q ⟶ Q') (c : R ⟶ R') (d : S ⟶ S') (e : T ⟶ T')
    (hi : a ≫ i'.hom = i.hom ≫ b) (hj : c ≫ j'.hom = j.hom ≫ b)
    (hk : c ≫ k'.hom = k.hom ≫ d) (hl : e ≫ l'.hom = l.hom ≫ d) :
    a ≫ (i' ≪≫ j'.symm ≪≫ k' ≪≫ l'.symm).hom =
      (i ≪≫ j.symm ≪≫ k ≪≫ l.symm).hom ≫ e := by
  have h₂ : b ≫ j'.inv = j.inv ≫ c := by rw [Iso.eq_inv_comp, ← Category.assoc, ← hj,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h₄ : d ≫ l'.inv = l.inv ≫ e := by rw [Iso.eq_inv_comp, ← Category.assoc, ← hl,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% hi, reassoc_of% h₂, reassoc_of% hk, h₄]
end

/-- Compare the derived image to a cochain model using two quasi-isomorphisms
into a common complex for every resolution. Only compatibility with lifts of
individual morphisms is needed. -/
public theorem compare (L : B ⥤ CochainComplex C ℕ)
    (M : CochainComplex B ℕ ⥤ CochainComplex C ℕ)
    (l : ∀ X : B, (W.mapHomologicalComplex upN).obj (injectiveResolution X).cocomplex ⟶
      M.obj (injectiveResolution X).cocomplex)
    (r : ∀ X : B, L.obj X ⟶ M.obj (injectiveResolution X).cocomplex)
    (hl : ∀ X, QuasiIso (l X)) (hr : ∀ X, QuasiIso (r X))
    (nl : ∀ {X Y} (f : X ⟶ Y) (g : (injectiveResolution X).cocomplex ⟶
      (injectiveResolution Y).cocomplex), (injectiveResolution X).ι ≫ g =
        (CochainComplex.single₀ _).map f ≫ (injectiveResolution Y).ι →
      (W.mapHomologicalComplex upN).map g ≫ l Y = l X ≫ M.map g)
    (nr : ∀ {X Y} (f : X ⟶ Y) (g : (injectiveResolution X).cocomplex ⟶
      (injectiveResolution Y).cocomplex), (injectiveResolution X).ι ≫ g =
        (CochainComplex.single₀ _).map f ≫ (injectiveResolution Y).ι →
      L.map f ≫ r Y = r X ≫ M.map g) :
    Nonempty (DerivedCategory.Plus.singleFunctor B 0 ⋙ W.rightDerivedFunctorPlus ≅
      L ⋙ localize C) := by
  let I := fun X : B => injectiveResolution X
  let F := localize B ⋙ W.rightDerivedFunctorPlus
  let G := localize C
  have h₁ (X : B) : IsIso (F.map (I X).ι) := by
    have := inverts (I X).ι (I X).quasiIso
    exact W.rightDerivedFunctorPlus.map_isIso _
  have h₂ (X : B) : IsIso ((unit W).app (I X).cocomplex) :=
    unit_iso W (I X).cocomplex (fun n => W.rightAcyclic_of_injective _)
  have h₃ (X : B) : IsIso (G.map (l X)) := inverts _ (hl X)
  have h₄ (X : B) : IsIso (G.map (r X)) := inverts _ (hr X)
  refine ⟨Functor.isoWhiskerRight single W.rightDerivedFunctorPlus ≪≫
    NatIso.ofComponents (fun X => asIso (F.map (I X).ι) ≪≫
      (asIso ((unit W).app (I X).cocomplex)).symm ≪≫ asIso (G.map (l X)) ≪≫
      (asIso (G.map (r X))).symm) ?_⟩
  intro X Y f
  let g := InjectiveResolution.desc f (I Y) (I X)
  have h := InjectiveResolution.desc_commutes f (I Y) (I X)
  refine ladder _ _ _ _ _ _ _ _ (F.map ((CochainComplex.single₀ _).map f)) (F.map g)
    (G.map ((W.mapHomologicalComplex upN).map g)) (G.map (M.map g)) (G.map (L.map f))
    ?_ ((unit W).naturality g) ?_ ?_
  · exact (F.map_comp _ _).symm.trans ((congrArg F.map h.symm).trans (F.map_comp _ _))
  · exact (G.map_comp _ _).symm.trans ((congrArg G.map (nl f g h)).trans (G.map_comp _ _))
  · exact (G.map_comp _ _).symm.trans ((congrArg G.map (nr f g h)).trans (G.map_comp _ _))

end Masullo.ADIV.UncompletedCoefficientComparison.Extension
