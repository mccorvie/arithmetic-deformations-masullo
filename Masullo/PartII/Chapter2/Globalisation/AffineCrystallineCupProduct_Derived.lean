module

public import Masullo.PartII.Chapter2.Globalisation.AffineCrystallineCupProduct_Cofree
import StacksFrontier.Algebra.Homology.Embedding.ExtendMapQuasiIso
import StacksFrontier.Algebra.Homology.DerivedCategory.DerivedSquareMapResolution

/-! # The map from the value on a resolution to the derived functor

Complete, Theorem II.2.3.2.1, pp. 166–167. For a resolution `X → K` in nonnegative degrees and a
functor `T` we define the canonical map `T(K) → RT(X)`. It is natural in `K`, and invertible as soon
as `K` maps to an injective resolution of `X` by a map whose image under `T` is a
quasi-isomorphism.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2.AffineCup

open CategoryTheory CategoryTheory.Limits HomologicalComplex

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

universe w u v u₁

variable {A : Type u} [Category.{v} A] [Abelian A] [EnoughInjectives A]
  {S : Type u₁} [CommRing S] (T : A ⥤ ModuleCat.{w} S) [T.Additive]
  {X : A} {K L : CochainComplex A ℕ}

/-- A resolution as a map of complexes in all integral degrees. -/
@[expose] def extendedMap (ι : (CochainComplex.single₀ A).obj X ⟶ K) :
    (CochainComplex.singleFunctor A 0).obj X ⟶ K.extend ComplexShape.embeddingUpNat :=
  (extendSingleIso ComplexShape.embeddingUpNat X 0 0 (by simp)).inv ≫
    (ComplexShape.embeddingUpNat.extendFunctor A).map ι

theorem extendedMap_quasiIso (ι : (CochainComplex.single₀ A).obj X ⟶ K) (hι : QuasiIso ι) :
    QuasiIso (extendedMap ι) := by
  have : QuasiIso ((ComplexShape.embeddingUpNat.extendFunctor A).map ι) :=
    (quasiIso_extendMap_iff ι ComplexShape.embeddingUpNat).2 hι
  exact quasiIso_comp _ _

/-- A resolution `X → K` as a map in the derived category. -/
@[expose] def resolutionArrow (ι : (CochainComplex.single₀ A).obj X ⟶ K) :
    (DerivedCategory.Plus.singleFunctor A 0).obj X ⟶ DerivedCategory.Plus.Qh.obj
      ((HomotopyCategory.Plus.quotient A).obj ⟨_, extend_plus K⟩) :=
  DerivedCategory.Plus.qhHomMk X (extend_plus K) (extendedMap ι)

theorem resolutionArrow_isIso (ι : (CochainComplex.single₀ A).obj X ⟶ K) (hι : QuasiIso ι) :
    IsIso (resolutionArrow ι) := by
  have h : IsIso (DerivedCategory.Plus.Qh.map (HomotopyCategory.Plus.quotientHomMk
      (CochainComplex.plus_singleFunctor_obj X) (extend_plus K) (extendedMap ι))) :=
    Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso A) _
      ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 (extendedMap_quasiIso ι hι))
  exact IsIso.comp_isIso' inferInstance h

/-- The derived functor applied to a resolution. -/
@[expose] def derivedArrow (ι : (CochainComplex.single₀ A).obj X ⟶ K) :
    DerivedCategory.Plus.ι.obj (T.rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor A 0).obj X)) ⟶
      DerivedCategory.Plus.ι.obj (T.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Qh.obj
        ((HomotopyCategory.Plus.quotient A).obj ⟨_, extend_plus K⟩))) :=
  DerivedCategory.Plus.ι.map (T.rightDerivedFunctorPlus.map (resolutionArrow ι))

theorem derivedArrow_isIso (ι : (CochainComplex.single₀ A).obj X ⟶ K) (hι : QuasiIso ι) :
    IsIso (derivedArrow T ι) := by
  have := resolutionArrow_isIso ι hι
  exact inferInstanceAs (IsIso (DerivedCategory.Plus.ι.map (T.rightDerivedFunctorPlus.map _)))

/-- The value of the functor on a complex maps to the derived functor. -/
@[expose] def valueArrow (K : CochainComplex A ℕ) :
    representedBy.obj ((T.mapHomologicalComplex (.up ℕ)).obj K) ⟶
      DerivedCategory.Plus.ι.obj (T.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Qh.obj
        ((HomotopyCategory.Plus.quotient A).obj ⟨_, extend_plus K⟩))) :=
  DerivedCategory.Q.map (mapHomologicalComplexExtendIso T K ComplexShape.embeddingUpNat).hom ≫
    T.mapHomologicalComplexDerivedUnit (extend_plus K)

/-- The canonical map `T(K) → RT(X)` for a resolution `X → K`. -/
@[expose] def toDerived (ι : (CochainComplex.single₀ A).obj X ⟶ K) (hι : QuasiIso ι) :
    representedBy.obj ((T.mapHomologicalComplex (.up ℕ)).obj K) ⟶
      DerivedCategory.Plus.ι.obj (T.rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor A 0).obj X)) :=
  have := derivedArrow_isIso T ι hι
  valueArrow T K ≫ inv (derivedArrow T ι)

theorem toDerived_comp (ι : (CochainComplex.single₀ A).obj X ⟶ K) (hι : QuasiIso ι) :
    toDerived T ι hι ≫ derivedArrow T ι = valueArrow T K := by
  have := derivedArrow_isIso T ι hι
  exact (Category.assoc _ _ _).trans
    ((congrArg (valueArrow T K ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _))

private theorem valueArrow_naturality (ρ : K ⟶ L) :
    representedBy.map ((T.mapHomologicalComplex (.up ℕ)).map ρ) ≫ valueArrow T L =
      valueArrow T K ≫ DerivedCategory.Plus.ι.map (T.rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Qh.map (HomotopyCategory.Plus.quotientHomMk (extend_plus K)
          (extend_plus L) (extendMap ρ ComplexShape.embeddingUpNat)))) := by
  have h₁ := T.mapHomologicalComplexDerivedUnit_naturality (extend_plus K) (extend_plus L)
    (extendMap ρ ComplexShape.embeddingUpNat)
  have h₂ : extendMap ((T.mapHomologicalComplex (.up ℕ)).map ρ) ComplexShape.embeddingUpNat ≫
      (mapHomologicalComplexExtendIso T L ComplexShape.embeddingUpNat).hom =
      (mapHomologicalComplexExtendIso T K ComplexShape.embeddingUpNat).hom ≫
        (T.mapHomologicalComplex (.up ℤ)).map (extendMap ρ ComplexShape.embeddingUpNat) := by
    rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
    exact (mapHomologicalComplexExtendIso_inv_naturality T K ρ ComplexShape.embeddingUpNat).symm
  have h₃ := congrArg DerivedCategory.Q.map h₂
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at h₃
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₃).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
  exact (Category.assoc _ _ _).symm

private theorem derivedArrow_comp (ι : (CochainComplex.single₀ A).obj X ⟶ K) (ρ : K ⟶ L) :
    derivedArrow T ι ≫ DerivedCategory.Plus.ι.map (T.rightDerivedFunctorPlus.map
        (DerivedCategory.Plus.Qh.map (HomotopyCategory.Plus.quotientHomMk (extend_plus K)
          (extend_plus L) (extendMap ρ ComplexShape.embeddingUpNat)))) =
      derivedArrow T (ι ≫ ρ) := by
  have h : extendedMap ι ≫ extendMap ρ ComplexShape.embeddingUpNat = extendedMap (ι ≫ ρ) :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((ComplexShape.embeddingUpNat.extendFunctor A).map_comp ι ρ).symm)
  have h' := (DerivedCategory.Plus.qhHomMk_comp X (extend_plus K) (extend_plus L)
    (extendedMap ι) (extendMap ρ ComplexShape.embeddingUpNat)).trans
      (congrArg (DerivedCategory.Plus.qhHomMk X (extend_plus L)) h)
  refine (DerivedCategory.Plus.ι.map_comp _ _).symm.trans (congrArg _ ?_)
  exact (T.rightDerivedFunctorPlus.map_comp _ _).symm.trans (congrArg _ h')

/-- The canonical map is natural in the resolution. -/
theorem toDerived_naturality (ι : (CochainComplex.single₀ A).obj X ⟶ K) (hι : QuasiIso ι)
    (κ : (CochainComplex.single₀ A).obj X ⟶ L) (hκ : QuasiIso κ) (ρ : K ⟶ L) (h : ι ≫ ρ = κ) :
    representedBy.map ((T.mapHomologicalComplex (.up ℕ)).map ρ) ≫ toDerived T κ hκ =
      toDerived T ι hι := by
  subst h
  have := derivedArrow_isIso T (ι ≫ ρ) hκ
  have h₁ := derivedArrow_comp T ι ρ
  refine (cancel_mono (derivedArrow T (ι ≫ ρ))).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (toDerived_comp T _ hκ)).trans ?_)
  refine (valueArrow_naturality T ρ).trans ?_
  refine (congrArg (· ≫ _) (toDerived_comp T ι hι).symm).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₁)

/-- The canonical map of an injective resolution is invertible. -/
theorem toDerived_isIso_of_injective (κ : (CochainComplex.single₀ A).obj X ⟶ L) (hκ : QuasiIso κ)
    (hL : ∀ n, Injective (L.X n)) : IsIso (toDerived T κ hκ) := by
  let I : InjectiveResolution X := { cocomplex := L, injective := hL, ι := κ, quasiIso := hκ }
  have hinj (n : ℤ) : Injective ((L.extend ComplexShape.embeddingUpNat).X n) :=
    inferInstanceAs (Injective (I.cochainComplex.X n))
  have hu : IsIso (T.rightDerivedFunctorPlusUnith.app
      ((HomotopyCategory.Plus.quotient A).obj ⟨_, extend_plus L⟩)) :=
    Functor.isIso_rightDerivedFunctorPlusUnit_app_of_rightAcyclic T
      ((HomotopyCategory.Plus.quotient A).obj ⟨_, extend_plus L⟩)
      (fun n => T.rightAcyclic_of_injective _)
  have h₁ : IsIso (T.mapHomologicalComplexDerivedUnit (extend_plus L)) :=
    inferInstanceAs (IsIso ((T.mapHomologicalComplexQhIso (extend_plus L)).inv ≫
      DerivedCategory.Plus.ι.map (T.rightDerivedFunctorPlusUnith.app
        ((HomotopyCategory.Plus.quotient A).obj ⟨_, extend_plus L⟩))))
  have h₂ : IsIso (valueArrow T L) := IsIso.comp_isIso' (DerivedCategory.Q.mapIso
    (mapHomologicalComplexExtendIso T L ComplexShape.embeddingUpNat)).isIso_hom h₁
  have := derivedArrow_isIso T κ hκ
  exact IsIso.comp_isIso' h₂ inferInstance

/-- The canonical map is invertible if the complex compares with an injective resolution. -/
theorem toDerived_isIso (ι : (CochainComplex.single₀ A).obj X ⟶ K) (hι : QuasiIso ι)
    (κ : (CochainComplex.single₀ A).obj X ⟶ L) (hκ : QuasiIso κ) (hL : ∀ n, Injective (L.X n))
    (ρ : K ⟶ L) (h : ι ≫ ρ = κ)
    (hρ : QuasiIso ((T.mapHomologicalComplex (.up ℕ)).map ρ)) : IsIso (toDerived T ι hι) := by
  have h₁ := toDerived_isIso_of_injective T κ hκ hL
  have h₂ : QuasiIso (extendMap ((T.mapHomologicalComplex (.up ℕ)).map ρ)
      ComplexShape.embeddingUpNat) := (quasiIso_extendMap_iff _ _).2 hρ
  have h₃ : IsIso (representedBy.map ((T.mapHomologicalComplex (.up ℕ)).map ρ)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 h₂
  exact toDerived_naturality T ι hι κ hκ ρ h ▸ IsIso.comp_isIso' h₃ h₁

end Masullo.PartII.Chapter2.AffineCup
