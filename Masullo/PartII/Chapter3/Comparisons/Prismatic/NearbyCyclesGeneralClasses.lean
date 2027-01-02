module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralNatural

/-!
# Representatives of cohomology classes after regular reduction

Every class in the reduction of an integral single object is represented
by an integral element, functorially for the purpose of testing its image.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly.ClosedFibre

open CategoryTheory Category Limits CochainComplex HomologicalComplex
open Masullo.ADIV.PrimeComparison

attribute [local instance] HasDerivedCategory.standard

universe u

local notation "S" => CochainComplex.singleFunctor AddCommGrpCat 0

/-- The functor taking derived cohomology of the explicit complex. -/
@[expose] def cohom (n : ℤ) : CochainComplex AddCommGrpCat.{u} ℤ ⥤ AddCommGrpCat.{u} :=
  DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor _ n

/-- The scalar cone on an abelian group in degree zero. -/
@[expose] def red (m : ℕ) : AddCommGrpCat.{u} ⥤ CochainComplex AddCommGrpCat.{u} ℤ :=
  (S) ⋙ FiniteFixed.reduction m

private def atZero : (S) ⋙ cohom.{u} 0 ≅ 𝟭 _ :=
  Functor.isoWhiskerLeft (S) (DerivedCategory.homologyFunctorFactors _ _) ≪≫
    homologyFunctorSingleIso _ (.up ℤ) 0

private theorem offZero (A : AddCommGrpCat.{u}) (n : ℤ) (hn : n ≠ 0) :
    IsZero ((cohom n).obj ((S).obj A)) :=
  (isZero_single_obj_homology (.up ℤ) 0 A n hn).of_iso
    ((DerivedCategory.homologyFunctorFactors _ _).app _)

private theorem mono_single (A : AddCommGrpCat.{u}) (m : ℕ) (hm : Mono (m • 𝟙 A)) (n : ℤ) :
    Mono ((cohom n).map (m • 𝟙 ((S).obj A))) := by
  by_cases hn : n = 0
  · subst n
    have e : (S).map (m • 𝟙 A) = m • 𝟙 ((S).obj A) := by
      rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    rw [← e]
    have h := atZero.hom.naturality (m • 𝟙 A)
    have ht : Mono (((S) ⋙ cohom 0).map (m • 𝟙 A) ≫ atZero.hom.app A) := by
      rw [h]
      exact mono_comp _ (m • 𝟙 A)
    exact mono_of_mono (((S) ⋙ cohom 0).map (m • 𝟙 A)) (atZero.hom.app A)
  · exact ⟨fun _ _ _ => (offZero A n hn).eq_of_tgt _ _⟩

private theorem epi_inr (A : AddCommGrpCat.{u}) (m : ℕ) (hm : Mono (m • 𝟙 A)) (n : ℤ) :
    Epi ((cohom n).map (mappingCone.inr (m • 𝟙 ((S).obj A)))) := by
  let f := m • 𝟙 ((S).obj A)
  have ht := DerivedCategory.mappingCone_triangle_distinguished f
  have h₁ : Mono ((DerivedCategory.homologyFunctor _ (n + 1)).map (DerivedCategory.Q.map f)) :=
    mono_single A m hm (n + 1)
  apply (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff _ ht n (n + 1)).mpr
  exact (cancel_mono (DerivedCategory.Q.map f |> (DerivedCategory.homologyFunctor _ (n + 1)).map)).mp
    ((DerivedCategory.HomologySequence.δ_comp _ ht n (n + 1)).trans zero_comp.symm)

private theorem natural {A B : AddCommGrpCat.{u}} (m : ℕ) (f : A ⟶ B) :
    mappingCone.inr (m • 𝟙 ((S).obj A)) ≫ (red m).map f =
      (S).map f ≫ mappingCone.inr (m • 𝟙 ((S).obj B)) :=
  (mappingCone.triangleMap (m • 𝟙 ((S).obj A)) (m • 𝟙 ((S).obj B)) ((S).map f)
    ((S).map f) (by simp)).comm₂

private theorem natural_apply {A B : AddCommGrpCat.{u}} (m : ℕ) (f : A ⟶ B)
    (n : ℤ) (a : (cohom n).obj ((S).obj A)) :
    (cohom n).map ((red m).map f) ((cohom n).map (mappingCone.inr (m • 𝟙 ((S).obj A))) a) =
      (cohom n).map (mappingCone.inr (m • 𝟙 ((S).obj B))) ((cohom n).map ((S).map f) a) :=
  ConcreteCategory.congr_hom (((cohom n).map_comp _ _).symm.trans
    ((congrArg (cohom n).map (natural m f)).trans ((cohom n).map_comp _ _))) a

/-- A representative detects lifting the class along any square after reduction. -/
theorem represent (A : AddCommGrpCat.{u}) (m : ℕ) (hm : Mono (m • 𝟙 A)) (n : ℤ)
    (y : (cohom n).obj ((red m).obj A)) :
    ∃ t : A, ∀ {B C : AddCommGrpCat.{u}} (f : A ⟶ B) (g : C ⟶ B) (z : C), f t = g z →
      ∃ w, (cohom n).map ((red m).map f) y = (cohom n).map ((red m).map g) w := by
  obtain ⟨a, rfl⟩ := (AddCommGrpCat.epi_iff_surjective _).mp (epi_inr A m hm n) y
  suffices h : ∃ t : A, ∀ {B C : AddCommGrpCat.{u}} (f : A ⟶ B) (g : C ⟶ B) (z : C), f t = g z →
      ∃ b, (cohom n).map ((S).map f) a = (cohom n).map ((S).map g) b by
    obtain ⟨t, ht⟩ := h
    refine ⟨t, fun {B C} f g z e => ?_⟩
    obtain ⟨b, hb⟩ := ht f g z e
    refine ⟨(cohom n).map (mappingCone.inr (m • 𝟙 ((S).obj C))) b, ?_⟩
    exact (natural_apply m f n a).trans ((congrArg
      ((cohom n).map (mappingCone.inr (m • 𝟙 ((S).obj B)))) hb).trans (natural_apply m g n b).symm)
  by_cases hn : n = 0
  · subst n
    refine ⟨atZero.hom.app A a, fun {B C} f g z e => ⟨atZero.inv.app C z, ?_⟩⟩
    apply (AddCommGrpCat.mono_iff_injective _).mp (inferInstance : Mono (atZero.hom.app B))
    refine (ConcreteCategory.congr_hom (atZero.hom.naturality f) a).trans (e.trans ?_)
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (atZero.hom.naturality g) (atZero.inv.app C z)).symm
    exact congrArg g (ConcreteCategory.congr_hom (atZero.inv_hom_id_app C) z).symm
  · exact ⟨0, fun {B C} _ _ _ _ => ⟨0, (AddCommGrpCat.subsingleton_of_isZero (offZero B n hn)).elim _ _⟩⟩

end Masullo.Foundations.PrismaticSite.NearbyAssembly.ClosedFibre
