module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesComparison_LocalCech

/-!
# Semilinear sections of sheaves on a chart with a nerve

Complete, Theorem II.3.8.4.1, p. 211. Let `C` index the tests of a chart in a site `B`, and let `N`
be a nerve in `C`. We combine the alternating complex of the nerve with the comparison of total
complexes. The derived value of an exact functor of compatible families, with its semilinear
endomorphism, is the alternating complex of the values of the sheaf on the nerve.
-/

attribute [local instance] HasDerivedCategory.standard

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Simplicial AlgebraicTopology Opposite
open ComplexShape HomologicalComplex

universe u

namespace Masullo.Foundations.PrismaticSite.NearbyCech

open Masullo.ADIV.PrimeComparison.ChaoticNerve NearbyTotal

variable {B : Type (u + 1)} [SmallCategory B] (K : GrothendieckTopology B)
  {C : Type (u + 1)} [SmallCategory C] (j : C ⥤ Bᵒᵖ) (N : SimplexCategory ⥤ C)
  {R : Type (u + 1)} [CommRing R]
  (L : ModuleCat.{u + 1} R ⥤ AddCommGrpCat.{u + 1}) [L.Additive]

variable (R) in
/-- The values of a sheaf on the tests of the chart. -/
@[expose] def chartDiagram : Sheaf K (ModuleCat.{u + 1} R) ⥤ C ⥤ ModuleCat.{u + 1} R :=
  sheafToPresheaf K _ ⋙ (Functor.whiskeringLeft _ _ _).obj j

instance instChartDiagramAdditive : (chartDiagram K j R).Additive where
  map_add := by intros; rfl

/-- Apply `L` to the compatible families of a sheaf on the chart. -/
@[expose] def chartFamilies : Sheaf K (ModuleCat.{u + 1} R) ⥤ AddCommGrpCat.{u + 1} :=
  chartDiagram K j R ⋙ familySections L

/-- The alternating complex of a sheaf on the nerve, in integer degrees. -/
@[expose] def chartCochains : Sheaf K (ModuleCat.{u + 1} R) ⥤ CochainComplex AddCommGrpCat.{u + 1} ℤ :=
  chartDiagram K j R ⋙ nerveCochains N L ⋙ embeddingUpNat.extendFunctor _

instance instChartFamiliesAdditive : (chartFamilies K j L).Additive := by
  unfold chartFamilies
  infer_instance

instance instChartCochainsAdditive : (chartCochains K j N L).Additive := by
  have : (embeddingUpNat.extendFunctor AddCommGrpCat.{u + 1}).Additive := inferInstance
  unfold chartCochains
  infer_instance

theorem chartCochains_neg (M : Sheaf K (ModuleCat.{u + 1} R)) (i : ℤ) (hi : i < 0) :
    IsZero (((chartCochains K j N L).obj M).X i) :=
  isZero_extend_X _ embeddingUpNat i fun n => by change (n : ℤ) ≠ i; omega

/-- The augmentation by the compatible families. -/
@[expose] def chartAugmentation :
    chartFamilies K j L ⋙ single _ (.up ℤ) 0 ⟶ chartCochains K j N L :=
  Functor.whiskerLeft (chartDiagram K j R)
    (Functor.whiskerLeft (familySections L) (singleExtend _).inv ≫
      Functor.whiskerRight (familyAugmentation N L) (embeddingUpNat.extendFunctor _))

variable {N}

theorem quasiIso_chartAugmentation [L.PreservesHomology] (hN : IsNerve N)
    (M : Sheaf K (ModuleCat.{u + 1} R)) (hM : Injective ((chartDiagram K j R).obj M)) :
    QuasiIso ((chartAugmentation K j N L).app M) := by
  have h := quasiIso_familyAugmentation L hN _ hM
  have h' : QuasiIso (extendMap ((familyAugmentation N L).app ((chartDiagram K j R).obj M))
      embeddingUpNat) := (quasiIso_extendMap_iff _ _).mpr h
  exact quasiIso_comp (hφ' := h') ((singleExtend _).inv.app _) _

variable (N)

private def evalExtend (E : Type*) [Category* E] [Abelian E] (n : ℕ) :
    embeddingUpNat.extendFunctor E ⋙ HomologicalComplex.eval E (.up ℤ) (n : ℤ) ≅
      HomologicalComplex.eval E (.up ℕ) n :=
  NatIso.ofComponents (fun K ↦ K.extendXIso embeddingUpNat (i := n) rfl) (fun {K L} f ↦ by
    change (extendMap f embeddingUpNat).f (n : ℤ) ≫ _ = _ ≫ f.f n
    refine (congrArg (· ≫ _) (extendMap_f f embeddingUpNat (i := n) (i' := (n : ℤ)) rfl)).trans ?_
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- The values of a sheaf on one test of the chart. -/
@[expose] def chartValue (c : C) : Sheaf K (ModuleCat.{u + 1} R) ⥤ ModuleCat.{u + 1} R :=
  chartDiagram K j R ⋙ (evaluation _ _).obj c

instance instChartValueAdditive (c : C) : (chartValue (R := R) K j c).Additive where
  map_add := by intros; rfl

/-- Each column of the double complex is the value on one test. -/
theorem quasiIso_chartColumn [L.PreservesHomology]
    {X Y : CochainComplex (Sheaf K (ModuleCat.{u + 1} R)) ℕ}
    (f : X ⟶ Y) (hf : ∀ c, QuasiIso (((chartValue K j c).mapHomologicalComplex (.up ℕ)).map f))
    (i : ℤ) : QuasiIso (((chartCochains K j N L ⋙ HomologicalComplex.eval _ (.up ℤ) i).mapHomologicalComplex
      (.up ℕ)).map f) := by
  by_cases hi : i < 0
  · have hz (M : CochainComplex (Sheaf K (ModuleCat.{u + 1} R)) ℕ) : IsZero
        (((chartCochains K j N L ⋙ HomologicalComplex.eval _ (.up ℤ) i).mapHomologicalComplex
          (.up ℕ)).obj M) := by
      rw [IsZero.iff_id_eq_zero]
      ext n : 1
      exact (chartCochains_neg K j N L (M.X n) i hi).eq_of_src _ _
    have : IsIso (((chartCochains K j N L ⋙ HomologicalComplex.eval _ (.up ℤ) i).mapHomologicalComplex
        (.up ℕ)).map f) := (hz X).isIso (hz Y) _
    infer_instance
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hi)
  let a : chartCochains K j N L ⋙ HomologicalComplex.eval _ (.up ℤ) (n : ℤ) ≅
      chartValue K j (N.obj ⦋n⦌) ⋙ L :=
    Functor.isoWhiskerLeft (chartDiagram K j R ⋙ nerveCochains N L) (evalExtend _ n)
  let b := NatIso.mapHomologicalComplex a (.up ℕ)
  have h := hf (N.obj ⦋n⦌)
  have h' : QuasiIso (((chartValue K j (N.obj ⦋n⦌) ⋙ L).mapHomologicalComplex (.up ℕ)).map f) := by
    change QuasiIso ((L.mapHomologicalComplex (.up ℕ)).map
      (((chartValue K j (N.obj ⦋n⦌)).mapHomologicalComplex (.up ℕ)).map f))
    exact quasiIso_map_of_preservesHomology _ _
  refine (quasiIso_iff_comp_right _ (b.hom.app _)).mp ?_
  rw [b.hom.naturality]
  exact (quasiIso_iff_comp_left (b.hom.app _) _).mpr h'

section Twist

variable (σ : R →+* R) {L} (t : ModuleCat.restrictScalars.{u + 1} σ ⋙ L ⟶ L)

/-- The semilinear action on compatible families of a twisted sheaf. -/
@[expose] def chartUntwist :
    sheafCompose K (ModuleCat.restrictScalars.{u + 1} σ) ⋙ chartFamilies K j L ⟶ chartFamilies K j L :=
  Functor.whiskerLeft (chartDiagram K j R) (familyUntwist σ t)

/-- The semilinear action on the alternating complex of a twisted sheaf. -/
@[expose] def chartCochainUntwist :
    sheafCompose K (ModuleCat.restrictScalars.{u + 1} σ) ⋙ chartCochains K j N L ⟶
      chartCochains K j N L :=
  Functor.whiskerLeft (chartDiagram K j R)
    (Functor.whiskerRight (cochainUntwist N σ t) (embeddingUpNat.extendFunctor _))

theorem chartAugmentation_untwist (M : Sheaf K (ModuleCat.{u + 1} R)) :
    (chartAugmentation K j N L).app ((sheafCompose K (ModuleCat.restrictScalars.{u + 1} σ)).obj M) ≫
        (chartCochainUntwist K j N σ t).app M =
      (single _ (.up ℤ) 0).map ((chartUntwist K j σ t).app M) ≫ (chartAugmentation K j N L).app M := by
  let D := (chartDiagram K j R).obj M
  have h := congrArg (embeddingUpNat.extendFunctor AddCommGrpCat.{u + 1}).map
    (familyAugmentation_untwist (N := N) σ t D)
  rw [Functor.map_comp, Functor.map_comp] at h
  have n := (singleExtend AddCommGrpCat.{u + 1}).inv.naturality ((familyUntwist σ t).app D)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) n.symm).trans (Category.assoc _ _ _))

end Twist

end Masullo.Foundations.PrismaticSite.NearbyCech
