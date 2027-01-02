module
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_HDescentCompare
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_HDescentSections
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.TorsionInjective

/-! Paper: Complete Theorem I.3.5.3.2, p. 103. Descent along h coverings for finite étale
coefficients over a fixed base scheme. -/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.Support
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open Generic Stacks.ComparingTopologies
open scoped Simplicial
universe u
variable (B : BigHSite.{u}) (X : B.Schemes)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The integral resolution on étale sheaves over `X`. -/
@[expose] public def restricted : CochainComplex (Sheaf (coarseTop B X) AddCommGrpCat.{u+1}) ℕ :=
  ((slicedRestriction (hAssociatedBigEtaleSite B) X).mapHomologicalComplex (.up ℕ)).obj
    integers.cocomplex

private theorem divisible (m : ℕ) [NeZero m] (V : (Over X)ᵒᵖ) :
    TorsionTotal.Divisible m ((sect (restricted B X)).obj V) := fun n ↦
  TorsionTotal.epi_sections.{_,_,u+1} Scheme.etaleTopology m (NeZero.ne m)
      (integers.cocomplex.X n) ((slice (hAssociatedBigEtaleSite B) X).obj V.unop)

private theorem fine_descent (J : CochainComplex (Sheaf (fineTop B X) AddCommGrpCat.{u+1}) ℕ)
    [hJ : ∀ n, Injective (J.X n)]
    {D : SimplexCategory ⥤ (Over X)ᵒᵖ} {U : Over X}
    {a : (Functor.const SimplexCategory).obj (op U) ⟶ D} (ha : IsCech D a)
    (hc : Sieve.generate (Presieve.singleton (a.app ⦋0⦌).unop) ∈ fineTop B X U) :
    QuasiIso (totalAugmentation (cechAug a (sect J))) :=
  cech_injective ha hc J

section Change
variable {C : Type (u+1)} [Category.{u} C] {T T' : GrothendieckTopology C}
  [HasSheafify T AddCommGrpCat.{u+1}] [HasSheafify T' AddCommGrpCat.{u+1}]
  (G : Sheaf T AddCommGrpCat.{u+1} ⥤ Sheaf T' AddCommGrpCat.{u+1}) [G.Additive]
  (i : G ⋙ sheafToPresheaf T' AddCommGrpCat.{u+1} ≅ sheafToPresheaf T AddCommGrpCat.{u+1})

private def sectChange (K : CochainComplex (Sheaf T AddCommGrpCat.{u+1}) ℕ) :
    sect ((G.mapHomologicalComplex (.up ℕ)).obj K) ⟶ sect K where
  app U :=
    { f := fun n ↦ (i.hom.app (K.X n)).app U
      comm' := fun n k _ ↦ (NatTrans.congr_app (i.hom.naturality (K.d n k)) U).symm }
  naturality _ _ g := HomologicalComplex.hom_ext _ _ fun n ↦ (i.hom.app (K.X n)).naturality g

private theorem sectChange_quasi (K : CochainComplex (Sheaf T AddCommGrpCat.{u+1}) ℕ)
    (U : Cᵒᵖ) : QuasiIso ((sectChange G i K).app U) := by
  have (n : ℕ) : IsIso (((sectChange G i K).app U).f n) :=
    inferInstanceAs (IsIso ((i.hom.app (K.X n)).app U))
  have : IsIso ((sectChange G i K).app U) := HomologicalComplex.Hom.isIso_of_components _
  infer_instance
end Change

private def coarsenIso : coarsen B X ⋙ sheafToPresheaf (coarseTop B X) AddCommGrpCat.{u+1} ≅
    sheafToPresheaf (fineTop B X) AddCommGrpCat.{u+1} :=
  NatIso.ofComponents (fun _ ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _)
    fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
    fun _ ↦ NatTrans.ext (funext fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Torsion sections of the integral étale resolution
satisfy Čech descent along coverings for the h topology. -/
public theorem cech_slice (m : ℕ) [NeZero m] {D : SimplexCategory ⥤ (Over X)ᵒᵖ} {U : Over X}
    {a : (Functor.const SimplexCategory).obj (op U) ⟶ D} (ha : IsCech D a)
    (hc : Sieve.generate (Presieve.singleton (a.app ⦋0⦌).unop) ∈ fineTop B X U) :
    QuasiIso (totalAugmentation (cechAug a (sect (restricted B X) ⋙ TorsionTotal.part m _))) := by
  obtain ⟨J, hJ, F, k, r, e, he, hs⟩ := exists_compare B X m
  obtain ⟨s, h⟩ := exists_torsionMap m k r e he hs (divisible B X m)
  exact cech_transfer a s h (cech_transfer a (sectChange _ (coarsenIso B X) J)
    (sectChange_quasi _ (coarsenIso B X) J) (fine_descent B X J ha hc))
end Masullo.Complete.BettiLattices.FormalGluing.Support
