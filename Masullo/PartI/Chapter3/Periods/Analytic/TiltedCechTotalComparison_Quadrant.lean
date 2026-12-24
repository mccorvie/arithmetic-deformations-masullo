module

public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Filtration
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Category.Grp.Abelian

/-!
# Totalization of nonnegative double complexes
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.TiltedCech

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape


/-- Extend a first-quadrant double complex by zero in both directions. -/
@[expose] def extendBoth :
    HomologicalComplex₂ AddCommGrpCat.{1} (.up ℕ) (.up ℕ) ⥤
    HomologicalComplex₂ AddCommGrpCat.{1} (.up ℤ) (.up ℤ) :=
  (embeddingUpNat.extendFunctor _).mapHomologicalComplex (.up ℕ) ⋙
    embeddingUpNat.extendFunctor _

/-- Totalization with integer indexing. -/
@[expose] def totalize :
    HomologicalComplex₂ AddCommGrpCat.{1} (.up ℕ) (.up ℕ) ⥤ CochainComplex AddCommGrpCat.{1} ℤ :=
  extendBoth ⋙ HomologicalComplex₂.totalFunctor _ _ _ (.up ℤ)

section

private theorem negative {C : Type*} [Category* C] [Abelian C]
    (K : CochainComplex C ℕ) (i : ℤ) (hi : i < 0) :
    IsZero ((K.extend embeddingUpNat).X i) :=
  K.isZero_extend_X embeddingUpNat i (fun n => by change (n : ℤ) ≠ i; omega)

private theorem vertical_zero {K : CochainComplex AddCommGrpCat.{1} ℕ}
    (f : K ⟶ K) (h : ∀ i, homologyMap f i = 0) (i : ℤ) :
    homologyMap (extendMap f embeddingUpNat) i = 0 := by
  by_cases hi : i < 0
  · exact (IsZero.of_epi (homologyπ _ _) (IsZero.of_mono (iCycles _ _) (negative K i hi))).eq_of_src _ _
  have e : embeddingUpNat.f i.toNat = i := Int.toNat_of_nonneg (by omega)
  rw [← cancel_mono (K.extendHomologyIso embeddingUpNat e).hom, zero_comp,
    extendHomologyIso_hom_naturality, h, comp_zero]

end

/-- The column criterion stated directly on a first-quadrant double complex. -/
theorem totalize_annihilation {Z : HomologicalComplex₂ AddCommGrpCat.{1} (.up ℕ) (.up ℕ)}
    (f : Z ⟶ Z) (hf : ∀ p q, homologyMap (f.f p) q = 0)
    (n : ℤ) (k : ℕ) (hk : n < k) :
    (End.of (homologyMap (totalize.map f) n) ^ k).asHom = 0 := by
  let E := (embeddingUpNat.extendFunctor AddCommGrpCat.{1}).mapHomologicalComplex (.up ℕ)
  have hp : ∀ p, p < 0 → IsZero ((extendBoth.obj Z).X p) := negative (E.obj Z)
  refine total_annihilation (extendBoth.map f) ?_ hp ?_ n k hk
  · intro p q hq
    by_cases h : p < 0
    · exact (HomologicalComplex.eval _ _ q).map_isZero (hp p h)
    have e : embeddingUpNat.f p.toNat = p := Int.toNat_of_nonneg (by omega)
    exact (negative (Z.X p.toNat) q hq).of_iso
      ((HomologicalComplex.eval _ _ q).mapIso ((E.obj Z).extendXIso embeddingUpNat e))
  · intro p q
    by_cases h : p < 0
    · exact ((homologyFunctor _ _ q).map_isZero (hp p h)).eq_of_src _ _
    have e : embeddingUpNat.f p.toNat = p := Int.toNat_of_nonneg (by omega)
    change homologyMap ((extendMap (E.map f) embeddingUpNat).f p) q = 0
    have hz : homologyMap ((E.map f).f p.toNat) q = 0 :=
      vertical_zero (f.f p.toNat) (hf p.toNat) q
    rw [extendMap_f _ _ e, homologyMap_comp, homologyMap_comp, hz, zero_comp, comp_zero]

end Masullo.Foundations.PrismaticSite.AOmega.TiltedCech
