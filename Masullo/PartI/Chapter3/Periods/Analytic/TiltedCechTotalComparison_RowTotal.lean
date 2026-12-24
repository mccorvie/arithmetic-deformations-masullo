module

public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_Quadrant
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Masullo.PartI.Chapter3.Periods.Analytic.TiltedCechTotalComparison_RowTotal_Imports

/-!
# Totalization and rowwise quasi-isomorphisms

The two extensions by zero commute with evaluation in nonnegative
degrees. Apply the first-quadrant comparison theorem to the flips.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.TiltedCech

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape
open StacksDraft.TotalComplexQuasiIso StacksDraft.TotalRowComparison
open DerivedCategory

attribute [local instance] HasDerivedCategory.standard

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "B" => HomologicalComplex₂ Ab₁ (up ℕ) (up ℕ)
local notation "E" => embeddingUpNat
local notation "V" => Functor.mapHomologicalComplex (embeddingUpNat.extendFunctor Ab₁) (up ℕ)

section

variable (Z : B)

private theorem hneg (p : ℤ) (h : p < 0) : IsZero ((extendBoth.obj Z).X p) :=
  ((V).obj Z).isZero_extend_X E p (fun n => by change (n : ℤ) ≠ p; omega)

private theorem vneg (p q : ℤ) (h : q < 0) : IsZero (((extendBoth.obj Z).X p).X q) := by
  by_cases hp : p < 0
  · exact (eval _ _ q).map_isZero (hneg Z p hp)
  have e : embeddingUpNat.f p.toNat = p := Int.toNat_of_nonneg (by omega)
  exact ((Z.X p.toNat).isZero_extend_X E q (fun n => by change (n : ℤ) ≠ q; omega)).of_iso
    ((eval _ _ q).mapIso (((V).obj Z).extendXIso E e))

private theorem row_extend {Z Z' : B} (g : Z ⟶ Z') (q : ℤ) (n : ℕ)
    (e : embeddingUpNat.f n = q)
    (h : QuasiIso (((eval _ _ n).mapHomologicalComplex (.up ℕ)).map g)) :
    QuasiIso (((eval _ _ q).mapHomologicalComplex (.up ℤ)).map (extendBoth.map g)) := by
  let G := eval Ab₁ (.up ℤ) q
  let i := NatIso.mapHomologicalComplex (embeddingUpNat.extendFunctorCompEvalIso Ab₁ e) (.up ℕ)
  have h' : QuasiIso ((G.mapHomologicalComplex (.up ℕ)).map ((V).map g)) :=
    (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (i.app Z) (i.app Z')
      (i.hom.naturality g).symm)).mpr h
  exact (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (mapHomologicalComplexExtendIso G ((V).obj Z) E).symm
      (mapHomologicalComplexExtendIso G ((V).obj Z') E).symm
      (mapHomologicalComplexExtendIso_inv_naturality G _ ((V).map g) E).symm)).mpr
    ((quasiIso_extendMap_iff _ _).mpr h')

end

/-- A quasi-isomorphism in each row gives an isomorphism after totalization
and localization. -/
def rowTotalIso {Z Z' : B} (g : Z ⟶ Z')
    (h : ∀ n, QuasiIso (((eval _ _ n).mapHomologicalComplex (.up ℕ)).map g)) :
    Q.obj (totalize.obj Z) ≅ Q.obj (totalize.obj Z') := by
  have hi : ∀ q, QuasiIso ((flipMap (extendBoth.map g)).f q) := by
    intro q
    by_cases hq : q < 0
    · have hz (K : B) : IsZero ((extendBoth.obj K).flip.X q) :=
        StacksDraft.TotalDegeneration.isZero_flip_X_of_neg _ (vneg K) _ hq
      have := (hz Z).isIso (hz Z') ((flipMap (extendBoth.map g)).f q)
      infer_instance
    · exact row_extend g q q.toNat (Int.toNat_of_nonneg (by omega)) (h _)
  have := quasiIso_total_map_flip (extendBoth.map g) (vneg Z) (hneg Z) (vneg Z') (hneg Z') hi
  exact Q.mapIso ((extendBoth.obj Z).totalFlipIso (.up ℤ)).symm ≪≫
    asIso (Q.map (HomologicalComplex₂.total.map (flipMap
      (extendBoth.map g)) (.up ℤ))) ≪≫ Q.mapIso ((extendBoth.obj Z').totalFlipIso (.up ℤ))

/-- Totalization of the zeroth column recovers its cochain complex. -/
def columnTotalIso (K : CochainComplex Ab₁ ℕ) :
    totalize.obj ((CochainComplex.single₀ _).obj K) ≅ K.extend E := by
  let i := (singleMapHomologicalComplex (embeddingUpNat.extendFunctor Ab₁) (.up ℕ) 0).app K
  let j := (embeddingUpNat.extendFunctor _).mapIso i ≪≫
    extendSingleIso E (K.extend E) 0 0 rfl
  have := isIso_totalSingleColumnUnit (K.extend E) 0
  exact (HomologicalComplex₂.totalFunctor _ _ _ (.up ℤ)).mapIso j ≪≫
    (asIso (totalSingleColumnUnit (K.extend E) 0)).symm ≪≫
    (shiftFunctorZero' _ (- (0 : ℤ)) (by simp)).app _

/-- The inclusion of the zeroth row computes the total complex if
every other row vanishes. -/
def rowZeroTotalIso (Z : B) (h : ∀ p q, q ≠ 0 → IsZero ((Z.X p).X q)) :
    Q.obj ((((eval _ _ 0).mapHomologicalComplex (.up ℕ)).obj Z).extend E) ≅
      Q.obj (totalize.obj Z) := by
  have hz (p q : ℤ) (hq : q ≠ 0) : IsZero (((extendBoth.obj Z).X p).X q) := by
    by_cases hp : p < 0
    · exact (eval _ _ q).map_isZero (hneg Z p hp)
    by_cases hn : q < 0
    · exact vneg Z p q hn
    have ep : embeddingUpNat.f p.toNat = p := Int.toNat_of_nonneg (by omega)
    have eq : embeddingUpNat.f q.toNat = q := Int.toNat_of_nonneg (by omega)
    exact ((h _ _ (show q.toNat ≠ 0 by omega)).of_iso
      ((Z.X p.toNat).extendXIso E eq)).of_iso
        ((eval _ _ q).mapIso (((V).obj Z).extendXIso E ep))
  have he (p q : ℤ) (hq : q ≠ 0) : ((extendBoth.obj Z).X p).ExactAt q :=
    (exactAt_iff_isZero_homology _ _).mpr
      (IsZero.of_epi (homologyπ _ _) (IsZero.of_mono (iCycles _ _) (hz _ _ hq)))
  have hd (p : ℤ) : ((extendBoth.obj Z).X p).d 0 1 = 0 := (hz p 1 one_ne_zero).eq_of_tgt _ _
  let fin := diagonalFinite_of_bounded _ 0 (vneg Z) (hneg Z)
  have := quasiIso_rowZeroTotalMap _ fin (vneg Z) he hd
  let j := asIso (Q.map (rowZeroTotalMap _ fin (vneg Z) he hd))
  let i := NatIso.mapHomologicalComplex
    (embeddingUpNat.extendFunctorCompEvalIso Ab₁ (i := 0) (i' := 0) rfl) (.up ℕ)
  exact Q.mapIso ((embeddingUpNat.extendFunctor _).mapIso (i.app Z).symm ≪≫
    mapHomologicalComplexExtendIso (eval _ _ (0 : ℤ)) ((V).obj Z) E) ≪≫
      j

end Masullo.Foundations.PrismaticSite.AOmega.TiltedCech
