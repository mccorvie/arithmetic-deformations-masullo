module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_CechComparison_Lift
public import Masullo.PartI.Chapter3.Periods.Analytic.ModMuCechDecalageBypass_Augmentation
import StacksFrontier.Homology.TotalComplexTransport

/-!
# Almost comparison of total complexes of cosimplicial complexes

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS §5 and Proposition 9.14. Let `g` be a map of
cosimplicial complexes which vanish in negative degrees, and let `Φ` be an additive functor to modules
which preserves coproducts. If `Φ(g)` is an almost isomorphism modulo `p` in every simplicial degree, then
it is one on the total complexes.

* `almost_cechTotal`: this statement.
* `almost_nerve`: the sections of an injective resolution of a sheaf over a simplicial diagram, at one
  index of the diagram, where the input is the condition `AlmostAt` at every power.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.DerivedCech

open CategoryTheory CategoryTheory.Limits Opposite Simplicial ComplexShape
open ModMuBypass.Coefficient FixedCech ProperPullback
open DerivedCategory (Q)

attribute [local instance] HasDerivedCategory.standard

section Abstract

variable {B : Type 2} [Category.{1} B] [Abelian B] {R : Type 1} [CommRing R]
  (Φ : B ⥤ ModuleCat.{1} R) [Φ.Additive]

/-- The image under `Φ` of the double complex of a cosimplicial complex. -/
private def imageDouble (X : CosimplicialObject (CochainComplex B ℤ)) :
    HomologicalComplex₂ (ModuleCat.{1} R) (up ℤ) (up ℤ) :=
  HomologicalComplex₂.mapBicomplex Φ (cechDouble.obj X)

private def imageDoubleMap {X Y : CosimplicialObject (CochainComplex B ℤ)} (g : X ⟶ Y) :
    imageDouble Φ X ⟶ imageDouble Φ Y :=
  ((Φ.mapHomologicalComplex (up ℤ)).mapHomologicalComplex (up ℤ)).map (cechDouble.map g)

private theorem imageDouble_neg (X : CosimplicialObject (CochainComplex B ℤ)) (u v : ℤ) (hv : v < 0) :
    IsZero (((imageDouble Φ X).X u).X v) :=
  Φ.map_isZero (cechDouble_isZero X u v hv)

private theorem imageDouble_zero (X : CosimplicialObject (CochainComplex B ℤ))
    (hX : ∀ n : ℕ, (X.obj ⦋n⦌).IsStrictlyGE 0) (u : ℤ) (hu : u < 0) :
    IsZero ((imageDouble Φ X).X u) := by
  rw [IsZero.iff_id_eq_zero]
  refine HomologicalComplex.hom_ext _ _ fun v => ?_
  rcases lt_or_ge v 0 with hv | hv
  · exact (imageDouble_neg Φ X u v hv).eq_of_src _ _
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hv
    have := hX n
    exact (Φ.map_isZero (((X.obj ⦋n⦌).isZero_of_isStrictlyGE 0 u hu).of_iso
      (cechDoubleTerm X u n))).eq_of_src _ _

/-- The column of simplicial degree `n`. -/
private def imageColumn (X : CosimplicialObject (CochainComplex B ℤ)) (n : ℕ) :
    ((HomologicalComplex₂.flipFunctor _ (up ℤ) (up ℤ)).obj (imageDouble Φ X)).X (n : ℤ) ≅
      (Φ.mapHomologicalComplex (up ℤ)).obj (X.obj ⦋n⦌) :=
  (Φ.mapHomologicalComplex (up ℤ)).mapIso
    (HomologicalComplex.extendXIso (cechColumns.obj X) embeddingUpNat (i := n) (i' := (n : ℤ)) rfl)

private theorem imageColumn_naturality {X Y : CosimplicialObject (CochainComplex B ℤ)} (g : X ⟶ Y)
    (n : ℕ) : ((HomologicalComplex₂.flipFunctor _ (up ℤ) (up ℤ)).map (imageDoubleMap Φ g)).f (n : ℤ) ≫
      (imageColumn Φ Y n).hom = (imageColumn Φ X n).hom ≫
        (Φ.mapHomologicalComplex (up ℤ)).map (g.app ⦋n⦌) := by
  have h : (HomologicalComplex.extendMap (cechColumns.map g) embeddingUpNat).f (n : ℤ) ≫
      (HomologicalComplex.extendXIso (cechColumns.obj Y) embeddingUpNat (i := n) (i' := (n : ℤ))
        rfl).hom = (HomologicalComplex.extendXIso (cechColumns.obj X) embeddingUpNat (i := n)
          (i' := (n : ℤ)) rfl).hom ≫ g.app ⦋n⦌ := by
    rw [HomologicalComplex.extendMap_f (cechColumns.map g) embeddingUpNat (i := n) (i' := (n : ℤ)) rfl,
      Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  exact ((Φ.mapHomologicalComplex (up ℤ)).map_comp _ _).symm.trans
    ((congrArg (Φ.mapHomologicalComplex (up ℤ)).map h).trans
      ((Φ.mapHomologicalComplex (up ℤ)).map_comp _ _))

variable [∀ X : CosimplicialObject (CochainComplex B ℤ), (cechDouble.obj X).HasTotal (up ℤ)]
  [∀ n : ℤ, PreservesColimitsOfShape
    (Discrete ↥(ComplexShape.π (up ℤ) (up ℤ) (up ℤ) ⁻¹' {n})) Φ]
  (p : ℕ) (a : ℕ → R)

/-- Paper: BMS §5 and Proposition 9.14. A map of cosimplicial complexes in nonnegative degrees which is an
almost isomorphism modulo `p` at every simplex is one on the total complexes. -/
theorem almost_cechTotal (hrec : ∀ n, ∃ b, a n = ((p : R) + b * a (n + 1)) * a (n + 1))
    {X Y : CosimplicialObject (CochainComplex B ℤ)} (g : X ⟶ Y)
    (hX : ∀ n : ℕ, (X.obj ⦋n⦌).IsStrictlyGE 0) (hY : ∀ n : ℕ, (Y.obj ⦋n⦌).IsStrictlyGE 0)
    (h : ∀ n : ℕ, Almost p a (Q.map ((Φ.mapHomologicalComplex (up ℤ)).map (g.app ⦋n⦌)))) :
    Almost p a (Q.map ((Φ.mapHomologicalComplex (up ℤ)).map (cechTotal.map g))) := by
  have key : Almost p a (Q.map (HomologicalComplex₂.total.map (imageDoubleMap Φ g) (up ℤ))) := by
    refine almost_rows p a hrec (imageDoubleMap Φ g) (imageDouble_neg Φ X) (imageDouble_zero Φ X hX)
      (imageDouble_neg Φ Y) (imageDouble_zero Φ Y hY) fun u hu => ?_
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hu
    refine almost_iso p a _ _ (Q.mapIso (imageColumn Φ X n).symm) (Q.mapIso (imageColumn Φ Y n).symm)
      ?_ (h n)
    refine (Q.map_comp _ _).symm.trans ((congrArg Q.map ?_).trans (Q.map_comp _ _))
    exact ((Iso.eq_inv_comp _).mpr ((Category.assoc _ _ _).symm.trans
      ((Iso.comp_inv_eq _).mpr (imageColumn_naturality Φ g n).symm)))
  refine almost_iso p a _ _ (Q.mapIso (HomologicalComplex₂.totalIso Φ (cechDouble.obj X)))
    (Q.mapIso (HomologicalComplex₂.totalIso Φ (cechDouble.obj Y))) ?_ key
  exact (Q.map_comp _ _).symm.trans ((congrArg Q.map
    (HomologicalComplex₂.totalMap_naturality Φ (cechDouble.obj X) (cechDouble.map g))).trans
      (Q.map_comp _ _))

end Abstract

section Sheaves

attribute [local instance 10000] directSheafify

variable {D C : Type 1} [Category.{0} D] [Category.{0} C] {J : GrothendieckTopology C}
  {R : Type 1} [CommRing R] (p : ℕ) (a : ℕ → R)

/-- Paper: BMS §5 and Proposition 9.14. Let `I` be an injective resolution of a sheaf `M` in nonnegative
degrees, and let `P` be a simplicial diagram of objects of the site. If the derived sections of `M` at all
terms `P ⦋n⦌ d` are almost the sections of `M`, then the total complex of the sections of `M` is almost the
total complex of the sections of `I`, at the index `d`. -/
theorem almost_nerve (hrec : ∀ n, ∃ b, a n = ((p : R) + b * a (n + 1)) * a (n + 1))
    (M : Sheaf J (ModuleCat.{1} R)) (P : SimplicialObject (D ⥤ C)) (d : D)
    (h : ∀ n : ℕ, AlmostAt p a J M (op ((P.obj (op ⦋n⦌)).obj d)))
    (I : CochainComplex (Sheaf J (ModuleCat.{1} R)) ℤ) (hI : I.IsStrictlyGE 0)
    (hi : ∀ i, Injective (I.X i)) (u : (HomologicalComplex.single _ (up ℤ) 0).obj M ⟶ I)
    (hu : QuasiIso u) :
    Almost p a (Q.map ((((evaluation Dᵒᵖ (ModuleCat.{1} R)).obj (op d)).mapHomologicalComplex
      (up ℤ)).map (cechTotal.map (nerveSectionsMap P
        (((sheafToPresheaf J (ModuleCat.{1} R)).mapHomologicalComplex (up ℤ)).map u))))) := by
  have hz (K : CochainComplex (Sheaf J (ModuleCat.{1} R)) ℤ) (hK : K.IsStrictlyGE 0) (n : ℕ) :
      ((nerveSections (((sheafToPresheaf J (ModuleCat.{1} R)).mapHomologicalComplex (up ℤ)).obj K)
        P).obj ⦋n⦌).IsStrictlyGE 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact ((Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ModuleCat.{1} R)).obj (P.obj (op ⦋n⦌)).op).map_isZero
      ((sheafToPresheaf J (ModuleCat.{1} R)).map_isZero (K.isZero_of_isStrictlyGE 0 i hi))
  refine almost_cechTotal _ p a hrec _ (hz _ inferInstance) (hz I hI) fun n => ?_
  exact h n I u

end Sheaves

end Masullo.Foundations.PrismaticSite.AOmega.DerivedCech
