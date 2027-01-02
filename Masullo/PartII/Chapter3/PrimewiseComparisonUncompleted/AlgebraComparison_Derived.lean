module

public import Masullo.PartII.Chapter3.PrimewiseComparisonUncompleted.AlgebraComparison_Model
public import Masullo.PartI.Chapter3.EtaleFrames.CosimplicialNormalizationLimit_Families
public import Masullo.PartI.Chapter3.EtaleFrames.CoherentNormalization
import Masullo.Foundations.ChartSite.NormalizedLimit

/-!
# Totalization in derived commutative algebras

Paper: Complete Theorem II.3.7.1.2, p. 202 (setup) and I.1.6.4.3, p. 46. For a commutative ring `R`
the totalization of cosimplicial commutative `R`-algebras is a functor to the quasicategory
`TotalLoc.derivedAlgebras R` of commutative algebras in the derived category. Its value is the limit
of the discrete algebras of the levels. No level is assumed flat. The underlying object is the
alternating cochain complex, naturally in all maps, so maps inducing isomorphisms of cohomology go to
equivalences of algebras.
-/

public section
noncomputable section

namespace Masullo.ADIV.SmallModel

open CategoryTheory SSet SSet.HomotopyCategory TauCeti Opposite AlgebraicTopology
open MonoidalCategory MonoidalClosed
open Masullo.Complete.EInfinity
open Masullo.Complete.EInfinity.CAlgEndpoint Masullo.Complete.EInfinity.SectionLimit
open Masullo.Complete.EInfinity.AlgebraTotalization Masullo.Complete.EInfinity.DiscreteResolution
open Masullo.Foundations.ChartSite
open scoped Simplicial

attribute [local instance] HasDerivedCategory.standard uliftCategory

variable (R : Type) [CommRing R]

section Normalized

variable {R} (C : CosimplicialObject (CommAlgCat.{0} R))

private theorem coface_eq (X : CosimplicialObject (ModuleCat.{0} R)) (n : ℕ) :
    ModuleCat.ofHom (cosimplicialCofaceSum X n) = ((alternatingCofaceMapComplex _).obj X).d n (n+1) := by
  have h : ((alternatingCofaceMapComplex _).obj X).d n (n+1) = AlternatingCofaceMapComplex.objD X n := by
    exact CochainComplex.of_d (fun k => X.obj ⦋k⦌) _ n
  rw [h]
  apply ModuleCat.hom_ext
  simp only [cosimplicialCofaceSum, AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum,
    ModuleCat.hom_zsmul, CosimplicialObject.δ, ModuleCat.hom_ofHom]

/-- The inclusion of the normalized cochains in all cochains. -/
private def normInclusion : (normalization R).obj C ⟶ (cochains R).obj C :=
  CochainComplex.ofHom (fun n => ModuleCat.ofHom (normalized C n).subtype) (fun n => by
    refine (congrArg (· ≫ ModuleCat.ofHom (normalized C (n+1)).subtype) (normComplex_d C n)).trans ?_
    exact Eq.trans (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
      (congrArg (ModuleCat.ofHom (normalized C n).subtype ≫ ·) (coface_eq (modules C) n)))

private def toNormalized : (normalization R).obj C ≅ NormalizedLimit.normComplex (modules C) :=
  HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro n m h
    obtain rfl : n + 1 = m := h
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    have hi : Mono (ModuleCat.ofHom (normalized C (n+1)).subtype) :=
      (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
    refine hi.right_cancellation _ _ ?_
    exact ((NormalizedLimit.inclusion (modules C)).comm n (n+1)).symm.trans
      ((normInclusion C).comm n (n+1)))

private theorem normInclusion_quasi : QuasiIso (normInclusion C) := by
  have h : normInclusion C = (toNormalized C).hom ≫ NormalizedLimit.inclusion (modules C) := by
    ext n : 1
    exact (Category.id_comp _).symm
  rw [h]
  exact quasiIso_comp (hφ := inferInstance) (hφ' := NormalizedLimit.inclusion_quasiIso (modules C)) _ _

private theorem normInclusion_natural {C D : CosimplicialObject (CommAlgCat.{0} R)} (f : C ⟶ D) :
    (normalization R).map f ≫ normInclusion D = normInclusion C ≫ (cochains R).map f := by
  ext n : 1
  rfl

private theorem normInclusion_isIso : IsIso (((ComplexShape.embeddingUpNat).extendFunctor
    (ModuleCat.{0} R) ⋙ DerivedCategory.Q).map (normInclusion C)) :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
    ((HomologicalComplex.quasiIso_extendMap_iff _ _).mpr (normInclusion_quasi C))

variable (R) in
/-- Paper: Complete I.1.6.4.3, p. 46. The normalized and the alternating cochains agree in the derived
category, naturally in all cosimplicial algebras. -/
def normalizedIso : totalization R ⋙ DerivedCategory.Q ≅ smallTotal R :=
  NatIso.ofComponents (fun C => @asIso _ _ _ _ (((ComplexShape.embeddingUpNat).extendFunctor
    (ModuleCat.{0} R) ⋙ DerivedCategory.Q).map (normInclusion C)) (normInclusion_isIso C)) fun {C D} f => by
    have h := congrArg (ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q).map
      (normInclusion_natural f)
    rw [Functor.map_comp, Functor.map_comp] at h
    exact h

end Normalized

local notation "Rc" => CommRingCat.of R

/-- The comparison of the cosimplicial limit with normalized cochains, over all cosimplicial
algebras and all their maps. -/
@[expose] def totalNormalization : NormalizationFamily (𝟭 (SimplexCategory ⥤ CommAlgCat.{0} Rc)) :=
  CoherentNormalization.family R

/-- Paper: Complete I.1.6.4.3, p. 46. The coherent limit over the simplex category, as a functor from
cosimplicial commutative algebras to commutative algebras in the derived category. -/
@[expose] def totalAlgebras : TotalFamily (𝟭 (SimplexCategory ⥤ CommAlgCat.{0} Rc)) :=
  (exists_totalFamily _ fun C => ⟨(totalNormalization R).pointwise C⟩).some

variable {R}

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The derived commutative algebra of a
cosimplicial commutative algebra. -/
@[expose] def derivedAlgebra (C : CosimplicialObject (CommAlgCat.{0} R)) :
    (TotalLoc.derivedAlgebras Rc).obj _⦋0⦌ :=
  (totalAlgebras R).functor.app (op ⦋0⦌) (nerveEquiv.symm (C : SimplexCategory ⥤ CommAlgCat.{0} Rc))

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The map of derived commutative algebras of a
map of cosimplicial commutative algebras. -/
@[expose] def derivedMap {C D : CosimplicialObject (CommAlgCat.{0} R)} (f : C ⟶ D) :
    Edge (derivedAlgebra C) (derivedAlgebra D) :=
  (nerve.edgeMk (C := SimplexCategory ⥤ CommAlgCat.{0} Rc) f).map (totalAlgebras R).functor

/-- Paper: Complete I.1.6.4.3, p. 46. The derived algebra is the limit of the discrete algebras of all
levels, in the quasicategory of commutative algebras. -/
theorem derivedAlgebra_isLimit (C : CosimplicialObject (CommAlgCat.{0} R)) :
    ∃ c : join Δ[0] (nerve (ULift.{1} SimplexCategory)) ⟶ (TotalLoc.derivedAlgebras Rc).obj,
      join.inr _ _ ≫ c = cosimplicialDiagram Rc C ∧ IsLimitCone c ∧ apex c = derivedAlgebra C :=
  ⟨(totalAlgebras R).cone ≫ evalAt (nerveEquiv.symm (C : SimplexCategory ⥤ CommAlgCat.{0} Rc)) _,
    over_at (totalAlgebras R).over C, (totalAlgebras R).isLimit_at C,
    apexFunctor_app (totalAlgebras R).cone C⟩

/-- Read the marked arrow before projection to normalized cochains. This retains
the coherent comparison on constants through the entire ordinal resolution. -/
private def underlyingIso : diagram (totalAlgebras R).functor ⋙ algebraToDerived Rc ≅ smallTotal R :=
  CoherentNormalization.output R

/-- Paper: Complete I.1.6.4.3, p. 46. The object of the derived category underlying the derived algebra
is the complex of cochains. -/
def derivedUnderlying (C : CosimplicialObject (CommAlgCat.{0} R)) :
    (algebraToDerived Rc).obj (.mk (derivedAlgebra C)) ≅ (smallTotal R).obj C :=
  underlyingIso.app C

/-- Paper: Complete I.1.6.4.3, p. 46. The identification of underlying objects is natural. -/
theorem derivedUnderlying_natural {C D : CosimplicialObject (CommAlgCat.{0} R)} (f : C ⟶ D) :
    (algebraToDerived Rc).map (homMk (derivedMap f)) ≫ (derivedUnderlying D).hom =
      (derivedUnderlying C).hom ≫ (smallTotal R).map f :=
  underlyingIso.hom.naturality f

/-- Paper: Complete I.1.6.4.3, p. 46. A map of cosimplicial algebras gives an equivalence of derived
algebras exactly when it is an isomorphism on totalizations. -/
theorem derivedMap_isEquivalence_iff {C D : CosimplicialObject (CommAlgCat.{0} R)} (f : C ⟶ D) :
    (derivedMap f).IsEquivalence ↔ IsIso ((smallTotal R).map f) := by
  refine ((totalAlgebras R).equivalence_iff (totalNormalization R) f).trans ?_
  refine (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).symm.trans ?_
  exact NatIso.isIso_map_iff (normalizedIso R) f

/-- Triangles of cosimplicial algebras give triangles of derived algebras. -/
theorem derivedMap_comp {C D E : CosimplicialObject (CommAlgCat.{0} R)} {f : C ⟶ D} {g : D ⟶ E}
    {h : C ⟶ E} (w : f ≫ g = h) :
    Nonempty ((derivedMap f).CompStruct (derivedMap g) (derivedMap h)) :=
  ((nerve.nonempty_compStruct_iff _ _ _).2 w).map fun t => t.map (totalAlgebras R).functor

/-- The underlying comparison uses the prescribed coherent marking on alternating cochains. -/
theorem derivedUnderlying_marked (C : CosimplicialObject (CommAlgCat.{0} R)) :
    derivedUnderlying C = (CoherentNormalization.output R).app C := by rfl

end Masullo.ADIV.SmallModel
