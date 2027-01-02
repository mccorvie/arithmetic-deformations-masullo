module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesAffineFunctorial_Roof
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-!
# Naturality of the roof for Frobenius fixed points

Used for Complete, Theorem II.3.8.4.1, p. 211. The roof depends on a functor `P` of sections and on
a functor `F` to complexes, with an augmentation and semilinear actions. Transformations `P ⟶ P'` and
`F ⟶ F'` which respect these data induce maps of all three complexes of the roof. Both legs commute
with them strictly. In the application the transformations are restrictions between charts.
-/

attribute [local instance] HasDerivedCategory.standard

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyRoof

open CategoryTheory Category Limits HomologicalComplex NearbyTotal CochainComplex
open ComplexShape (embeddingUpNat)

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasCoproducts.{0} B]
variable {P P' : A ⥤ B} {F F' : A ⥤ CochainComplex B ℤ} [P.Additive] [P'.Additive] [F.Additive]
  [F'.Additive] {T : A ⥤ A} [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  {M : A}

section Legs

variable (σ : P ⟶ P') (τ : F ⟶ F') (ε : P ⋙ single B (.up ℤ) 0 ⟶ F)
  (ε' : P' ⋙ single B (.up ℤ) 0 ⟶ F') (u : T ⋙ P ⟶ P) (u' : T ⋙ P' ⟶ P') (w : T ⋙ F ⟶ F)
  (w' : T ⋙ F' ⟶ F') (φ : M ⟶ T.obj M) (I : InjectiveResolution M)
  (J : InjectiveResolution (T.obj M))

/-- The map of pairs of sections induced by a transformation. -/
@[expose] def sectionPair (K L : CochainComplex A ℕ) :
    (P.mapHomologicalComplex (.up ℕ)).obj K ⊞ (P.mapHomologicalComplex (.up ℕ)).obj L ⟶
      (P'.mapHomologicalComplex (.up ℕ)).obj K ⊞ (P'.mapHomologicalComplex (.up ℕ)).obj L :=
  biprod.map ((NatTrans.mapHomologicalComplex σ (.up ℕ)).app K)
    ((NatTrans.mapHomologicalComplex σ (.up ℕ)).app L)

theorem sectionPair_square (hu : ∀ X, u.app X ≫ σ.app X = σ.app (T.obj X) ≫ u'.app X) :
    fixedDifferential T I J P u φ ≫ sectionPair σ I.cocomplex J.cocomplex =
      sectionPair σ I.cocomplex ((T.mapHomologicalComplex (.up ℕ)).obj I.cocomplex) ≫
        fixedDifferential T I J P' u' φ := by
  let N := NatTrans.mapHomologicalComplex σ (.up ℕ)
  have n₁ := N.naturality (twistComparison T I J)
  have n₂ := N.naturality (InjectiveResolution.desc φ J I)
  have n₃ : untwistTerms u I.cocomplex ≫ N.app _ = N.app _ ≫ untwistTerms u' I.cocomplex :=
    HomologicalComplex.hom_ext _ _ fun n => hu (I.cocomplex.X n)
  have d₁ : fixedDifferential T I J P u φ ≫ biprod.fst =
      biprod.fst - biprod.snd ≫ untwistTerms u I.cocomplex := biprod.lift_fst _ _
  have d₂ : fixedDifferential T I J P u φ ≫ biprod.snd = biprod.snd ≫
      (P.mapHomologicalComplex (.up ℕ)).map (twistComparison T I J) - biprod.fst ≫
        (P.mapHomologicalComplex (.up ℕ)).map (InjectiveResolution.desc φ J I) := biprod.lift_snd _ _
  have d₁' : fixedDifferential T I J P' u' φ ≫ biprod.fst =
      biprod.fst - biprod.snd ≫ untwistTerms u' I.cocomplex := biprod.lift_fst _ _
  have d₂' : fixedDifferential T I J P' u' φ ≫ biprod.snd = biprod.snd ≫
      (P'.mapHomologicalComplex (.up ℕ)).map (twistComparison T I J) - biprod.fst ≫
        (P'.mapHomologicalComplex (.up ℕ)).map (InjectiveResolution.desc φ J I) := biprod.lift_snd _ _
  unfold sectionPair
  apply biprod.hom_ext
  · rw [assoc, biprod.map_fst, ← assoc, d₁, assoc, d₁', Preadditive.sub_comp, Preadditive.comp_sub,
      biprod.map_fst, biprod.map_snd_assoc, assoc, n₃]
  · rw [assoc, biprod.map_snd, ← assoc, d₂, assoc, d₂', Preadditive.sub_comp, Preadditive.comp_sub,
      biprod.map_snd_assoc, biprod.map_fst_assoc, assoc, assoc, n₁, n₂]

/-- The map of pairs of total complexes induced by a transformation. -/
@[expose] def totalPair (K L : CochainComplex A ℕ) :
    (totalOf F).obj K ⊞ (totalOf F).obj L ⟶ (totalOf F').obj K ⊞ (totalOf F').obj L :=
  biprod.map (totalChange τ K) (totalChange τ L)

theorem totalPair_square (hw : ∀ X, w.app X ≫ τ.app X = τ.app (T.obj X) ≫ w'.app X) :
    totalDifferential F w φ I J ≫ totalPair τ I.cocomplex J.cocomplex =
      totalPair τ I.cocomplex ((T.mapHomologicalComplex (.up ℕ)).obj I.cocomplex) ≫
        totalDifferential F' w' φ I J := by
  have n₁ := totalChange_naturality τ (twistComparison T I J)
  have n₂ := totalChange_naturality τ (InjectiveResolution.desc φ J I)
  have n₃ := totalChange_untwist τ w w' hw I.cocomplex
  unfold totalPair totalDifferential
  apply biprod.hom_ext
  · rw [assoc, biprod.map_fst, biprod.lift_fst_assoc, assoc, biprod.lift_fst, Preadditive.sub_comp,
      Preadditive.comp_sub, biprod.map_fst, biprod.map_snd_assoc, assoc, n₃]
  · rw [assoc, biprod.map_snd, biprod.lift_snd_assoc, assoc, biprod.lift_snd, Preadditive.sub_comp,
      Preadditive.comp_sub, biprod.map_snd_assoc, biprod.map_fst_assoc, assoc, assoc, n₁, n₂]

theorem semilinearEnd_change (hw : ∀ X, w.app X ≫ τ.app X = τ.app (T.obj X) ≫ w'.app X) :
    (𝟙 _ - semilinearEnd F w φ) ≫ τ.app M = τ.app M ≫ (𝟙 _ - semilinearEnd F' w' φ) := by
  rw [Preadditive.sub_comp, Preadditive.comp_sub, id_comp, comp_id, semilinearEnd, semilinearEnd,
    assoc, hw, NatTrans.naturality_assoc]

/-- The map between the fixed points on a resolution. -/
@[expose] def leftChange (hu : ∀ X, u.app X ≫ σ.app X = σ.app (T.obj X) ≫ u'.app X) (m : ℕ) :
    finiteFibre m (extendMap (fixedDifferential T I J P u φ) embeddingUpNat) ⟶
      finiteFibre m (extendMap (fixedDifferential T I J P' u' φ) embeddingUpNat) :=
  fibreSquare m (extendMap (sectionPair σ _ _) embeddingUpNat)
    (extendMap (sectionPair σ _ _) embeddingUpNat)
    ((extendMap_comp _ _ _).symm.trans ((congrArg (extendMap · embeddingUpNat)
      (sectionPair_square σ u u' φ I J hu)).trans (extendMap_comp _ _ _)))

/-- The map between the middle terms of two roofs. -/
@[expose] def middleChange (hw : ∀ X, w.app X ≫ τ.app X = τ.app (T.obj X) ≫ w'.app X)
    (m : ℕ) :
    finiteFibre m (totalDifferential F w φ I J) ⟶ finiteFibre m (totalDifferential F' w' φ I J) :=
  fibreSquare m _ _ (totalPair_square τ w w' φ I J hw)

/-- The map between the fibres of `1 - ψ`. -/
@[expose] def rightChange (hw : ∀ X, w.app X ≫ τ.app X = τ.app (T.obj X) ≫ w'.app X)
    (m : ℕ) :
    finiteFibre m (𝟙 _ - semilinearEnd F w φ) ⟶ finiteFibre m (𝟙 _ - semilinearEnd F' w' φ) :=
  fibreSquare m _ _ (semilinearEnd_change τ w w' φ hw)

private theorem rowPair_change
    (hε : ∀ X, ε.app X ≫ τ.app X = (single B (.up ℤ) 0).map (σ.app X) ≫ ε'.app X)
    (K L : CochainComplex A ℕ) :
    extendMap (sectionPair σ K L) embeddingUpNat ≫ rowPair ε' K L =
      rowPair ε K L ≫ totalPair τ K L := by
  have n₁ := rowComparison_change τ σ ε ε' hε K
  have n₂ := rowComparison_change τ σ ε ε' hε L
  unfold rowPair totalPair sectionPair
  apply biprod.hom_ext
  · rw [assoc, biprod.lift_fst, ← assoc, ← extendMap_comp, biprod.map_fst, extendMap_comp, assoc, n₁,
      assoc, biprod.map_fst, biprod.lift_fst_assoc, assoc]
  · rw [assoc, biprod.lift_snd, ← assoc, ← extendMap_comp, biprod.map_snd, extendMap_comp, assoc, n₂,
      assoc, biprod.map_snd, biprod.lift_snd_assoc, assoc]

/-- The left leg of the roof is natural. -/
theorem roofLeft_change (hu : ∀ X, u.app X ≫ σ.app X = σ.app (T.obj X) ≫ u'.app X)
    (hw : ∀ X, w.app X ≫ τ.app X = τ.app (T.obj X) ≫ w'.app X)
    (h : ∀ X, ε.app (T.obj X) ≫ w.app X = (single B (.up ℤ) 0).map (u.app X) ≫ ε.app X)
    (h' : ∀ X, ε'.app (T.obj X) ≫ w'.app X = (single B (.up ℤ) 0).map (u'.app X) ≫ ε'.app X)
    (hε : ∀ X, ε.app X ≫ τ.app X = (single B (.up ℤ) 0).map (σ.app X) ≫ ε'.app X) (m : ℕ) :
    leftChange σ u u' φ I J hu m ≫ roofLeft ε' u' w' φ I J h' m =
      roofLeft ε u w φ I J h m ≫ middleChange τ w w' φ I J hw m :=
  fibreSquare_comm m _ _ _ _ (rowPair_change σ τ ε ε' hε _ _) (rowPair_change σ τ ε ε' hε _ _)

/-- The right leg of the roof is natural. -/
theorem roofRight_change (hw : ∀ X, w.app X ≫ τ.app X = τ.app (T.obj X) ≫ w'.app X)
    (m : ℕ) :
    rightChange τ w w' φ hw m ≫ roofRight w' φ I J m =
      roofRight w φ I J m ≫ middleChange τ w w' φ I J hw m := by
  have n₁ := columnComparison_change τ I.ι
  have n₂ := columnComparison_change τ (twistedAugmentation T I.ι)
  refine fibreSquare_comm m _ _ _ _ ?_ ?_
  · unfold columnPair totalPair
    apply biprod.hom_ext
    · rw [assoc, biprod.lift_fst, assoc, biprod.map_fst, biprod.lift_fst_assoc, n₁]
    · rw [assoc, biprod.lift_snd, assoc, biprod.map_snd, biprod.lift_snd_assoc, assoc, ← n₂,
        NatTrans.naturality_assoc]
  · unfold columnFirst totalPair
    apply biprod.hom_ext
    · rw [assoc, biprod.lift_fst, assoc, biprod.map_fst, biprod.lift_fst_assoc, n₁]
    · rw [assoc, biprod.lift_snd, assoc, biprod.map_snd, biprod.lift_snd_assoc, comp_zero, zero_comp]

end Legs

end Masullo.Foundations.PrismaticSite.NearbyRoof
