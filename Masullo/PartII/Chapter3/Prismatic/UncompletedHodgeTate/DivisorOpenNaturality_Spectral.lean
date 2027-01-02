module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Truncation
import Mathlib.Algebra.Homology.SpectralObject.FirstPage
import Mathlib.CategoryTheory.Triangulated.TStructure.SpectralObject
import StacksFrontier.Algebra.Homology.DerivedCategory.TruncGELTSingle
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorInjective.Leray

/-! # The spectral sequence of truncations with its filtration

Complete, Part II, Proposition II.3.1.3.2, p. 176. The last step of the printed proof applies
hypercohomology to the truncation filtration. This file records that spectral sequence for any
additive functor between abelian categories, together with the actual filtration of the abutment:
the step `F^i` is the image of the hypercohomology of the truncation `τ_{≤ d - i}`.
-/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen

open CategoryTheory Limits ComposableArrows Abelian.SpectralObject DerivedCategory

section Abutment

variable {V : Type*} [Category* V] [Abelian V]

private theorem quotient_of_images (S : ShortComplex V) (h : S.ShortExact)
    {M : V} (a : S.X₁ ⟶ M) (b : S.X₂ ⟶ M) [Mono a] [Mono b] (w : S.f ≫ b = a)
    (hab : Subobject.mk a ≤ Subobject.mk b) :
    Nonempty (S.X₃ ≅ cokernel (Subobject.ofLE _ _ hab)) := by
  refine ⟨h.gIsCokernel.coconePointUniqueUpToIso (cokernelIsCokernel S.f) ≪≫
    cokernel.mapIso S.f _ (Subobject.underlyingIso a).symm (Subobject.underlyingIso b).symm ?_⟩
  apply (cancel_mono (Subobject.mk b).arrow).mp
  simp only [Category.assoc, Subobject.ofLE_arrow, Iso.symm_hom, Subobject.underlyingIso_arrow, w]

section Filtration

variable (X : Abelian.SpectralObject V EInt)
    (d : ℤ) {M : V}
    (e : (X.H d).obj (mk₁ (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le))) ≅ M)

private def inclusion (b : EInt) :=
  X.fromOpcycles (homOfLE (bot_le : (⊥ : EInt) ≤ b)) (homOfLE le_top)
    (homOfLE bot_le) rfl d ≫ e.hom

private instance mono_inclusion (b : EInt) : Mono (inclusion X d e b) := by
  dsimp only [inclusion]
  infer_instance

private def imageAt (b : EInt) : Subobject M := Subobject.mk (inclusion X d e b)

private theorem inclusion_comp {a b : EInt} (h : a ≤ b) :
    X.opcyclesMap _ _ _ _
        (threeδ₂Toδ₁ (homOfLE bot_le) (homOfLE h) (homOfLE le_top)
          (homOfLE bot_le) (homOfLE le_top) rfl rfl) d ≫ inclusion X d e b =
      inclusion X d e a := by
  dsimp only [inclusion]
  rw [← Category.assoc, X.opcyclesMap_fromOpcycles _ _ _ _
    (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)) rfl (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤)) rfl
    _ (𝟙 _) d (by simp) (by simp),
    (X.H d).map_id, Category.comp_id]

private theorem imageAt_mono : Monotone (imageAt X d e) := by
  intro a b hab
  exact Subobject.mk_le_mk_of_comm _ (inclusion_comp X d e hab)

private theorem interval_quotient {a b : EInt} (h : a ≤ b)
    (hab : imageAt X d e a ≤ imageAt X d e b) :
    Nonempty (X.E (homOfLE bot_le) (homOfLE h) (homOfLE le_top) (d - 1) d (d + 1) ≅
      cokernel (Subobject.ofLE _ _ hab)) := by
  exact quotient_of_images _
    (X.shortComplexOpcyclesThreeδ₂Toδ₁_shortExact (homOfLE bot_le) (homOfLE h)
      (homOfLE le_top) (homOfLE bot_le) (homOfLE le_top) rfl rfl (d - 1) d (d + 1))
    (inclusion X d e a) (inclusion X d e b) (inclusion_comp X d e h) hab

variable [X.IsFirstQuadrant]

private theorem imageAt_bot (b : EInt) (hb : b ≤ (0 : ℤ)) :
    imageAt X d e b = ⊥ := by
  apply Subobject.mk_eq_bot_iff_zero.mpr
  have hz := X.isZero_opcycles (homOfLE bot_le) (homOfLE (le_top : b ≤ ⊤)) d
    (X.isZero₁_of_isFirstQuadrant ⊥ b bot_le hb d)
  exact hz.eq_of_src (inclusion X d e b) 0

private theorem imageAt_top (b : EInt) (hb : d < b) :
    imageAt X d e b = ⊤ := by
  have := X.isIso_fromOpcycles (homOfLE bot_le) (homOfLE (le_top : b ≤ ⊤))
    (homOfLE bot_le) rfl d (X.isZero₂_of_isFirstQuadrant b ⊤ le_top d hb)
  have : Epi (inclusion X d e b) := by
    dsimp only [inclusion]
    infer_instance
  exact (Subobject.epi_iff_mk_eq_top _).mp this

end Filtration

section Pages

variable (X : Abelian.SpectralObject V EInt) [X.IsFirstQuadrant]

private theorem stable_interval (i j : ℕ) (d r : ℤ) (hd : d = i + j) (hr : d + 2 ≤ r) :
    Nonempty ((X.E₂SpectralSequenceNat.page r).X (i, j) ≅
      X.E (homOfLE bot_le)
        (homOfLE (show ((j : ℤ) : EInt) ≤ ((j + 1 : ℤ) : EInt) by simp))
        (homOfLE le_top) (d - 1) d (d + 1)) := by
  let a : EInt := (j - r + 2 : ℤ)
  let b : EInt := (j : ℤ)
  let c : EInt := (j + 1 : ℤ)
  let z : EInt := (j + r - 1 : ℤ)
  have ha : a ≤ (0 : ℤ) := WithBotTop.coe_le_coe.mpr (by omega)
  have hz : (d - 1 : ℤ) < z := WithBotTop.coe_lt_coe.mpr (by omega)
  have hab : a ≤ b := WithBotTop.coe_le_coe.mpr (by omega)
  have hbc : b ≤ c := WithBotTop.coe_le_coe.mpr (by omega)
  have hcz : c ≤ z := WithBotTop.coe_le_coe.mpr (by omega)
  exact ⟨X.spectralSequencePageXIso coreE₂CohomologicalNat r (by omega) (i, j)
    a b c z rfl rfl rfl rfl (d - 1) d (d + 1) hd ≪≫
    (X.isoMapFourδ₁Toδ₀' ⊥ a b c z bot_le hab hbc hcz (d - 1) d (d + 1)
      (X.isZero₁_of_isFirstQuadrant ⊥ a bot_le ha _)).symm ≪≫
    X.isoMapFourδ₄Toδ₃' ⊥ b c z ⊤ bot_le hbc hcz le_top (d - 1) d (d + 1)
      (X.isZero₂_of_isFirstQuadrant z ⊤ le_top _ hz)⟩

private theorem diagram_abutment (d : ℕ) (M : V)
    (e : (X.H d).obj (mk₁ (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le))) ≅ M) :
    let F := fun i : ℕ => imageAt X d e ((d + 1 - i : ℤ) : EInt)
    ∃ hF : Antitone F, F 0 = ⊤ ∧ F (d+1) = ⊥ ∧
      ∀ i j : ℕ, i + j = d → Nonempty ((X.E₂SpectralSequenceNat.page (d+2)).X (i,j) ≅
        cokernel (Subobject.ofLE _ _ (hF (Nat.le_succ i)))) := by
  intro F
  have hF : Antitone F := fun i j hij =>
    imageAt_mono X d e (WithBotTop.coe_le_coe.mpr (by omega))
  refine ⟨hF, ?_, ?_, ?_⟩
  · exact imageAt_top X d e _ (WithBotTop.coe_lt_coe.mpr (by omega))
  · exact imageAt_bot X d e _ (WithBotTop.coe_le_coe.mpr (by omega))
  intro i j hij
  obtain ⟨v⟩ := stable_interval X i j d (d+2) (by omega) le_rfl
  have h₀ : F i = imageAt X d e (j + 1 : ℤ) :=
    congrArg (fun k : ℤ => imageAt X d e k) (show (d + 1 - i : ℤ) = j + 1 by omega)
  have h₁ : F (i + 1) = imageAt X d e (j : ℤ) :=
    congrArg (fun k : ℤ => imageAt X d e k) (show (d + 1 - ↑(i+1) : ℤ) = j by omega)
  suffices ∀ h : F (i+1) ≤ F i, Nonempty ((X.E₂SpectralSequenceNat.page (d+2)).X (i,j) ≅
      cokernel (Subobject.ofLE _ _ h)) from this (hF (Nat.le_succ i))
  rw [h₀, h₁]
  exact fun h => ⟨v ≪≫ (interval_quotient X d e
    (show ((j : ℤ) : EInt) ≤ ((j+1 : ℤ) : EInt) by simp) h).some⟩

end Pages
end Abutment

section Truncation

universe u v w t s l

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
    {V : Type t} [Category.{s} V] [Abelian V] [HasDerivedCategory.{l} V]
    [EnoughInjectives A] (G : A ⥤ V) [G.Additive] (K : Plus A)

private def truncationObject : Abelian.SpectralObject V EInt :=
  (((Plus.TStructure.t.spectralObject K).mapTriangulatedFunctor
    G.rightDerivedFunctorPlus).mapHomologicalFunctor (Plus.homologyFunctor _ 0))

private theorem successor_le {n : ℤ} {i : EInt} (h : n < i) :
    ((n + 1 : ℤ) : EInt) ≤ i := by
  induction i using WithBotTop.rec with
  | bot => simp at h
  | top => exact le_top
  | coe i =>
    rw [WithBotTop.coe_lt_coe] at h
    exact WithBotTop.coe_le_coe.mpr (by omega)

private theorem firstQuadrant [K.IsGE 0] : (truncationObject G K).IsFirstQuadrant where
  isZero₁ i j hij hj n := by
    let T := Plus.TStructure.t (C := A)
    have h := (T.eTruncGE.obj i).map_isZero (T.isZero_eTruncLT_obj_obj K 0 j hj)
    have := T.isGE_of_isZero h (n + 1)
    have := G.isGE_rightDerivedFunctorPlus_obj
      ((T.eTruncGE.obj i).obj ((T.eTruncLT.obj j).obj K)) (n + 1)
    exact Plus.isZero_homology_of_isGE (G.rightDerivedFunctorPlus.obj
      ((T.eTruncGE.obj i).obj ((T.eTruncLT.obj j).obj K))) (n + 1) n (by omega)
  isZero₂ i j hij n hi := by
    let T := Plus.TStructure.t (C := A)
    have := T.isGE_eTruncGE_obj_obj (n + 1) i (successor_le hi) ((T.eTruncLT.obj j).obj K)
    have := G.isGE_rightDerivedFunctorPlus_obj
      ((T.eTruncGE.obj i).obj ((T.eTruncLT.obj j).obj K)) (n + 1)
    exact Plus.isZero_homology_of_isGE (G.rightDerivedFunctorPlus.obj
      ((T.eTruncGE.obj i).obj ((T.eTruncLT.obj j).obj K))) (n + 1) n (by omega)

private def oneStep (i j : ℤ) :
    ((truncationObject G K).H (i + j)).obj (mk₁ (homOfLE
      (show (j : EInt) ≤ ((j + 1 : ℤ) : EInt) by simp))) ≅
      (Plus.homologyFunctor _ i).obj (G.rightDerivedFunctorPlus.obj
        ((Plus.singleFunctor A 0).obj ((Plus.homologyFunctor A j).obj K))) :=
  (G.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor _ (i + j)).mapIso
    ((Plus.truncGELTIsoHomologyFunctorCompSingleFunctor j).app K) ≪≫
  (Plus.singleFunctorCompHomologyFunctorShiftIso G.rightDerivedFunctorPlus i j).app _

/-- Paper: Complete Proposition II.3.1.3.2, p. 176. The step `F^i` of the truncation filtration on
the `d`th hypercohomology of `K`: the image of the hypercohomology of `τ_{< d + 1 - i} K`. -/
@[expose] def truncationStep (d i : ℕ) :
    Subobject ((Plus.homologyFunctor V (d : ℤ)).obj (G.rightDerivedFunctorPlus.obj K)) :=
  imageSubobject ((Plus.homologyFunctor V (d : ℤ)).map (G.rightDerivedFunctorPlus.map
    ((Plus.TStructure.t.truncLTι ((d : ℤ) + 1 - i)).app K)))

private theorem image_of_epi {X Y Z : V} (p : X ⟶ Y) (m : Y ⟶ Z) [Epi p] [Mono m] :
    imageSubobject (p ≫ m) = Subobject.mk m := by
  have h : imageSubobject (p ≫ m) = imageSubobject m := by
    apply le_antisymm (imageSubobject_comp_le p m)
    have : IsIso (Subobject.ofLE _ _ (imageSubobject_comp_le p m)) := by
      have : Epi (Subobject.ofLE _ _ (imageSubobject_comp_le p m)) := inferInstance
      exact isIso_of_mono_of_epi _
    exact Subobject.le_of_comm (inv (Subobject.ofLE _ _ (imageSubobject_comp_le p m))) (by
      rw [IsIso.inv_comp_eq, Subobject.ofLE_arrow])
  rw [h, imageSubobject_mono]

private theorem imageAt_eq (d i : ℕ) :
    imageAt (truncationObject G K) d (Iso.refl _) ((d + 1 - i : ℤ) : EInt) =
      truncationStep G K d i := by
  let X := truncationObject G K
  let b : EInt := ((d + 1 - i : ℤ) : EInt)
  have h := X.p_fromOpcycles (homOfLE (bot_le : (⊥ : EInt) ≤ b)) (homOfLE le_top)
    (homOfLE bot_le) rfl d
  have e : (X.H d).map (twoδ₂Toδ₁ (homOfLE (bot_le : (⊥ : EInt) ≤ b)) (homOfLE le_top)
      (homOfLE bot_le) rfl) =
      (Plus.homologyFunctor V (d : ℤ)).map (G.rightDerivedFunctorPlus.map
        ((Plus.TStructure.t.truncLTι ((d : ℤ) + 1 - i)).app K)) := by
    have key : ((Plus.TStructure.t (C := A)).ω₁.map (twoδ₂Toδ₁ (homOfLE (bot_le : (⊥ : EInt) ≤ b))
        (homOfLE le_top) (homOfLE bot_le) rfl)).app K =
        (Plus.TStructure.t.truncLTι ((d : ℤ) + 1 - i)).app K := by
      refine (NatTrans.hcomp_app _ _ _).trans ?_
      refine (congrArg (fun t => t ≫ _) (NatTrans.congr_app
        ((Plus.TStructure.t (C := A)).eTruncGE.map_id (⊥ : EInt)) _)).trans ?_
      exact Category.id_comp _
    exact congrArg (fun t => (Plus.homologyFunctor V (d : ℤ)).map
      (G.rightDerivedFunctorPlus.map t)) key
  have h₂ : imageSubobject (X.pOpcycles (homOfLE (bot_le : (⊥ : EInt) ≤ b)) (homOfLE le_top) d ≫
      X.fromOpcycles (homOfLE (bot_le : (⊥ : EInt) ≤ b)) (homOfLE le_top)
        (homOfLE bot_le) rfl d) = truncationStep G K d i := by
    rw [h, e]
    rfl
  rw [← h₂, image_of_epi]
  have h₃ : inclusion X d (Iso.refl _) b = X.fromOpcycles (homOfLE (bot_le : (⊥ : EInt) ≤ b))
      (homOfLE le_top) (homOfLE bot_le) rfl d := Category.comp_id _
  unfold imageAt
  congr 1

/-- Paper: Complete Proposition II.3.1.3.2, p. 176. The spectral sequence of the truncation
filtration. Its second page is the derived functor of the cohomology objects, it converges to the
derived functor of `K`, and the filtration of the abutment is the image filtration of the
truncations. -/
theorem truncation_spectralSequence [K.IsGE 0] :
    ∃ E : E₂CohomologicalSpectralSequenceNat V,
      (∀ i j : ℕ, Nonempty ((E.page 2).X (i,j) ≅
        (Plus.homologyFunctor _ i).obj (G.rightDerivedFunctorPlus.obj
          ((Plus.singleFunctor A 0).obj ((Plus.homologyFunctor A j).obj K))))) ∧
      ∀ d : ℕ, ∃ hF : Antitone (truncationStep G K d),
        truncationStep G K d 0 = ⊤ ∧ truncationStep G K d (d+1) = ⊥ ∧
        ∀ i j : ℕ, i + j = d → Nonempty ((E.page (d+2)).X (i,j) ≅
          cokernel (Subobject.ofLE _ _ (hF (Nat.le_succ i)))) := by
  let X := truncationObject G K
  have : X.IsFirstQuadrant := firstQuadrant G K
  refine ⟨X.E₂SpectralSequenceNat, fun i j => ⟨X.spectralSequenceFirstPageXIso
    coreE₂CohomologicalNat (i,j) _ _ rfl rfl _ rfl ≪≫ oneStep G K i j⟩, fun d => ?_⟩
  have h := diagram_abutment X d _ (Iso.refl _)
  rwa [show (fun i : ℕ => imageAt X d (Iso.refl _) ((d + 1 - i : ℤ) : EInt)) =
    truncationStep G K d from funext (imageAt_eq G K d)] at h

end Truncation

end Masullo.PartII.Chapter3.UncompletedHodgeTate.DivisorOpen
