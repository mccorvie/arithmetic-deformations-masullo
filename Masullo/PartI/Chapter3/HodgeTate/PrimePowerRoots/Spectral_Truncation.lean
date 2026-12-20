module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.HodgeTateSpectral.Truncation
import Mathlib.Algebra.Homology.SpectralObject.FirstPage
import Mathlib.CategoryTheory.Triangulated.TStructure.SpectralObject
import StacksFrontier.Algebra.Homology.DerivedCategory.TruncGELTSingle
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorInjective.Leray

/-! Truncations and finite filtrations for the natural Hodge–Tate spectral sequence.
The diagram-category version of the abutment construction extends the module version
in `Interpolation.HodgeTateSpectral.Abutment`. -/

noncomputable section
namespace Masullo.ADII.Hab.PrimePower.SpectralConstruction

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
    ∃ (F : ℕ → Subobject M) (hF : Antitone F), F 0 = ⊤ ∧ F (d+1) = ⊥ ∧
      ∀ i j : ℕ, i + j = d → Nonempty ((X.E₂SpectralSequenceNat.page (d+2)).X (i,j) ≅
        cokernel (Subobject.ofLE _ _ (hF (Nat.le_succ i)))) := by
  let F := fun i : ℕ => imageAt X d e ((d + 1 - i : ℤ) : EInt)
  have hF : Antitone F := fun i j hij =>
    imageAt_mono X d e (WithBotTop.coe_le_coe.mpr (by omega))
  refine ⟨F, hF, ?_, ?_, ?_⟩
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

/-- Hypercohomology of a connective object in an abelian category. Apply the right derived
functor to its truncation triangles and take the finite filtration by opcycles. -/
public theorem diagram_hypercohomology [K.IsGE 0] :
    ∃ E : E₂CohomologicalSpectralSequenceNat V,
      (∀ i j : ℕ, Nonempty ((E.page 2).X (i,j) ≅
        (Plus.homologyFunctor _ i).obj (G.rightDerivedFunctorPlus.obj
          ((Plus.singleFunctor A 0).obj ((Plus.homologyFunctor A j).obj K))))) ∧
      ∀ d : ℕ, ∃ (F : ℕ → Subobject ((Plus.homologyFunctor _ d).obj
          (G.rightDerivedFunctorPlus.obj K))) (hF : Antitone F), F 0 = ⊤ ∧ F (d+1) = ⊥ ∧
        ∀ i j : ℕ, i + j = d → Nonempty ((E.page (d+2)).X (i,j) ≅
          cokernel (Subobject.ofLE _ _ (hF (Nat.le_succ i)))) := by
  let X := truncationObject G K
  have : X.IsFirstQuadrant := firstQuadrant G K
  refine ⟨X.E₂SpectralSequenceNat, fun i j => ?_, fun d => diagram_abutment X d _ (Iso.refl _)⟩
  exact ⟨X.spectralSequenceFirstPageXIso coreE₂CohomologicalNat (i,j)
    _ _ rfl rfl _ rfl ≪≫ oneStep G K i j⟩

section Evaluated

attribute [local instance] HasDerivedCategory.standard

variable {R : Type*} [CommRing R] (ev : V ⥤ ModuleCat.{0} R)
    [ev.Additive] [PreservesFiniteLimits ev] [PreservesFiniteColimits ev]

private def mapSpectralObject (X : Abelian.SpectralObject V EInt) :
    Abelian.SpectralObject (ModuleCat.{0} R) EInt where
  H n := X.H n ⋙ ev
  δ' n₀ n₁ h := Functor.whiskerRight (X.δ' n₀ n₁ h) ev
  exact₁' n₀ n₁ h D := by
    obtain ⟨_, _, _, f, g, rfl⟩ := mk₂_surjective D
    exact ((X.exact₁ f g _ rfl n₀ n₁ h).map ev).exact_toComposableArrows
  exact₂' n D := by
    obtain ⟨_, _, _, f, g, rfl⟩ := mk₂_surjective D
    exact ((X.exact₂ f g _ rfl n).map ev).exact_toComposableArrows
  exact₃' n₀ n₁ h D := by
    obtain ⟨_, _, _, f, g, rfl⟩ := mk₂_surjective D
    exact ((X.exact₃ f g _ rfl n₀ n₁ h).map ev).exact_toComposableArrows

private def evaluatedObject : Abelian.SpectralObject (ModuleCat.{0} R) EInt :=
  mapSpectralObject ev (truncationObject G K)

private theorem evaluatedQuadrant [K.IsGE 0] : (evaluatedObject G K ev).IsFirstQuadrant where
  isZero₁ i j hij hj n := by
    have := firstQuadrant G K
    exact ev.map_isZero ((truncationObject G K).isZero₁_of_isFirstQuadrant i j hij hj n)
  isZero₂ i j hij n hi := by
    have := firstQuadrant G K
    exact ev.map_isZero ((truncationObject G K).isZero₂_of_isFirstQuadrant i j hij n hi)

open Masullo.ADIV.Interpolation.HodgeTateSpectral in
/-- Evaluate the spectral object of truncations by an exact functor to modules. The finite
filtration can be realized as submodules of any specified objectwise abutment. -/
public theorem evaluated_hypercohomology [K.IsGE 0] (M : ℕ → ModuleCat.{0} R)
    (e : ∀ d : ℕ, Nonempty (ev.obj ((Plus.homologyFunctor _ d).obj
      (G.rightDerivedFunctorPlus.obj K)) ≅ M d)) :
    ∃ E : E₂CohomologicalSpectralSequenceNat (ModuleCat.{0} R),
      (∀ i j : ℕ, Nonempty ((E.page 2).X (i,j) ≅ ev.obj
        ((Plus.homologyFunctor _ i).obj (G.rightDerivedFunctorPlus.obj
          ((Plus.singleFunctor A 0).obj ((Plus.homologyFunctor A j).obj K)))))) ∧
      ∀ d : ℕ, ∃ F : ℕ → Submodule R (M d), Antitone F ∧ F 0 = ⊤ ∧ F (d+1) = ⊥ ∧
        ∀ i j : ℕ, i+j = d → Nonempty ((E.page (d+2)).X (i,j) ≅
          ModuleCat.of R (F i ⧸ (F (i+1)).comap (F i).subtype)) := by
  let X := evaluatedObject G K ev
  have : X.IsFirstQuadrant := evaluatedQuadrant G K ev
  obtain ⟨h₂, hF⟩ := firstQuadrant_abutment X M e
  refine ⟨X.E₂SpectralSequenceNat, fun i j => ⟨(h₂ i j).some ≪≫ ev.mapIso (oneStep G K i j)⟩, ?_⟩
  intro d
  obtain ⟨F, ha, h₀, hz, h⟩ := hF d
  exact ⟨F, ha, h₀, hz, fun i j hij => h i j hij _ le_rfl⟩

end Evaluated

end Truncation

end Masullo.ADII.Hab.PrimePower.SpectralConstruction
