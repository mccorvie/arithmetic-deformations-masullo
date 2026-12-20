module

public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Pushforward
import Masullo.PartIII.Chapter4.LubinTateCrystals_DiagramResolutions_Imports

/-! Complete III.4.3.5.1, p. 335. Functorial resolutions for the diagram
category before taking order limits. The construction by iterated cokernels
adapts the private helpers of RamifiedCrystallineSite.Pushforward. -/

public section
noncomputable section
namespace Masullo.ADIII.LTCrystals.ChartLimit

open CategoryTheory Limits

section FunctorialResolutions

variable {C : Type*} [Category* C] [Abelian C]

-- In an evaluated resolution the two arrows agree with the constructed maps
-- by the differential and augmentation formulas.
private theorem resolutionExact_of_eq {S : ShortComplex C} (h : S.Exact)
    {f : S.X₁ ⟶ S.X₂} {g : S.X₂ ⟶ S.X₃} (hf : f = S.f) (hg : g = S.g) :
    (ShortComplex.mk f g (by rw [hf, hg, S.zero])).Exact := by
  subst f g
  exact h

-- Composing the cokernel sequence on the left by an epi and on the right
-- by a mono preserves exactness at its middle term.
private theorem resolutionExact {A B D E : C} (p : E ⟶ A) [Epi p]
    (i : A ⟶ B) (j : cokernel i ⟶ D) (hj : Mono j) :
    (ShortComplex.mk (p ≫ i) (cokernel.π i ≫ j)
      (by simp only [Category.assoc, cokernel.condition_assoc, zero_comp, comp_zero])).Exact := by
  let S := ShortComplex.mk (p ≫ i) (cokernel.π i) (by simp only [Category.assoc,
    cokernel.condition, comp_zero])
  let T := ShortComplex.mk (p ≫ i) (cokernel.π i ≫ j)
    (by simp only [Category.assoc, cokernel.condition_assoc, zero_comp, comp_zero])
  let a : S ⟶ ShortComplex.cokernelSequence i :=
    ⟨p, 𝟙 _, 𝟙 _, (Category.comp_id _).symm, (Category.id_comp _).trans (Category.comp_id _).symm⟩
  let b : S ⟶ T := ⟨𝟙 _, 𝟙 _, j,
    (Category.id_comp _).trans (Category.comp_id _).symm, Category.id_comp _⟩
  have : Epi a.τ₁ := ‹Epi p›
  have : IsIso a.τ₂ := inferInstanceAs (IsIso (𝟙 B))
  have : Mono a.τ₃ := inferInstanceAs (Mono (𝟙 (cokernel i)))
  have : Epi b.τ₁ := inferInstanceAs (Epi (𝟙 E))
  have : IsIso b.τ₂ := inferInstanceAs (IsIso (𝟙 B))
  have : Mono b.τ₃ := hj
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono b).mp
    ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono a).mpr (ShortComplex.cokernelSequence_exact i))

variable {J : C ⥤ C} (η : 𝟭 C ⟶ J)

-- Form successive cokernels in the functor category to retain naturality.
private def resolutionQuotient : ℕ → C ⥤ C
  | 0 => 𝟭 C
  | n + 1 => cokernel (Functor.whiskerLeft (resolutionQuotient n) η)

private def resolutionDifferential (n : ℕ) :
    resolutionQuotient η n ⋙ J ⟶ resolutionQuotient η (n + 1) ⋙ J :=
  cokernel.π (Functor.whiskerLeft (resolutionQuotient η n) η) ≫
    Functor.whiskerLeft (resolutionQuotient η (n + 1)) η

private theorem resolutionDifferential_sq (n : ℕ) :
    resolutionDifferential η n ≫ resolutionDifferential η (n + 1) = 0 := by
  let u := Functor.whiskerLeft (resolutionQuotient η n) η
  let v := Functor.whiskerLeft (resolutionQuotient η (n + 1)) η
  let w := Functor.whiskerLeft (resolutionQuotient η (n + 2)) η
  calc
    _ = cokernel.π u ≫ (v ≫ cokernel.π v ≫ w) := Category.assoc _ _ _
    _ = cokernel.π u ≫ (0 ≫ w) :=
      congrArg (cokernel.π u ≫ ·) (cokernel.condition_assoc v w)
    _ = 0 := (congrArg (cokernel.π u ≫ ·) zero_comp).trans comp_zero

private def resolutionOfEmbedding : CochainComplex (C ⥤ C) ℕ :=
  CochainComplex.of (fun n ↦ resolutionQuotient η n ⋙ J) (resolutionDifferential η)
    (resolutionDifferential_sq η)

private theorem resolutionOfEmbedding_d (n : ℕ) :
    (resolutionOfEmbedding η).d n (n + 1) = resolutionDifferential η n :=
  CochainComplex.of_d (fun k ↦ resolutionQuotient η k ⋙ J) (resolutionDifferential η) n

private theorem exists_resolutionAugmentation :
    ∃ ι : CochainComplex.single₀ C ⟶ (resolutionOfEmbedding η).asFunctor,
      ∀ A : C, (ι.app A).f 0 = η.app A := by
  let ι : CochainComplex.single₀ C ⟶ (resolutionOfEmbedding η).asFunctor :=
    { app A := (CochainComplex.fromSingle₀Equiv _ A).symm ⟨η.app A, by
        change η.app A ≫ ((resolutionOfEmbedding η).d 0 1).app A = 0
        rw [resolutionOfEmbedding_d]
        exact congr_app ((cokernel.condition_assoc
          (Functor.whiskerLeft (resolutionQuotient η 0) η)
          (Functor.whiskerLeft (resolutionQuotient η 1) η)).trans zero_comp) A⟩
      naturality A B f := by
        apply (CochainComplex.fromSingle₀Equiv _ A).injective
        apply Subtype.ext
        simp only [CochainComplex.fromSingle₀Equiv_apply_coe, HomologicalComplex.comp_f,
          CochainComplex.single₀_map_f_zero]
        exact (congrArg (f ≫ ·) (CochainComplex.fromSingle₀Equiv_symm_apply_f_zero
          (C := (resolutionOfEmbedding η).asFunctor.obj B) (η.app B) _)).trans
          ((η.naturality f).trans (congrArg (· ≫ J.map f)
            (CochainComplex.fromSingle₀Equiv_symm_apply_f_zero
              (C := (resolutionOfEmbedding η).asFunctor.obj A) (η.app A) _).symm)) }
  exact ⟨ι, fun _ ↦ CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _⟩

private theorem resolutionAugmentation_quasiIso (hmono : ∀ A : C, Mono (η.app A))
    (ι : CochainComplex.single₀ C ⟶ (resolutionOfEmbedding η).asFunctor)
    (hι : ∀ A : C, (ι.app A).f 0 = η.app A) (A : C) : QuasiIso (ι.app A) := by
  have hmonos (n : ℕ) : Mono (Functor.whiskerLeft (resolutionQuotient η n) η) := by
    have (B : C) : Mono ((Functor.whiskerLeft (resolutionQuotient η n) η).app B) :=
      hmono ((resolutionQuotient η n).obj B)
    exact NatTrans.mono_of_mono_app _
  let K := (resolutionOfEmbedding η).asFunctor.obj A
  have hd (n : ℕ) : K.d n (n + 1) = (resolutionDifferential η n).app A :=
    congr_app (resolutionOfEmbedding_d η n) A
  have hzero := hι A
  let E := (CategoryTheory.evaluation C C).obj A
  constructor
  intro n
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    · constructor
      · have hex := (resolutionExact (𝟙 (𝟭 C)) (Functor.whiskerLeft (resolutionQuotient η 0) η)
          (Functor.whiskerLeft (resolutionQuotient η 1) η) (hmonos 1)).map E
        have hfirst := congr_app (Category.id_comp (Functor.whiskerLeft
          (resolutionQuotient η 0) η)) A
        exact resolutionExact_of_eq hex (hzero.trans hfirst.symm) (hd 0)
      · exact (congrArg (fun f ↦ Mono f) hzero).mpr (hmono A)
    all_goals rfl
  | succ n =>
    apply (quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj A n)).mpr
    rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)]
    have hex := (resolutionExact
      (cokernel.π (Functor.whiskerLeft (resolutionQuotient η n) η))
      (Functor.whiskerLeft (resolutionQuotient η (n + 1)) η)
      (Functor.whiskerLeft (resolutionQuotient η (n + 2)) η) (hmonos (n + 2))).map E
    exact resolutionExact_of_eq hex (hd n) (hd (n + 1))

end FunctorialResolutions

/-- Module-valued diagrams on a category with small homs have functorial
injective resolutions, obtained by successive functorial embeddings. -/
theorem diagram_resolutions (I : Type 1) [Category.{0} I] (A : Type 1) [CommRing A] :
    Nonempty (Resolutions (Iᵒᵖ ⥤ ModuleCat.{1} A)) := by
  let C := Iᵒᵖ ⥤ ModuleCat.{1} A
  have : HasCoproducts.{0} (ModuleCat.{1} A) := hasCoproducts_shrink.{0, 1}
  have : IsGrothendieckAbelian.{1} C :=
    { ab5OfSize := { ofShape := fun _ _ _ ↦ by infer_instance }
      hasSeparator := Presheaf.hasSeparator I (ModuleCat.{1} A) }
  let η := Stacks.Injectives.FunctorialEmbedding.unit.{1} C
  obtain ⟨ι, hι⟩ := exists_resolutionAugmentation η
  refine ⟨⟨(resolutionOfEmbedding η).asFunctor, ι,
    resolutionAugmentation_quasiIso η (Stacks.Injectives.FunctorialEmbedding.mono_unit_app C)
      ι hι, fun B n ↦ ?_⟩⟩
  exact Stacks.Injectives.FunctorialEmbedding.injective_embedding_obj.{1}
    C ((resolutionQuotient η n).obj B)

end Masullo.ADIII.LTCrystals.ChartLimit
