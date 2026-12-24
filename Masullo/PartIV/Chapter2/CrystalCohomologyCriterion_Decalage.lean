module

public import Masullo.PartIII.Chapter4.DecalageComparison.Decalage
public import Masullo.PartIII.Chapter4.DeformedDeRhamFiltration.FormalSite
import Masullo.PartIV.Chapter2.CrystalCohomologyCriterion_Decalage_Imports

/-! Complete IV.2.5.2 (3), p. 424. Resolve a complex of étale sheaves by termwise
regular objects using compatible resolutions of the truncations. The pullback
description of décalage preserves quasi-isomorphisms on these models, so it
descends along the localization and can be evaluated on sections. -/

noncomputable section

namespace Masullo.PartIV.Shtukas

open CategoryTheory Masullo.ADIII AlgebraicGeometry Limits Pretriangulated

attribute [local instance] HasDerivedCategory.standard


section Regular

open ZeroObject

variable {Λ : Type*} [CommRing Λ] {C : Type*} [Category* C] [Abelian C] [Linear Λ C]

private theorem regularSum (t : Λ) (X Y : C)
    (hX : Mono (t • 𝟙 X)) (hY : Mono (t • 𝟙 Y)) : Mono (t • 𝟙 (X ⊞ Y)) := by
  constructor
  intro Z f g h
  rw [Linear.comp_smul, Linear.comp_smul, Category.comp_id, Category.comp_id] at h
  apply biprod.hom_ext
  · rw [← cancel_mono (t • 𝟙 X)]
    simp only [Linear.comp_smul, Category.comp_id, ← Linear.smul_comp, h]
  · rw [← cancel_mono (t • 𝟙 Y)]
    simp only [Linear.comp_smul, Category.comp_id, ← Linear.smul_comp, h]

private theorem regularColimit [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C]
    (t : Λ) {D : ℕ ⥤ C} {c : Cocone D} (hc : IsColimit c)
    (h : ∀ n, Mono (t • 𝟙 (D.obj n))) : Mono (t • 𝟙 c.pt) := by
  have : ∀ n, Mono ((t • 𝟙 D).app n) := h
  have := NatTrans.mono_of_mono_app (t • 𝟙 D)
  apply colim.map_mono' (t • 𝟙 D) hc hc
  intro n
  show c.ι.app n ≫ (t • 𝟙 c.pt) = (t • 𝟙 (D.obj n)) ≫ c.ι.app n
  rw [Linear.comp_smul, Linear.smul_comp]
  exact congrArg (fun u => t • u) ((Category.comp_id (c.ι.app n)).trans (Category.id_comp _).symm)

private theorem regularResolution [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C]
    (t : Λ) (hcover : ∀ X : C, ∃ (Y : C) (_ : Mono (t • 𝟙 Y)) (p : Y ⟶ X), Epi p)
    (M : CochainComplex C ℤ) :
    ∃ (K : CochainComplex C ℤ) (p : K ⟶ M), (∀ i, Mono (t • 𝟙 (K.X i))) ∧ QuasiIso p := by
  let P : ObjectProperty C := fun X => Mono (t • 𝟙 X)
  have : P.ContainsZero := ⟨0, isZero_zero _, (isZero_zero _).mono _⟩
  obtain ⟨Q, q, g, hq, _, hreg, _, hladder⟩ :=
    StacksDraft.UnboundedLeftDerivedFunctor.exists_sequence_quasiIso_truncLE P
      (regularSum t) hcover M
  let D := Functor.ofSequence g
  let s : Cocone D := Cocone.mk M
    (NatTrans.ofSequence (fun n => q n ≫ M.ιTruncLE (n : ℤ)) (fun n => by
      rw [Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map]
      exact (hladder n).trans (Category.comp_id _).symm))
  refine ⟨_, (colimit.isColimit D).desc s, fun i => ?_,
    StacksDraft.UnboundedLeftDerivedFunctor.quasiIso_of_isColimit_of_quasiIso_truncLE q hq
      (colimit.isColimit D) _ (fun n => (colimit.isColimit D).fac s n)⟩
  exact regularColimit t (isColimitOfPreserves (HomologicalComplex.eval C (.up ℤ) i)
    (colimit.isColimit D)) (fun n => hreg n i)

private theorem leftLinear {A B : Type*} [Category* A] [Category* B]
    [Preadditive A] [Preadditive B] [Linear Λ A] [Linear Λ B]
    {F : A ⥤ B} {G : B ⥤ A} [G.Linear Λ] (adj : F ⊣ G) : F.Linear Λ := by
  rw [Functor.linear_iff]
  intro X r
  apply (adj.homEquiv X (F.obj X)).injective
  have hn := adj.homEquiv_naturality_left (r • 𝟙 X) (𝟙 (F.obj X))
  rw [Category.comp_id, Linear.smul_comp, Category.id_comp] at hn
  rw [hn, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    Functor.map_smul, Linear.comp_smul]

end Regular

section Sheaves

variable {Y : Scheme.{0}} {R : Type 1} [CommRing R]
local notation "J" => Scheme.smallEtaleTopology Y

private theorem regularCover [IsDomain R] (t : R) (ht : t ≠ 0) (X : Sheaf J (ModuleCat.{1} R)) :
    ∃ (Z : Sheaf J (ModuleCat.{1} R)) (_ : Mono (t • 𝟙 Z)) (p : Z ⟶ X), Epi p := by
  let P := X.obj ⋙ forget (ModuleCat.{1} R) ⋙ ModuleCat.free R
  let ε : P ⟶ X.obj := Functor.whiskerLeft X.obj (ModuleCat.adj R).counit
  have : ∀ U, Epi (ε.app U) := fun U =>
    (ModuleCat.epi_iff_surjective _).2 (fun x => ⟨ModuleCat.freeMk x, by
      exact ModuleCat.freeDesc_apply (M := X.obj.obj U) (𝟙 _) x⟩)
  have : Epi ε := NatTrans.epi_of_epi_app _
  let F := presheafToSheaf J (ModuleCat.{1} R)
  have : (sheafToPresheaf J (ModuleCat.{1} R)).Linear R := ⟨fun _ _ => rfl⟩
  have : F.Linear R := leftLinear (sheafificationAdjunction J _)
  have hε : Epi (F.map ε) := inferInstance
  let a : F.obj X.obj ≅ X := (sheafificationNatIso J _).symm.app X
  refine ⟨F.obj P, ?_, F.map ε ≫ a.hom, inferInstance⟩
  have : ∀ U, Mono ((t • 𝟙 P).app U) := fun U =>
    (ModuleCat.mono_iff_injective _).mpr (IsSMulRegular.of_ne_zero (M := (X.obj.obj U →₀ R)) ht)
  have := NatTrans.mono_of_mono_app (t • 𝟙 P)
  rw [← F.map_id, ← F.map_smul]
  infer_instance

private theorem decalageSections (t : R) (K : CochainComplex (Sheaf J (ModuleCat.{1} R)) ℤ)
    (h : ∀ i, Mono (t • 𝟙 (K.X i))) (i : ℤ) (U : Y.Etaleᵒᵖ) :
    IsSMulRegular ((K.X i).obj.obj U) t ∧ Function.Injective ((decalageι t K i).hom.app U) ∧
    (∀ z, (K.d i (i+1)).hom.app U ((decalageι t K i).hom.app U z) =
      t • (decalageι t K (i+1)).hom.app U (((decalageComplex t K h).d i (i+1)).hom.app U z)) ∧
    ∀ z, z ∈ Set.range ((decalageι t K i).hom.app U) ↔ ∃ y, (K.d i (i+1)).hom.app U z = t • y := by
  let F := sheafToPresheaf J (ModuleCat.{1} R) ⋙ (evaluation _ _).obj U
  have := h (i + 1)
  have := h i
  refine ⟨(ModuleCat.mono_iff_injective (F.map (t • 𝟙 (K.X i)))).mp inferInstance,
    (ModuleCat.mono_iff_injective (F.map (decalageι t K i))).mp inferInstance, ?_, ?_⟩
  · intro z
    have eq : decalageι t K i ≫ K.d i (i+1) =
        t • ((decalageComplex t K h).d i (i+1) ≫ decalageι t K (i+1)) := by
      exact (smul_decalageDiv t K i).symm.trans (congrArg (fun u => t • u)
        (by rw [decalageComplex_d]; exact (decalageD_comp_ι t K h i).symm))
    exact ConcreteCategory.congr_hom (congrArg (fun u => F.map u) eq) z
  · let G := F ⋙ forget (ModuleCat.{1} R)
    have hp := (IsPullback.of_hasPullback (K.d i (i+1)) (t • 𝟙 (K.X (i+1)))).map G
    intro z
    exact (Set.ext_iff.mp (Types.range_fst_of_isPullback hp) z).trans
      (exists_congr fun _ => eq_comm)

end Sheaves


section QuasiIso

open HomologicalComplex

variable {Λ : Type*} [CommRing Λ] {C : Type*} [Category* C] [Abelian C] [Linear Λ C]
  {t : Λ} {K L : CochainComplex C ℤ} {Z : C}

private theorem eta_d_ι (h : ∀ i, Mono (t • 𝟙 (K.X i))) (i : ℤ) :
    (decalageComplex t K h).d i (i+1) ≫ decalageι t K (i+1) = decalageDiv t K i := by
  rw [decalageComplex_d]
  exact decalageD_comp_ι t K h i

private theorem eta_map_ι (h : ∀ i, Mono (t • 𝟙 (K.X i)))
    (k : ∀ i, Mono (t • 𝟙 (L.X i))) (f : K ⟶ L) (i : ℤ) :
    (decalageMap t h k f).f i ≫ decalageι t L i = decalageι t K i ≫ f.f i :=
  decalageMapCycles_comp_ι t f i

private theorem eta_cycle (h : ∀ i, Mono (t • 𝟙 (K.X i))) {i : ℤ}
    (x : Z ⟶ (decalageComplex t K h).X i)
    (hx : x ≫ (decalageComplex t K h).d i (i+1) = 0) :
    (x ≫ decalageι t K i) ≫ K.d i (i+1) = 0 := by
  erw [Category.assoc, ← smul_decalageDiv, ← eta_d_ι h, Linear.comp_smul,
    ← Category.assoc, hx, zero_comp, smul_zero]

private theorem eta_divisible (h : ∀ i, Mono (t • 𝟙 (K.X i))) {i : ℤ}
    (y : Z ⟶ K.X i) (x : Z ⟶ K.X (i+1)) (hy : y ≫ K.d i (i+1) = t • x) :
    ∃ z : Z ⟶ (decalageComplex t K h).X i,
      z ≫ decalageι t K i = y ∧ z ≫ (decalageComplex t K h).d i (i+1) ≫ decalageι t K (i+1) = x := by
  have a : y ≫ K.d i (i+1) = x ≫ (t • 𝟙 _) := by
    rw [Linear.comp_smul, Category.comp_id, hy]
  refine ⟨pullback.lift y x a, pullback.lift_fst _ _ _, ?_⟩
  rw [eta_d_ι]
  exact pullback.lift_snd _ _ _

private theorem eta_mono (h : ∀ i, Mono (t • 𝟙 (K.X i)))
    (k : ∀ i, Mono (t • 𝟙 (L.X i))) (f : K ⟶ L) [QuasiIso f] (i : ℤ) :
    Mono (homologyMap (decalageMap t h k f) (i+1)) := by
  have hi : (ComplexShape.up ℤ).prev (i+1) = i := ComplexShape.prev_eq' _ rfl
  have hj : (ComplexShape.up ℤ).next (i+1) = i+1+1 := ComplexShape.next_eq' _ rfl
  apply (mono_homologyMap_iff_up_to_refinements _ _ _ _ hi hj).mpr
  intro Z x hx y hy
  have cyc : (t • (x ≫ decalageι t K (i+1))) ≫ K.d (i+1) (i+1+1) = 0 := by
    rw [Linear.smul_comp, eta_cycle h x hx, smul_zero]
  have bd : (t • (x ≫ decalageι t K (i+1))) ≫ f.f (i+1) = (y ≫ decalageι t L i) ≫ L.d i (i+1) := by
    erw [Linear.smul_comp, Category.assoc, ← eta_map_ι h k, ← Category.assoc, hy,
      Category.assoc, eta_d_ι, Category.assoc, ← smul_decalageDiv, Linear.comp_smul]
  obtain ⟨Z', π, hπ, u, hu⟩ :=
    (mono_homologyMap_iff_up_to_refinements f _ _ _ hi hj).mp inferInstance _ cyc _ bd
  rw [Linear.comp_smul] at hu
  obtain ⟨v, _, hv⟩ := eta_divisible h u _ hu.symm
  refine ⟨Z', π, hπ, v, ?_⟩
  have := h (i+1+1)
  erw [← cancel_mono (decalageι t K (i+1)), Category.assoc, Category.assoc, hv]
  rfl

private theorem eta_epi (h : ∀ i, Mono (t • 𝟙 (K.X i)))
    (k : ∀ i, Mono (t • 𝟙 (L.X i))) (f : K ⟶ L) [QuasiIso f] (i : ℤ) :
    Epi (homologyMap (decalageMap t h k f) (i+1)) := by
  have hi : (ComplexShape.up ℤ).prev (i+1) = i := ComplexShape.prev_eq' _ rfl
  have hj : (ComplexShape.up ℤ).next (i+1) = i+1+1 := ComplexShape.next_eq' _ rfl
  apply (epi_homologyMap_iff_up_to_refinements _ _ _ _ hi hj).mpr
  intro Z y hy
  obtain ⟨Z', π, hπ, x, hx, z, hz⟩ :=
    (epi_homologyMap_iff_up_to_refinements f _ _ _ hi hj).mp inferInstance _ (eta_cycle k y hy)
  obtain ⟨u, hu, hu'⟩ := eta_divisible h x 0 (by rw [hx, smul_zero])
  obtain ⟨v, _, hv⟩ := eta_divisible k (t • z) (z ≫ L.d i (i+1)) (Linear.smul_comp ..)
  have := h (i+1+1+1)
  have := k (i+1+1)
  refine ⟨Z', π, hπ, u, ?_, v, ?_⟩
  · erw [← cancel_mono (decalageι t K (i+1+1)), Category.assoc, zero_comp, hu']
  · erw [← cancel_mono (decalageι t L (i+1)), Preadditive.add_comp, Category.assoc,
      Category.assoc, Category.assoc, eta_map_ι, ← Category.assoc u, hu, hv, hz]

private theorem eta_quasiIso (h : ∀ i, Mono (t • 𝟙 (K.X i)))
    (k : ∀ i, Mono (t • 𝟙 (L.X i))) (f : K ⟶ L) [QuasiIso f] :
    QuasiIso (decalageMap t h k f) := by
  rw [quasiIso_iff]
  intro i
  rw [quasiIsoAt_iff_isIso_homologyMap]
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, i = j + 1 := ⟨i - 1, by omega⟩
  have := eta_mono h k f j
  have := eta_epi h k f j
  exact isIso_of_mono_of_epi _

end QuasiIso


section Localize

-- Adapt the argument for torsion-free modules in StacksFrontier.Homology.Eta.Derived
-- to any resolving full subcategory of an abelian category.
variable {C : Type*} [Category* C] [Abelian C] (P : ObjectProperty C)
  [P.ContainsZero] [HasBinaryBiproducts P.FullSubcategory]

local notation "Inc" => Functor.mapHomotopyCategory (ObjectProperty.ι P) (ComplexShape.up ℤ)
local notation "U₀" => Functor.mapHomologicalComplex (ObjectProperty.ι P) (ComplexShape.up ℤ)

private theorem localizeHomotopy
    (hres : ∀ M : CochainComplex C ℤ, ∃ (K : CochainComplex C ℤ) (p : K ⟶ M),
      (∀ i, P (K.X i)) ∧ QuasiIso p) :
    (Inc ⋙ DerivedCategory.Qh).IsLocalization
      ((HomotopyCategory.quasiIso C (.up ℤ)).inverseImage Inc) := by
  let I := Inc
  let W := HomotopyCategory.quasiIso C (ComplexShape.up ℤ)
  let D : ObjectProperty (HomotopyCategory C (ComplexShape.up ℤ)) :=
    I.essImage
  let : D.IsTriangulated := by dsimp [D]; infer_instance
  let Φ : LocalizerMorphism (W.inverseImage D.ι) W :=
    { functor := D.ι, map := le_rfl }
  have hW : W.IsSaturated :=
    (HomotopyCategory.isSaturated_subcategoryAcyclic_and_quasiIso_and_kernel_eq
      (DerivedCategory.Qh (C := C))).2.1.1
  let : W.IsCompatibleWithTriangulation := by
    dsimp only [W]
    rw [HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
    infer_instance
  let : Φ.HasLeftResolutions := by
    intro X
    obtain ⟨K, q, hreg, hq⟩ := hres X.as
    let K' := HomologicalComplex.liftObjectProperty P K hreg
    let Y := (HomotopyCategory.quotient _ _).obj K'
    let e : I.obj Y ≅ (HomotopyCategory.quotient _ _).obj K := Iso.refl _
    let YP : D.FullSubcategory := ⟨I.obj Y, ⟨Y, ⟨Iso.refl _⟩⟩⟩
    let a : D.ι.obj YP ⟶ X := e.hom ≫ (HomotopyCategory.quotient _ _).map q
    have he : W e.hom := by
      change W (𝟙 _)
      exact W.id_mem _
    exact ⟨⟨a, by
      dsimp only [W, a]
      exact (HomotopyCategory.quasiIso _ _).comp_mem _ _
        he
        ((HomotopyCategory.quotient_map_mem_quasiIso_iff q).2 hq)⟩⟩
  have hΦ :=
    (D.isSaturated_and_isCompatibleWithTriangulation_inverseImage_ι_and_isLocalizedEquivalence
      W hW).2.2
  let : Φ.IsLocalizedEquivalence := hΦ inferInstance
  let : (D.ι ⋙ DerivedCategory.Qh).IsLocalization (W.inverseImage D.ι) := by
    change (Φ.functor ⋙ DerivedCategory.Qh).IsLocalization (W.inverseImage D.ι)
    exact CategoryTheory.LocalizerMorphism.IsLocalizedEquivalence.isLocalization
      Φ DerivedCategory.Qh
  let E : (HomotopyCategory P.FullSubcategory (ComplexShape.up ℤ)) ≌
      D.FullSubcategory := I.toEssImage.asEquivalence
  let J : E.symm.functor ⋙ I ≅ D.ι :=
    CategoryTheory.Functor.isoWhiskerLeft E.inverse (Functor.toEssImageCompι I).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      CategoryTheory.Functor.isoWhiskerRight E.counitIso D.ι ≪≫
      D.ι.leftUnitor
  let WT := W.inverseImage I
  have hLoc : (I ⋙ DerivedCategory.Qh).IsLocalization WT := by
    apply CategoryTheory.Functor.IsLocalization.of_equivalence_source
      (D.ι ⋙ DerivedCategory.Qh) (W.inverseImage D.ι)
      (I ⋙ DerivedCategory.Qh) WT E.symm
    · intro X Y g hg
      apply (W.inverseImage I).le_isoClosure
      exact (W.arrow_mk_iso_iff
        (((Functor.mapArrowFunctor _ _).mapIso J).app (Arrow.mk g))).2 hg
    · intro X Y g hg
      change IsIso (DerivedCategory.Qh.map (I.map g))
      exact Localization.inverts DerivedCategory.Qh W _ hg
    · exact CategoryTheory.Functor.isoWhiskerRight J DerivedCategory.Qh
  exact hLoc


private theorem localizeComplex
    (hres : ∀ M : CochainComplex C ℤ, ∃ (K : CochainComplex C ℤ) (p : K ⟶ M),
      (∀ i, P (K.X i)) ∧ QuasiIso p) :
    (U₀ ⋙ DerivedCategory.Q).IsLocalization
      ((HomologicalComplex.quasiIso C (.up ℤ)).inverseImage U₀) := by
  let Q := HomotopyCategory.quotient P.FullSubcategory (ComplexShape.up ℤ)
  let W := (HomologicalComplex.quasiIso C (.up ℤ)).inverseImage U₀
  let W' := (HomotopyCategory.quasiIso C (.up ℤ)).inverseImage Inc
  have : (Inc ⋙ DerivedCategory.Qh).IsLocalization W' := localizeHomotopy P hres
  let e : U₀ ⋙ DerivedCategory.Q ≅ Q ⋙ Inc ⋙ DerivedCategory.Qh :=
    (Functor.isoWhiskerLeft U₀ (DerivedCategory.quotientCompQhIso C)).symm ≪≫
      Functor.isoWhiskerRight
        (Functor.mapHomotopyCategoryFactors P.ι (ComplexShape.up ℤ)).symm DerivedCategory.Qh ≪≫
      Functor.associator _ _ _
  have iffQ {X Y : CochainComplex P.FullSubcategory ℤ} (f : X ⟶ Y) :
      W' (Q.map f) ↔ W f := by
    change HomotopyCategory.quasiIso C _ ((Inc).map (Q.map f)) ↔ _
    rw [show (Inc).map (Q.map f) = (HomotopyCategory.quotient C _).map ((U₀).map f) from
      Functor.mapHomotopyCategory_map P.ι f]
    exact HomotopyCategory.quotient_map_mem_quasiIso_iff _
  have hcomp : (Q ⋙ Inc ⋙ DerivedCategory.Qh).IsLocalization W := by
    refine Functor.IsLocalization.comp _ _
      (HomologicalComplex.homotopyEquivalences P.FullSubcategory (ComplexShape.up ℤ))
      W' W ?_ ?_ ?_
    · rw [← MorphismProperty.IsInvertedBy.iff_of_iso _ e]
      intro X Y f hf
      have : QuasiIso ((U₀).map f) := hf
      change IsIso (DerivedCategory.Q.map ((U₀).map f))
      infer_instance
    · intro X Y f hf
      have : IsIso (Q.map f) :=
        HomotopyCategory.quotient_inverts_homotopyEquivalences _ _ _ hf
      apply (iffQ f).mp
      change HomotopyCategory.quasiIso C _ ((Inc).map (Q.map f))
      exact MorphismProperty.of_isIso _ _
    · intro X Y f hf
      obtain ⟨g, rfl⟩ := Q.map_surjective f
      exact MorphismProperty.map_mem_map _ _ _ ((iffQ g).mp hf)
  exact Functor.IsLocalization.of_equivalence_target
    (L := Q ⋙ Inc ⋙ DerivedCategory.Qh) _ _ CategoryTheory.Equivalence.refl
    (Functor.rightUnitor _ ≪≫ e.symm)

end Localize


section Functoriality

open ZeroObject

variable {Λ : Type*} [CommRing Λ] {C : Type*} [Category* C] [Abelian C] [Linear Λ C]
  (t : Λ)

private def regularObjects (C : Type*) [Category* C] [Abelian C] [Linear Λ C] :
    ObjectProperty C := fun X => Mono (t • 𝟙 X)

local notation "P₀" => regularObjects t C
local notation "U₀" => Functor.mapHomologicalComplex (ObjectProperty.ι P₀) (ComplexShape.up ℤ)

private theorem regularBiproducts : HasBinaryBiproducts (P₀).FullSubcategory := by
  constructor
  intro X Y
  let b : BinaryBicone X Y := {
    pt := ⟨X.obj ⊞ Y.obj, regularSum t _ _ X.property Y.property⟩
    fst := ObjectProperty.homMk biprod.fst
    snd := ObjectProperty.homMk biprod.snd
    inl := ObjectProperty.homMk biprod.inl
    inr := ObjectProperty.homMk biprod.inr
    inl_fst := ObjectProperty.hom_ext P₀ biprod.inl_fst
    inl_snd := ObjectProperty.hom_ext P₀ biprod.inl_snd
    inr_fst := ObjectProperty.hom_ext P₀ biprod.inr_fst
    inr_snd := ObjectProperty.hom_ext P₀ biprod.inr_snd }
  apply hasBinaryBiproduct_of_total b
  exact ObjectProperty.hom_ext P₀ biprod.total

private def etaFunctor : CochainComplex (P₀).FullSubcategory ℤ ⥤ CochainComplex C ℤ where
  obj K := decalageComplex t ((U₀).obj K) (fun i => (K.X i).property)
  map {K L} f := decalageMap t (K := (U₀).obj K) (L := (U₀).obj L)
    (fun i => (K.X i).property) (fun i => (L.X i).property)
    ((U₀).map f)
  map_id K := by
    apply HomologicalComplex.Hom.ext
    funext i
    have : Mono (t • 𝟙 (((U₀).obj K).X (i+1))) := (K.X (i+1)).property
    erw [← cancel_mono (decalageι t ((U₀).obj K) i), eta_map_ι, (U₀).map_id,
      HomologicalComplex.id_f, HomologicalComplex.id_f, Category.id_comp, Category.comp_id]
  map_comp {K L M} f g := by
    apply HomologicalComplex.Hom.ext
    funext i
    have : Mono (t • 𝟙 (((U₀).obj M).X (i+1))) := (M.X (i+1)).property
    erw [← cancel_mono (decalageι t ((U₀).obj M) i), eta_map_ι, Functor.map_comp,
      HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, eta_map_ι,
      ← Category.assoc, ← Category.assoc, eta_map_ι]
    rfl


private theorem existsEta [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C]
    (hcover : ∀ X : C, ∃ (Y : C) (_ : Mono (t • 𝟙 Y)) (p : Y ⟶ X), Epi p) :
    ∃ L : DerivedCategory C ⥤ DerivedCategory C, computesEta t L := by
  have : (P₀).ContainsZero := ⟨0, isZero_zero _, (isZero_zero _).mono _⟩
  have : HasBinaryBiproducts (P₀).FullSubcategory := regularBiproducts t
  let W := (HomologicalComplex.quasiIso C (.up ℤ)).inverseImage U₀
  let Q := U₀ ⋙ DerivedCategory.Q
  have : Q.IsLocalization W := localizeComplex P₀ (regularResolution t hcover)
  let E := etaFunctor (C := C) t ⋙ DerivedCategory.Q
  have hE : W.IsInvertedBy E := by
    intro K L f hf
    have : QuasiIso ((U₀).map f) := hf
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso C _).mpr
      (eta_quasiIso (t := t) (K := (U₀).obj K) (L := (U₀).obj L)
        (fun i => (K.X i).property) (fun i => (L.X i).property) ((U₀).map f))
  let e := Localization.fac E hE Q
  refine ⟨Localization.lift E hE Q, (computesEta_def _ _).mpr ⟨fun K h =>
    e.app (HomologicalComplex.liftObjectProperty P₀ K h), ?_⟩⟩
  intro K L h k f
  let g : HomologicalComplex.liftObjectProperty P₀ K h ⟶
      HomologicalComplex.liftObjectProperty P₀ L k :=
    { f i := ObjectProperty.homMk (f.f i)
      comm' := fun i j hij => ObjectProperty.hom_ext P₀ (f.comm i j) }
  exact e.hom.naturality g

end Functoriality

section Models

variable {Y : Scheme.{0}} {R : Type 1} [CommRing R] [IsDomain R]

/-- Paper: Complete §III.4.5.3.1, p. 348. Existence of the derived décalage functor
on the small étale site, computed naturally on termwise regular complexes. -/
public theorem existsEtaleDecalage (t : R) (ht : t ≠ 0) :
    ∃ L : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{1} R)) ⥤
      DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{1} R)), computesEta t L := by
  have : AB5OfSize.{0, 0} (ModuleCat.{1} R) := AB5OfSize_of_univLE.{0, 0, 1, 1} _
  exact existsEta t (regularCover t ht)

/-- Paper: Complete §IV.2.5.2 (3), p. 424. A termwise regular representative and
the sectionwise description of the décalage on it. -/
public theorem etaleDecalageModel (t : R) (ht : t ≠ 0)
    (L : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{1} R)) ⥤
      DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{1} R))) (hL : computesEta t L)
    (K : DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{1} R))) :
    ∃ (A B : CochainComplex (Sheaf Y.smallEtaleTopology (ModuleCat.{1} R)) ℤ)
      (_ : DerivedCategory.Q.obj A ≅ K) (_ : DerivedCategory.Q.obj B ≅ L.obj K)
      (j : ∀ i, B.X i ⟶ A.X i), ∀ i U,
      IsSMulRegular ((A.X i).obj.obj U) t ∧ Function.Injective ((j i).hom.app U) ∧
      (∀ z, (A.d i (i+1)).hom.app U ((j i).hom.app U z) =
        t • (j (i+1)).hom.app U ((B.d i (i+1)).hom.app U z)) ∧
      ∀ z, z ∈ Set.range ((j i).hom.app U) ↔ ∃ y, (A.d i (i+1)).hom.app U z = t • y := by
  have : AB5OfSize.{0, 0} (ModuleCat.{1} R) := AB5OfSize_of_univLE.{0, 0, 1, 1} _
  obtain ⟨e, _⟩ := (computesEta_def _ _).mp hL
  obtain ⟨A, u, hA, hu⟩ :=
    regularResolution t (regularCover t ht) (DerivedCategory.Q.objPreimage K)
  let a := asIso (DerivedCategory.Q.map u) ≪≫ DerivedCategory.Q.objObjPreimageIso K
  exact ⟨A, decalageComplex t A hA, a, (e A hA).symm ≪≫ L.mapIso a,
    decalageι t A, decalageSections t A hA⟩

end Models

end Masullo.PartIV.Shtukas
