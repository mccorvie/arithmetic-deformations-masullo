module

public import Masullo.PartIV.Chapter2.PerfectRealizations
public import Masullo.PartIV.Chapter2.CrystalCohomologyCriterion
public import Masullo.PartIV.Chapter2.FixedVectorRank
public import Masullo.PartIV.Chapter2.HigherDirectImages
public import Masullo.PartIV.Chapter2.CohomologyCrystals
import Masullo.PartIV.Chapter2.LubinTateCohomology_Imports

/-! Complete §IV.2.5, pp. 423–430. Lubin–Tate crystals and their cohomology. -/

public section

noncomputable section

namespace Masullo.PartIV.Shtukas

open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII

attribute [local instance] HasDerivedCategory.standard

section PairCompletion

open CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite CountableMilnorTower
open CochainComplex

attribute [local instance] derivedCountableProducts

variable {A : Type} [CommRing A]

-- The quotient of the tower of cones by the target tower is the shifted source tower.
private theorem coneTower_exact
    {X Y : ℕ → CochainComplex (ModuleCat.{0} A) ℤ}
    (dx : ∀ n, X (n + 1) ⟶ X n) (dy : ∀ n, Y (n + 1) ⟶ Y n)
    (u : ∀ n, X n ⟶ Y n) (hu : ∀ n, u (n + 1) ≫ dy n = dx n ≫ u n)
    (dz : ∀ n, mappingCone (u (n + 1)) ⟶ mappingCone (u n))
    (hdz : ∀ n, dz n = mappingCone.map _ _ (dx n) (dy n) (hu n)) :
    let T := Functor.ofOpSequence (X := fun n => mappingCone (u n)) dz
    IsZero (DerivedCategory.Q.obj (countableMilnorFunctor.obj
      (Functor.ofOpSequence (X := fun n => (X n)⟦(1 : ℤ)⟧) (fun n => (dx n)⟦(1 : ℤ)⟧')))) →
    ∃ i : Functor.ofOpSequence dy ⟶ T,
      (∀ n : ℕ, i.app (op n) = mappingCone.inr (u n)) ∧
      QuasiIso (countableMilnorFunctor.map i) := by
  dsimp only
  intro hz
  let i := NatTrans.ofOpSequence (F := Functor.ofOpSequence dy)
    (G := Functor.ofOpSequence (X := fun n => mappingCone (u n)) dz)
    (fun n => mappingCone.inr (u n)) (fun n => by
      rw [Functor.ofOpSequence_map_homOfLE_succ, Functor.ofOpSequence_map_homOfLE_succ, hdz n]
      exact ((mappingCone.triangleMap _ _ _ _ (hu n)).comm₂).symm)
  let p := NatTrans.ofOpSequence
    (F := Functor.ofOpSequence (X := fun n => mappingCone (u n)) dz)
    (G := Functor.ofOpSequence (X := fun n => (X n)⟦(1 : ℤ)⟧) (fun n => (dx n)⟦(1 : ℤ)⟧'))
    (fun n => (mappingCone.triangle (u n)).mor₃) (fun n => by
      simp only [Functor.ofOpSequence_map_homOfLE_succ, hdz n]
      exact ((mappingCone.triangleMap _ _ _ _ (hu n)).comm₃).symm)
  let S := ShortComplex.mk i p (by
    apply NatTrans.ext
    funext n
    exact (mappingCone.triangleRotateShortComplex (u n.unop)).zero)
  have h (n : ℕᵒᵖ) : (S.map ((evaluation _ _).obj n)).ShortExact :=
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).mpr fun j =>
      (mappingCone.triangleRotateShortComplexSplitting (u n.unop) j).shortExact)
  have hmono (n : ℕᵒᵖ) : Mono (S.f.app n) := (h n).mono_f
  have hepi (n : ℕᵒᵖ) : Epi (S.g.app n) := (h n).epi_g
  let : Mono S.f := NatTrans.mono_of_mono_app S.f
  let : Epi S.g := NatTrans.epi_of_epi_app S.g
  have hS : S.ShortExact := by
    refine { exact := ?_ }
    rw [ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
    apply NatTrans.ext
    funext n
    exact (IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology _).mp (h n).exact)
      (S.mapHomologyIso ((evaluation _ _).obj n)).symm).eq_of_src _ _
  let hT := countableMilnorFunctor_map_shortExact S hS
  refine ⟨i, fun _ => rfl, (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp ?_⟩
  exact (Triangle.isZero₃_iff_isIso₁ _ (DerivedCategory.triangleOfSES_distinguished hT)).mp hz

private theorem coneMap_smul {X Y X' Y' : CochainComplex (ModuleCat.{0} A) ℤ}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {a : X ⟶ X'} {b : Y ⟶ Y'}
    (h : f ≫ b = a ≫ f') (t : A) :
    t • mappingCone.map f f' a b h =
      mappingCone.map f f' (t • a) (t • b) (by rw [Linear.comp_smul, Linear.smul_comp, h]) := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.smul_f_apply, mappingCone.map,
    mappingCone.desc_f _ _ _ _ n (n + 1) rfl, HomComplex.Cochain.zero_cochain_comp_v, HomComplex.Cochain.ofHom_v,
    HomologicalComplex.comp_f, Linear.smul_comp, Linear.comp_smul, smul_add]

private theorem perfect_derivedComplete (I : Ideal A) [IsAdicComplete I A]
    (K : DerivedCategory (ModuleCat.{0} A)) (hK : StacksDraft.Perfect.IsPerfect K) :
    IsDerivedComplete I K := by
  obtain ⟨P, _, _, _, _, hfin, hproj, ⟨e⟩⟩ := hK
  apply DerivedCompleteRecurrence.isDerivedComplete_of_iso e.symm
  let C : ObjectProperty (ModuleCat.{0} A) := fun N => IsDerivedCompleteModule I N
  have hs := AdicWeakSerre.derivedCompleteModules_isWeakSerreClass_and_homology_iff A I
  let : C.IsWeakSerreClass := hs.1
  have hterms (n : ℤ) : C (P.X n) := by
    let := hfin n
    let := hproj n
    exact (isDerivedCompleteModule_of_isAdicComplete_and_adicCompletion_surjective A I (P.X n)).1
      (IsAdicComplete.of_finite_projective I (P.X n))
  apply (hs.2 _).mp
  intro n
  apply C.prop_of_iso ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} A) n).app P).symm
  exact C.prop_of_isColimit_cokernelCofork (P.homologyIsCokernel _ n rfl) (hterms _)
    (C.prop_of_isLimit_kernelFork (P.cyclesIsKernel n _ rfl) (hterms n) (hterms _))

private theorem milnorIso_map {C : Type*} [Category* C] [Preadditive C]
    [HasProductsOfShape ℕ C] (F : C ⥤ C) [F.Additive] [F.IsEquivalence]
    (X Y : ℕ → C) (d : ∀ n, X (n + 1) ⟶ X n) (t : ∀ n, Y (n + 1) ⟶ Y n)
    (e : ∀ n, F.obj (X n) ≅ Y n)
    (he : ∀ n, F.map (d n) ≫ (e n).hom = (e (n + 1)).hom ≫ t n)
    (h : IsIso (milnorMap X d)) : IsIso (milnorMap Y t) := by
  let E := PreservesProduct.iso F X ≪≫ Pi.mapIso e
  have hp (n : ℕ) : E.hom ≫ Pi.π Y n = F.map (Pi.π X n) ≫ (e n).hom := by
    dsimp only [E, Iso.trans_hom]
    rw [Category.assoc, Pi.mapIso_hom_π, PreservesProduct.iso_hom, piComparison_comp_π_assoc]
  have hE : F.map (milnorMap X d) ≫ E.hom = E.hom ≫ milnorMap Y t := by
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, hp, ← F.map_comp_assoc, milnorMap_π, F.map_sub, F.map_comp,
      Preadditive.sub_comp, Category.assoc, he, Category.assoc E.hom, milnorMap_π,
      Preadditive.comp_sub, hp, ← Category.assoc E.hom, hp, Category.assoc]
  rw [show milnorMap Y t = E.inv ≫ F.map (milnorMap X d) ≫ E.hom by
    rw [hE, E.inv_hom_id_assoc]]
  infer_instance

private theorem tower_shift_zero {X : ℕ → CochainComplex (ModuleCat.{0} A) ℤ}
    (d : ∀ n, X (n + 1) ⟶ X n)
    (h : IsZero (DerivedCategory.Q.obj (countableMilnorFunctor.obj (Functor.ofOpSequence d)))) :
    IsZero (DerivedCategory.Q.obj (countableMilnorFunctor.obj
      (Functor.ofOpSequence (X := fun n => (X n)⟦(1 : ℤ)⟧) (fun n => (d n)⟦(1 : ℤ)⟧')))) := by
  let Q := DerivedCategory.Q (C := ModuleCat.{0} A)
  let F := CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{0} A)) (1 : ℤ)
  obtain ⟨δ, hδ⟩ := map_quasiIso_and_milnor_triangle.2 (Functor.ofOpSequence d)
  obtain ⟨ε, hε⟩ := map_quasiIso_and_milnor_triangle.2
    (Functor.ofOpSequence (X := fun n => (X n)⟦(1 : ℤ)⟧) (fun n => (d n)⟦(1 : ℤ)⟧'))
  simp only [Functor.ofOpSequence_map_homOfLE_succ] at hδ hε
  have hD := (Triangle.isZero₁_iff_isIso₂ _ hδ).mp h
  apply (Triangle.isZero₁_iff_isIso₂ _ hε).mpr
  exact milnorIso_map F (fun n => Q.obj (X n)) (fun n => Q.obj ((X n)⟦(1 : ℤ)⟧))
    (fun n => Q.map (d n)) (fun n => Q.map ((d n)⟦(1 : ℤ)⟧'))
    (fun n => (Q.commShiftIso (1 : ℤ)).symm.app (X n))
    (fun n => (Q.commShiftIso (1 : ℤ)).inv.naturality (d n)) hD

private theorem scalarTower_zero (K : CochainComplex (ModuleCat.{0} A) ℤ)
    (a : A) (ha : IsDerivedCompleteAt (DerivedCategory.Q.obj K) a) :
    IsZero (DerivedCategory.Q.obj (countableMilnorFunctor.obj
      (Functor.ofOpSequence (X := fun _ => K) (fun _ => a • 𝟙 K)))) := by
  obtain ⟨δ, hδ⟩ := map_quasiIso_and_milnor_triangle.2
      (Functor.ofOpSequence (X := fun _ => K) (fun _ => a • 𝟙 K))
  simp only [Functor.ofOpSequence_map_homOfLE_succ] at hδ
  apply (Triangle.isZero₁_iff_isIso₂ _ hδ).mpr
  have hm : DerivedCategory.Q.map (a • 𝟙 K) = a • 𝟙 (DerivedCategory.Q.obj K) :=
    (Functor.map_smul DerivedCategory.Q a (𝟙 K)).trans
      (congrArg (a • ·) (DerivedCategory.Q.map_id K))
  change IsIso (milnorMap (fun _ : ℕ => DerivedCategory.Q.obj K)
    (fun _ => DerivedCategory.Q.map (a • 𝟙 K)))
  rw [hm]
  exact isDerivedCompleteAt_iff_isIso.mp ha

-- The outer Koszul cone scales the inner transitions by b, giving weights b and b * a.
private theorem weightedElemTower_zero (K : CochainComplex (ModuleCat.{0} A) ℤ)
    (a b : A) (hb : IsDerivedCompleteAt (DerivedCategory.Q.obj K) b)
    (hab : IsDerivedCompleteAt (DerivedCategory.Q.obj K) (b * a)) :
    IsZero (DerivedCategory.Q.obj (countableMilnorFunctor.obj
      (Functor.ofOpSequence (fun n => b • derivedElemStep a K n)))) := by
  let u := fun n : ℕ => (a ^ (n + 1)) • 𝟙 K
  have hu (n : ℕ) : u (n + 1) ≫ (b • 𝟙 K) = ((b * a) • 𝟙 K) ≫ u n := by
    simp only [u, Linear.comp_smul, Category.comp_id, smul_smul]
    congr 1
    ring
  have ht (n : ℕ) : b • derivedElemStep a K n =
      mappingCone.map (u (n + 1)) (u n) ((b * a) • 𝟙 K) (b • 𝟙 K) (hu n) := by
    rw [derivedElemStep_def]
    simpa only [smul_smul] using! coneMap_smul
      (f := u (n + 1)) (f' := u n) (a := a • 𝟙 K) (b := 𝟙 K) (by
        simp only [u, Linear.comp_smul, Category.comp_id, smul_smul]
        rw [pow_succ a (n + 1), mul_comm (a ^ (n + 1)) a]) b
  have hz := scalarTower_zero K (b * a) hab
  have hz' := tower_shift_zero (X := fun _ => K) (fun _ => (b * a) • 𝟙 K) hz
  obtain ⟨i, _, hi⟩ := coneTower_exact (X := fun _ => K) (Y := fun _ => K)
    (fun _ => (b * a) • 𝟙 K) (fun _ => b • 𝟙 K) u hu
    (fun n => b • derivedElemStep a K n) ht hz'
  have := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hi
  exact (scalarTower_zero K b hb).of_iso (asIso (DerivedCategory.Q.map
    (countableMilnorFunctor.map i))).symm

private theorem milnor_comp {X Y Z : Tower.{0, 0} (A := A)} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : QuasiIso (countableMilnorFunctor.map f))
    (hg : QuasiIso (countableMilnorFunctor.map g)) :
    QuasiIso (countableMilnorFunctor.map (f ≫ g)) := by
  rw [Functor.map_comp]
  exact quasiIso_comp _ _ (hφ := hf) (hφ' := hg)

private theorem pairTowerAugmentation (K : CochainComplex (ModuleCat.{0} A) ℤ)
    (a b : A) (ha : IsDerivedCompleteAt (DerivedCategory.Q.obj K) a)
    (hb : IsDerivedCompleteAt (DerivedCategory.Q.obj K) b)
    (hab : IsDerivedCompleteAt (DerivedCategory.Q.obj K) (b * a)) :
    let T := Functor.ofOpSequence (X := derivedPairStage a b K) (derivedPairStep a b K)
    ∃ p : (Functor.const ℕᵒᵖ).obj K ⟶ T,
      (∀ n : ℕ, p.app (op n) = mappingCone.inr ((a ^ (n + 1)) • 𝟙 K) ≫
        mappingCone.inr ((b ^ (n + 1)) • 𝟙 (derivedElemStage a K n))) ∧
      QuasiIso (countableMilnorFunctor.map p) := by
  dsimp only
  let u := fun n : ℕ => (a ^ (n + 1)) • 𝟙 K
  have hu (n : ℕ) : u (n + 1) ≫ 𝟙 K = (a • 𝟙 K) ≫ u n := by
    simp only [u, Linear.comp_smul, Category.comp_id, smul_smul]
    rw [pow_succ _ (n + 1), mul_comm (_ ^ (n + 1)) _]
  have ha' := tower_shift_zero (X := fun _ => K) (fun _ => a • 𝟙 K) (scalarTower_zero K a ha)
  obtain ⟨i, hi, qi⟩ := coneTower_exact (X := fun _ => K) (Y := fun _ => K)
    (fun _ => a • 𝟙 K) (fun _ => 𝟙 K) u hu (derivedElemStep a K)
    (derivedElemStep_def a K) ha'
  let v := fun n : ℕ => (b ^ (n + 1)) • 𝟙 (derivedElemStage a K n)
  have hv (n : ℕ) : v (n + 1) ≫ derivedElemStep a K n =
      (b • derivedElemStep a K n) ≫ v n := by
    simp only [v, Linear.smul_comp, Linear.comp_smul, Category.comp_id, Category.id_comp, smul_smul]
    rw [pow_succ _ (n + 1), mul_comm (_ ^ (n + 1)) _]
  have hb' := tower_shift_zero (X := derivedElemStage a K) (fun n => b • derivedElemStep a K n)
    (weightedElemTower_zero K a b hb hab)
  obtain ⟨j, hj, qj⟩ := coneTower_exact (X := derivedElemStage a K) (Y := derivedElemStage a K)
    (fun n => b • derivedElemStep a K n) (derivedElemStep a K) v hv
    (derivedPairStep a b K) (derivedPairStep_def a b K) hb'
  let F := Functor.ofOpSequence (X := fun _ => K) (fun _ => 𝟙 K)
  let z : (Functor.const ℕᵒᵖ).obj K ⟶ F :=
    NatTrans.ofOpSequence (fun _ => 𝟙 K) (fun n => by
      rw [Functor.ofOpSequence_map_homOfLE_succ]
      rfl)
  have qz : QuasiIso (countableMilnorFunctor.map z) :=
    map_quasiIso_and_milnor_triangle.1 z (fun _ => inferInstanceAs (QuasiIso (𝟙 K)))
  refine ⟨z ≫ i ≫ j, fun n => ?_, ?_⟩
  · exact (Category.id_comp (i.app (op n) ≫ j.app (op n))).trans
      (congrArg₂ (· ≫ ·) (hi n) (hj n))
  · exact milnor_comp z _ qz (milnor_comp i j qi qj)

private theorem quasiIso_lift_congr {K P : CochainComplex (ModuleCat.{0} A) ℤ}
    {d d' : P ⟶ P} (hd : d = d') {i i' : K ⟶ P} (hi : i = i')
    (h : HomComplex.δ (-1) 0 0 + HomComplex.Cochain.ofHom (i ≫ d) = 0)
    (h' : HomComplex.δ (-1) 0 0 + HomComplex.Cochain.ofHom (i' ≫ d') = 0) :
    QuasiIso (mappingCocone.lift d i 0 h) ↔ QuasiIso (mappingCocone.lift d' i' 0 h') := by
  subst d' i'
  rfl

-- Compare the given lift to the augmentation of the constant tower by naturality.
private theorem tower_lift_quasiIso (K : CochainComplex (ModuleCat.{0} A) ℤ)
    (X : ℕ → CochainComplex (ModuleCat.{0} A) ℤ) (d : ∀ n, X (n + 1) ⟶ X n)
    (p : (Functor.const ℕᵒᵖ).obj K ⟶ Functor.ofOpSequence d)
    (hp : QuasiIso (countableMilnorFunctor.map p))
    (D : (∏ᶜ X) ⟶ (∏ᶜ X)) (hD : ∀ n, D ≫ Pi.π X n = Pi.π X n - Pi.π X (n + 1) ≫ d n)
    (u : ∀ n, K ⟶ X n) (hu : ∀ n, p.app (op n) = u n)
    (h : HomComplex.δ (-1) 0 0 + HomComplex.Cochain.ofHom (Pi.lift u ≫ D) = 0) :
    QuasiIso (mappingCocone.lift D (Pi.lift u) 0 h) := by
  let C := TowerAugmentation.ofCone (constCone ℕᵒᵖ K)
  let B := TowerAugmentation.ofCone (⟨K, p⟩ : Cone (Functor.ofOpSequence d))
  let : ∀ n : ℕ, Epi (((Functor.const ℕᵒᵖ).obj K).map (homOfLE (Nat.le_succ n)).op) :=
    fun _ => inferInstanceAs (Epi (𝟙 K))
  have hC : QuasiIso C.augmentationMap :=
    quasiIso_augmentationMap_ofCone _ (isLimitConstCone ℕᵒᵖ K)
  have hB : QuasiIso B.augmentationMap := by
    have eqB : B.augmentationMap = C.augmentationMap ≫ countableMilnorFunctor.map p :=
      (Category.id_comp _).symm.trans
        (C.augmentationMap_naturality B (𝟙 K) p (fun _ => rfl))
    rw [eqB]
    exact quasiIso_comp _ _ (hφ := hC) (hφ' := hp)
  have hd : D = oneMinusShift (Functor.ofOpSequence d) := by
    apply Pi.hom_ext
    intro n
    exact (hD n).trans (by
      simpa only [Functor.ofOpSequence_map_homOfLE_succ] using!
        (oneMinusShift_π (Functor.ofOpSequence d) n).symm)
  have hi : Pi.lift u = B.productLift := by
    have he : u = fun n => p.app (op n) := funext fun n => (hu n).symm
    rw [he]
    rfl
  have h' : HomComplex.δ (-1) 0 0 + HomComplex.Cochain.ofHom
      (B.productLift ≫ oneMinusShift (Functor.ofOpSequence d)) = 0 := by
    simp only [TowerAugmentation.productLift_oneMinusShift, HomComplex.δ_zero,
      HomComplex.Cochain.ofHom_zero, add_zero]
  exact (quasiIso_lift_congr hd hi h h').mpr hB

private theorem pairAugmentation_quasiIso (K : CochainComplex (ModuleCat.{0} A) ℤ)
    (a b : A) (ha : IsDerivedCompleteAt (DerivedCategory.Q.obj K) a)
    (hb : IsDerivedCompleteAt (DerivedCategory.Q.obj K) b)
    (hab : IsDerivedCompleteAt (DerivedCategory.Q.obj K) (b * a)) :
    QuasiIso (derivedPairCompletionMap a b K) := by
  obtain ⟨p, hp, hq⟩ := pairTowerAugmentation K a b ha hb hab
  obtain ⟨h, he⟩ := derivedPairCompletionMap_lift a b K
  rw [he]
  exact tower_lift_quasiIso K _ (derivedPairStep a b K) p hq _
    (derivedPairOneMinusShift_π a b K) _ hp h

end PairCompletion

local notation "bc" => derivedBaseChangeFunctor

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothBSchemes H)
local notation "D[" x "]" => PowerSeries (HeightOneSpectrum.adicCompletionIntegers H (PlaceIndex.w x))
local notation "φ[" x "]" => IntegralModel.localFrobenius G (canonicalLocalGround g (PlaceIndex.liesOver x))

/-- Paper: Complete Proposition IV.2.5.2.1, p. 424. Completion of a perfect
complex at (w,h) is extension to D. -/
theorem perfect_local (x : PlaceIndex F H) {M : DerivedCategory (ModuleCat.{0} S)}
    (hM : StacksDraft.Perfect.IsPerfect M) : IsIso (toLocalCompletion (g := g) x M) := by
  let V := x.w.adicCompletionIntegers H
  let D := PowerSeries V
  let J := (IsLocalRing.maximalIdeal V).comap (PowerSeries.constantCoeff (R := V))
  let a : D := PowerSeries.C
    ((canonicalLocalGround g x.liesOver).intMap (canonicalLocalUniformizer x.v))
  let b : D := PowerSeries.X
  let N := (derivedBaseChangeFunctor (localDiscMap x.w)).obj M
  let K := DerivedCategory.Q.objPreimage N
  have : IsAdicComplete J D := PowerSeries.isAdicComplete_comap_constantCoeff _
  have ha : a ∈ J := by
    show PowerSeries.constantCoeff a ∈ IsLocalRing.maximalIdeal V
    rw [show PowerSeries.constantCoeff a = _ from PowerSeries.constantCoeff_C _,
      ← localUniformizer_span_eq_maximalIdeal (canonicalLocalGround g x.liesOver)
        _ (canonicalLocalUniformizer_irreducible x.v)]
    exact Ideal.mem_span_singleton_self _
  have hb : b ∈ J := by
    show PowerSeries.constantCoeff b ∈ IsLocalRing.maximalIdeal V
    rw [PowerSeries.constantCoeff_X]
    exact Ideal.zero_mem _
  have hN : StacksDraft.Perfect.IsPerfect N :=
    StacksDraft.Perfect.isPerfect_derivedExtensionScalars (localDiscMap x.w) M hM
  have hK : IsDerivedComplete J (DerivedCategory.Q.obj K) :=
    DerivedCompleteRecurrence.isDerivedComplete_of_iso (DerivedCategory.Q.objObjPreimageIso N).symm
      (perfect_derivedComplete J N hN)
  have hq := pairAugmentation_quasiIso K a b (hK a ha) (hK b hb)
    (hK (b * a) (J.mul_mem_left b ha))
  have := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr hq
  unfold toLocalCompletion
  exact IsIso.comp_isIso' inferInstance this

/-- Paper: Complete Proposition IV.2.5.2.1, p. 424. The linearization over D
using ordinary derived scalar extension for a perfect complex. -/
@[expose] def integralLinearization {M : DerivedCategory (ModuleCat.{0} S)}
    (hM : StacksDraft.Perfect.IsPerfect M) {x : PlaceIndex F H} (L : LocalComparison G x M) :
    (bc φ[x]).obj ((bc (localDiscMap x.w)).obj M) ⟶ (bc (localDiscMap x.w)).obj M :=
  letI := perfect_local (g := g) x hM
  let m := toLocalCompletion (g := g) x M
  (bc φ[x]).map m ≫ L.linear G ≫ inv m

/-- Paper: Complete Proposition IV.2.5.2.1, p. 424. The comparison after
extension along a local ring map, with the two scalar towers collapsed. -/
def restrictedLinearization {M : DerivedCategory (ModuleCat.{0} S)}
    (hM : StacksDraft.Perfect.IsPerfect M) {x : PlaceIndex F H} (L : LocalComparison G x M)
    {P : Type} [CommRing P] (ρ : D[x] →+* P) :
    (bc (ρ.comp (φ[x].comp (localDiscMap x.w)))).obj M ⟶
      (bc (ρ.comp (localDiscMap x.w))).obj M :=
  let i := localDiscMap x.w
  (baseChangeComp (φ[x].comp i) ρ).inv.app M ≫
    (bc ρ).map ((baseChangeComp i φ[x]).inv.app M ≫
      integralLinearization G hM L) ≫ (baseChangeComp i ρ).hom.app M

/-- Paper: Complete Proposition IV.2.5.2.1, p. 424. Each local restriction
is an equivalence if the original linearization becomes one. -/
theorem restricted_isIso {M : DerivedCategory (ModuleCat.{0} S)}
    (hM : StacksDraft.Perfect.IsPerfect M) {x : PlaceIndex F H} (L : LocalComparison G x M)
    {P : Type} [CommRing P] (ρ : D[x] →+* P)
    (h : IsIso ((bc ρ).map L.linearization)) :
    IsIso (restrictedLinearization G hM L ρ) := by
  have := perfect_local (g := g) x hM
  unfold restrictedLinearization integralLinearization LocalComparison.linear
  simp only [Functor.map_comp]
  infer_instance

/-- Paper: Complete Proposition IV.2.5.2.1, p. 424. Apply the criterion over
the punctured discs. Levels start at one. -/
theorem crystal_criterion {X : Sm} (C : CrystalModel G X)
    (h : StacksDraft.Perfect.IsPerfect C.M) (L : ∀ x, LocalComparison G x C.M)
    (hp : ∀ x j, IsIso ((bc (punctureMap G x j)).map (L x).linearization)) :
    let w := fun z : PunctureIndex F H => (⟨z.v, z.w, z.liesOver⟩ : PlaceIndex F H)
    let d := groundLegs G w (fun z => punctureMap G (w z) z.level)
    ∃ E : PerfectEdges d C.M, ∀ z, (E.edge z).hom =
      restrictedLinearization G h (L (w z)) (punctureMap G (w z) z.level) := by
  intro w d
  exact ⟨⟨h, fun z => @asIso _ _ _ _ _ (restricted_isIso G h (L (w z)) _
    (hp (w z) z.level))⟩, fun _ => rfl⟩

/-- Paper: Complete Proposition IV.2.5.2.1, p. 424. The same maps over U
give an adic extension of these punctured comparisons. -/
theorem crystal_criterion_adic {X : Sm} (C : CrystalModel G X)
    (h : StacksDraft.Perfect.IsPerfect C.M) (L : ∀ x, LocalComparison G x C.M)
    (hu : ∀ x, IsIso ((bc (adicMap G x)).map (L x).linearization)) :
    ∃ E : PerfectEdges (groundLegs G id (adicMap G)) C.M, ∀ x, (E.edge x).hom =
      restrictedLinearization G h (L x) (adicMap G x) := by
  exact ⟨⟨h, fun x => @asIso _ _ _ _ _ (restricted_isIso G h (L x) _ (hu x))⟩, fun _ => rfl⟩

/-- Paper: Complete Proposition IV.2.5.2.1, p. 424. An adic comparison
satisfies the puncture hypothesis of the criterion on every disc. -/
theorem adic_implies_punctures {M : DerivedCategory (ModuleCat.{0} S)}
    (x : PlaceIndex F H) (L : LocalComparison G x M)
    (hu : IsIso ((bc (adicMap G x)).map L.linearization)) (j : ℕ) :
    IsIso ((bc (punctureMap G x j)).map L.linearization) := by
  rw [← adicMap_puncture]
  exact baseChangeComp_isIso _ _ _ hu

section Restriction

open CochainComplex.DerivedExtensionScalars StacksDraft.DerivedExtensionScalarsComp

variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]

-- Both composition isomorphisms lift the same comparison on cochain complexes.
private theorem ltc296_comp_eq (f : A →+* B) (g : B →+* C) :
    baseChangeComp f g = totalDerivedExtensionScalarsComp.{0, 0} f g := by
  rw [baseChangeComp_def]
  apply Iso.ext
  refine Functor.leftDerived_ext (totalDerivedExtensionScalars.{0, 0, 0} (g.comp f)).functor
    (totalDerivedExtensionScalars.{0, 0, 0} (g.comp f)).comparison
    (HomologicalComplex.quasiIso (ModuleCat.{0} A) (ComplexShape.up ℤ)) _ _ _ ?_
  apply NatTrans.ext
  funext P
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app]
  exact (derivedExtensionScalarsCompIso_hom_app_comp_comparison f g P).trans
    (totalDerivedExtensionScalarsComp_comparison.{0, 0} f g P)

private theorem ltc296_assoc (f : A →+* B) (g : B →+* C) (h : C →+* D)
    (M : DerivedCategory (ModuleCat.{0} A)) :
    (bc h).map ((baseChangeComp f g).hom.app M) ≫ (baseChangeComp (g.comp f) h).hom.app M =
      (baseChangeComp g h).hom.app ((bc f).obj M) ≫ (baseChangeComp f (h.comp g)).hom.app M := by
  simp only [ltc296_comp_eq]
  exact totalDerivedExtensionScalarsComp_assoc.{0, 0} f g h M

-- Restrict a map between two scalar extensions, allowing the composite ring map
-- to be given by a separate presentation.
private theorem ltc296_restrict (a b : A →+* B) (g : B →+* C) (h : C →+* D)
    (k : B →+* D) (e : h.comp g = k) (M : DerivedCategory (ModuleCat.{0} A))
    (u : (bc a).obj M ⟶ (bc b).obj M) :
    (bc h).map ((baseChangeComp a g).inv.app M ≫ (bc g).map u ≫
        (baseChangeComp b g).hom.app M) ≫
        (baseChangeComp (g.comp b) h).hom.app M ≫
        eqToHom (congrArg (fun ρ => (bc (ρ.comp b)).obj M) e) =
      (baseChangeComp (g.comp a) h).hom.app M ≫
        eqToHom (congrArg (fun ρ => (bc (ρ.comp a)).obj M) e) ≫
        (baseChangeComp a k).inv.app M ≫ (bc k).map u ≫ (baseChangeComp b k).hom.app M := by
  subst k
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  have hn := (baseChangeComp g h).hom.naturality u
  rw [Functor.comp_map] at hn
  apply (cancel_epi ((bc h).map ((baseChangeComp a g).hom.app M))).mp
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id_app_assoc, Functor.map_comp,
    Category.assoc, ltc296_assoc b g h, ← Category.assoc, hn, Category.assoc,
    ← Category.assoc _ ((baseChangeComp (g.comp a) h).hom.app M),
    ltc296_assoc a g h, Category.assoc, Iso.hom_inv_id_app_assoc]

end Restriction

/-- Paper: Complete Proposition IV.2.5.2.1, p. 424. Base change of the adic restricted
linearization (over `U`, through `adicMap`) along the restriction `U → P_{j+1}` is the restricted
linearization over the `j`-th puncture (through `punctureMap`). The two sides live over
`(bc (r.comp (adicMap.comp _))).obj M` and `(bc ((punctureMap).comp _)).obj M` respectively; they are
related by the `baseChangeComp` isomorphisms and the `eqToHom` transport along
`adicMap_puncture`. -/
theorem restrictedLinearization_adic_restrict {M : DerivedCategory (ModuleCat.{0} S)}
    (hM : StacksDraft.Perfect.IsPerfect M) {x : PlaceIndex F H} (L : LocalComparison G x M)
    (j : ℕ) :
    let i := localDiscMap x.w
    let r := adicToPuncturedDisc G (𝓞 F) x.liesOver j
    (bc r).map (restrictedLinearization G hM L (adicMap G x)) ≫
        (baseChangeComp ((adicMap G x).comp i) r).hom.app M ≫
        eqToHom (congrArg (fun ρ => (bc (ρ.comp i)).obj M) (adicMap_puncture G x j)) =
      (baseChangeComp ((adicMap G x).comp (φ[x].comp i)) r).hom.app M ≫
        eqToHom (congrArg (fun ρ => (bc (ρ.comp (φ[x].comp i))).obj M)
          (adicMap_puncture G x j)) ≫
        restrictedLinearization G hM L (punctureMap G x j) := by
  intro i r
  exact ltc296_restrict (φ[x].comp i) i (adicMap G x) r (punctureMap G x j)
    (adicMap_puncture G x j) M
    ((baseChangeComp i φ[x]).inv.app M ≫ integralLinearization G hM L)

/-- Paper: Complete Proposition IV.2.5.2.1, p. 424. Functoriality for maps
respecting local data, simultaneously for U and every puncture. -/
theorem crystal_criterion_functorial {M N : DerivedCategory (ModuleCat.{0} S)}
    (h : StacksDraft.Perfect.IsPerfect M) (k : StacksDraft.Perfect.IsPerfect N)
    (x : PlaceIndex F H) (L : LocalComparison G x M) (L' : LocalComparison G x N)
    (f : M ⟶ N) (hf : integralLinearization G h L ≫ (bc (localDiscMap x.w)).map f =
      (bc φ[x]).map ((bc (localDiscMap x.w)).map f) ≫ integralLinearization G k L')
    {P : Type} [CommRing P] (ρ : D[x] →+* P) :
    restrictedLinearization G h L ρ ≫ (bc (ρ.comp (localDiscMap x.w))).map f =
      (bc (ρ.comp (φ[x].comp (localDiscMap x.w)))).map f ≫
        restrictedLinearization G k L' ρ := by
  let i := localDiscMap x.w
  have e := (baseChangeComp i φ[x]).inv.naturality f
  rw [Functor.comp_map] at e
  unfold restrictedLinearization
  rw [Category.assoc, Category.assoc, ← NatTrans.naturality, Functor.comp_map,
    NatTrans.naturality_assoc, Functor.comp_map, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, Category.assoc, hf, ← Category.assoc _ _ (integralLinearization G k L'),
    ← e, Category.assoc _ _ (integralLinearization G k L')]

end Masullo.PartIV.Shtukas
