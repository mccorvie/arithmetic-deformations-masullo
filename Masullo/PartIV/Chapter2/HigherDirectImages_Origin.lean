module

public import Masullo.PartIV.Chapter2.FixedVectorRank
public import Masullo.PartIV.Chapter2.HigherDirectImages_Decalage
import Masullo.PartIV.Chapter2.HigherDirectImages_Origin_Imports

/-! Complete IV.2.5.3, p. 427. Finiteness at the origin.

After derived reduction by h, the shift in the second Milnor tower vanishes.
The resulting single completion gives control in the two adjacent degrees. -/

noncomputable section

namespace Masullo.PartIV.Shtukas.DirectImage

open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard
local notation "bc" => derivedBaseChangeFunctor

open CategoryTheory.Pretriangulated Opposite Limits CountableMilnorTower CochainComplex
open CochainComplex.DerivedExtensionScalars
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

section
variable {A B : Type} [CommRing A] [CommRing B]

open DerivedCategory (Q)

-- The adjunction unit lands in a complex of B-modules, so it kills b.
private theorem bc_map_smul_zero (f : A →+* B) (b : A) (hb : f b = 0)
    (X : DerivedCategory (ModuleCat.{0} A)) (u : X ⟶ X) :
    (bc f).map (b • u) = 0 := by
  let F := derivedExtensionScalarsGeneral.{0,0,0} f
  let U := ModuleCat.restrictScalars.{0} f
  let J := F.functor.obj X
  let L := Q.objPreimage J
  let e := U.mapDerivedCategory.mapIso (Q.objObjPreimageIso J).symm ≪≫ U.mapDerivedCategoryFactors.app L
  have hzero : b • 𝟙 ((U.mapHomologicalComplex (.up ℤ)).obj L) = 0 := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun z => ?_
    change f b • (show L.X n from z) = 0
    rw [hb, zero_smul]
  have hz : b • 𝟙 (U.mapDerivedCategory.obj J) = 0 := by
    apply (cancel_mono e.hom).mp
    have e0 := congrArg Q.map hzero
    rw [Functor.map_smul, Q.map_id, Q.map_zero] at e0
    rw [Linear.smul_comp, Category.id_comp, Limits.zero_comp]
    rw [← Category.comp_id e.hom, ← Linear.comp_smul]
    exact (congrArg (e.hom ≫ ·) e0).trans Limits.comp_zero
  change F.functor.map (b • u) = 0
  apply (F.adjunction.homEquiv X (F.functor.obj X)).injective
  rw [F.adjunction.homAddEquiv_zero]
  have he := F.adjunction.homEquiv_naturality_left (b • u) (𝟙 J)
  rw [Category.comp_id, Linear.smul_comp] at he
  refine he.trans ?_
  rw [← Category.comp_id (u ≫ _), ← Linear.comp_smul]
  exact (congrArg (_ ≫ ·) hz).trans Limits.comp_zero

-- A tower with transition maps divisible by b becomes acyclic after reduction modulo b.
private theorem weighted_limit_zero (f : A →+* B) (b : A) (hb : f b = 0)
    {X : ℕ → CochainComplex (ModuleCat.{0} A) ℤ}
    (d : ∀ n, X (n+1) ⟶ X n) :
    IsZero ((bc f).obj (Q.obj (countableMilnorFunctor.obj
      (Functor.ofOpSequence (X := X) (fun n => b • d n))))) := by
  let T := Functor.ofOpSequence (X := X) (fun n => b • d n)
  let F := (derivedExtensionScalarsGeneral.{0,0,0} f).functor
  let z : (∏ᶜ X) ⟶ (∏ᶜ X) := Pi.lift fun n => Pi.π X (n+1) ≫ d n
  have hm : oneMinusShift T = 𝟙 (∏ᶜ X) - b • z := by
    apply Pi.hom_ext
    intro n
    refine (oneMinusShift_π T n).trans ?_
    dsimp only [T]
    rw [Functor.ofOpSequence_map_homOfLE_succ]
    change Pi.π X n - Pi.π X (n+1) ≫ (b • d n) = (𝟙 _ - b • z) ≫ Pi.π X n
    dsimp only [z]
    rw [Preadditive.sub_comp, Category.id_comp, Linear.smul_comp, Linear.comp_smul, Pi.lift_comp_π]
  apply (Triangle.isZero₁_iff_isIso₂ _ (F.map_distinguished _
    (DerivedCategory.mappingCocone_triangle_distinguished (oneMinusShift T)))).mpr
  change IsIso ((derivedExtensionScalarsGeneral.{0,0,0} f).functor.map (Q.map (oneMinusShift T)))
  have he := bc_map_smul_zero f b hb (Q.obj (∏ᶜ X)) (Q.map z)
  have hid : F.map (Q.map (𝟙 (∏ᶜ X) - b • z)) = 𝟙 _ := by
    rw [Q.map_sub, Functor.map_smul, Q.map_id, F.map_sub, F.map_id,
      show F.map (b • Q.map z) = 0 from he, sub_zero]
  have hh : F.map (Q.map (oneMinusShift T)) = 𝟙 _ :=
    (congrArg (fun g => F.map (Q.map g)) hm).trans hid
  change IsIso (F.map (Q.map (oneMinusShift T)))
  rw [hh]
  infer_instance

private theorem coneTower_exact
    {X Y : ℕ → CochainComplex (ModuleCat.{0} A) ℤ}
    (dx : ∀ n, X (n + 1) ⟶ X n) (dy : ∀ n, Y (n + 1) ⟶ Y n)
    (u : ∀ n, X n ⟶ Y n) (hu : ∀ n, u (n + 1) ≫ dy n = dx n ≫ u n)
    (dz : ∀ n, mappingCone (u (n + 1)) ⟶ mappingCone (u n))
    (hdz : ∀ n, dz n = mappingCone.map _ _ (dx n) (dy n) (hu n)) :
    let T := Functor.ofOpSequence (X := fun n => mappingCone (u n)) dz
    let L := Functor.ofOpSequence (X := fun n => (X n)⟦(1 : ℤ)⟧) (fun n => (dx n)⟦(1 : ℤ)⟧')
    ∃ (a : Q.obj (countableMilnorFunctor.obj (Functor.ofOpSequence dy)) ⟶
        Q.obj (countableMilnorFunctor.obj T)) (b : Q.obj (countableMilnorFunctor.obj T) ⟶
        Q.obj (countableMilnorFunctor.obj L)) (δ : _),
      Triangle.mk a b δ ∈ distTriang _ := by
  dsimp only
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
  let seq := ShortComplex.mk i p (by
    apply NatTrans.ext
    funext n
    exact (mappingCone.triangleRotateShortComplex (u n.unop)).zero)
  have h (n : ℕᵒᵖ) : (seq.map ((evaluation _ _).obj n)).ShortExact :=
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).mpr fun j =>
      (mappingCone.triangleRotateShortComplexSplitting (u n.unop) j).shortExact)
  have hmono (n : ℕᵒᵖ) : Mono (seq.f.app n) := (h n).mono_f
  have hepi (n : ℕᵒᵖ) : Epi (seq.g.app n) := (h n).epi_g
  let : Mono seq.f := NatTrans.mono_of_mono_app seq.f
  let : Epi seq.g := NatTrans.epi_of_epi_app seq.g
  have hS : seq.ShortExact := by
    refine { exact := ?_ }
    rw [ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
    apply NatTrans.ext
    funext n
    exact (IsZero.of_iso ((ShortComplex.exact_iff_isZero_homology _).mp (h n).exact)
      (seq.mapHomologyIso ((evaluation _ _).obj n)).symm).eq_of_src _ _
  let hT := countableMilnorFunctor_map_shortExact seq hS
  exact ⟨_, _, _, DerivedCategory.triangleOfSES_distinguished hT⟩

private theorem pair_origin (K : CochainComplex (ModuleCat.{0} A) ℤ)
    (f : A →+* B) (a b : A) (hb : f b = 0) :
    Nonempty ((bc f).obj (Q.obj (countableMilnorFunctor.obj
      (Functor.ofOpSequence (derivedElemStep a K)))) ≅
        (bc f).obj (Q.obj (derivedPairCompletion a b K))) := by
  let v := fun n : ℕ => (b ^ (n + 1)) • 𝟙 (derivedElemStage a K n)
  have hv (n : ℕ) : v (n + 1) ≫ derivedElemStep a K n =
      (b • derivedElemStep a K n) ≫ v n := by
    simp only [v, Linear.smul_comp, Linear.comp_smul, Category.comp_id, Category.id_comp, smul_smul]
    rw [pow_succ _ (n + 1), mul_comm (_ ^ (n + 1)) _]
  obtain ⟨u, w, δ, h⟩ := coneTower_exact (X := derivedElemStage a K) (Y := derivedElemStage a K)
    (fun n => b • derivedElemStep a K n) (derivedElemStep a K) v hv
    (derivedPairStep a b K) (derivedPairStep_def a b K)
  let F := (derivedExtensionScalarsGeneral.{0,0,0} f).functor
  have hi : IsIso (F.map u) := by
    apply (Triangle.isZero₃_iff_isIso₁ _ (F.map_distinguished _ h)).mp
    exact weighted_limit_zero f b hb (X := fun n => (derivedElemStage a K n)⟦(1 : ℤ)⟧)
      (fun n => (derivedElemStep a K n)⟦(1 : ℤ)⟧')
  have he : derivedPairOneMinusShift a b K =
      oneMinusShift (Functor.ofOpSequence (derivedPairStep a b K)) := by
    apply Pi.hom_ext
    intro n
    refine (derivedPairOneMinusShift_π a b K n).trans ?_
    simpa only [Functor.ofOpSequence_map_homOfLE_succ] using!
      (oneMinusShift_π (Functor.ofOpSequence (derivedPairStep a b K)) n).symm
  have ht : derivedPairCompletion a b K = countableMilnorFunctor.obj
      (Functor.ofOpSequence (derivedPairStep a b K)) :=
    congrArg (fun g : (∏ᶜ derivedPairStage a b K) ⟶ (∏ᶜ derivedPairStage a b K) => mappingCocone g) he
  rw [ht]
  let e := asIso (F.map u)
  exact ⟨e⟩

private theorem rangeIso_of_ge (T : Triangle (DerivedCategory (ModuleCat.{0} A)))
    (h : T ∈ distTriang _) (b i : ℤ) (hi : i < b) (hz : T.obj₃.IsGE b) :
    IsIso ((DerivedCategory.homologyFunctor _ i).map T.mor₁) := by
  have : Epi ((DerivedCategory.homologyFunctor _ i).map T.mor₁) := by
    rw [DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff _ h i]
    exact (DerivedCategory.isZero_of_isGE T.obj₃ b i hi).eq_of_tgt _ _
  have : Mono ((DerivedCategory.homologyFunctor _ i).map T.mor₁) := by
    rw [DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff _ h (i - 1) i (by omega)]
    exact (DerivedCategory.isZero_of_isGE T.obj₃ b (i - 1) (by omega)).eq_of_src _ _
  exact isIso_of_mono_of_epi _

private theorem fibre_ge (T : Triangle (DerivedCategory (ModuleCat.{0} A)))
    (h : T ∈ distTriang _) (b : ℤ)
    (hiso : ∀ j, j < b → IsIso ((DerivedCategory.homologyFunctor _ j).map T.mor₂)) :
    T.obj₁.IsGE b := by
  rw [DerivedCategory.isGE_iff]
  intro j hj
  have := hiso j hj
  have := hiso (j - 1) (by omega)
  apply (DerivedCategory.HomologySequence.exact₁ _ h (j - 1) j (by omega)).isZero_X₂
  · exact (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff _ h (j - 1) j
      (by omega)).mp inferInstance
  · exact (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff _ h j).mp inferInstance

variable [IsNoetherianRing A]

-- Finite cohomology over the complete noetherian ring makes the difference
-- operator on the scalar tower invertible on cohomology below c.
private theorem scalarTower_ge (K : CochainComplex (ModuleCat.{0} A) ℤ)
    (I : Ideal A) [IsAdicComplete I A] (a : A) (ha : a ∈ I) (c : ℤ)
    (hf : ∀ j, j < c → Module.Finite A (coh (DerivedCategory.Q.obj K) j)) :
    (DerivedCategory.Q.obj (countableMilnorFunctor.obj
      (Functor.ofOpSequence (X := fun _ => K) (fun _ => a • 𝟙 K)))).IsGE c := by
  obtain ⟨δ, hδ⟩ := map_quasiIso_and_milnor_triangle.2
      (Functor.ofOpSequence (X := fun _ => K) (fun _ => a • 𝟙 K))
  simp only [Functor.ofOpSequence_map_homOfLE_succ] at hδ
  apply fibre_ge _ hδ
  intro j hj
  have hm : DerivedCategory.Q.map (a • 𝟙 K) = a • 𝟙 (DerivedCategory.Q.obj K) :=
    (Functor.map_smul DerivedCategory.Q a (𝟙 K)).trans
      (congrArg (a • ·) (DerivedCategory.Q.map_id K))
  change IsIso ((DerivedCategory.homologyFunctor _ j).map
    (milnorMap (fun _ : ℕ => DerivedCategory.Q.obj K) (fun _ => DerivedCategory.Q.map (a • 𝟙 K))))
  rw [hm]
  let M := coh (DerivedCategory.Q.obj K) j
  have : Module.Finite A M := hf j hj
  have hc : IsDerivedCompleteModule I M :=
    (isDerivedCompleteModule_of_isAdicComplete_and_adicCompletion_surjective A I M).1
      (AdicCompletion.isAdicComplete_of_finite_of_isNoetherianRing I M)
  exact (isIso_homology_map_oneSubSmulShift_iff A _ a j).mpr
    ((isDerivedCompleteAt_single_iff_isIso_oneSubSmulShift M a).mp (hc a ha))

private theorem milnor_const (K : CochainComplex (ModuleCat.{0} A) ℤ) :
    Nonempty (Q.obj K ≅ Q.obj (countableMilnorFunctor.obj
      (Functor.ofOpSequence (X := fun _ => K) (fun _ => 𝟙 K)))) := by
  let F := Functor.ofOpSequence (X := fun _ => K) (fun _ => 𝟙 K)
  let z : (Functor.const ℕᵒᵖ).obj K ⟶ F :=
    NatTrans.ofOpSequence (fun _ => 𝟙 K) (fun n => by
      rw [Functor.ofOpSequence_map_homOfLE_succ]
      rfl)
  let C := TowerAugmentation.ofCone (constCone ℕᵒᵖ K)
  let : ∀ n : ℕ, Epi (((Functor.const ℕᵒᵖ).obj K).map (homOfLE (Nat.le_succ n)).op) :=
    fun _ => inferInstanceAs (Epi (𝟙 K))
  have hC : QuasiIso C.augmentationMap :=
    quasiIso_augmentationMap_ofCone _ (isLimitConstCone ℕᵒᵖ K)
  have qz : QuasiIso (countableMilnorFunctor.map z) :=
    map_quasiIso_and_milnor_triangle.1 z (fun _ => inferInstanceAs (QuasiIso (𝟙 K)))
  let e := asIso (Q.map C.augmentationMap)
  let d := asIso (Q.map (countableMilnorFunctor.map z))
  exact ⟨e ≪≫ d⟩

private theorem elem_finite (K : CochainComplex (ModuleCat.{0} A) ℤ)
    (I : Ideal A) [IsAdicComplete I A] (a : A) (ha : a ∈ I) (i : ℤ)
    (hf : ∀ n, n ≤ i + 1 → Module.Finite A (coh (Q.obj K) n)) :
    Module.Finite A (coh (Q.obj (countableMilnorFunctor.obj
      (Functor.ofOpSequence (derivedElemStep a K)))) i) := by
  let u := fun n : ℕ => (a ^ (n + 1)) • 𝟙 K
  have hu (n : ℕ) : u (n + 1) ≫ 𝟙 K = (a • 𝟙 K) ≫ u n := by
    simp only [u, Linear.comp_smul, Category.comp_id, smul_smul]
    rw [pow_succ _ (n + 1), mul_comm (_ ^ (n + 1)) _]
  obtain ⟨v, w, δ, h⟩ := coneTower_exact (X := fun _ => K) (Y := fun _ => K)
    (fun _ => a • 𝟙 K) (fun _ => 𝟙 K) u hu (derivedElemStep a K) (derivedElemStep_def a K)
  have hs (j : ℤ) (hj : j < i + 1) : Module.Finite A (coh (Q.obj (K⟦(1 : ℤ)⟧)) j) := by
    have he : coh (Q.obj (K⟦(1 : ℤ)⟧)) j ≅ coh (Q.obj K) (1+j) :=
      (DerivedCategory.homologyFunctorFactors _ j).app _ ≪≫
        ((HomologicalComplex.homologyFunctor _ (.up ℤ) 0).shiftIso 1 j (1+j) rfl).app K ≪≫
        (DerivedCategory.homologyFunctorFactors _ (1+j)).symm.app K
    have := hf (1+j) (by omega)
    exact Module.Finite.equiv he.symm.toLinearEquiv
  have hz := scalarTower_ge (K⟦(1 : ℤ)⟧) I a ha _ hs
  have hi : IsIso ((DerivedCategory.homologyFunctor _ i).map v) := rangeIso_of_ge _ h (i+1) i (by omega) hz
  obtain ⟨e⟩ := milnor_const K
  let e' := asIso ((DerivedCategory.homologyFunctor _ i).map v)
  let d : coh (Q.obj K) i ≅ coh (Q.obj (countableMilnorFunctor.obj
      (Functor.ofOpSequence (derivedElemStep a K)))) i := (DerivedCategory.homologyFunctor _ i).mapIso e ≪≫ e'
  have := hf i (by omega)
  exact Module.Finite.equiv d.toLinearEquiv

private theorem finite_middle {M N P : Type} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [AddCommGroup P] [Module A P]
    (f : M →ₗ[A] N) (g : N →ₗ[A] P) (h : Function.Exact f g)
    [Module.Finite A M] [Module.Finite A P] : Module.Finite A N := by
  apply Module.Finite.of_exact (f := f) (g := g.rangeRestrict) _ g.surjective_rangeRestrict
  intro x
  exact (show g.rangeRestrict x = 0 ↔ g x = 0 from Subtype.ext_iff).trans (h x)

private theorem finite_restrict (f : A →+* B) (Y : ModuleCat.{0} B)
    (h : Module.Finite A ((ModuleCat.restrictScalars f).obj Y)) :
    Module.Finite B Y := by
  let g : (ModuleCat.restrictScalars f).obj Y →ₛₗ[f] Y :=
    { toFun := fun y => y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_surjective g (fun y => ⟨y, rfl⟩)

private theorem finite_reduction [IsDomain A] (f : A →+* B) (hf : Function.Surjective f)
    (b : A) (ht : RingHom.ker f = Ideal.span {b}) (hne : b ≠ 0)
    (K : DerivedCategory (ModuleCat.{0} A)) (i : ℤ)
    (h : Module.Finite A (coh K i)) (h' : Module.Finite A (coh K (i+1))) :
    Module.Finite B (coh ((bc f).obj K) i) := by
  obtain ⟨P, l, hP, hp, hl, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{0,0} (Q.objPreimage K)
  have : IsIso (Q.map l) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ l).mpr hl
  let e := asIso (Q.map l) ≪≫ Q.objObjPreimageIso K
  let F := derivedExtensionScalarsGeneral.{0,0,0} f
  let U := ModuleCat.restrictScalars.{0} f
  let L := ((ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)).obj P
  have hic := F.comparison_isIso_of_kFlat P hP
  let d : Q.obj L ≅ (bc f).obj K := (asIso (F.comparison.app P)).symm ≪≫ F.functor.mapIso e
  obtain ⟨h₀, hs⟩ := Reduction.reduction_shortExact f hf b ht P (fun j ↦ by
    have := hp j
    exact smul_right_injective (P.X j) hne)
  let T := DerivedCategory.triangleOfSES hs
  have hT := DerivedCategory.triangleOfSES_distinguished hs
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} A) i
  have hm : Module.Finite A (H.obj T.obj₂) :=
    (Module.Finite.equiv_iff (H.mapIso e).toLinearEquiv).mpr h
  have hn : Module.Finite A ((DerivedCategory.homologyFunctor (ModuleCat.{0} A) (i+1)).obj T.obj₁) :=
    (Module.Finite.equiv_iff ((DerivedCategory.homologyFunctor (ModuleCat.{0} A) (i+1)).mapIso e).toLinearEquiv).mpr h'
  have hz : Module.Finite A (H.obj T.obj₃) := finite_middle (H.map T.mor₂).hom
    (DerivedCategory.HomologySequence.δ T i (i+1) rfl).hom
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (DerivedCategory.HomologySequence.exact₃ _ hT i (i+1) rfl))
  let j : H.obj T.obj₃ ≅ U.obj (coh ((bc f).obj K) i) :=
    H.mapIso ((U.mapDerivedCategoryFactors.app L).symm ≪≫ U.mapDerivedCategory.mapIso d) ≪≫
      (U.mapDerivedCategoryHomologyIso i).app _
  exact finite_restrict f _ (Module.Finite.equiv j.toLinearEquiv)

private theorem finite_pair_origin [IsDomain A] (f : A →+* B) (hf : Function.Surjective f)
    (I : Ideal A) [IsAdicComplete I A] (a b : A) (ha : a ∈ I)
    (ht : RingHom.ker f = Ideal.span {b}) (hne : b ≠ 0)
    (K : CochainComplex (ModuleCat.{0} A) ℤ) (i : ℤ)
    (h : ∀ n, n ≤ i + 2 → Module.Finite A (coh (Q.obj K) n)) :
    Module.Finite B (coh ((bc f).obj (Q.obj (derivedPairCompletion a b K))) i) := by
  have hb : f b = 0 := RingHom.mem_ker.mp (ht.symm ▸ Ideal.mem_span_singleton_self b)
  obtain ⟨e⟩ := pair_origin K f a b hb
  apply (Module.Finite.equiv_iff ((DerivedCategory.homologyFunctor _ i).mapIso e).toLinearEquiv).mp
  apply finite_reduction f hf b ht hne
  · exact elem_finite K I a ha i (fun j hj => h j (by omega))
  · exact elem_finite K I a ha (i+1) (fun j hj => h j (by omega))

end

section Specialization

open DerivedCategory (Q)
variable {A B : Type} [CommRing A] [CommRing B]

-- The comparison obtained from the one-parameter tower is already an
-- isomorphism modulo the remaining parameter.
private theorem residue_comparison (f : A →+* B) (a b : A) (hb : f b = 0)
    (K : CochainComplex (ModuleCat.{0} A) ℤ) :
    let r := Ideal.Quotient.mk (Ideal.span {f a})
    ∃ u : (bc f).obj (Q.obj K) ⟶ (bc f).obj (Q.obj (derivedPairCompletion a b K)),
      IsIso ((bc r).map u) := by
  intro r
  have he : derivedElemOneMinusShift a K =
      oneMinusShift (Functor.ofOpSequence (derivedElemStep a K)) := by
    apply Pi.hom_ext
    intro n
    refine (derivedElemOneMinusShift_π a K n).trans ?_
    simpa only [Functor.ofOpSequence_map_homOfLE_succ] using!
      (oneMinusShift_π (Functor.ofOpSequence (derivedElemStep a K)) n).symm
  let j : derivedElemCompletion a K ≅
      countableMilnorFunctor.obj (Functor.ofOpSequence (derivedElemStep a K)) :=
    eqToIso (congrArg (fun d : (∏ᶜ derivedElemStage a K) ⟶ (∏ᶜ derivedElemStage a K) =>
      mappingCocone d) he)
  obtain ⟨e⟩ := pair_origin K f a b hb
  let u := Q.map (derivedElemCompletionMap a K)
  have ha : r.comp f a = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hu : IsIso ((bc r).map ((bc f).map u)) :=
    (NatIso.isIso_map_iff (baseChangeComp f r) u).mpr
      (DeformedDeRhamReduction.specialization_completion_general (r.comp f) a ha K)
  refine ⟨(bc f).map u ≫ (bc f).map (Q.map j.hom) ≫ e.hom, ?_⟩
  rw [Functor.map_comp, Functor.map_comp]
  infer_instance

end Specialization

section Disc
open DerivedCategory (Q)

open RingTheory.TorIndependence

private theorem powerSeriesMap_flat {R T : Type} [CommRing R] [CommRing T]
    [IsNoetherianRing R] {f : R →+* T} (hf : f.Flat) : (PowerSeries.map f).Flat := by
  let A := PowerSeries R
  let B := PowerSeries T
  let I : Ideal A := Ideal.span {PowerSeries.X}
  let := (PowerSeries.map f).toAlgebra
  have hX : algebraMap A B PowerSeries.X = PowerSeries.X := PowerSeries.map_X f
  have hI : I.map (algebraMap A B) = Ideal.span {PowerSeries.X} := by
    rw [Ideal.map_span, Set.image_singleton, hX]
  have hc : IsAdicComplete I B := by
    apply (IsAdicComplete.map_algebraMap_iff («S» := B) I B).mp
    rw [hI, ← PowerSeries.ker_constantCoeff, RingHom.ker_eq_comap_bot]
    exact PowerSeries.isAdicComplete_comap_constantCoeff _
  have hr : IsSMulRegular B (PowerSeries.X : A) := by
    rw [← isSMulRegular_algebraMap_iff B, hX]
    exact PowerSeries.X_mul_injective
  -- Modulo X the map of power series rings is the original coefficient map.
  let J := I.map (algebraMap A B)
  let e := (PowerSeries.quotientSpanXAlgEquiv R R).toRingEquiv
  let e' := (Ideal.quotEquivOfEq hI).trans (PowerSeries.quotientSpanXAlgEquiv T T).toRingEquiv
  have he : e'.toRingHom.comp (algebraMap (A ⧸ I) (B ⧸ J)) = f.comp e.toRingHom := by
    apply RingHom.ext
    intro z
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [RingHom.comp_apply, Ideal.Quotient.algebraMap_quotient_map_quotient]
    exact (PowerSeries.quotientSpanXAlgEquiv_mk (A := T) (PowerSeries.map f p)).trans
      ((PowerSeries.constantCoeff_map f p).trans
        (congrArg f (PowerSeries.quotientSpanXAlgEquiv_mk (A := R) p)).symm)
  have hflat : Module.Flat (A ⧸ I) (B ⧸ J) := by
    rw [← RingHom.flat_algebraMap_iff, ← RingHom.Flat.comp_iff_of_bijective_left
      (g := e'.toRingHom) e'.bijective, he]
    exact (RingHom.Flat.of_bijective (f := e.toRingHom) e.bijective).comp hf
  have := Disc.flatReduction (T := B) (PowerSeries.X : A)
  exact Module.Flat.of_flat_quotSMulTop_of_isAdicComplete hr

private theorem localDiscFlat {H : Type} [Field H] [NumberField H]
    (w : HeightOneSpectrum (𝓞 H)) : (localDiscMap w).Flat :=
  powerSeriesMap_flat (RingHom.flat_algebraMap_iff.mpr inferInstance)

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H}
local notation "S" => PowerSeries (𝓞 H)
local notation "π[" x "]" => LocalGround.intMap (canonicalLocalGround g (PlaceIndex.liesOver x))
  (canonicalLocalUniformizer (PlaceIndex.v x))

/-- Paper: Complete III.4.2.4.2–3, pp. 323–324. The origin of the local
completion receives the base change of the global origin by a map inducing
an isomorphism after derived reduction modulo the base uniformizer. -/
public theorem origin_mod_uniformizer (x : PlaceIndex F H)
    (M : DerivedCategory (ModuleCat.{0} S)) :
    let V := x.w.adicCompletionIntegers H
    let o := PowerSeries.constantCoeff (R := 𝓞 H)
    let p := PowerSeries.constantCoeff (R := V)
    let r := Ideal.Quotient.mk (Ideal.span {π[x]})
    ∃ u : (bc (algebraMap (𝓞 H) V)).obj ((bc o).obj M) ⟶
        (bc p).obj (localCompletion (g := g) x M), IsIso ((bc r).map u) := by
  intro V o p r
  let l := localDiscMap x.w
  let i := algebraMap (𝓞 H) V
  have hs : i.comp o = p.comp l := by
    apply RingHom.ext
    intro z
    simp only [o, p, l, localDiscMap, i, RingHom.comp_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
    rfl
  let N := (bc l).obj M
  let e : (bc i).obj ((bc o).obj M) ≅ (bc p).obj (Q.obj (Q.objPreimage N)) :=
    (baseChangeComp o i).app M ≪≫
      eqToIso (congrArg (fun f : S →+* V => (bc f).obj M) hs) ≪≫
      ((baseChangeComp l p).app M).symm ≪≫ (bc p).mapIso (Q.objObjPreimageIso N).symm
  obtain ⟨v,hv⟩ := residue_comparison p (PowerSeries.C π[x]) PowerSeries.X
    PowerSeries.constantCoeff_X (Q.objPreimage N)
  dsimp only [p] at hv
  rw [PowerSeries.constantCoeff_C] at hv
  refine ⟨e.hom ≫ v, ?_⟩
  have : IsIso ((bc r).map v) := hv
  exact (bc r).map_comp e.hom v ▸ (inferInstance : IsIso ((bc r).map e.hom ≫ (bc r).map v))

private theorem finite_origin (x : PlaceIndex F H)
    (K : DerivedCategory (ModuleCat.{0} S)) (i : ℕ) (hf : finiteThrough K i) :
    let V := x.w.adicCompletionIntegers H
    Module.Finite V (coh ((bc (PowerSeries.constantCoeff (R := V))).obj
      (localCompletion (g := g) x K)) i) := by
  intro V
  let D := PowerSeries V
  let I := (IsLocalRing.maximalIdeal V).comap (PowerSeries.constantCoeff (R := V))
  let a : D := PowerSeries.C π[x]
  let f := localDiscMap x.w
  let N := (bc f).obj K
  let P := Q.objPreimage N
  have : IsAdicComplete I D := PowerSeries.isAdicComplete_comap_constantCoeff _
  have ha : a ∈ I := by
    show PowerSeries.constantCoeff a ∈ IsLocalRing.maximalIdeal V
    rw [show PowerSeries.constantCoeff a = _ from PowerSeries.constantCoeff_C _,
      ← localUniformizer_span_eq_maximalIdeal (canonicalLocalGround g x.liesOver)
        _ (canonicalLocalUniformizer_irreducible x.v)]
    exact Ideal.mem_span_singleton_self _
  refine finite_pair_origin PowerSeries.constantCoeff PowerSeries.constantCoeff_surj I a PowerSeries.X
    ha PowerSeries.ker_constantCoeff PowerSeries.X_ne_zero P i ?_
  intro n hn
  have : Module.Finite S (coh K n) := hf n hn
  have he : Module.Finite D (PullbackModule f (coh K n)) :=
    Module.Finite.base_change S (ScalarTarget f) (coh K n)
  let e := (DerivedCategory.homologyFunctor (ModuleCat.{0} D) n).mapIso
    (Q.objObjPreimageIso N) ≪≫ (flatDerivedHomologyIso f (localDiscFlat x.w) n).app K
  exact (Module.Finite.equiv_iff e.symm.toLinearEquiv).mp he

/-- Paper: Complete IV.2.5.3, p. 427. Finiteness after specializing and inverting the uniformizer. -/
public theorem finite_origin_field (x : PlaceIndex F H)
    (K : DerivedCategory (ModuleCat.{0} S)) (i : ℕ) (hf : finiteThrough K i) :
    let V := x.w.adicCompletionIntegers H
    let E := x.w.adicCompletion H
    let R := PullbackModule (x.w.adicCompletionIntegers H).subtype
      (coh (A := V) ((bc (PowerSeries.constantCoeff (R := V))).obj
        (localCompletion (g := g) x K)) i)
    Module.Finite E R := by
  intro V E R
  have h := finite_origin (g := g) x K i hf
  let M := coh (A := V) ((bc (PowerSeries.constantCoeff (R := V))).obj
    (localCompletion (g := g) x K)) i
  have : Module.Finite V M := h
  exact Module.Finite.base_change V (ScalarTarget V.subtype) M

end Disc
end Masullo.PartIV.Shtukas.DirectImage

namespace Masullo.PartIV.Shtukas.DirectImage

open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard

local notation "bc" => derivedBaseChangeFunctor

open AlgebraicGeometry Opposite Limits Masullo.ADII.Scholze Masullo.ADII.Higher

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)
local notation "D[" x "]" => PowerSeries (HeightOneSpectrum.adicCompletionIntegers H (PlaceIndex.w x))
local notation "φ[" x "]" => IntegralModel.localFrobenius G (canonicalLocalGround g (PlaceIndex.liesOver x))
local notation "π[" x "]" => LocalGround.intMap (canonicalLocalGround g (PlaceIndex.liesOver x))
  (canonicalLocalUniformizer (PlaceIndex.v x))

local notation "Sm" => ObjectProperty.FullSubcategory (smoothBSchemes H)

private theorem rank_after_lift {V : Type} [CommRing V] (M : ModuleCat.{0} V) :
    Module.rank (ULift.{1} V) ((moduleCatLift V).obj M) =
      Cardinal.lift.{1} (Module.rank V M) := by
  let e : (moduleCatLift V).obj M ≃+ M := (ULift.moduleEquiv (R := V) (M := M)).toAddEquiv
  have eq := lift_rank_eq_of_equiv_equiv (ULift.ringEquiv (R := V)) e
    (ULift.ringEquiv (R := V)).bijective (fun r m => by rfl)
  simpa only [Cardinal.lift_id, Cardinal.lift_umax, Cardinal.lift_uzero] using eq

private theorem rank_after_field {V E M : Type} [CommRing V] [Field E]
    [AddCommGroup M] [Module V M] (f : V →+* E) (hf : Function.Injective f) :
    Module.rank E (PullbackModule f M) = Module.rank V M := by
  let : Algebra V E := f.toAlgebra
  have : FaithfulSMul V E := (faithfulSMul_iff_algebraMap_injective V E).mpr hf
  exact (TensorProduct.isBaseChange V M E).rank_eq

/-- Paper: Complete IV.2.5.3, p. 427. Finiteness and rank of the derived origin fibre.
The completion argument only needs finite cohomology through degree i+2. -/
public theorem origin_rank (X : Sm) (i : ℕ) (x : PlaceIndex F H)
    (KX : DerivedCategory (ModuleCat.{0} S)) (hf : finiteThrough KX i)
    (T : PrismaticComparison G X x KX)
    (D : sheafComparisons G x X (formsC (g := g) x X)) :
    let V := x.w.adicCompletionIntegers H
    let E := x.w.adicCompletion H
    let R := PullbackModule (x.w.adicCompletionIntegers H).subtype
      (coh (A := V) ((bc (PowerSeries.constantCoeff (R := V))).obj
        (localCompletion (g := g) x KX)) i)
    Module.Finite E R ∧ Module.finrank E R = Module.finrank (ULift.{1} V)
      ((DerivedCategory.homologyFunctor (ModuleCat.{1} (ULift.{1} V)) (i : ℤ)).obj
        (Eta.formsSections (g := g) x X)) := by
  intro V E R
  refine ⟨finite_origin_field (g := g) x KX i hf, ?_⟩
  let K := (bc (PowerSeries.constantCoeff (R := V))).obj (localCompletion (g := g) x KX)
  let L := moduleCatLift V
  let j : L.mapDerivedCategory.obj K ≅ completedCrisSections G x X :=
    L.mapDerivedCategory.mapIso T.crystallineComparison ≪≫ T.origin.computes
  let d : L.obj (coh (A := V) K i) ≅
      (DerivedCategory.homologyFunctor _ (i : ℤ)).obj (completedCrisSections G x X) :=
    ((L.mapDerivedCategoryHomologyIso (i : ℤ)).app K).symm ≪≫
      (DerivedCategory.homologyFunctor _ (i : ℤ)).mapIso j
  change Cardinal.toNat (Module.rank E R) = Cardinal.toNat _
  rw [show Module.rank E R = Module.rank V (coh K i) from
    rank_after_field (M := coh K i) V.subtype Subtype.val_injective,
    ← Eta.cris_rank G x X i D, ← d.toLinearEquiv.rank_eq, rank_after_lift, Cardinal.toNat_lift]

end Masullo.PartIV.Shtukas.DirectImage
