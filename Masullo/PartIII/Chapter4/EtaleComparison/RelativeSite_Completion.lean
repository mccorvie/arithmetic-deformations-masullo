module

public import Masullo.PartIII.Chapter4.CompletedDeformation
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import TauCeti.RingTheory.AdicCompletion.Algebra
import StacksFrontier.Homology.DerivedComplete.AdicDerivedCompletionKoszul
import StacksFrontier.Homology.DerivedComplete.MilnorEpiTower
import StacksFrontier.Homology.DerivedComplete.CompleteAdic

/-! Algebraic completion facts for the relative prismatic site of Complete §III.4.4.2,
pp. 338–339. The finite-quotient square calculation follows the ordinary-prism calculation
in `PrismaticSite/FlatDescent/CechAcyclicity_Pushout`. The pair completion argument uses the
Milnor tower proof also used in Complete §IV.2.5 (`LubinTateCohomology`). Both calculations
are independent of the divided Frobenius operations. -/

public section

noncomputable section

namespace Masullo.ADIII.RelativePrismDescent

open CategoryTheory Limits Opposite
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard

section RingSquares

open CommRingCat

variable {R B C D : Type} [CommRing R] [CommRing B] [CommRing C] [CommRing D]

private theorem prismQuotientSquare {f : R →+* B} {g : R →+* C}
    {b : B →+* D} {c : C →+* D}
    (h : IsPushout (ofHom f) (ofHom g) (ofHom b) (ofHom c))
    {I : Ideal R} {J : Ideal B} {K : Ideal C} {L : Ideal D}
    (hf : I.map f = J) (hg : I.map g = K) (hb : J.map b = L) (hc : K.map c = L) :
    IsPushout (ofHom (Ideal.quotientMap J f (Ideal.map_le_iff_le_comap.mp hf.le)))
      (ofHom (Ideal.quotientMap K g (Ideal.map_le_iff_le_comap.mp hg.le)))
      (ofHom (Ideal.quotientMap L b (Ideal.map_le_iff_le_comap.mp hb.le)))
      (ofHom (Ideal.quotientMap L c (Ideal.map_le_iff_le_comap.mp hc.le))) := by
  let f' := ofHom (Ideal.quotientMap J f (Ideal.map_le_iff_le_comap.mp hf.le))
  let g' := ofHom (Ideal.quotientMap K g (Ideal.map_le_iff_le_comap.mp hg.le))
  let b' := ofHom (Ideal.quotientMap L b (Ideal.map_le_iff_le_comap.mp hb.le))
  let c' := ofHom (Ideal.quotientMap L c (Ideal.map_le_iff_le_comap.mp hc.le))
  have hw : f' ≫ b' = g' ≫ c' := by
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    exact congrArg ((Ideal.Quotient.mk L).comp ·) (congrArg CommRingCat.Hom.hom h.w)
  let u := ofHom (Ideal.Quotient.mk J)
  let v := ofHom (Ideal.Quotient.mk K)
  let w := ofHom (Ideal.Quotient.mk L)
  have cond (s : PushoutCocone f' g') :
      ofHom f ≫ u ≫ s.inl = ofHom g ≫ v ≫ s.inr :=
    congrArg (ofHom (Ideal.Quotient.mk I) ≫ ·) s.condition
  let d (s : PushoutCocone f' g') := h.desc _ _ (cond s)
  have hd (s : PushoutCocone f' g') : L ≤ RingHom.ker (d s).hom := by
    rw [← hb, Ideal.map_le_iff_le_comap]
    intro x hx
    have he : (d s).hom (b x) = s.inl.hom (Ideal.Quotient.mk J x) :=
      congrArg (fun k => CommRingCat.Hom.hom k x) (h.inl_desc _ _ (cond s))
    exact RingHom.mem_ker.mpr (he.trans (by rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]))
  let l (s : PushoutCocone f' g') := ofHom (Ideal.Quotient.lift L (d s).hom (hd s))
  have hl (s) : b' ≫ l s = s.inl :=
    CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext
      (congrArg CommRingCat.Hom.hom (h.inl_desc _ _ (cond s))))
  have hr (s) : c' ≫ l s = s.inr :=
    CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext
      (congrArg CommRingCat.Hom.hom (h.inr_desc _ _ (cond s))))
  refine ⟨⟨hw⟩, ⟨PushoutCocone.IsColimit.mk hw l hl hr ?_⟩⟩
  intro s m hm hn
  apply CommRingCat.hom_ext
  apply Ideal.Quotient.ringHom_ext
  have h₁ : w ≫ m = w ≫ l s :=
    h.hom_ext (congrArg (u ≫ ·) (hm.trans (hl s).symm))
      (congrArg (v ≫ ·) (hn.trans (hr s).symm))
  exact congrArg CommRingCat.Hom.hom h₁

/-- Completion does not change the finite reductions of a tensor square. -/
theorem completedTensor_reduction_isPushout {f : R →+* B} {g : R →+* C}
    {b : B →+* D} {c : C →+* D}
    (h : IsPushout (ofHom f) (ofHom g) (ofHom b) (ofHom c))
    {I : Ideal R} {J : Ideal B} {K : Ideal C} {L : Ideal D}
    (hf : I.map f = J) (hg : I.map g = K) (hb : J.map b = L) (hc : K.map c = L)
    (fg : L.FG) (e : ℕ) :
    let t := algebraMap D (AdicCompletion L D)
    ∀ (M : Ideal (AdicCompletion L D)), ∀ hM : L.map t = M,
    IsPushout (ofHom (Ideal.quotientMap (J ^ e) f (I := I ^ e)
        (Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow, hf]))))
      (ofHom (Ideal.quotientMap (K ^ e) g (I := I ^ e)
        (Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow, hg]))))
      (ofHom (Ideal.quotientMap (M ^ e) (t.comp b) (I := J ^ e)
        (Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow, ← Ideal.map_map, hb, hM]))))
      (ofHom (Ideal.quotientMap (M ^ e) (t.comp c) (I := K ^ e)
        (Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow, ← Ideal.map_map, hc, hM])))) := by
  intro t M hM
  subst M
  let M := L.map t
  let w := Ideal.quotientMap (M ^ e) t (I := L ^ e)
    (Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow]))
  have hw : Function.Bijective w := AdicCompletion.quotientMap_algebraMap_bijective fg e
  have q := prismQuotientSquare h (I := I ^ e) (J := J ^ e) (K := K ^ e) (L := L ^ e)
    (by rw [Ideal.map_pow, hf]) (by rw [Ideal.map_pow, hg])
    (by rw [Ideal.map_pow, hb]) (by rw [Ideal.map_pow, hc])
  refine q.of_iso (.refl _) (.refl _) (.refl _) (RingEquiv.ofBijective w hw).toCommRingCatIso
    (by simp) (by simp) ?_ ?_
  · exact CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext rfl)
  · exact CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext rfl)

end RingSquares

section RelativePairCompletion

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

end RelativePairCompletion

/-- Classical completeness for a two-generated ideal implies that the pair Koszul
completion map of the ring in degree zero is an isomorphism. -/
theorem adicComplete_pairCompletionMap_isIso {R : Type} [CommRing R] (a b : R)
    (h : IsAdicComplete (Ideal.span {a} ⊔ Ideal.span {b}) R) :
    IsIso (DerivedCategory.Q.map (derivedPairCompletionMap a b
      ((CochainComplex.singleFunctor (ModuleCat.{0} R) (0 : ℤ)).obj (ModuleCat.of R R)))) := by
  let := KoszulCompletion.derivedCountableProducts R
  let I := Ideal.span {a} ⊔ Ideal.span {b}
  let M := ModuleCat.of R R
  let K := (CochainComplex.singleFunctor (ModuleCat.{0} R) (0 : ℤ)).obj M
  have ha : a ∈ I := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  have hb : b ∈ I := Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  have hba : b * a ∈ I := Ideal.mul_mem_left _ _ ha
  have hc : IsDerivedCompleteModule I M :=
    (isDerivedCompleteModule_of_isAdicComplete_and_adicCompletion_surjective R I M).1 h
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2
    (pairAugmentation_quasiIso K a b (hc a ha) (hc b hb) (hc (b * a) hba))

end Masullo.ADIII.RelativePrismDescent
