module

public import Masullo.PartIV.Chapter2.FixedVectorRank
import Masullo.PartIV.Chapter2.HigherDirectImages_Coefficients_Imports

/-! Complete III.4.4.3.3 and IV.2.5.3. Fixed fibres and finite coefficients.

Use the normalized retract to see derived completeness. Derived Nakayama applied
to the cokernel of a set of lifts gives finiteness from the residue field alone. -/

noncomputable section

namespace Masullo.PartIV.Shtukas.DirectImage.Complete

open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII Limits
open CochainComplex.DerivedExtensionScalars
open StacksDraft.DerivedExtensionScalarsComp
open DerivedCategory (Q)
open scoped TensorProduct Simplicial
attribute [local instance] HasDerivedCategory.standard
local notation "bc" => derivedBaseChangeFunctor
open AlgebraicGeometry Opposite Masullo.ADII.Scholze Masullo.ADII.Higher

open CategoryTheory.Pretriangulated CountableMilnorTower CochainComplex
attribute [local instance] Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

section
variable {A : Type} [CommRing A]
private theorem regular_cocone (P : CochainComplex (ModuleCat.{0} A) ℤ) (q : P ⟶ P) (t : A)
    (hp : ∀ j, IsSMulRegular (P.X j) t) (j : ℤ) :
    IsSMulRegular ((mappingCocone q).X j) t := by
  apply IsSMulRegular.of_right_eq_zero_of_smul
  intro z hz
  let u := (mappingCocone.fst q).f j
  let v := (mappingCocone.snd q).v j (j + -1) rfl
  have hu : u z = 0 := hp j ((map_smul u.hom t z).symm.trans
    (by simp only [hz,map_zero,smul_zero]))
  have hv : v z = 0 := hp _ ((map_smul v.hom t z).symm.trans
    (by simp only [hz,map_zero,smul_zero]))
  have he := ConcreteCategory.congr_hom (mappingCocone.id_X q j (j + -1) rfl) z
  change ((mappingCocone.inl q).v j j (add_zero j)).hom (u z) +
    ((mappingCocone.inr q).val.v (j + -1) j (by omega)).hom (v z) = z at he
  rw [hu,hv,map_zero,map_zero,add_zero] at he
  exact he.symm

private theorem reg_terms {B : Type} [CommRing B] (f : A →+* B) (t : A)
    (R : SimplexCategory ⥤ CommAlgCat.{0} B)
    (hr : ∀ a, IsSMulRegular (R.obj a) (algebraMap B (R.obj a) (f t))) (j : ℤ) :
    let P := ((ModuleCat.restrictScalars f).mapHomologicalComplex (.up ℤ)).obj (prismCochains R)
    IsSMulRegular (P.X j) t := by
  intro P
  by_cases hj : 0 ≤ j
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hj
    let X := (RelativeAlgebra.modules B).obj R
    let e : (prismCochains R).X (n : ℤ) ≅ ModuleCat.of B (RelativeTotal.term X n) :=
      ((RelativeAlgebra.cochains B).obj R).extendXIso
        ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)
    have h : IsSMulRegular (R.obj ⦋n⦌) (f t) :=
      (isSMulRegular_algebraMap_iff (R.obj ⦋n⦌)).mp (hr _)
    intro z w he
    apply e.toLinearEquiv.injective
    apply Subtype.ext
    have hu : f t • e.toLinearEquiv z = f t • e.toLinearEquiv w :=
      (e.toLinearEquiv.map_smul (f t) z).symm.trans
        ((congrArg e.toLinearEquiv he).trans (e.toLinearEquiv.map_smul (f t) w))
    exact h (congrArg Subtype.val hu)
  have hX := HomologicalComplex.isZero_extend_X ((RelativeAlgebra.cochains B).obj R)
    ComplexShape.embeddingUpNat j (fun n => by rw [ComplexShape.embeddingUpNat_f]; omega)
  have hh := ModuleCat.isZero_iff_subsingleton.mp hX
  have : Subsingleton (P.X j) := hh
  exact fun _ _ _ => Subsingleton.elim _ _

private theorem mapCocone {B : Type} [CommRing B] (f : A →+* B)
    (P : CochainComplex (ModuleCat.{0} A) ℤ) (q : P ⟶ P) :
    let T := (ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)
    Nonempty (T.obj (mappingCocone (q - 𝟙 P)) ≅ mappingCocone (T.map q - 𝟙 (T.obj P))) := by
  intro T
  rw [← T.map_id, ← T.map_sub]
  exact ⟨((T.commShiftIso (-1 : ℤ)).app (mappingCone (q - 𝟙 P))) ≪≫
    (CategoryTheory.shiftFunctor _ (-1 : ℤ)).mapIso (mappingCone.mapHomologicalComplexIso (q - 𝟙 P)
      (ModuleCat.extendScalars f))⟩

private theorem stage [IsDomain A] (t : A)
    (P : CochainComplex (ModuleCat.{0} A) ℤ) (q : P ⟶ P)
    (hp : ∀ j, IsSMulRegular (P.X j) t) (n : ℕ) (i : ℤ) :
    let f := Ideal.Quotient.mk (Ideal.span {t^(n+1)})
    let T := (ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)
    Nonempty (((derivedElemStage t (mappingCocone (q - 𝟙 P)) n).homology i) ≃+
      ((mappingCocone (T.map q - 𝟙 (T.obj P))).homology i)) := by
  intro f T
  let S := ModuleCat.restrictScalars.{0} f
  let E := mappingCocone (q - 𝟙 P)
  obtain ⟨hz,hs⟩ := Reduction.reduction_shortExact f Ideal.Quotient.mk_surjective (t^(n+1))
    Ideal.mk_ker E (fun j => (regular_cocone P _ t hp j).pow _)
  let U := ((ModuleCat.extendRestrictScalarsAdj f).mapHomologicalComplex (.up ℤ)).unit.app E
  let C := ShortComplex.mk ((t^(n+1)) • 𝟙 E) U hz
  have : QuasiIso (mappingCone.descShortComplex C) := mappingCone.quasiIso_descShortComplex hs
  let e := asIso (HomologicalComplex.homologyMap (mappingCone.descShortComplex C) i)
  obtain ⟨k⟩ := mapCocone f P q
  let a := e ≪≫ (S.mapHomologicalComplexHomologyIso (.up ℤ) i).app (T.obj E) ≪≫
    S.mapIso ((HomologicalComplex.homologyFunctor _ _ i).mapIso k)
  exact ⟨a.toLinearEquiv.toAddEquiv⟩

private theorem comp_iso (K : CochainComplex (ModuleCat.{0} A) ℤ) (t : A)
    (hc : IsDerivedComplete (Ideal.span {t}) (Q.obj K)) :
    IsDerivedElemComplete t K := by
  let u := fun n : ℕ => (t ^ (n+1)) • 𝟙 K
  let dz : ∀ n : ℕ, mappingCone (u (n+1)) ⟶ mappingCone (u n) := derivedElemStep t K
  let dx := fun _ : ℕ => t • 𝟙 K
  let U := Functor.ofOpSequence (X := fun n => mappingCone (u n)) dz
  let V := (Functor.const ℕᵒᵖ).obj K
  let L := Functor.ofOpSequence (X := fun _ => K⟦(1 : ℤ)⟧)
    (fun n => (dx n)⟦(1 : ℤ)⟧')
  have hu (n : ℕ) : u (n+1) ≫ 𝟙 K = dx n ≫ u n := by
    simp only [dx,u, Linear.comp_smul, Category.comp_id, smul_smul]
    rw [pow_succ _ (n + 1), mul_comm (_ ^ (n + 1)) _]
  have hdz (n : ℕ) : dz n = mappingCone.map _ _ (dx n) (𝟙 K) (hu n) :=
    derivedElemStep_def t K n
  let i : V ⟶ U := NatTrans.ofOpSequence (F := V) (G := U)
    (fun n => mappingCone.inr (u n)) (fun n => by
      simp only [U, Functor.ofOpSequence_map_homOfLE_succ, hdz n]
      exact ((mappingCone.triangleMap _ _ _ _ (hu n)).comm₂).symm)
  let p : U ⟶ L := NatTrans.ofOpSequence (F := U) (G := L)
    (fun n => (mappingCone.triangle (u n)).mor₃) (fun n => by
      simp only [U, L, Functor.ofOpSequence_map_homOfLE_succ, hdz n]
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
  have hz : IsZero (Q.obj (countableMilnorFunctor.obj L)) := by
    obtain ⟨δ,hδ⟩ := map_quasiIso_and_milnor_triangle.2 L
    simp only [L, dx, Functor.ofOpSequence_map_homOfLE_succ, Functor.map_smul,
      CategoryTheory.Functor.map_id] at hδ
    refine (Triangle.isZero₁_iff_isIso₂ _ hδ).mpr ?_
    have hk : IsDerivedComplete (Ideal.span {t}) (Q.obj (K⟦(1 : ℤ)⟧)) := by
      rw [isDerivedComplete_iff_forall_isDerivedCompleteModule_homology] at hc ⊢
      intro j
      have he : coh (Q.obj (K⟦(1 : ℤ)⟧)) j ≅ coh (Q.obj K) (1+j) :=
        (DerivedCategory.homologyFunctorFactors _ j).app _ ≪≫
          ((HomologicalComplex.homologyFunctor _ (.up ℤ) 0).shiftIso 1 j (1+j) rfl).app K ≪≫
          (DerivedCategory.homologyFunctorFactors _ (1+j)).symm.app K
      exact (hc _).of_iso he.symm
    have hm : Q.map (t • 𝟙 (K⟦(1 : ℤ)⟧)) = t • 𝟙 (Q.obj (K⟦(1 : ℤ)⟧)) :=
      (Functor.map_smul Q t _).trans (congrArg (t • ·) (Q.map_id _))
    change IsIso (milnorMap (fun _ : ℕ => Q.obj (K⟦(1 : ℤ)⟧))
      (fun _ => Q.map (t • 𝟙 (K⟦(1 : ℤ)⟧))))
    rw [hm]
    exact isDerivedCompleteAt_iff_isIso.mp (hk t (Ideal.subset_span (Set.mem_singleton t)))
  have hi : IsIso (Q.map (countableMilnorFunctor.map i)) :=
    (Triangle.isZero₃_iff_isIso₁ _ (DerivedCategory.triangleOfSES_distinguished hT)).mp hz
  let a := TowerAugmentation.ofCone (constCone ℕᵒᵖ K)
  let b : TowerAugmentation U := ⟨K, fun n => mappingCone.inr (u n), fun n => by
    simp only [U, Functor.ofOpSequence_map_homOfLE_succ, hdz n]
    exact ((mappingCone.triangleMap _ _ _ _ (hu n)).comm₂).trans (Category.id_comp _)⟩
  let : ∀ n : ℕ, Epi (((Functor.const ℕᵒᵖ).obj K).map (homOfLE (Nat.le_succ n)).op) :=
    fun _ => inferInstanceAs (Epi (𝟙 K))
  have ha : QuasiIso a.augmentationMap :=
    quasiIso_augmentationMap_ofCone _ (isLimitConstCone ℕᵒᵖ K)
  have eq : 𝟙 K ≫ b.augmentationMap = a.augmentationMap ≫ countableMilnorFunctor.map i :=
    a.augmentationMap_naturality b (𝟙 K) i (fun _ => rfl)
  have hb : IsIso (Q.map b.augmentationMap) := by
    erw [Category.id_comp] at eq
    erw [eq,Q.map_comp]
    have hi' := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr ha
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hi' hi
  have hd : derivedElemOneMinusShift t K = oneMinusShift U := by
    apply Pi.hom_ext
    intro n
    have h := oneMinusShift_π U n
    simp only [U, Functor.ofOpSequence_map_homOfLE_succ] at h
    exact (derivedElemOneMinusShift_π t K n).trans h.symm
  have aux (d : towerProductObj U ⟶ towerProductObj U) (hd : d = oneMinusShift U)
      (w : HomComplex.δ (-1) 0 (0 : HomComplex.Cochain b.source (towerProductObj U) (-1)) +
        HomComplex.Cochain.ofHom (b.productLift ≫ d) = 0) :
      IsIso (Q.map (mappingCocone.lift d b.productLift 0 w)) := by
    subst d
    exact hb
  obtain ⟨w,hw⟩ := derivedElemCompletionMap_lift t K
  rw [IsDerivedElemComplete, hw]
  exact aux _ hd w

private theorem retract {M N : ModuleCat.{0} A} (i : M ⟶ N) (p : N ⟶ M) (hi : i ≫ p = 𝟙 M)
    {I : Ideal A} (hN : IsDerivedCompleteModule I N) : IsDerivedCompleteModule I M := by
  rw [bijective_recurrence_iff_isDerivedCompleteModule] at hN ⊢
  intro f hf
  constructor
  · intro x y h
    have he : (fun n => i (x n)) = (fun n => i (y n)) := by
      apply (hN f hf).1
      funext n
      simpa only [map_sub,map_smul] using congrArg i.hom (congrFun h n)
    funext n
    exact (show p (i (x n)) = x n from ConcreteCategory.congr_hom hi _).symm.trans
      ((congrArg p (congrFun he n)).trans (ConcreteCategory.congr_hom hi _))
  · intro b
    obtain ⟨x,hx⟩ := (hN f hf).2 (fun n => i (b n))
    refine ⟨fun n => p (x n),?_⟩
    funext n
    simpa only [map_sub,map_smul] using (congrArg p.hom (congrFun hx n)).trans
      (show p (i (b n)) = b n from ConcreteCategory.congr_hom hi _)

private theorem scalars {B : Type} [CommRing B] (g : A →+* B) (C : CommAlgCat.{0} B) (t : A)
    (hC : IsAdicComplete (Ideal.span {algebraMap B C (g t)}) C) :
    IsDerivedCompleteModule (Ideal.span {t})
      ((ModuleCat.restrictScalars g).obj (ModuleCat.of B C)) := by
  let f := (algebraMap B C).comp g
  have hc := (isDerivedCompleteModule_of_isAdicComplete_and_adicCompletion_surjective
    (↑C) (Ideal.span {f t}) (↑C)).1 hC
  rw [bijective_recurrence_iff_isDerivedCompleteModule] at hc ⊢
  intro r hr
  have h : f r ∈ Ideal.span {f t} :=
    Ideal.mem_span_singleton.mpr (map_dvd f (Ideal.mem_span_singleton.mp hr))
  have he (x : (ModuleCat.restrictScalars g).obj (ModuleCat.of B C)) :
      r • x = f r • (show C from x) := by
    exact Algebra.smul_def (g r) (show C from x)
  simp only [he]
  exact hc _ h
private theorem prism_complete {B : Type} [CommRing B] (g : A →+* B) (t : A)
    (R : SimplexCategory ⥤ CommAlgCat.{0} B)
    (hc : ∀ a, IsAdicComplete (Ideal.span {algebraMap B (R.obj a) (g t)}) (R.obj a)) :
    let P := ((ModuleCat.restrictScalars g).mapHomologicalComplex (.up ℤ)).obj (prismCochains R)
    IsDerivedComplete (Ideal.span {t}) (Q.obj P) := by
  intro P
  have hP (m : ℤ) : IsDerivedCompleteModule (Ideal.span {t}) (P.X m) := by
    by_cases hm : 0 ≤ m
    · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hm
      let S := ModuleCat.restrictScalars.{0} g
      let X := (RelativeAlgebra.modules B).obj R
      let e : (prismCochains R).X (n : ℤ) ≅ ModuleCat.of B (RelativeTotal.term X n) :=
        ((RelativeAlgebra.cochains B).obj R).extendXIso
          ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)
      obtain ⟨i,p,hi⟩ := Reduction.term_retract X n
      have hh : S.map i ≫ S.map p = 𝟙 _ := by rw [← S.map_comp,hi,S.map_id]
      exact (retract _ _ hh (scalars g (R.obj ⦋n⦌) t (hc ⦋n⦌))).of_iso (S.mapIso e.symm)
    have hX : IsZero ((prismCochains R).X m) :=
      HomologicalComplex.isZero_extend_X _ _ _ (fun n => by rw [ComplexShape.embeddingUpNat_f]; omega)
    have : Subsingleton (P.X m) := by
      have hx := ModuleCat.isZero_iff_subsingleton.mp hX
      exact hx
    exact IsDerivedCompleteModule.of_subsingleton _
  rw [isDerivedComplete_iff_forall_isDerivedCompleteModule_homology]
  intro i
  exact (IsDerivedCompleteModule.homology P hP i).of_iso
    ((DerivedCategory.homologyFunctorFactors _ i).app P).symm

private theorem cocone_complete (t : A) (K : CochainComplex (ModuleCat.{0} A) ℤ)
    (hc : IsDerivedComplete (Ideal.span {t}) (Q.obj K)) (q : K ⟶ K) :
    IsDerivedComplete (Ideal.span {t}) (Q.obj (mappingCocone q)) := by
  intro f hf
  exact isDerivedCompleteAt_of_distTriang
    (DerivedCategory.mappingCocone_triangle_distinguished q) (hc f hf) (hc f hf)

private theorem finite_of_exact [IsNoetherianRing A] (t : A) [IsAdicComplete (Ideal.span {t}) A]
    (M N : ModuleCat.{0} A) (d : M →ₗ[A] N) (hM : IsDerivedCompleteModule (Ideal.span {t}) M)
    (h : Function.Exact (fun z : M => t • z) d) [Finite N] : Module.Finite A M := by
  classical
  let I := Ideal.span {t}
  let R := LinearMap.range d
  let y : R → M := fun z => z.property.choose
  let q : (R →₀ A) →ₗ[A] M := Finsupp.linearCombination A y
  have hn : ∀ m : M, ∃ n, d (q n) = d m := by
    intro m
    let z : R := ⟨d m, m,rfl⟩
    refine ⟨Finsupp.single z 1,?_⟩
    simp only [q, Finsupp.linearCombination_single, one_smul]
    exact z.property.choose_spec
  let l : ModuleCat.of A (R →₀ A) ⟶ M := ModuleCat.ofHom q
  have hA : IsDerivedCompleteModule I (ModuleCat.of A A) :=
    (isDerivedCompleteModule_of_isAdicComplete_and_adicCompletion_surjective A I A).1
      (inferInstanceAs (IsAdicComplete (Ideal.span {t}) A))
  have hR := IsDerivedCompleteModule.of_finite_free hA (ModuleCat.of A (R →₀ A))
  have hQ : IsDerivedCompleteModule I (ModuleCat.of A (M ⧸ q.range)) :=
    (IsDerivedCompleteModule.cokernel l hR hM).of_iso (ModuleCat.cokernelIsoRangeQuotient l)
  have htop : I • (⊤ : Submodule A (M ⧸ q.range)) = ⊤ := by
    apply top_unique
    intro b _
    obtain ⟨m, rfl⟩ := q.range.mkQ_surjective b
    obtain ⟨n,hn⟩ := hn m
    obtain ⟨z,hz⟩ := (h (m - q n)).mp (by rw [map_sub,hn,sub_self])
    have hu : q.range.mkQ (t • z) ∈ I • (⊤ : Submodule A (M ⧸ q.range)) := by
      rw [map_smul]
      exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton t)) Submodule.mem_top
    have hzero : q.range.mkQ (q n) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨n, rfl⟩
    change t • z = _ at hz
    rwa [hz,map_sub,hzero,sub_zero] at hu
  have hQ' := subsingleton_of_isDerivedCompleteModule_of_quotient_smul A I
    (ModuleCat.of A (M ⧸ q.range)) (IsNoetherian.noetherian I) hQ
    (Submodule.Quotient.subsingleton_iff.mpr htop)
  exact Module.Finite.of_surjective q
    (LinearMap.range_eq_top.mp (Submodule.Quotient.subsingleton_iff.mp hQ'))

open HomologicalComplex
private theorem finite_complete [IsNoetherianRing A] (t : A) [IsAdicComplete (Ideal.span {t}) A]
    (K : CochainComplex (ModuleCat.{0} A) ℤ) (hc : IsDerivedComplete (Ideal.span {t}) (Q.obj K))
    (i : ℤ) (hf : Finite ((derivedElemStage t K 0).homology i)) :
    Module.Finite A (K.homology i) := by
  let T := mappingCone.triangle (t • 𝟙 K)
  have ht := DerivedCategory.mappingCone_triangle_distinguished (t • 𝟙 K)
  let m := (homologyMap T.mor₂ i).hom
  have h₁ : Function.Exact (homologyMap (t • 𝟙 K) i).hom m :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (homologyMap_exact₂_of_distTriang T ht i)
  rw [homologyMap_smul_id_of_linear] at h₁
  rw [isDerivedComplete_iff_forall_isDerivedCompleteModule_homology] at hc
  have : Finite (T.obj₃.homology i) := by
    let U (a : A) := mappingCone (a • 𝟙 K)
    change Finite ((U (t^1)).homology i) at hf
    rw [pow_one] at hf
    exact hf
  exact finite_of_exact t _ _ m
    ((hc i).of_iso ((DerivedCategory.homologyFunctorFactors _ i).app K)) h₁

end
section Origin

open DerivedCompleteRecurrence

private theorem shift_complete {A : Type} [CommRing A] (t : A)
    (P : CochainComplex (ModuleCat.{0} A) ℤ) (hp : IsDerivedComplete (Ideal.span {t}) (Q.obj P)) :
    IsDerivedComplete (Ideal.span {t}) ((Q.obj P)⟦(1 : ℤ)⟧) := by
  apply isDerivedComplete_of_iso ((Q.commShiftIso (1 : ℤ)).app P)
  rw [isDerivedComplete_iff_forall_isDerivedCompleteModule_homology] at hp ⊢
  intro j
  let e : coh (Q.obj (P⟦(1 : ℤ)⟧)) j ≅ coh (Q.obj P) (1+j) :=
    (DerivedCategory.homologyFunctorFactors _ j).app _ ≪≫
      ((HomologicalComplex.homologyFunctor _ (.up ℤ) 0).shiftIso 1 j (1+j) rfl).app P ≪≫
      (DerivedCategory.homologyFunctorFactors _ (1+j)).symm.app P
  exact (hp _).of_iso e.symm

private theorem complete_quotient {A B : Type} [CommRing A] [IsDomain A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f)
    (b : A) (ht : RingHom.ker f = Ideal.span {b}) (hne : b ≠ 0)
    (t : A) (K : DerivedCategory (ModuleCat.{0} A)) (hK : IsDerivedComplete (Ideal.span {t}) K) :
    IsDerivedComplete (Ideal.span {f t}) ((bc f).obj K) := by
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
  have hT := rot_of_distTriang _ (rot_of_distTriang _ (DerivedCategory.triangleOfSES_distinguished hs))
  have h₁ := shift_complete t P (isDerivedComplete_of_iso e.symm hK)
  have h₂ : IsDerivedComplete (Ideal.span {t}) T.obj₃ :=
    fun r hr => isDerivedCompleteAt_of_distTriang hT (h₁ r hr) (h₁ r hr)
  rw [isDerivedComplete_iff_forall_isDerivedCompleteModule_homology] at h₂ ⊢
  intro i
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} A) i
  let j : H.obj T.obj₃ ≅ U.obj (coh ((bc f).obj K) i) :=
    H.mapIso ((U.mapDerivedCategoryFactors.app L).symm ≪≫ U.mapDerivedCategory.mapIso d) ≪≫
      (U.mapDerivedCategoryHomologyIso i).app _
  have h := (h₂ i).of_iso j
  rw [bijective_recurrence_iff_isDerivedCompleteModule] at h ⊢
  intro y hy
  obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp hy
  obtain ⟨w,rfl⟩ := hf z
  rw [← map_mul]
  exact h (t * w) (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))

private theorem normalized_complete {A : Type} [CommRing A] (t : A)
    (R : SimplexCategory ⥤ CommAlgCat.{0} A)
    (hc : ∀ a, IsAdicComplete (Ideal.span {algebraMap A (R.obj a) t}) (R.obj a)) :
    IsDerivedComplete (Ideal.span {t}) (Q.obj (prismCochains R)) := by
  let F := ModuleCat.restrictScalars.{0} (RingHom.id A)
  let M := prismCochains R
  let P := (F.mapHomologicalComplex (.up ℤ)).obj M
  have hp : IsDerivedComplete (Ideal.span {t}) (Q.obj P) := prism_complete (RingHom.id A) t R hc
  rw [isDerivedComplete_iff_forall_isDerivedCompleteModule_homology] at hp ⊢
  intro i
  let e : coh (Q.obj P) i ≅ coh (Q.obj M) i :=
    (DerivedCategory.homologyFunctorFactors _ i).app P ≪≫
      (F.mapHomologicalComplexHomologyIso (.up ℤ) i).app M ≪≫
      (ModuleCat.restrictScalarsId' _ rfl).app _ ≪≫
      ((DerivedCategory.homologyFunctorFactors _ i).app M).symm
  exact (hp i).of_iso e

end Origin

private theorem cohomologyUnit_apply {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    {K : DerivedCategory (ModuleCat.{0} A)} {J : DerivedCategory (ModuleCat.{0} B)}
    (m : (bc f).obj K ⟶ J) (a : ℤ) (z : coh K a) :
    cohomologyUnit f m a z =
      ((DerivedCategory.homologyFunctor (ModuleCat.{0} A) a).map
        ((derivedExtensionScalarsGeneral.{0,0,0} f).adjunction.homEquiv K J m) ≫
        ((ModuleCat.restrictScalars f).mapDerivedCategoryHomologyIso a).hom.app J) z := by
  rw [cohomologyUnit_eq]
  rfl

section
-- The argument of DerivedProductAgreement.homologyπ_mapHomologyIso_hom.
private theorem cyclesCompare {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (P : ShortComplex C) (F : C ⥤ D) [F.Additive] [F.PreservesLeftHomologyOf P] :
    (P.map F).homologyπ ≫ (P.mapHomologyIso F).hom =
      (P.mapCyclesIso F).hom ≫ F.map P.homologyπ := by
  let h := P.homologyData.left
  rw [h.mapCyclesIso_eq F, h.mapHomologyIso_eq F]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% (h.map F).homologyπ_comp_homologyIso_hom]
  congr 1
  change F.map h.π ≫ F.map h.homologyIso.inv =
    F.map h.cyclesIso.inv ≫ F.map P.homologyπ
  rw [← F.map_comp, ← F.map_comp]
  congr 1
  symm
  rw [Iso.inv_comp_eq, ← Category.assoc, ← h.homologyπ_comp_homologyIso_hom]
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable {R B : Type} [CommRing R] [CommRing B]
open DerivedCategory (Q)

private def cycleClass (K : CochainComplex (ModuleCat.{0} R) ℤ) (a : ℤ) :
    K.cycles a ⟶ coh (Q.obj K) a :=
  K.homologyπ a ≫ (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R) a).inv.app K

private theorem classSurj (K : CochainComplex (ModuleCat.{0} R) ℤ) (a : ℤ) :
    Function.Surjective (cycleClass K a) := by
  intro z
  let e := (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R) a).app K
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ a)).mp inferInstance (e.hom z)
  exact ⟨y, (congrArg e.inv hy).trans (ModuleCat.inv_hom_apply e z)⟩

-- Read the derived semilinear action on a representative cycle via the
-- adjoint cochain map and exact restriction of scalars.
private theorem cycleAction (f : R →+* B)
    (K : CochainComplex (ModuleCat.{0} R) ℤ) (J : CochainComplex (ModuleCat.{0} B) ℤ)
    (p : K ⟶ ((ModuleCat.restrictScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).obj J)
    (d : Q.obj K ⟶ (ModuleCat.restrictScalars f).mapDerivedCategory.obj (Q.obj J))
    (hu : d ≫
      (ModuleCat.restrictScalars f).mapDerivedCategoryFactors.hom.app _ = Q.map p)
    (a : ℤ) (z : K.cycles a) :
    ∃ w : J.cycles a, J.iCycles a w = p.f a (K.iCycles a z) ∧
      ((DerivedCategory.homologyFunctor (ModuleCat.{0} R) a).map d ≫
        ((ModuleCat.restrictScalars f).mapDerivedCategoryHomologyIso a).hom.app (Q.obj J))
            (cycleClass K a z) = cycleClass J a w := by
  let F := ModuleCat.restrictScalars f
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} R) a
  let adj := (derivedExtensionScalarsGeneral.{0,0,0} f).adjunction
  let c := HomologicalComplex.cyclesMap p a ≫ ((J.sc a).mapCyclesIso F).hom
  have hi : c ≫ F.map (J.iCycles a) = K.iCycles a ≫ p.f a := by
    dsimp only [c]
    rw [Category.assoc]
    exact (congrArg (HomologicalComplex.cyclesMap p a ≫ ·)
      (ShortComplex.mapCyclesIso_hom_iCycles (J.sc a) F)).trans (HomologicalComplex.cyclesMap_i p a)
  refine ⟨c z, ConcreteCategory.congr_hom hi z, ?_⟩
  have hv : H.map d ≫ (F.mapDerivedCategoryHomologyIso a).hom.app (Q.obj J) =
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R) a).hom.app K ≫
        HomologicalComplex.homologyMap p a ≫ ((J.sc a).mapHomologyIso F).hom ≫
          F.map ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} B) a).inv.app J) := by
    rw [Functor.mapDerivedCategoryHomologyIso_hom_app_Q, ← Category.assoc, ← Functor.map_comp, hu,
      DerivedCategory.homologyFunctorFactors_hom_naturality_assoc]
    rfl
  have hπ : (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj J).homologyπ a) ≫
      ((J.sc a).mapHomologyIso F).hom =
      ((J.sc a).mapCyclesIso F).hom ≫ F.map (J.homologyπ a) :=
    cyclesCompare (J.sc a) F
  let E := (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R) a).app K
  let D := (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} B) a).app J
  let m := ((J.sc a).mapHomologyIso F).hom
  let r := HomologicalComplex.cyclesMap p a
  let P := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj J
  have hz : E.hom (cycleClass K a z) = K.homologyπ a z :=
    ModuleCat.hom_inv_apply E (K.homologyπ a z)
  have hr : HomologicalComplex.homologyMap p a (E.hom (cycleClass K a z)) =
      P.homologyπ a (r z) :=
    (congrArg (HomologicalComplex.homologyMap p a) hz).trans
      (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality p a) z)
  have hw : m (P.homologyπ a (r z)) = F.map (J.homologyπ a) (c z) :=
    ConcreteCategory.congr_hom hπ (r z)
  exact (ConcreteCategory.congr_hom hv (cycleClass K a z)).trans
      (congrArg (F.map D.inv) ((congrArg m hr).trans hw))

private theorem restrict {O : Type} [CommRing O] (g : O →+* R) (f : R →+* R)
    (hf : ∀ z, f (g z) = g z)
    (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (p : K ⟶ ((ModuleCat.restrictScalars f).mapHomologicalComplex (.up ℤ)).obj K) :
    let P := ((ModuleCat.restrictScalars g).mapHomologicalComplex (.up ℤ)).obj K
    ∃ q : P ⟶ P, ∀ a z, q.f a z = p.f a z := by
  intro P
  let v (a : ℤ) : P.X a ⟶ P.X a := ModuleCat.ofHom (R := O) (X := P.X a) (Y := P.X a)
    { toFun := fun z : P.X a => (show P.X a from p.f a z)
      map_add' := fun z y => map_add (p.f a).hom (show K.X a from z) (show K.X a from y)
      map_smul' := by
        intro c z
        change (p.f a) (g c • (show K.X a from z)) = g c • (show K.X a from p.f a z)
        rw [map_smul]
        change f (g c) • (show K.X a from p.f a z) = _
        rw [hf] }
  exact ⟨{ f := v, comm' := by
             intro i j _
             ext z
             exact ConcreteCategory.congr_hom (p.comm i j) z }, fun _ _ => rfl⟩

private theorem derive {O : Type} [CommRing O] (g : O →+* R) (f : R →+* R)
    (hf : ∀ z, f (g z) = g z)
    (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (p : K ⟶ ((ModuleCat.restrictScalars f).mapHomologicalComplex (.up ℤ)).obj K)
    (u : (bc f).obj (Q.obj K) ⟶ Q.obj K)
    (hu : (derivedExtensionScalarsGeneral.{0,0,0} f).adjunction.homEquiv _ _ u ≫
      (ModuleCat.restrictScalars f).mapDerivedCategoryFactors.hom.app _ = Q.map p) :
    let G := ModuleCat.restrictScalars g
    let P := (G.mapHomologicalComplex (.up ℤ)).obj K
    let b := G.mapDerivedCategoryFactors.app K
    ∃ q : P ⟶ P, (∀ a z, q.f a z = p.f a z) ∧
      ∀ a,
        let c := (G.mapDerivedCategoryHomologyIso a).app (Q.obj K)
        let H := DerivedCategory.homologyFunctor (ModuleCat.{0} O) a
        ∀ z, (c.inv ≫ H.map (b.hom ≫ Q.map q ≫ b.inv) ≫ c.hom) z =
           cohomologyUnit f u a z := by
  intro G P b
  obtain ⟨q,hq⟩ := restrict g f hf K p
  refine ⟨q,hq,?_⟩
  intro a c H z
  obtain ⟨s, hs⟩ := classSurj P a ((c.inv ≫ H.map b.hom) z)
  obtain ⟨y,hy,ey⟩ := cycleAction g P K (𝟙 P) b.inv
    (by rw [Q.map_id]; exact b.inv_hom_id) a s
  obtain ⟨w,hw,ew⟩ := cycleAction g P K q (Q.map q ≫ b.inv)
    (by rw [Category.assoc, show b.inv ≫ G.mapDerivedCategoryFactors.hom.app K = 𝟙 _ from
              b.inv_hom_id]; exact Category.comp_id _) a s
  have hy' : z = cycleClass K a y := by
    change (H.map b.inv ≫ c.hom) (cycleClass P a s) = _ at ey
    rw [hs, ← ModuleCat.comp_apply, Category.assoc, ← Category.assoc (H.map _),
      ← Functor.map_comp, Iso.hom_inv_id, H.map_id, Category.id_comp, Iso.inv_hom_id] at ey
    exact ey
  obtain ⟨t,ht,et⟩ := cycleAction f K K p _ hu a y
  have he : w = t := by
    apply (ModuleCat.mono_iff_injective (K.iCycles a)).mp inferInstance
    exact hw.trans ((hq _ _).trans ((congrArg (p.f a) hy.symm).trans ht.symm))
  change (H.map (Q.map q ≫ b.inv) ≫ c.hom) (cycleClass P a s) = _ at ew
  rw [hs, ← ModuleCat.comp_apply, Category.assoc, ← Category.assoc (H.map _),
    ← Functor.map_comp, he] at ew
  exact ew.trans (et.symm.trans ((cohomologyUnit_apply f u a _).symm.trans
    (congrArg (cohomologyUnit f u a) hy'.symm)))

open CategoryTheory.Pretriangulated CochainComplex

private theorem fixed (K : CochainComplex (ModuleCat.{0} R) ℤ)
    (q : K ⟶ K) (V : DerivedCategory (ModuleCat.{0} R)) (b : V ≅ Q.obj K) :
    IsFixedFibre (Q.obj (mappingCocone (q - 𝟙 K))) V (b.hom ≫ Q.map q ≫ b.inv) := by
  let T := Q.mapTriangle.obj (mappingCocone.triangle (q - 𝟙 K))
  refine ⟨T.mor₁ ≫ b.inv, b.hom ≫ T.mor₃,
    isomorphic_distinguished T (DerivedCategory.mappingCocone_triangle_distinguished _) _
      (Triangle.isoMk _ _ (Iso.refl _) b b ?_ ?_ ?_)⟩
  · change (T.mor₁ ≫ b.inv) ≫ b.hom = 𝟙 _ ≫ T.mor₁
    rw [Category.assoc, b.inv_hom_id, Category.id_comp]; exact Category.comp_id T.mor₁
  · change (b.hom ≫ Q.map q ≫ b.inv - 𝟙 V) ≫ b.hom = b.hom ≫ Q.map (q - 𝟙 K)
    rw [Q.map_sub, Q.map_id, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
      Category.comp_id, Category.assoc, Category.assoc, b.inv_hom_id, Category.comp_id]
  · change (b.hom ≫ T.mor₃) ≫ (𝟙 _)⟦(1 : ℤ)⟧' = b.hom ≫ T.mor₃
    rw [CategoryTheory.Functor.map_id, Category.comp_id]

private theorem transport {O : Type} [CommRing O] (g : O →+* R)
    {K J : DerivedCategory (ModuleCat.{0} R)} (e : K ≅ J)
    (q : (ModuleCat.restrictScalars g).mapDerivedCategory.obj J ⟶
          (ModuleCat.restrictScalars g).mapDerivedCategory.obj J)
    (a : ℤ) :
    let G := ModuleCat.restrictScalars g
    let B := G.mapDerivedCategory.mapIso e
    let H := DerivedCategory.homologyFunctor (ModuleCat.{0} O) a
    let M := DerivedCategory.homologyFunctor (ModuleCat.{0} R) a
    let c := G.mapDerivedCategoryHomologyIso a
    (c.inv.app K ≫ H.map (B.hom ≫ q ≫ B.inv) ≫ c.hom.app K) =
      G.map (M.map e.hom) ≫ (c.inv.app J ≫ H.map q ≫ c.hom.app J) ≫ G.map (M.map e.inv) := by
  intro G B H M c
  have h : c.inv.app K ≫ H.map B.hom = G.map (M.map e.hom) ≫ c.inv.app J :=
    (c.inv.naturality e.hom).symm
  have k : H.map B.inv ≫ c.hom.app K = c.hom.app J ≫ G.map (M.map e.inv) :=
    c.hom.naturality e.inv
  rw [H.map_comp, H.map_comp, ← Category.assoc, ← Category.assoc, h,
    Category.assoc, Category.assoc, Category.assoc, k, Category.assoc, Category.assoc]

end

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
local notation "Sm" => ObjectProperty.FullSubcategory (smoothBSchemes H)
local notation "S" => PowerSeries (𝓞 H)
open CochainComplex
section
variable {X : ObjectProperty.FullSubcategory (smoothBSchemes H)} (x : PlaceIndex F H)

/-- Paper: Complete III.4.2.4.3, p. 324. The origin is derived complete at
the local parameter. Use the prism terms before taking the principal quotient. -/
public theorem origin_complete (K : DerivedCategory (ModuleCat.{0} S))
    (R : RelativePrismModel G X x)
    (e : localCompletion (g := g) x K ≅ Q.obj (prismCochains R.rings)) :
    let V := x.w.adicCompletionIntegers H
    let t := (canonicalLocalGround g x.liesOver).intMap (canonicalLocalUniformizer x.v)
    let o := PowerSeries.constantCoeff (R := V)
    IsDerivedElemComplete t (Q.objPreimage ((bc o).obj (localCompletion (g := g) x K))) := by
  intro V t o
  have hR := normalized_complete (PowerSeries.C t) R.rings (fun a => by
    refine Disc.complete_smaller _ _ ?_ (Submodule.fg_span_singleton _) (R.complete a)
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_insert _ _)))
  have ho : RingHom.ker o = Ideal.span {PowerSeries.X} := by
    ext z
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  have h := complete_quotient o PowerSeries.constantCoeff_surj PowerSeries.X ho
    PowerSeries.X_ne_zero (PowerSeries.C t) _ (DerivedCompleteRecurrence.isDerivedComplete_of_iso e.symm hR)
  dsimp only [o] at h
  rw [PowerSeries.constantCoeff_C] at h
  exact comp_iso _ t (DerivedCompleteRecurrence.isDerivedComplete_of_iso
    (Q.objObjPreimageIso _).symm h)

/-- Restriction of the normalized Frobenius gives a derived operator, with the
specified action in every degree. Its fixed fibre is the actual mapping cocone. -/
public theorem fixed_model (A : WittPeriod G x)
    (K : DerivedCategory (ModuleCat.{0} S)) (L : PrismaticComparison G X x K)
    (T : LaurentResolution G x A K L) :
    let P := ((ModuleCat.restrictScalars A.coeff).mapHomologicalComplex (.up ℤ)).obj
      (prismCochains T.rings)
    let J := geometricLaurent G x A K
    let M := (ModuleCat.restrictScalars A.coeff).mapDerivedCategory.obj J
    ∃ (q : P ⟶ P) (u : M ⟶ M)
      (m : ∀ a, coh (A := A.W) J a →ₛₗ[A.varphi.toRingHom] coh (A := A.W) J a),
      (∀ a z, q.f a z = T.action.chain.f a z) ∧
      IsFixedFibre (Q.obj (mappingCocone (q - 𝟙 P))) M u ∧
      (∀ a, let e := ((ModuleCat.restrictScalars A.coeff).mapDerivedCategoryHomologyIso a).app J
            let f := (DerivedCategory.homologyFunctor _ a).map u
            ∀ z, (e.inv ≫ f ≫ e.hom).hom z = m a z) ∧
      (∀ a, let w := (DerivedCategory.homologyFunctor _ a).map T.compare.hom
            ∀ z, w (m a z) = cohomologyUnit A.varphi.toRingHom T.action.derived a (w z)) := by
  intro P J M
  let R := prismCochains T.rings
  let B := ModuleCat.restrictScalars A.coeff
  obtain ⟨q,hq,he⟩ := derive A.coeff A.varphi.toRingHom A.fixes R T.action.chain
    T.action.derived T.action.adjoint
  let b := B.mapDerivedCategoryFactors.app R
  let e := B.mapDerivedCategory.mapIso T.compare
  let u := fun a => (DerivedCategory.homologyFunctor (ModuleCat.{0} A.W) a).mapIso T.compare
  let ψ := b.hom ≫ Q.map q ≫ b.inv
  let Φ := e.hom ≫ ψ ≫ e.inv
  let m (a : ℤ) : coh (A := A.W) J a →ₛₗ[A.varphi.toRingHom] coh (A := A.W) J a :=
    (u a).inv.hom.comp ((cohomologyUnit A.varphi.toRingHom T.action.derived a).comp (u a).hom.hom)
  refine ⟨q, Φ, m, hq, ?_, ?_, ?_⟩
  · have hf := fixed P q _ (e ≪≫ b)
    simp only [Iso.trans_hom, Iso.trans_inv, Category.assoc] at hf
    simp only [Φ, ψ, Category.assoc]
    exact hf
  · intro a E k z
    let C := B.mapDerivedCategoryHomologyIso a
    have ht := transport A.coeff T.compare ψ a
    have hh : (E.inv ≫ k ≫ E.hom) =
        B.map (u a).hom ≫ (C.inv.app (Q.obj R) ≫
          (DerivedCategory.homologyFunctor (ModuleCat.{0} (x.v.adicCompletionIntegers F)) a).map ψ ≫
          C.hom.app (Q.obj R)) ≫ B.map (u a).inv := ht
    rw [hh]
    exact congrArg (u a).inv (he a ((u a).hom z))
  · intro a w z
    exact ModuleCat.hom_inv_apply (u a) _

/-- Paper: Complete III.4.4.3.3, pp. 341–342. The fixed fibre is derived complete.
Its cohomology is finite as soon as the ordinary residue fibre has finite cohomology.
The calculation with ordinary quotients works at each positive level. -/
public theorem integral_fibre (A : WittPeriod G x)
    (K : DerivedCategory (ModuleCat.{0} S)) (L : PrismaticComparison G X x K)
    (T : LaurentResolution G x A K L) :
    let P := ((ModuleCat.restrictScalars A.coeff).mapHomologicalComplex (.up ℤ)).obj
      (prismCochains T.rings)
    let t := canonicalLocalUniformizer x.v
    ∀ q : P ⟶ P,
      let E := mappingCocone (q - 𝟙 P)
      IsDerivedElemComplete t E ∧
      (∀ i : ℕ, Finite ((derivedElemStage t E 0).homology (i : ℤ)) →
        Module.Finite (x.v.adicCompletionIntegers F) (E.homology (i : ℤ))) ∧
      ∀ n i : ℕ,
        let f := Ideal.Quotient.mk (Ideal.span {t ^ (n+1)})
        let B := (ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)
        Nonempty (((derivedElemStage t E n).homology (i : ℤ)) ≃+
          (mappingCocone (B.map q - 𝟙 (B.obj P))).homology (i : ℤ)) := by
  intro P t q E
  let O := x.v.adicCompletionIntegers F
  have hc : IsDerivedComplete (Ideal.span {t}) (Q.obj E) := by
    apply cocone_complete
    apply prism_complete
    intro a
    have h := (T.term a).1
    have he : A.inc (A.base t) = A.coeff t := RingHom.congr_fun A.extendsBase t
    rw [← he]
    exact h
  have : IsAdicComplete (Ideal.span {t}) O := by
    dsimp only [O,t]
    rw [← (canonicalLocalUniformizer_irreducible x.v).maximalIdeal_eq]
    infer_instance
  refine ⟨comp_iso E t hc, fun i ↦ finite_complete t E hc i, ?_⟩
  intro n i
  have hr : ∀ j, IsSMulRegular (P.X j) (canonicalLocalUniformizer x.v) := by
    apply reg_terms
    intro a
    have he : A.inc (A.base (canonicalLocalUniformizer x.v)) = A.coeff (canonicalLocalUniformizer x.v) :=
      RingHom.congr_fun A.extendsBase _
    rw [← he]
    exact (T.term a).2.1
  exact stage t P q hr n i

end
end Masullo.PartIV.Shtukas.DirectImage.Complete
