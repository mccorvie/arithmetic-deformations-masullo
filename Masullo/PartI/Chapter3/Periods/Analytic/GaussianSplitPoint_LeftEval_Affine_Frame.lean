module

public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_HorizontalCocycle
import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_LeftEval_Affine_Frame_Imports

/-! Empty frames and degree-zero Taylor classes on étale algebras. -/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit.AffineFrame
open CategoryTheory Limits SimplexCategory
open Masullo.ADII Masullo.ADII.Scholze Masullo.ADII.EtaleSection
open _root_.Masullo.ADII.Affine
open Masullo.Foundations.PrismaticSite CoherentChange PeriodLabels
open scoped Simplicial TensorProduct

attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S
local notation "Sm" => smoothRings.FullSubcategory
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S

section Substitution
variable {R T : Type} [CommRing R] [CommRing T] [Algebra S R] [Algebra S T]
  {e k : ℕ} (U : ToricPresentation e R) (V : ToricPresentation k T)

private theorem transfer (hT : Algebra.Etale S T) (g : R →ₐ[S] T)
    (m : U.coeff →+* V.coeff) (v : Fin e → Fin k)
    (hp : ∀ x, m (U.polynomial x) = V.polynomial (MvPolynomial.rename v x))
    (he : ∀ i, V.ε (MvPolynomial.X (v i)) = g (U.ε (MvPolynomial.X i)))
    {s : R →ₐ[S] U.coeff} (hs : IsSection U s) (r : R) :
    Ideal.Quotient.mk (redIdeal V) (m (s r)) =
      Ideal.Quotient.mk (redIdeal V) (etaleSection hT V (g r)) := by
  have he' : V.ε.comp (MvPolynomial.rename v) = g.comp U.ε := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, MvPolynomial.rename_X, he, AlgHom.comp_apply]
  have hle : U.a ≤ V.a.comap (MvPolynomial.rename v (R := S)).toRingHom := by
    refine sup_le ?_ ?_
    · intro y hy
      apply Ideal.mem_sup_left
      change V.ε (MvPolynomial.rename v y) = 0
      exact (AlgHom.congr_fun he' y).trans ((congrArg g (show U.ε y = 0 from hy)).trans (map_zero _))
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      apply Ideal.mem_sup_right
      change MvPolynomial.rename v (algebraMap S _ h) ∈ _
      rw [AlgHom.commutes]
      exact Ideal.mem_span_singleton_self _
  have hm : redIdeal U ≤ (redIdeal V).comap m := by
    rw [redIdeal, Ideal.map_le_iff_le_comap]
    intro y hy
    change m (U.polynomial y) ∈ redIdeal V
    rw [hp]
    exact Ideal.mem_map_of_mem _ (hle hy)
  obtain ⟨p, rfl⟩ := U.onto r
  have hr := etaleSection_isSection hT V (MvPolynomial.rename v p)
  rw [show V.ε (MvPolynomial.rename v p) = _ from AlgHom.congr_fun he' p, AlgHom.comp_apply] at hr
  refine Eq.trans ?_ hr.symm
  rw [← hp, Ideal.Quotient.eq, ← map_sub]
  exact hm (Ideal.Quotient.eq.mp (hs p))

private theorem star (hR : Algebra.Etale S R) (r : R) :
    U.includeStar (etaleSection hR U r) =
      U.blockMap (a := 0) (b := 1) Fin.castSucc (etaleSection hR (U.blocks 0) r) := by
  let v (i : Fin e) := finProdFinEquiv ((1 : Fin 2), i)
  have hp (x : P[e]) : U.includeStar (U.polynomial x) =
      (U.blocks 1).polynomial (MvPolynomial.rename v x) := by
    let g := U.exists_rename (U.blocks 1) v U.starIndex_eval
    exact (QPowerCech.localCompletedMap_polynomial U (U.blocks 1) g.choose x).trans
      (congrArg (U.blocks 1).polynomial (RingHom.congr_fun g.choose_spec x))
  have he : U.includeStar.comp (etaleSection hR U) = etaleSection hR (U.blocks 1) :=
    etale_ext hR _ fun y => transfer U _ hR (AlgHom.id _ _) U.includeStar.toRingHom v
      hp U.starIndex_eval (etaleSection_isSection hR U) y
  exact AlgHom.congr_fun (he.trans
    (blockMap_comp_etaleSection U hR (a := 0) (b := 1) Fin.castSucc).symm) r

end Substitution

section Chart

variable {A B : Sm}

private theorem stage_natural (f : A ⟶ B) (hA : Algebra.Etale ℤ A.obj)
    (hB : Algebra.Etale ℤ B.obj) (V : generatingSets A.obj) (W : generatingSets B.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (x : A.obj) :
    ((stageMap f V W hw).app ⦋0⦌).hom (EtaleSection.stageSection A hA V x) =
      EtaleSection.stageSection B hB W (f.hom.hom x) := by
  let U := (_root_.Masullo.ADII.Affine.stage A V).blocks 0
  let Z := (_root_.Masullo.ADII.Affine.stage B W).blocks 0
  let m : U.coeff →+* Z.coeff := ((stageMap f V W hw).app ⦋0⦌).hom.toRingHom
  let v := labelMap f V W hw
  let w (t : Fin ((0+1)*V.val.card)) :=
    finProdFinEquiv ((finProdFinEquiv.symm t).1, v (finProdFinEquiv.symm t).2)
  have hp (y) : m (U.polynomial y) = Z.polynomial (MvPolynomial.rename w y) := by
    obtain ⟨g, hg, he⟩ := substitution_spec (_root_.Masullo.ADII.Affine.stage A V) (_root_.Masullo.ADII.Affine.stage B W) _ v (labelMap_eval f V W hw) ⦋0⦌
    exact (RingHom.congr_fun he _).trans
      ((QPowerCech.localCompletedMap_polynomial U Z g y).trans
        (congrArg Z.polynomial (RingHom.congr_fun hg y)))
  let g := Algebra.TensorProduct.map (AlgHom.id ℤ S) f.hom.hom.toIntAlgHom
  let l : S ⊗[ℤ] A.obj →ₐ[S] S ⊗[ℤ] B.obj :=
    { g.toRingHom with
      commutes' := fun c => by
        change g (algebraMap S _ c) = _
        simp only [g, Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one] }
  have he (i) : Z.ε (MvPolynomial.X (w i)) = l (U.ε (MvPolynomial.X i)) := by
    obtain ⟨⟨j,i⟩,rfl⟩ := finProdFinEquiv.surjective i
    simp only [Z, U, w, ToricPresentation.blocks_eval, ToricPresentation.blockEval,
      MvPolynomial.aeval_X, Equiv.symm_apply_apply, stage_eval, v, labelMap]
    rfl
  have := hA
  have e : ((m.comp (EtaleSection.stageSection A hA V)).toIntAlgHom) =
      ((EtaleSection.stageSection B hB W).comp f.hom.hom).toIntAlgHom :=
    Algebra.FormallyUnramified.ext_of_iInf _ (redIdeal_separated (constantLift_etale B hB) Z)
      fun y => transfer U Z (constantLift_etale B hB) l m w hp he
        (etaleSection_isSection (constantLift_etale A hA) U) ((1 : S) ⊗ₜ[ℤ] y)
  exact AlgHom.congr_fun e x

private theorem cocycle_natural (f : A ⟶ B) (hA : Algebra.Etale ℤ A.obj)
    (hB : Algebra.Etale ℤ B.obj) (V : generatingSets A.obj) (W : generatingSets B.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (x : A.obj) :
    taylorZeroCocyclesMap f (etaleZeroCocycle A hA V x) =
      etaleZeroCocycle B hB W (f.hom.hom x) := by
  apply Subtype.ext
  apply Subtype.ext
  erw [taylorZeroCocyclesMap_val, etaleZeroCocycle_val, etaleZeroCocycle_val]
  have hc := congrArg (fun z => (z.app ⦋0⦌).hom (EtaleSection.stageSection A hA V x))
    (ι_commonMap f V W hw)
  change (commonMap f).app ⦋0⦌ (((colimit.ι (Affine.stages A) V).app ⦋0⦌).hom _) =
    ((colimit.ι (Affine.stages B) W).app ⦋0⦌).hom (((stageMap f V W hw).app ⦋0⦌).hom _) at hc
  erw [
    stage_natural f hA hB V W hw] at hc
  exact hc

end Chart

local notation "Ih" => Ideal.span (Set.singleton h)
local notation "Hh" => ToricPresentation.hCompletion.mapHomologicalComplex (ComplexShape.up ℕ)
local notation "Qh" => ComplexShape.embeddingUpNat.extendFunctor (ModuleCat Sh) ⋙ DerivedCategory.Q
local notation "H₀" => DerivedCategory.homologyFunctor (ModuleCat Sh : Type 1) 0
local notation "Cx" => CochainComplex (ModuleCat Sh : Type 1) ℕ
local notation "hat(" R ")" => AdicCompletion (Ideal.span {algebraMap S R h}) R

section Read
open HomologicalComplex
private def cyclesIso (K : Cx) : (H₀).obj ((Qh).obj K) ≅ K.cycles 0 :=
  (DerivedCategory.homologyFunctorFactors _ 0).app _ ≪≫
    K.extendHomologyIso ComplexShape.embeddingUpNat (j := 0) rfl ≪≫
    (asIso (K.homologyπ 0)).symm

private def readZero (K : Cx) : (H₀).obj ((Qh).obj K) ⟶ K.X 0 :=
  (cyclesIso K).hom ≫ K.iCycles 0

private theorem readZero_natural {K L : Cx} (f : K ⟶ L) :
    (H₀).map ((Qh).map f) ≫ readZero L = readZero K ≫ f.f 0 := by
  have hc : (asIso (K.homologyπ 0)).inv ≫ cyclesMap f 0 =
      homologyMap f 0 ≫ (asIso (L.homologyπ 0)).inv := by
    rw [Iso.eq_comp_inv, Category.assoc, asIso_hom, ← homologyπ_naturality,
      ← Category.assoc]
    exact (Iso.inv_hom_id_assoc (asIso (K.homologyπ 0)) _)
  have hn := (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} Sh) 0).hom.naturality
    (extendMap f ComplexShape.embeddingUpNat)
  simp only [readZero, cyclesIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Category.assoc]
  erw [← Category.assoc, hn, Category.assoc, ← Category.assoc (homologyMap _ _),
    extendHomologyIso_hom_naturality f ComplexShape.embeddingUpNat (j := 0) rfl,
    Category.assoc, ← Category.assoc (homologyMap _ _), ← hc]
  simp only [Category.assoc, cyclesMap_i]
  rfl

private theorem readZero_inj (K : Cx) : Function.Injective (readZero K).hom := by
  have : Mono (readZero K) := by unfold readZero; infer_instance
  exact (ModuleCat.mono_iff_injective _).mp this

private def readIso (K : Cx) (hK : K.d 0 1 = 0) : (H₀).obj ((Qh).obj K) ≅ K.X 0 :=
  cyclesIso K ≪≫ K.iCyclesIso 0 1 (ComplexShape.next_eq' _ (show (ComplexShape.up ℕ).Rel 0 1 from rfl)) hK

end Read

section Generator

local notation "M" => ModuleCat.of Sh Sh
local notation "K₀" => Functor.obj (CochainComplex.single₀ (ModuleCat Sh : Type 1)) M
local notation "l" => HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat M 0 0 rfl

private def unitIso : (H₀).obj (unitSingle Sh) ≅ M :=
  (H₀).mapIso ((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{0} Sh) 0).app M ≪≫ DerivedCategory.Q.mapIso (l).symm) ≪≫
    readIso K₀ (by rfl)

/-- The generator expressed using extension of a nonnegative single complex. -/
def generator : (H₀).obj (unitSingle Sh) := unitIso.inv.hom (1 : Sh)

private theorem generator_map (K : Cx) (f : K₀ ⟶ K) :
    (readZero K).hom (((H₀).map (((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{0} Sh) 0).app M).hom ≫ DerivedCategory.Q.map
      ((l).inv ≫ HomologicalComplex.extendMap f ComplexShape.embeddingUpNat))).hom generator) =
      (f.f 0).hom (1 : Sh) := by
  rw [DerivedCategory.Q.map_comp, ← Category.assoc, Functor.map_comp]
  have h := ConcreteCategory.congr_hom (readZero_natural f)
    (((H₀).map (((DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{0} Sh) 0).app M).hom ≫ DerivedCategory.Q.map (l).inv)).hom generator)
  exact h.trans (congrArg (f.f 0).hom (ModuleCat.hom_inv_apply unitIso (1 : Sh)))

end Generator

section Comparison
variable {R : Type} [CommRing R] [Algebra S R] {k : ℕ} (F : FramedPresentation 0 k R)
/-- The section reduces to the identity modulo `(h, J)` (after any map `m`). -/
private theorem framed_section_mod {T : Type} [CommRing T] (m : F.presentation.coeff →+* T)
    (I : Ideal T) (hm : ∀ p ∈ F.presentation.a, m (F.presentation.polynomial p) ∈ I)
    (p : P[0+k]) :
    Ideal.Quotient.mk I (m (F.fromAdic (F.sectionMap (F.presentation.ε p)))) =
      Ideal.Quotient.mk I (m (F.presentation.polynomial p)) := by
  let U := F.presentation
  let A := AdicCompletion U.a P[0+k]
  let f := m.comp F.fromAdic.toRingHom
  have hle : U.a.map (algebraMap P[0+k] A) ≤ I.comap f := by
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    change m (F.fromAdic (algebraMap P[0+k] A b)) ∈ I
    erw [F.exists_fromAdic.exists.choose_spec.1]
    exact hm b hb
  have hx : F.sectionMap (U.ε p) - algebraMap P[0+k] A p ∈
      RingHom.ker (AdicCompletion.evalOneₐ U.a).toRingHom := by
    apply RingHom.mem_ker.mpr
    rw [RingHom.map_sub]
    exact sub_eq_zero.mpr ((F.exists_section.exists.choose_spec.2 p).trans
      (AdicCompletion.evalOneₐ_of _ _).symm)
  rw [AdicCompletion.ker_evalOneₐ_eq_map U.a U.a.fg_of_isNoetherianRing] at hx
  erw [← F.exists_fromAdic.exists.choose_spec.1 p, Ideal.Quotient.eq, ← map_sub, ← map_sub]
  exact hle hx
private theorem section_eq (hR : Algebra.Etale S R) (r : R) :
    F.sectionQ (algebraMap R hat(R) r) = etaleSection hR F.presentation r := by
  have hs : IsSection F.presentation (F.fromAdic.comp F.sectionMap) :=
    framed_section_mod F (RingHom.id _) _ fun _ ha => Ideal.mem_map_of_mem _ ha
  exact (F.exists_sectionQ.exists.choose_spec r).trans
    (AlgHom.congr_fun (hs.eq hR (etaleSection_isSection hR _)) r)

private theorem corner (hR : Algebra.Etale S R) (r : R) :
    let U := F.presentation
    U.eta.f 0 (F.comparison.f 0 (fun _ => algebraMap R hat(R) r)) =
      U.iota.f 0 ⟨etaleSection hR (U.blocks 0) r, Submodule.mem_top⟩ := by
  intro U
  rw [U.eta_apply, U.iota_apply]
  apply congrArg (fun z : (U.column 0).X 0 => U.bicomplex.ιTotal (.up ℕ) 0 0 0 rfl z)
  funext i
  apply Subtype.ext
  let t : Fin 0 ↪o Fin 0 := RelEmbedding.refl _
  have hi : i = t.trans (Fin.castLEOrderEmb (Nat.le_add_right 0 k)) :=
    DFunLike.ext _ _ fun j => j.elim0
  exact (congrArg U.includeStar
    ((congrArg (F.comparison.f 0 (fun _ => algebraMap R hat(R) r)) hi).trans
      ((F.comparison_coord _ _ t).trans (section_eq F hR r)))).trans (star U hR r)

private theorem horizontal (U : ToricPresentation k R) (hR : Algebra.Etale S R) (r : R) :
    (normalizedCochains U.cech).d 0 1 ⟨etaleSection hR (U.blocks 0) r, Submodule.mem_top⟩ = 0 := by
  let x : U.cech.obj ⦋0⦌ := etaleSection hR (U.blocks 0) r
  have hx : (U.cech.map (δ 0)).hom x = (U.cech.map (δ 1)).hom x :=
    (AlgHom.congr_fun (blockMap_comp_etaleSection U hR (a := 0) (b := 1) (δ 0).toOrderHom) r).trans
      (AlgHom.congr_fun (blockMap_comp_etaleSection U hR (a := 0) (b := 1) (δ 1).toOrderHom) r).symm
  apply Subtype.ext
  change (∑ i : Fin 2, (-1 : ℤ) ^ i.val • (U.cech.map (δ i)).hom.toLinearMap) x = 0
  rw [LinearMap.sum_apply, Fin.sum_univ_two]
  simp only [AlgHom.toLinearMap_apply, Fin.val_zero, Fin.val_one, pow_zero,
    pow_one, one_smul, neg_smul, hx]
  rw [LinearMap.neg_apply, AlgHom.toLinearMap_apply, add_neg_cancel]

end Comparison
private theorem read_exists (K : Cx) (x : K.X 0) (hx : (K.d 0 1).hom x = 0) :
    ∃ y, (readZero K).hom y = x := by
  let f := ModuleCat.ofHom (LinearMap.toSpanSingleton Sh (K.X 0) x)
  have hf : f ≫ K.d 0 1 = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change (K.d 0 1).hom ((1 : Sh) • x) = 0
    rw [one_smul, hx]
  let g := (CochainComplex.fromSingle₀Equiv K (ModuleCat.of Sh Sh)).symm ⟨f,hf⟩
  refine ⟨_, (generator_map K g).trans ?_⟩
  dsimp only [g]
  erw [CochainComplex.fromSingle₀Equiv_symm_apply_f_zero]
  exact one_smul Sh x

local notation "Cs" => CochainComplex (ModuleCat S : Type 1) ℕ

private theorem read_completed {K L : Cs} (f : K ⟶ L)
    (y : (H₀).obj ((Qh).obj ((Hh).obj K))) (x : K.X 0)
    (h : (readZero ((Hh).obj K)).hom y = AdicCompletion.of Ih (K.X 0) x) :
    (readZero ((Hh).obj L)).hom (((H₀).map ((Qh).map ((Hh).map f))).hom y) =
      AdicCompletion.of Ih (L.X 0) ((f.f 0).hom x) := by
  refine (ConcreteCategory.congr_hom (readZero_natural ((Hh).map f)) y).trans ?_
  exact (congrArg (AdicCompletion.map Ih (f.f 0).hom) h).trans (AdicCompletion.map_of _ _ _)

private theorem read_completed_exists (K : Cs) (x : K.X 0) (hx : (K.d 0 1).hom x = 0) :
    ∃ y, (readZero ((Hh).obj K)).hom y = AdicCompletion.of Ih (K.X 0) x := by
  apply read_exists
  exact (AdicCompletion.map_of Ih (K.d 0 1).hom x).trans (by rw [hx, map_zero]; rfl)

private theorem read_class (A : Sm) (ζ : taylorZeroCocycles A) :
    (readZero (cochains.obj A)).hom (((H₀).map (taylorCocycleClass A ζ)).hom generator) = ζ.val := by
  refine (generator_map _ (taylorCocycleChain A ζ)).trans ?_
  erw [taylorCocycleChain_f_zero]
  exact one_smul Sh _

section Framing
variable {R : Type} [CommRing R] [Algebra S R] {k : ℕ} (F : FramedPresentation 0 k R)
local notation "Hq" => (Qh) ⋙ (H₀)

private theorem frame_constant (hR : Algebra.Etale S R) (A : Sm)
    (φ : (R ⧸ Ideal.span {algebraMap S R h}) ≃+* A.obj)
    (r : R) (ζ : taylorZeroCocycles A)
    (hζ : ((liftMap F.presentation A φ).app ⦋0⦌).hom
      (etaleSection hR (F.presentation.blocks 0) r) = ζ.val.val)
    (y : (Hq).obj ((Hh).obj F.L))
    (hy : (readZero _).hom y =
      AdicCompletion.of Ih (F.L.X 0) (fun _ => algebraMap R hat(R) r)) :
    ((H₀).map (framedEquiv F A φ).hom).hom y =
      ((H₀).map (taylorCocycleClass A ζ)).hom generator := by
  let U := F.presentation
  let x : normalizedCoeff U.cech 0 := ⟨etaleSection hR (U.blocks 0) r, Submodule.mem_top⟩
  obtain ⟨z,hz⟩ := read_completed_exists (normalizedCochains U.cech) x (horizontal U hR r)
  let a := (Hh).map F.comparison ≫ (Hh).map U.eta
  have ha : ((Hq).map a).hom y = ((Hq).map ((Hh).map U.iota)).hom z := by
    apply readZero_inj
    rw [show a = _ from ((Hh).map_comp F.comparison U.eta).symm]
    refine (read_completed _ _ _ hy).trans (Eq.trans ?_ (read_completed _ _ _ hz).symm)
    exact congrArg (AdicCompletion.of Ih (U.affineTotal.X 0)) (corner F hR r)
  have hb : ((Hq).map (lastArrow U A φ)).hom z =
      ((H₀).map (taylorCocycleClass A ζ)).hom generator := by
    apply readZero_inj (cochains.obj A)
    refine (ConcreteCategory.congr_hom (readZero_natural (lastArrow U A φ)) z).trans ?_
    refine (congrArg ((lastArrow U A φ).f 0).hom hz).trans (Eq.trans ?_ (read_class A ζ).symm)
    exact Subtype.ext ((lastArrow_apply_val U A φ 0 x).trans hζ)
  obtain ⟨m,hm,he⟩ := framedEquiv_spec F A φ
  rw [he, ← Category.assoc, ← (Qh).map_comp, (H₀).map_comp]
  refine (congrArg ((H₀).map m).hom ha).trans ?_
  exact (ConcreteCategory.congr_hom (((H₀).map_comp _ m).symm.trans (congrArg (H₀).map hm)) z).trans hb

private theorem frame_other (hR : Algebra.Etale S R) (A : Sm)
    (φ : (R ⧸ Ideal.span {algebraMap S R h}) ≃+* A.obj)
    {n : ℕ} (U : ToricPresentation n R) (r : R) (ζ : taylorZeroCocycles A)
    (hζ : ((liftMap U A φ).app ⦋0⦌).hom (etaleSection hR (U.blocks 0) r) = ζ.val.val)
    (y : (Hq).obj ((Hh).obj F.L))
    (hy : (readZero _).hom y =
      AdicCompletion.of Ih (F.L.X 0) (fun _ => algebraMap R hat(R) r)) :
    ((H₀).map (framedEquiv F A φ).hom).hom y =
      ((H₀).map (taylorCocycleClass A ζ)).hom generator := by
  obtain ⟨m,rfl⟩ : ∃ m, n = 0 + m := ⟨n, (Nat.zero_add n).symm⟩
  let G : FramedPresentation 0 m R := ⟨F.toEtaleFrame, U, fun i => i.elim0⟩
  have h : (framedEquiv F A φ).hom = (framedEquiv G A φ).hom :=
    (framedEquiv_independent F G rfl A φ).trans (Category.id_comp _)
  rw [h]
  exact frame_constant G hR A φ r ζ hζ y hy

end Framing

section Coordinates

open Hab.TaylorBaseChange
variable (A : Sm) {k : ℕ} (F : FramedPresentation 0 k (S ⊗[ℤ] A.obj))

private theorem noDifferential (K : EtaleFrame 0 (S ⊗[ℤ] A.obj)) :
    ((Hh).obj K.L).d 0 1 = 0 := by
  have hd : K.L.d 0 1 = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (_ : (Fin 1 ↪o Fin 0) → hat((S ⊗[ℤ] A.obj))) = _
    funext i
    exact Fin.elim0 (i 0)
  change ToricPresentation.hCompletion.map (K.L.d 0 1) = 0
  rw [hd, Functor.map_zero]

private theorem hatComplete (R : Type) [CommRing R] [Algebra S R] :
    IsAdicComplete Ih hat(R) := by
  rw [← IsAdicComplete.map_algebraMap_iff («S» := R), Ideal.map_span]
  change IsAdicComplete (Ideal.span (algebraMap S R '' {h})) hat(R)
  rw [Set.image_singleton]
  exact AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)

private def firstEntry (_E : EtaleFrame 0 (S ⊗[ℤ] A.obj)) :
    AdicCompletion Ih ((Fin 0 ↪o Fin 0) → hat((S ⊗[ℤ] A.obj))) ≃ₗ[S] hat((S ⊗[ℤ] A.obj)) :=
  letI : Unique (Fin 0 ↪o Fin 0) :=
    ⟨⟨RelEmbedding.refl _⟩, fun _ => by ext i; exact Fin.elim0 i⟩
  have := hatComplete (S ⊗[ℤ] A.obj)
  ((AdicCompletion.congr Ih (LinearEquiv.funUnique (Fin 0 ↪o Fin 0) S hat((S ⊗[ℤ] A.obj)))).restrictScalars S).trans
    (AdicCompletion.ofLinearEquiv Ih hat((S ⊗[ℤ] A.obj))).symm

private theorem firstEntry_of (E : EtaleFrame 0 (S ⊗[ℤ] A.obj)) (x : hat((S ⊗[ℤ] A.obj))) :
    firstEntry A E (AdicCompletion.of Ih (E.L.X 0) (fun _ => x)) = x := by
  have := hatComplete (S ⊗[ℤ] A.obj)
  let : Unique (Fin 0 ↪o Fin 0) := ⟨⟨RelEmbedding.refl _⟩, fun _ => by ext i; exact Fin.elim0 i⟩
  refine Eq.trans (congrArg (AdicCompletion.ofLinearEquiv Ih hat((S ⊗[ℤ] A.obj))).symm (AdicCompletion.map_of Ih (LinearEquiv.funUnique (Fin 0 ↪o Fin 0) S hat((S ⊗[ℤ] A.obj))).toLinearMap (fun _ => x))) ?_
  exact (AdicCompletion.ofLinearEquiv Ih hat((S ⊗[ℤ] A.obj))).symm_apply_apply x

/-- Power series coordinates read through the framed equivalence. -/
def coordinates : (H₀).obj (taylorCochains.obj A) ≃+ PowerSeries A.obj :=
  let e := (H₀).mapIso (framedEquiv F A (fiberEquiv A)).symm ≪≫
    readIso _ (noDifferential A F.toEtaleFrame)
  (e.toLinearEquiv.toAddEquiv.trans (firstEntry A F.toEtaleFrame).toAddEquiv).trans
    (constLiftEquiv A.obj).toAddEquiv

/-- Recover a constant from its degree-zero representative in the empty frame. -/
theorem coordinates_of_frame (y : (H₀).obj (taylorCochains.obj A)) (x : A.obj)
    (hy : let K := (Hh).obj F.L
          let j := (H₀).mapIso (framedEquiv F A (fiberEquiv A)).symm ≪≫
            (DerivedCategory.homologyFunctorFactors _ 0).app _ ≪≫
            K.extendHomologyIso ComplexShape.embeddingUpNat (j := 0) rfl
          (K.iCycles 0).hom ((asIso (K.homologyπ 0)).inv.hom (j.hom.hom y)) =
            AdicCompletion.of Ih (F.L.X 0) (fun _ => constIncl A.obj x)) :
    coordinates A F y = PowerSeries.C x := by
  let e := (H₀).mapIso (framedEquiv F A (fiberEquiv A)).symm ≪≫
    readIso _ (noDifferential A F.toEtaleFrame)
  change e.hom.hom y = _ at hy
  change constLiftEquiv A.obj (firstEntry A F.toEtaleFrame (e.hom.hom y)) = _
  erw [hy, firstEntry_of, (constLiftEquiv_spec A.obj).2]

/-- A horizontal étale section corresponds to the constant power series. -/
theorem coordinates_constant (hA : Algebra.Etale ℤ A.obj) (V : generatingSets A.obj) (x : A.obj) :
    coordinates A F (((H₀).map (taylorCocycleClass A (etaleZeroCocycle A hA V x))).hom generator) =
      PowerSeries.C x := by
  let E := F.toEtaleFrame
  let b := readIso _ (noDifferential A E)
  let a := (H₀).mapIso (framedEquiv F A (fiberEquiv A))
  let y := b.inv.hom (AdicCompletion.of Ih (E.L.X 0) (fun _ => constIncl A.obj x))
  have hy : (readZero ((Hh).obj E.L)).hom y =
      AdicCompletion.of Ih (E.L.X 0) (fun _ => constIncl A.obj x) :=
    ModuleCat.hom_inv_apply b _
  have he := frame_other F (constantLift_etale A hA) A (fiberEquiv A)
    (Affine.stage A V) ((1 : S) ⊗ₜ[ℤ] x) (etaleZeroCocycle A hA V x)
    (by rw [Hab.TaylorNatural.liftMap_stage]; rfl) y hy
  rw [← he]
  change constLiftEquiv A.obj (firstEntry A E ((readZero _).hom (a.inv.hom (a.hom.hom y)))) = _
  rw [ModuleCat.inv_hom_apply, hy, firstEntry_of, (constLiftEquiv_spec A.obj).2]

/-- Multiplication by the Taylor parameter acts by the variable in these coordinates. -/
theorem coordinates_h (y : (H₀).obj (taylorCochains.obj A)) :
    coordinates A F (algebraMap S Sh h • y) = PowerSeries.X * coordinates A F y := by
  let e := (H₀).mapIso (framedEquiv F A (fiberEquiv A)).symm ≪≫
    readIso _ (noDifferential A F.toEtaleFrame)
  let f := firstEntry A F.toEtaleFrame
  let g := constLiftEquiv A.obj
  change g (f (e.hom.hom (algebraMap S Sh h • y))) = PowerSeries.X * g (f (e.hom.hom y))
  erw [map_smul]
  let a : AdicCompletion Ih ((Fin 0 ↪o Fin 0) → hat((S ⊗[ℤ] A.obj))) := e.hom.hom y
  change g (f (algebraMap S Sh h • a)) = PowerSeries.X * g (f a)
  rw [IsScalarTower.algebraMap_smul, map_smul, Algebra.smul_def]
  erw [map_mul, (constLiftEquiv_spec A.obj).1]

open PowerSeries in
private theorem series_ext {R T : Type} [CommRing R] [CommRing T]
    (f g : PowerSeries R →+ PowerSeries T) (hC : ∀ x, f (C x) = g (C x))
    (hf : ∀ z, f (PowerSeries.X * z) = PowerSeries.X * f z) (hg : ∀ z, g (PowerSeries.X * z) = PowerSeries.X * g z) :
    ∀ z, f z = g z := by
  intro z
  ext n
  induction n generalizing z with
  | zero =>
    rw [z.eq_X_mul_shift_add_const, map_add f, map_add g, hf, hg, hC,
      map_add, map_add, coeff_zero_X_mul, coeff_zero_X_mul]
  | succ n ih =>
    rw [z.eq_X_mul_shift_add_const, map_add f, map_add g, hf, hg, hC,
      map_add, map_add, coeff_succ_X_mul, coeff_succ_X_mul, ih]

private theorem inverse_h (z : PowerSeries A.obj) :
    (coordinates A F).symm (PowerSeries.X * z) =
      algebraMap S Sh h • (coordinates A F).symm z := by
  apply (coordinates A F).injective
  rw [AddEquiv.apply_symm_apply, coordinates_h, AddEquiv.apply_symm_apply]

/-- The constants, including the choice of stage, are characterized by their coordinates. -/
theorem constant_eq (hA : Algebra.Etale ℤ A.obj) (V : generatingSets A.obj) (x : A.obj) :
    (coordinates A F).symm (PowerSeries.C x) =
      ((H₀).map (taylorCocycleClass A (etaleZeroCocycle A hA V x))).hom generator :=
  (coordinates A F).symm_apply_eq.mpr (coordinates_constant A F hA V x).symm

/-- Change of affine rings acts coefficientwise, including on the output of
an arbitrary additive comparison. -/
theorem coordinates_natural {B : Sm} {m : ℕ} (G : FramedPresentation 0 m (S ⊗[ℤ] B.obj))
    (hA : Algebra.Etale ℤ A.obj) (hB : Algebra.Etale ℤ B.obj) (f : A ⟶ B)
    (y : (H₀).obj (taylorCochains.obj A)) :
    coordinates B G (((H₀).map (taylorCochains.map f)).hom y) =
      PowerSeries.map f.hom.hom (coordinates A F y) := by
  let u := ((H₀).map (taylorCochains.map f)).hom
  let p := (coordinates B G).toAddMonoidHom.comp
    (u.toAddMonoidHom.comp (coordinates A F).symm.toAddMonoidHom)
  let q := PowerSeries.map f.hom.hom
  have hc (x) : p (PowerSeries.C x) = q (PowerSeries.C x) := by
    let := generatingSets_filtered A
    obtain ⟨V⟩ := IsFiltered.nonempty (C := generatingSets A.obj)
    obtain ⟨W,hw⟩ := exists_targetStage f V
    change coordinates B G (u ((coordinates A F).symm (PowerSeries.C x))) = _
    have h := (H₀).map_comp (taylorCocycleClass A (etaleZeroCocycle A hA V x))
      (taylorCochains.map f)
    erw [taylorCocycleClass_comp, cocycle_natural f hA hB V W hw] at h
    rw [constant_eq A F hA V]
    refine (congrArg (coordinates B G) (ConcreteCategory.congr_hom h.symm generator)).trans ?_
    exact (coordinates_constant B G hB W _).trans (PowerSeries.map_C _ _).symm
  have hp (z) : p (PowerSeries.X * z) = PowerSeries.X * p z := by
    change coordinates B G (u ((coordinates A F).symm _)) = _
    rw [inverse_h, map_smul, coordinates_h]
    rfl
  have he := series_ext p q.toAddMonoidHom hc hp
    (fun z => (map_mul q _ z).trans (congrArg (· * q z) (PowerSeries.map_X _))) (coordinates A F y)
  change coordinates B G (u ((coordinates A F).symm (coordinates A F y))) = _ at he
  rw [AddEquiv.symm_apply_apply] at he
  exact he

/-- The coefficient action on a constant is obtained by mapping the integral series. -/
theorem coordinates_smul (y : (H₀).obj (taylorCochains.obj A)) (a : Sh) :
    coordinates A F (a • y) =
      PowerSeries.map (Int.castRingHom A.obj) (periodTaylorEquiv a) * coordinates A F y := by
  let u := PowerSeries.map (Int.castRingHom A.obj)
  let p := (coordinates A F).toAddMonoidHom.comp
    ((LinearMap.toSpanSingleton Sh _ y).toAddMonoidHom.comp periodTaylorEquiv.symm.toAddMonoidHom)
  let q := (AddMonoidHom.mulRight (coordinates A F y)).comp u.toAddMonoidHom
  have hc (x : ℤ) : p (PowerSeries.C x) = q (PowerSeries.C x) := by
    rw [show PowerSeries.C x = (x : PowerSeries ℤ) from map_intCast PowerSeries.C x]
    change coordinates A F (periodTaylorEquiv.symm (x : PowerSeries ℤ) • y) =
      u (x : PowerSeries ℤ) * coordinates A F y
    rw [map_intCast, map_intCast, Int.cast_smul_eq_zsmul, map_zsmul, zsmul_eq_mul]
  have hp (z) : p (PowerSeries.X * z) = PowerSeries.X * p z := by
    change coordinates A F (periodTaylorEquiv.symm (PowerSeries.X * z) • y) = _
    rw [map_mul, periodTaylorEquiv.symm_apply_eq.mpr periodTaylorEquiv_h.symm, mul_smul,
      coordinates_h]
    rfl
  have hq (z) : q (PowerSeries.X * z) = PowerSeries.X * q z := by
    change u (PowerSeries.X * z) * _ = _
    rw [map_mul, PowerSeries.map_X, mul_assoc]
    rfl
  have he := series_ext p q hc hp hq (periodTaylorEquiv a)
  change coordinates A F (periodTaylorEquiv.symm (periodTaylorEquiv a) • y) = _ at he
  rw [RingEquiv.symm_apply_apply] at he
  exact he

end Coordinates
end Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit.AffineFrame
