module

public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.PrimeNerve
public import Masullo.PartI.Chapter3.QDeRham.CompletedCrisComparison
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison
import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.CyclotomicBaseChange
import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.Fibre
import StacksFrontier.Algebra.Category.CommAlgCat.CoconeOfRingCocone

/-! The finite cyclotomic and Taylor comparisons for the Adams and ordinary
numerator enlargements, on the common affine cochains. -/

public section
noncomputable section

namespace Masullo.ADII.Hab

open CategoryTheory Limits Pretriangulated
open Masullo.Complete.CrystallineSite (qOmega)

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "S" => Polynomial ℤ
local notation "ι" => algebraMap S Habiro
local notation "E[" ν "]" => derivedTotalFunctor (enlargedData ν)
local notation "C[" ν "]" => E[ν] ⋙ cyclotomicCompletionFunctor

/-- Paper: Complete Lemma I.3.1.2.1, p. 74. Clause c3 of (I.3.1.2.3).
For either enlargement, the cyclotomic completion unit induces a natural
isomorphism on derived quotients by every positive power of either allowed scalar. -/
theorem enlarged_cyclotomic_quotient_unit (ν : Enlargement) {m : ℕ} (hm : 1 < m)
    {c : S} (hc : IsCyclOrQInt m c) {s : ℕ} (hs : 1 ≤ s) :
    IsIso (Functor.whiskerRight (Functor.whiskerLeft E[ν] cyclotomicCompletionUnit)
      (derivedReduction (ι (c ^ s)))) := by
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  intro A
  let K := E[ν].obj A
  let η := cyclotomicCompletionUnit.app K
  obtain ⟨W, v, w, hd⟩ := distinguished_cocone_triangle η
  let P := fun d : S => IsLeftRegular (ι (d ^ s)) ∧ IsIso (ι (d ^ s) • 𝟙 W)
  have primitive (j : ℕ) (hj : 1 < j) : P (cycl j) := by
    have ht : IsTaylorOrCyclotomic (cycl j) := Or.inr ⟨j, hj, rfl⟩
    have hr : IsLeftRegular (ι (cycl j ^ s)) := by
      rw [map_pow]
      exact (isRegular_of_isTaylorOrCyclotomic ht).left.pow s
    have hi := isIso_cyclotomicCompletionUnit_reduction ht hs
    exact ⟨hr, (isIso_derivedReduction_map_iff hd hr).mp
      (NatIso.isIso_app_of_isIso (Functor.whiskerRight cyclotomicCompletionUnit
        (derivedReduction (ι (cycl j ^ s)))) K)⟩
  have h : P c := by
    rcases hc with rfl | rfl
    · exact primitive m hm
    rw [qInt_eq_prod_cycl (by omega)]
    refine Finset.prod_induction _ P ?_ ?_ ?_
    · intro x y hx hy
      have he : ι ((x * y) ^ s) • 𝟙 W =
          (ι (x ^ s) • 𝟙 W) ≫ (ι (y ^ s) • 𝟙 W) := by
        rw [mul_pow, map_mul, mul_smul, Linear.smul_comp, Category.id_comp]
      have hx' : IsIso (ι (x ^ s) • 𝟙 W) := hx.2
      have hy' : IsIso (ι (y ^ s) • 𝟙 W) := hy.2
      exact ⟨by rw [mul_pow, map_mul]; exact hx.1.mul hy.1,
        he.symm ▸ inferInstanceAs (IsIso ((ι (x ^ s) • 𝟙 W) ≫ (ι (y ^ s) • 𝟙 W)))⟩
    · dsimp only [P]
      rw [one_pow, map_one, one_smul]
      exact ⟨(IsSMulRegular.one Habiro).isLeftRegular, inferInstance⟩
    · intro j hj
      obtain ⟨hne, hd⟩ := Finset.mem_erase.mp hj
      have := Nat.pos_of_mem_divisors hd
      exact primitive j (by omega)
  exact (isIso_derivedReduction_map_iff hd h.1).mpr h.2

section

open AlgebraicTopology Masullo.ADII.Affine
open scoped Simplicial

local notation "Sm" => smoothRings.FullSubcategory
local notation "U₀" => Taylor.underlying
local notation "U₁" => (Functor.obj (Functor.whiskeringRight SimplexCategory _ _) U₀)
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat Habiro)

private theorem ete351_colimit_reduction (ν : Enlargement) (A : Sm) (a : SimplexCategory) :
    Reduction (ι h) ((U₀).map ((colimMap (Original.stagesArrow ν A)).app a)) := by
  let := generatingSets_filtered A
  let ev := (evaluation SimplexCategory (CommAlgCat.{0} Habiro)).obj a
  let G := ev ⋙ U₀
  have hc (F : EnvelopeData) :
      IsColimit ((forget (ModuleCat Habiro)).mapCocone (G.mapCocone (colimit.cocone (stages F A)))) :=
    isColimitOfPreserves (forget (CommAlgCat.{0} Habiro))
      (isColimitOfPreserves ev (colimit.isColimit (stages F A)))
  refine Reduction.filtered (hc habiroData) (hc (enlargedData ν))
    (Functor.whiskerRight (Original.stagesArrow ν A) G) (fun V => ?_) _ (fun V => ?_)
  · change Reduction (ι h) ((U₀).map (((Original.stagesArrow ν A).app V).app a))
    rw [Original.stagesArrow_app_app]
    exact TaylorNerve.includeEnvelope_reduction ((stage A V).blocks a.len) ν
  · exact (G.map_comp _ _).symm.trans
      ((congrArg G.map (ι_colimMap (Original.stagesArrow ν A) V)).trans (G.map_comp _ _))

private theorem ete351_extended_reduction (ν : Enlargement) (A : Sm) :
    IsIso ((derivedReduction (ι h)).map (DerivedCategory.Q.map ((Original.extended ν).app A))) := by
  rw [Original.extended, Functor.whiskerRight_app, Original.comparison_app]
  let g := (Alt).map ((U₁).map (colimMap (Original.stagesArrow ν A)))
  let f := HomologicalComplex.extendMap g ComplexShape.embeddingUpNat
  exact (isIso_derivedReduction_map_iff (DerivedCategory.mappingCone_triangle_distinguished f)
    (isRegular_of_isTaylorOrCyclotomic isTaylorOrCyclotomic_h).left).mpr
      (Reduction.cone (g := g) (fun n => ete351_colimit_reduction ν A ⦋n⦌))

end

/-- Paper: Complete Lemma I.3.1.2.1, p. 74. Clause c4.
The derived Taylor completion of the enlarged complex is naturally isomorphic
to the intrinsic q-de Rham functor. On the original common nerve the isomorphism
followed by the normalized-cochain comparison is the Taylor expansion of
Proposition I.3.2.1.3. -/
theorem enlarged_taylor_comparison_natural (ν : Enlargement) :
    ∃! e : (C[ν]) ⋙ taylorCompletionFunctor ≅ qOmega,
      Functor.whiskerRight (Original.extended ν) DerivedCategory.Q ≫
        Functor.whiskerLeft E[ν] cyclotomicCompletionUnit ≫
        Functor.whiskerLeft (C[ν]) taylorCompletionUnit ≫
        e.hom ≫ TaylorNatural.completedComparison.hom = TaylorNatural.comparison := by
  let f : TaylorNatural.uncompleted ⟶ E[ν] :=
    Functor.whiskerRight (Original.extended ν) DerivedCategory.Q
  let c := Functor.whiskerLeft E[ν] cyclotomicCompletionUnit
  let t := Functor.whiskerLeft (C[ν]) taylorCompletionUnit
  let u := f ≫ c
  let v := u ≫ t
  let R := derivedReduction (ι h)
  have hc : IsIso (Functor.whiskerRight cyclotomicCompletionUnit R) := by
    have hpow := isIso_cyclotomicCompletionUnit_reduction isTaylorOrCyclotomic_h (s := 1) le_rfl
    rw [pow_one] at hpow
    exact hpow
  have hr : IsIso (Functor.whiskerRight u R) := by
    apply +allowSynthFailures NatIso.isIso_of_isIso_app
    intro A
    have hf : IsIso ((Functor.whiskerRight f R).app A) := ete351_extended_reduction ν A
    have hcA : IsIso ((Functor.whiskerRight c R).app A) :=
      @NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ hc (E[ν].obj A)
    change IsIso ((Functor.whiskerRight (f ≫ c) R).app A)
    rw [Functor.whiskerRight_comp, NatTrans.comp_app]
    infer_instance
  obtain ⟨e, he, he_unique⟩ := TaylorNatural.comparison_iso v
    (fun A => taylorCompletion_complete (isTaylorCompletion_obj ((C[ν]).obj A))
      _ (Ideal.mem_span_singleton_self _))
    (TaylorNatural.unit_bijective_of_reduction u hr)
  let d : qOmega ≅ TaylorNatural.restrictedCochains := TaylorNatural.completedComparison
  have fac : ∀ k : (C[ν]) ⋙ taylorCompletionFunctor ≅ qOmega,
      (Functor.whiskerRight (Original.extended ν) DerivedCategory.Q ≫
        Functor.whiskerLeft E[ν] cyclotomicCompletionUnit ≫
        Functor.whiskerLeft (C[ν]) taylorCompletionUnit ≫
        k.hom ≫ TaylorNatural.completedComparison.hom = TaylorNatural.comparison) ↔
        v ≫ (k ≪≫ d).hom = TaylorNatural.comparison := by
    intro k
    change (f ≫ c ≫ t ≫ k.hom ≫ d.hom = TaylorNatural.comparison) ↔
      ((f ≫ c) ≫ t) ≫ (k ≪≫ d).hom = TaylorNatural.comparison
    simp only [Iso.trans_hom, Category.assoc]
  refine ⟨e ≪≫ d.symm, (fac _).mpr ?_, fun k hk => ?_⟩
  · simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      using he
  · have hk' := he_unique (k ≪≫ d) ((fac k).mp hk)
    apply Iso.ext
    apply (cancel_mono d.hom).mp
    simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      using congrArg Iso.hom hk'

section Witness

open Masullo.Complete.UncompletedCrystalline
open CochainComplex.DerivedExtensionScalars CochainComplex.DerivedTensor
open scoped ZeroObject

local notation "D" => DerivedCategory (ModuleCat Habiro)
local notation "k" => CyclotomicField 6 ℚ

private theorem ete337_deRham_constant {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    [Nontrivial A] :
    ¬ IsZero ((KaehlerDifferential.deRhamComplex R A).homology 0) := by
  let K := KaehlerDifferential.deRhamComplex R A
  let x : K.X 0 := (1 : A) • exteriorPower.ιMulti A 0
    (fun _ => KaehlerDifferential.D R A 1)
  have hx : x ≠ 0 := by
    intro h
    let u := exteriorPower.zeroEquiv A (KaehlerDifferential R A)
    have hx₁ : u x = 1 := by simp only [u, x, one_smul, exteriorPower.zeroEquiv_ιMulti]
    exact one_ne_zero (hx₁.symm.trans ((congrArg u h).trans u.map_zero))
  have hd : K.d 0 1 x = 0 := by
    have he := KaehlerDifferential.deRhamComplex_d_smul_ιMulti_D (A := R) (B := A) 0 (fun _ => 1)
    exact he.trans (by
      simp only [Derivation.map_one_eq_zero]
      exact (exteriorPower.ιMulti A 1).map_zero)
  let a := ModuleCat.ofHom (LinearMap.toSpanSingleton R (K.X 0) x)
  have ha : a ≫ K.d 0 1 = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    simpa only [a, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
      LinearMap.toSpanSingleton_apply_one, ModuleCat.hom_zero, LinearMap.zero_apply] using hd
  have hnext : (ComplexShape.up ℕ).next 0 = 1 := (ComplexShape.up ℕ).next_eq' rfl
  let z := K.liftCycles a 1 hnext ha
  intro hz
  have hz' : IsZero (K.cycles 0) := hz.of_iso (asIso (K.homologyπ 0))
  have hza := K.liftCycles_i a 1 hnext ha
  change z ≫ K.iCycles 0 = a at hza
  rw [hz'.eq_of_tgt z 0, zero_comp] at hza
  exact hx (by
    simpa only [a, ModuleCat.hom_ofHom, ModuleCat.hom_zero, LinearMap.toSpanSingleton_apply_one,
      LinearMap.zero_apply] using congrArg (fun f : ModuleCat.of R R ⟶ K.X 0 => f 1) hza.symm)

private theorem ete337_reduction_zero (r : Habiro) : IsZero ((derivedReduction r).obj (0 : D)) := by
  let T := canonicalDerivedTensorProduct Habiro
  let M := (DerivedCategory.singleFunctor (ModuleCat Habiro) 0).obj
    (ModuleCat.of Habiro (Habiro ⧸ Ideal.span {r}))
  let := T.commShift_left M
  have := T.exact_left M
  exact (T.tensor.flip.obj M).map_isZero (isZero_zero D)

private theorem ete337_zero_of_dvd {K : D} {r t : Habiro} (hr : IsLeftRegular r)
    (ht : t ∣ r) (hz : IsZero ((derivedReduction r).obj K)) :
    IsZero ((derivedReduction t).obj K) := by
  let F := derivedReduction r
  have hi := (isIso_derivedReduction_map_iff (contractible_distinguished₁ K) hr).mp
    ((ete337_reduction_zero r).isIso hz (F.map (0 : 0 ⟶ K)))
  let G := derivedReduction t
  have := G.map_isIso (r • 𝟙 K)
  obtain ⟨b, hb⟩ := ht
  have he : r • 𝟙 K = (t • 𝟙 K) ≫ (b • 𝟙 K) := by
    rw [hb, mul_smul, Linear.smul_comp, Category.id_comp]
  apply IsZero.of_epi_eq_zero (G.map (r • 𝟙 K))
  rw [he, Functor.map_comp]
  exact (congrArg (fun f => f ≫ G.map (b • 𝟙 K)) (derivedReduction_map_scalar t K)).trans
    zero_comp

private theorem ete337_torus_cyclotomic_nonzero (ν : Enlargement) :
    ¬ IsZero (derivedBaseChange (zetaHom 6) (C[ν].obj torus)) := by
  let T := TensorProduct ℤ k torus.obj
  let p : torus.obj →+* k := LaurentPolynomial.eval₂ (Int.castRingHom k) 1
  let f : T →ₐ[k] k := Algebra.TensorProduct.productLeftAlgHom (AlgHom.id k k) p.toIntAlgHom
  have : Nontrivial T := f.toRingHom.domain_nontrivial
  obtain ⟨e⟩ := rational_rawFibre_homology ν torus (m := 6) (by decide)
    (isCyclotomicCompletion_obj (E[ν].obj torus)) 0
  intro hz
  have hz' := (DerivedCategory.homologyFunctor (ModuleCat k) (0 : ℤ)).map_isZero hz
  let u := exteriorPower.zeroEquiv T (KaehlerDifferential k T)
  have hsub := ModuleCat.isZero_iff_subsingleton.mp (hz'.of_iso e.symm)
  exact one_ne_zero (by
    have he := hsub.elim (u.symm 1) (u.symm 0)
    exact u.symm.injective he)

private theorem ete337_qOmega_torus_nonzero : ¬ IsZero (qOmega.obj torus) := by
  let L := habiroCohomology.obj torus
  have hmod := (isTaylorCompletion_obj L).unit_reduction 1
  rw [pow_one] at hmod
  have hi := isIso_fibreAtOne_map (taylorCompletionUnit.app L)
    (by simpa only [taylorCompletionUnit_app] using hmod)
  let e := fibreAtOne.mapIso (strictIso.app torus) ≪≫ chartComparison.app torus
  intro hz
  have : fibreAtOne.Additive := (totalDerivedExtensionScalars.{0, 0, 0} TaylorNerve.aug).additive
  have hzL : IsZero (fibreAtOne.obj L) :=
    (fibreAtOne.map_isZero hz).of_iso (@asIso _ _ _ _
      (fibreAtOne.map (taylorCompletionUnit.app L)) hi)
  let K := Masullo.ADII.Affine.deRham.obj torus
  have hzK : IsZero (DerivedCategory.Q.obj (K.extend ComplexShape.embeddingUpNat)) := hzL.of_iso e.symm
  let H := DerivedCategory.homologyFunctor (ModuleCat ℤ) (0 : ℤ)
  have hzH := (H.map_isZero hzK).of_iso
    ((DerivedCategory.homologyFunctorFactors (ModuleCat ℤ) (0 : ℤ)).app _).symm
  have hzero : (K.extend ComplexShape.embeddingUpNat).ExactAt (0 : ℤ) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr hzH
  exact ete337_deRham_constant (R := ℤ) (A := LaurentPolynomial ℤ)
    ((HomologicalComplex.exactAt_iff_isZero_homology _ _).mp
      ((HomologicalComplex.extend_exactAt_iff K ComplexShape.embeddingUpNat
        (j := 0) (j' := (0 : ℤ)) rfl).mp hzero))

/-- The smooth torus gives a joint witness for both enlargements at mixed order
six and precision two. Both cyclotomic quotients have nonzero coefficients and
nonzero reduced cochains, and the intrinsic Taylor complex is nonzero. -/
theorem enlarged_thickenings_torus_witness (ν : Enlargement) :
    1 < (6 : ℕ) ∧ 1 ≤ (2 : ℕ) ∧
    (∀ c : S, IsCyclOrQInt 6 c →
      Nontrivial (Habiro ⧸ Ideal.span {ι (c ^ 2)}) ∧
        ¬ IsZero ((derivedReduction (ι (c ^ 2))).obj (E[ν].obj torus))) ∧
    ¬ IsZero (qOmega.obj torus) := by
  refine ⟨by decide, by decide, ?_, ete337_qOmega_torus_nonzero⟩
  intro c hc
  let r := ι (c ^ 2)
  let t := ι (cycl 6)
  have ht : cycl 6 ∣ c := by
    rcases hc with rfl | rfl
    · exact dvd_rfl
    rw [qInt_eq_prod_cycl (by decide : 0 < 6)]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨by decide, Nat.mem_divisors.mpr
      ⟨dvd_rfl, by decide⟩⟩)
  have hd : t ∣ r := map_dvd ι (ht.trans (by rw [pow_two]; exact dvd_mul_right c c))
  have hr : IsLeftRegular r := by
    dsimp only [r]
    rw [map_pow]
    apply IsLeftRegular.pow
    rcases hc with rfl | rfl
    · exact (isRegular_of_isTaylorOrCyclotomic (Or.inr ⟨6, by decide, rfl⟩)).left
    · exact (qInt_isSMulRegular (by decide : 1 ≤ 6)).isLeftRegular
  obtain ⟨hker, g, hg, hgf⟩ := zetaHom_ker_flat_factor 6
  have hspan : Ideal.span {r} ≤ RingHom.ker (zetaHom 6) := by
    rw [hker]
    exact Ideal.span_singleton_le_span_singleton.mpr hd
  refine ⟨(Ideal.Quotient.lift _ (zetaHom 6) hspan).domain_nontrivial, fun hz => ?_⟩
  let u := Functor.whiskerRight (Functor.whiskerLeft E[ν] cyclotomicCompletionUnit)
    (derivedReduction r)
  have hi : IsIso (u.app torus) :=
    @NatIso.isIso_app_of_isIso _ _ _ _ _ _ u
      (enlarged_cyclotomic_quotient_unit ν (by decide) hc (by decide)) torus
  let K := C[ν].obj torus
  have hz' : IsZero ((derivedReduction t).obj K) :=
    ete337_zero_of_dvd hr hd (hz.of_iso (asIso (u.app torus)).symm)
  let G := derivedReduction t
  have hzero : IsIso (G.map (0 : (0 : D) ⟶ K)) :=
    (ete337_reduction_zero t).isIso hz' _
  have hbase := isIso_baseChange_of_quotient (Ideal.span {t}) g hg (0 : (0 : D) ⟶ K) hzero
  rw [hgf] at hbase
  let F := (derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom 6)).functor
  have : F.Additive := (derivedExtensionScalarsGeneral.{0, 0, 0} (zetaHom 6)).additive
  exact ete337_torus_cyclotomic_nonzero ν
    ((F.map_isZero (isZero_zero D)).of_iso (asIso (F.map (0 : (0 : D) ⟶ K))).symm)

end Witness

end Masullo.ADII.Hab
