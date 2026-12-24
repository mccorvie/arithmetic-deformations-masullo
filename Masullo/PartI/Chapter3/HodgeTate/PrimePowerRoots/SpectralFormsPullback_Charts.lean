module

public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.Spectral_Models
import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.SpectralFormsPullback_Charts_Imports

/-! # Affine comparison for the functorial Hodge–Tate rows

Complete, Theorem I.3.1.4.1 and Proposition I.3.1.4.2, pp. 79–81.
The objectwise construction in `Spectral_Models` keeps its affine comparison
private. We need that comparison as an isomorphism of diagrams *before*
taking the derived right Kan extension, so we retain it here.
-/

noncomputable section
namespace Masullo.ADII.Hab.PrimePower.SpectralConstruction

open CategoryTheory Limits HomologicalComplex DerivedCategory AlgebraicGeometry Opposite
open Masullo.ADII.Affine Masullo.ADIV.Interpolation HodgeTateSpectral
open scoped TensorProduct AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SchFT" => (ObjectProperty.FullSubcategory
  (fun Y : Descent.smoothSchemes.FullSubcategory => QuasiCompact (specZIsTerminal.from Y.obj)))
local notation "t[" c "]" => algebraMap (Polynomial ℤ) Habiro c

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
open Descent.SmallCharts Masullo.Complete.Globalisation

attribute [local instance] diagram_injectives
  Functor.additive_of_preservesBinaryBiproducts preservesBinaryBiproducts_of_preservesBinaryProducts

/-- The inclusion of the small category of smooth affine schemes in the finite-type schemes. -/
@[expose] public def formsInclusion : C ⥤ SchFT :=
  ObjectProperty.lift (fun Y : Descent.smoothSchemes.FullSubcategory =>
    QuasiCompact (specZIsTerminal.from Y.obj))
      (Descent.smoothSchemes.lift U smooth_U)
      (fun c => inferInstanceAs (QuasiCompact (specZIsTerminal.from (U.obj c))))

/-- Ordinary forms over the base-changed affine algebras, with geometric substitutions. -/
@[expose] public def chartForms (R : Type) [CommRing R] (j : ℕ) : Cᵒᵖ ⥤ ModuleCat.{0} R :=
  equiv.functor.leftOp ⋙ Masullo.ADII.Affine.deRham ⋙
    (ModuleCat.extendScalars (algebraMap ℤ R)).mapHomologicalComplex (.up ℕ) ⋙
    HomologicalComplex.eval _ _ j

/-- Right Kan extension from the small affine charts. -/
@[expose] public def chartRan (R : Type) [CommRing R] :
    (Cᵒᵖ ⥤ ModuleCat.{0} R) ⥤ (SchFTᵒᵖ ⥤ ModuleCat.{0} R) :=
  formsInclusion.op.ran

public instance chartRan_additive (R : Type) [CommRing R] : (chartRan R).Additive := by
  dsimp only [chartRan]
  infer_instance

section ChartHomology

private def evaluationIso {R : Type} [CommRing R]
    (F : Cᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℕ) (j : ℕ) :
    F ⋙ HomologicalComplex.homologyFunctor _ _ j ≅ (diagramComplex F).homology j := by
  let D := (diagramComplex F).sc j
  let ev := evaluation Cᵒᵖ (ModuleCat.{0} R)
  refine NatIso.ofComponents (fun t => D.mapHomologyIso (ev.obj t)) ?_
  intro a b i
  change ShortComplex.homologyMap (D.mapNatTrans (ev.map i)) ≫
      (D.mapHomologyIso (ev.obj b)).hom =
    (D.mapHomologyIso (ev.obj a)).hom ≫ (ev.map i).app D.homology
  rw [ShortComplex.homologyMap_mapNatTrans, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

private def homologyDiagramIso {R : Type} [CommRing R]
    (F : Cᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℕ) (j : ℕ) :
    (Plus.homologyFunctor _ j).obj (diagramPlus F) ≅
      F ⋙ HomologicalComplex.homologyFunctor _ _ j :=
  (homologyFunctorFactors _ j).app ((diagramComplex F).extend ComplexShape.embeddingUpNat) ≪≫
    (diagramComplex F).extendHomologyIso ComplexShape.embeddingUpNat rfl ≪≫
    (evaluationIso F j).symm

end ChartHomology

section LocalComparison

open scoped ChangeOfRings
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "S" => Polynomial ℤ
local notation "upN" => ComplexShape.embeddingUpNat
local notation "E[" A "]" => (HomologicalComplex.extend (totalComplex habiroData A) upN)
local notation "G[" p "]" => (Functor.mapHomologicalComplex (ModuleCat.extendScalars (localPoint p (Subtype.val p))) (ComplexShape.up ℤ))

/-- The cyclotomic point factors through the quotient by the divisor, followed by
localization at the integers prime to p. -/
private theorem local_point_flat (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : 1 < n) :
    ∃ g : (Habiro ⧸ Ideal.span {t[cycl n]}) →+* localCycl p n,
      g.Flat ∧ g.comp (Ideal.Quotient.mk _) = localPoint p n := by
  let I : Ideal S := Ideal.span {cycl n}
  let J : Ideal Habiro := Ideal.span {t[cycl n]}
  have hcoe (f : S) : (evalZetaO n f : CyclotomicField n ℚ) = Polynomial.aeval (zeta n) f :=
    Polynomial.aeval_subalgebra_coe f (Om n) (zetaO n)
  have hsurj : Function.Surjective (evalZetaO n) := by
    rintro ⟨x, hx⟩
    rw [Om, Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨f, hf⟩ := hx
    exact ⟨f, Subtype.ext ((hcoe f).trans hf)⟩
  have hker : RingHom.ker (evalZetaO n) = I := by
    have hz := zeta_isPrimitiveRoot n
    ext f
    rw [RingHom.mem_ker, Subtype.ext_iff, hcoe, show I = Ideal.span {cycl n} from rfl,
      Ideal.mem_span_singleton, cycl, Polynomial.cyclotomic_eq_minpoly hz (NeZero.pos n)]
    exact minpoly.isIntegrallyClosed_dvd_iff (hz.isIntegral (NeZero.pos n)) f
  let e : (S ⧸ I) ≃+* Om n :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  have he (c : S) : e (Ideal.Quotient.mk I c) = evalZetaO n c :=
    (congrArg (RingHom.quotientKerEquivOfSurjective hsurj)
      (Ideal.quotEquivOfEq_mk hker.symm c)).trans
      (RingHom.quotientKerEquivOfSurjective_apply_mk hsurj c)
  have hb := quotient_bijective (Or.inr ⟨n, hn, rfl⟩ : IsTaylorOrCyclotomic (cycl n))
    (s := 1) le_rfl
  let d₁ : (S ⧸ Ideal.span {cycl n ^ 1}) ≃+* (Habiro ⧸ Ideal.span {t[cycl n ^ 1]}) :=
    RingEquiv.ofBijective _ hb
  have hI : I = Ideal.span {cycl n ^ 1} := by rw [pow_one]
  have hJ : Ideal.span {t[cycl n ^ 1]} = J := by rw [pow_one]
  let d := (Ideal.quotEquivOfEq hI).trans (d₁.trans (Ideal.quotEquivOfEq hJ))
  let g := (algebraMap (Om n) (localCycl p n)).comp (e.toRingHom.comp d.symm.toRingHom)
  refine ⟨g, (RingHom.Flat.of_bijective (d.symm.trans e).bijective).comp
    (RingHom.flat_algebraMap_iff.mpr
      (IsLocalization.flat (localCycl p n) (Algebra.algebraMapSubmonoid (Om n) (pComplement p)))), ?_⟩
  have hkill : J ≤ RingHom.ker (localPoint p n) :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr
      ((localPoint_algebraMap p n _).trans (evalLocal_cycl p n))))
  ext x
  obtain ⟨y, hy⟩ := d.surjective (Ideal.Quotient.mk J x)
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hd : d (Ideal.Quotient.mk I c) = Ideal.Quotient.mk J t[c] := by
    dsimp only [d, RingEquiv.trans_apply]
    rw [Ideal.quotEquivOfEq_mk]
    exact Ideal.quotEquivOfEq_mk hJ _
  have hval : localPoint p n t[c] = localPoint p n x := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact RingHom.mem_ker.mp (hkill (Ideal.Quotient.eq.mp (hd.symm.trans hy)))
  change g (Ideal.Quotient.mk J x) = localPoint p n x
  rw [← hy]
  change algebraMap (Om n) (localCycl p n) (e (d.symm (d _))) = _
  rw [RingEquiv.symm_apply_apply, he, ← hval, localPoint_algebraMap]
  rfl

private theorem chart_forms_regular (O : Type) [CommRing O] (A : SmoothZ)
    (i : ℕ) {r : O} (hr : IsRegular r) :
    IsSMulRegular ((deRhamComplexOver O A).X i) r := by
  let T := O ⊗[ℤ] A.obj
  let Ω := ⋀[T]^i (KaehlerDifferential O T)
  have : Algebra.Smooth ℤ A.obj := A.property
  have : Algebra.Smooth O T := inferInstanceAs (Algebra.Smooth O (O ⊗[ℤ] A.obj))
  have : Module.Projective T Ω := exteriorPower.instProjective i
  have : Module.Flat T Ω := Module.Flat.of_projective
  have : Module.Flat O Ω := Module.Flat.trans O T Ω
  exact Module.Flat.isSMulRegular_of_isRegular (M := Ω) hr

private theorem local_generic_point (p : Nat.Primes) [NeZero p.val] :
    let T := localCycl p p.val
    let K := CyclotomicField p.val ℚ
    ∃ g : T →+* K, g.comp (localPoint p p.val) = zetaHom p.val ∧
      letI := g.toAlgebra
      IsLocalization.Away (localUnif p p.val) K := by
  intro T K
  let M := Algebra.algebraMapSubmonoid (Om p.val) (pComplement p)
  let i : Om p.val →+* K := (Om p.val).val.toRingHom
  have hi : Function.Injective i := fun _ _ h => Subtype.ext h
  have hM : M ≤ nonZeroDivisors (Om p.val) := by
    rintro _ ⟨z, hz, rfl⟩
    refine mem_nonZeroDivisors_of_ne_zero ?_
    have hz0 : z ≠ 0 := fun h => (mem_pComplement_iff p z).mp hz (h ▸ dvd_zero _)
    simpa using hz0
  have hu : ∀ x : M, IsUnit (i x) := fun x => isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff i hi).mpr (nonZeroDivisors.ne_zero (hM x.property)))
  let g : T →+* K := IsLocalization.lift hu
  have hg : Function.Injective g := by
    apply (IsLocalization.lift_injective_iff hu).mpr
    exact fun _ _ => ⟨fun h => congrArg i (IsLocalization.injective T hM h),
      fun h => congrArg _ (hi h)⟩
  have hz : g (localZeta p p.val) = zeta p.val := IsLocalization.lift_eq hu (zetaO p.val)
  refine ⟨g, ?_, Symbols.away p g hg (localZeta p p.val) hz ?_⟩
  · have h : g.comp (evalLocal p p.val) = evalZeta p.val := by
      refine Polynomial.ringHom_ext' (Subsingleton.elim ..) ?_
      rw [RingHom.comp_apply, evalLocal_X, hz, evalZeta, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X]
    apply RingHom.ext
    intro x
    unfold localPoint habiroPoint zetaHom
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (proj p.val x)
    rw [← ha, Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk]
    exact RingHom.congr_fun h a
  · intro n hn
    have h : (n : ℤ) ∈ pComplement p :=
      (mem_pComplement_iff p n).mpr (by exact_mod_cast hn)
    have he : IsUnit (algebraMap (Om p.val) T (algebraMap ℤ (Om p.val) (n : ℤ))) :=
      IsLocalization.map_units T (⟨_, ⟨(n : ℤ), h, rfl⟩⟩ : M)
    simpa only [map_natCast] using he

/-- The integral representatives give the comparison on the affine forms
after specialization. Naturality is checked on those representatives. -/
private theorem affine_symbols (p : Nat.Primes) [NeZero p.val] (A : SmoothZ) :
    let W := bockstein t[cycl p.val] E[A]
      (habiro_nerve_regular A p.property.one_lt (isCyclOrQInt_cycl p.val))
    ∃ θ : (deRhamComplexOver (localCycl p p.val) A).extend upN ≅ (G[p]).obj W,
      Symbols.Represents p (localPoint p p.val) A θ := by
  obtain ⟨g, hg, hloc⟩ := local_generic_point p
  let := g.toAlgebra
  have : IsLocalization.Away (localUnif p p.val) (CyclotomicField p.val ℚ) := hloc
  have hr : IsRegular (localUnif p p.val) := isRegular_iff_ne_zero.mpr
    (sub_ne_zero.mpr ((localZeta_isPrimitiveRoot p p.val).ne_one p.property.one_lt))
  have hf := local_point_flat p p.val p.property.one_lt
  have hπ : localPoint p p.val t[h] = localUnif p p.val := by
    rw [localPoint_algebraMap, h, map_sub, map_one, evalLocal_X, localUnif_def]
  have hres := Symbols.residue_of_cartier p (localPoint p p.val) A (localUnif p p.val) hf hπ
    (fun m => Symbols.cartier_of_mod_p p A _ _ hf hπ m (Symbols.specialAt_mod_p p A m))
  obtain ⟨β, hβ⟩ := Symbols.rational p A
  exact Symbols.descend p (localPoint p p.val) A (localUnif p p.val)
    (fun m => chart_forms_regular _ A m hr) hres (zetaHom p.val) hg β hβ

private theorem affine_homology_forms (p : Nat.Primes) [NeZero p.val] (j : ℕ) :
    Nonempty ((deRham ⋙ (ModuleCat.extendScalars (algebraMap ℤ (localCycl p p.val))).mapHomologicalComplex
      (.up ℕ) ⋙ HomologicalComplex.eval _ _ j) ≅
      ((Original.ordinary ⋙ (upN).extendFunctor _ ⋙ G[p]) ⋙ homologyFunctor _ _ (j : ℤ))) := by
  let O := localCycl p p.val
  let t := t[cycl p.val]
  obtain ⟨D₀, ω, hD⟩ := NaturalForms.exists_D O
  let D : SmoothZ ⥤ CochainComplex (ModuleCat.{0} O) ℕ :=
    { obj := fun A => deRhamComplexOver O A
      map := fun {A B} f => (ω A).inv ≫ D₀.map f ≫ (ω B).hom
      map_id := fun A => by rw [D₀.map_id, Category.id_comp, Iso.inv_hom_id]
      map_comp := fun f g => by rw [D₀.map_comp]; simp only [Category.assoc, Iso.hom_inv_id_assoc] }
  let e := NaturalForms.baseChangeNatIso O D₀ ω hD
  let eD : D₀ ≅ D := NatIso.ofComponents ω (by
    intro A B f
    change D₀.map f ≫ (ω B).hom = (ω A).hom ≫ ((ω A).inv ≫ D₀.map f ≫ (ω B).hom)
    rw [Iso.hom_inv_id_assoc])
  choose θ hθ using fun A => affine_symbols p A
  choose ρ hρ using fun A => bockstein_flat_specialization t E[A]
    (habiro_nerve_regular A p.property.one_lt (isCyclOrQInt_cycl p.val)) (localPoint p p.val)
    (local_point_flat p p.val p.property.one_lt) (j : ℤ)
  let u (A : SmoothZ) : (D.obj A).X j ≅ ((G[p]).obj E[A]).homology (j : ℤ) :=
    ((D.obj A).extendXIso upN (i := j) (i' := j) rfl).symm ≪≫
      (HomologicalComplex.eval _ _ (j : ℤ)).mapIso (θ A) ≪≫ ρ A
  let v : D ⋙ HomologicalComplex.eval _ _ j ≅
      (Original.ordinary ⋙ (upN).extendFunctor _ ⋙ G[p]) ⋙ homologyFunctor _ _ (j : ℤ) :=
    NatIso.ofComponents u (by
      intro A B f
      exact Symbols.natural p (localPoint p p.val) f (D.map f) (hD f) j hθ hρ)
  exact ⟨Functor.isoWhiskerRight (e ≪≫ eD) (HomologicalComplex.eval _ _ j) ≪≫ v⟩

/-- Extending by zero and taking integer-indexed homology agrees naturally
with nonnegative homology after applying an additive functor degreewise. -/
private def extended_homology_iso {R T : Type} [CommRing R] [CommRing T]
    (F : ModuleCat.{0} R ⥤ ModuleCat.{0} T) [F.Additive] (j : ℕ) :
    F.mapHomologicalComplex (.up ℕ) ⋙ homologyFunctor _ _ j ≅
      (upN).extendFunctor _ ⋙ F.mapHomologicalComplex (.up ℤ) ⋙ homologyFunctor _ _ (j : ℤ) := by
  let H := homologyFunctor (ModuleCat.{0} T) (.up ℤ) (j : ℤ)
  let F₀ := F.mapHomologicalComplex (ComplexShape.up ℕ)
  let F₁ := F.mapHomologicalComplex (ComplexShape.up ℤ)
  let M (K : CochainComplex (ModuleCat.{0} R) ℕ) := mapHomologicalComplexExtendIso F K upN
  let a (K : CochainComplex (ModuleCat.{0} R) ℕ) :=
    (F₀.obj K).extendHomologyIso upN (j := j) (j' := (j : ℤ)) rfl
  refine NatIso.ofComponents (fun K => (a K).symm ≪≫ H.mapIso (M K)) ?_
  intro K L g
  change homologyMap (F₀.map g) j ≫ ((a L).inv ≫ H.map (M L).hom) =
    ((a K).inv ≫ H.map (M K).hom) ≫ H.map (F₁.map (extendMap g upN))
  have h : (M K).hom ≫ F₁.map (extendMap g upN) ≫ (M L).inv =
      extendMap (F₀.map g) upN := by
    rw [mapHomologicalComplexExtendIso_inv_naturality F K g upN, Iso.hom_inv_id_assoc]
  apply (cancel_mono (H.mapIso (M L)).inv).mp
  apply (cancel_epi (a K).hom).mp
  simp only [Functor.mapIso_inv, Category.assoc, Iso.hom_inv_id_assoc,
    ← H.map_comp, Iso.hom_inv_id, H.map_id]
  rw [h, ← Category.assoc (a K).hom]
  have hn : (a K).hom ≫ homologyMap (F₀.map g) j =
      H.map (extendMap (F₀.map g) upN) ≫ (a L).hom :=
    (extendHomologyIso_hom_naturality (F₀.map g) upN (hj' := rfl)).symm
  rw [hn, Category.assoc, Iso.hom_inv_id_assoc, Category.comp_id]

end LocalComparison

/-- Paper: Complete Theorem I.3.1.4.1, pp. 79–80, equation (I.3.1.4.3). In the basis of the
conormal line given by the class of the cyclotomic divisor, the homology of the specialized
affine nerve identifies with the ordinary form diagram, naturally for ring substitutions.
This is the additive part of the affine Hodge–Tate comparison. -/
private theorem localChart_homology_forms (p : Nat.Primes) (n : ℕ) [NeZero n]
    (hn : n = p.val) (j : ℕ) :
    Nonempty (chartInput p n ⋙ HomologicalComplex.homologyFunctor _ _ j ≅
      chartForms (localCycl p n) j) := by
  subst n
  obtain ⟨e⟩ := affine_homology_forms p j
  let F := ModuleCat.extendScalars (localPoint p p.val)
  let h := Functor.isoWhiskerLeft Original.ordinary (extended_homology_iso F j)
  exact ⟨Functor.isoWhiskerLeft equiv.functor.leftOp (h ≪≫ e.symm)⟩

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. The actual chart row used by
`natural_from_charts`, before evaluation on a scheme. -/
@[expose] public def rows (p : Nat.Primes) (n : ℕ) [NeZero n] (i j : ℕ) :
    SchFTᵒᵖ ⥤ ModuleCat.{0} (localCycl p n) :=
  (Plus.homologyFunctor _ i).obj ((chartRan (localCycl p n)).rightDerivedFunctorPlus.obj
    ((Plus.singleFunctor _ 0).obj ((Plus.homologyFunctor _ j).obj (chartPlus p n))))

/-- Paper: Complete Theorem I.3.1.4.1, p. 80. Affine Hodge–Tate forms in the
cyclotomic basis, natural for substitutions between all small charts. -/
public theorem affineFormsIso (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val) (j : ℕ) :
    Nonempty ((Plus.homologyFunctor _ j).obj (chartPlus p n) ≅ chartForms (localCycl p n) j) :=
  ⟨homologyDiagramIso (chartInput p n) j ≪≫ (localChart_homology_forms p n hn j).some⟩

end Masullo.ADII.Hab.PrimePower.SpectralConstruction
