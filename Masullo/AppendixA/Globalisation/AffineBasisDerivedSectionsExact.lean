module

public import Masullo.AppendixA.Globalisation.FramedTheorem
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Masullo.AppendixA.Globalisation.AffineBasisDerivedSectionsExact_Imports

public section
noncomputable section

namespace Masullo.ADI.Globalization

open AlgebraicGeometry CategoryTheory Limits Opposite
open Masullo.ADI.AffineDiagram (qis)
open Masullo.ADII.Higher.IAlgebra (derivedConst diagramEquivalences IsHomotopyLimitCone)

attribute [local instance] HasDerivedCategory.standard

local notation "S" => Polynomial ℤ
local notation "Coeff" => (ModuleCat ℤ : Type 1)
local notation "SheafComplex(" f ")" =>
  CochainComplex (Sheaf (Scheme.smallEtaleTopology (EtaleSite.thickening f 0)) Coeff) ℤ
local notation "specialTop(" f ")" => op (topEtale (EtaleSite.thickening f 0))

variable {V : Scheme.{0}} {f : V ⟶ Spec (CommRingCat.of S)}

/-- Paper: Complete Definition A.5.8.14, p. 554. Forget the chosen spectrum presentation and
coordinates, retaining the étale map to `V`. -/
@[expose] def basisForget (f : V ⟶ Spec (CommRingCat.of S)) : Basis f ⥤ V.Etale where
  obj c := @Scheme.Etale.mk _ _ c.map c.etale
  map u := MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom u.1.toRingHom)) u.2 trivial
  map_id c := MorphismProperty.Over.Hom.ext (Spec.map_id (CommRingCat.of c.R))
  map_comp u v := MorphismProperty.Over.Hom.ext (specMap_algHom_comp v.1 u.1)

/-- Paper: Complete Definition A.5.8.14, p. 554. The full category of étale objects isomorphic
over `V` to an affine chart with étale coordinates is equivalent to `Basis f` by forgetting the
presentation and coordinates. The essential image includes every object admitting such a chart. -/
theorem basisForget_isEquivalence (f : V ⟶ Spec (CommRingCat.of S)) :
    (basisForget f).toEssImage.IsEquivalence := by
  let instFaithfulBasisForget : (basisForget f).Faithful := {
    map_injective eq := by
      apply Subtype.ext
      have ringEq := Spec.map_injective (congrArg (fun u ↦ u.left) eq)
      exact AlgHom.ext fun x ↦ congrArg (fun u : _ ⟶ _ ↦ CommRingCat.Hom.hom u x) ringEq }
  let instFullBasisForget : (basisForget f).Full := {
    map_surjective {c d} u := by
      let k := Spec.preimage u.left
      have hk : Spec.map k = u.left := Spec.map_preimage _
      have hw : u.left ≫ d.map = c.map := MorphismProperty.Over.w u
      have hbase : CommRingCat.ofHom (algebraMap S d.R) ≫ k =
          CommRingCat.ofHom (algebraMap S c.R) := by
        apply Spec.map_injective
        rw [Spec.map_comp, hk, ← d.over, ← c.over]
        exact (Category.assoc u.left d.map f).symm.trans (congrArg (· ≫ f) hw)
      let φ : d.R →ₐ[S] c.R :=
        { k.hom with
          commutes' := fun s ↦ congrArg (fun a : _ ⟶ _ ↦ CommRingCat.Hom.hom a s) hbase }
      exact ⟨⟨φ, (congrArg (· ≫ d.map) hk).trans hw⟩, MorphismProperty.Over.Hom.ext hk⟩ }
  infer_instance

/-- Paper: Complete Definition A.5.8.14, p. 554. The special fibre used by the section diagram
is the pullback along `Spec ℤ → Spec S` given by evaluation at `q = 1`. -/
theorem basisSpecialFibre_isPullback (f : V ⟶ Spec (CommRingCat.of S)) :
    ∃ p : EtaleSite.thickening f 0 ⟶ Spec (CommRingCat.of ℤ),
      IsPullback (pullback.fst f (EtaleSite.base 0)) p f
        (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (1 : ℤ)))) := by
  let T := S ⧸ (hIdeal S) ^ (0 + 1)
  let e : T ≃+* ℤ := (Ideal.quotEquivOfEq (show (hIdeal S) ^ (0 + 1) =
      Ideal.span {Polynomial.X - Polynomial.C (1 : ℤ)} by
    simp only [Nat.zero_add, pow_one, hIdeal, Algebra.algebraMap_self, RingHom.id_apply,
      Masullo.ADII.h, Polynomial.C_1])).trans (Polynomial.quotientSpanXSubCAlgEquiv (1 : ℤ)).toRingEquiv
  let i : Spec (CommRingCat.of T) ≅ Spec (CommRingCat.of ℤ) :=
    Scheme.Spec.mapIso e.symm.toCommRingCatIso.op
  refine ⟨pullback.snd f (EtaleSite.base 0) ≫ i.hom, ?_⟩
  refine (IsPullback.of_hasPullback f (EtaleSite.base 0)).of_iso
    (Iso.refl _) (Iso.refl _) i (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · exact (Category.id_comp _).symm
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · change EtaleSite.base 0 ≫ 𝟙 _ = Spec.map e.symm.toCommRingCatIso.hom ≫
      Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (1 : ℤ)))
    rw [Category.comp_id, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro p
    change (Ideal.Quotient.mk ((hIdeal S) ^ (0 + 1))) p = e.symm (p.eval 1)
    apply e.injective
    rw [RingEquiv.apply_symm_apply]
    exact Polynomial.quotientSpanXSubCAlgEquiv_mk (1 : ℤ) p

/-- Paper: Complete Lemma A.5.8.15, p. 555. Every chart in the section diagram has special
fibre `U ×_V V₀` with its projection to `V₀`. -/
theorem basisFibre_isPullback (c : Basis f) :
    IsPullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (hIdeal c.R))))
      ((basisFibre f).obj c).hom ((basisForget f).obj c).hom
      (pullback.fst f (EtaleSite.base 0)) :=
  EtaleChartOver.isPullback_fibreTo c

/-- Paper: Complete Lemma A.5.8.15, p. 555. The cone of restriction maps from sections at
`V₀` to sections at the special fibres of the affine charts. -/
@[expose] def basisSectionCone (I : SheafComplex(f)) :
    (Functor.const (Basis f)ᵒᵖ).obj ((secFunctor ℤ I).obj specialTop(f)) ⟶
      (basisFibre f).op ⋙ secFunctor ℤ I :=
  (Functor.constComp _ _ (secFunctor ℤ I)).inv ≫ Functor.whiskerRight (basisAug f) (secFunctor ℤ I)

/-- Paper: Complete Lemma A.5.8.15, p. 555. The coherent restriction cone of a section diagram
in the localization at objectwise quasi-isomorphisms. -/
@[expose] def derivedBasisSectionCone (I : SheafComplex(f)) :
    (derivedConst (qis ℤ) (Basis f)ᵒᵖ).obj
        ((qis ℤ).Q.obj ((secFunctor ℤ I).obj specialTop(f))) ⟶
      (diagramEquivalences (qis ℤ) (Basis f)ᵒᵖ).Q.obj ((basisFibre f).op ⋙ secFunctor ℤ I) :=
  eqToHom (Functor.congr_obj (Localization.Construction.fac _ _) _) ≫
    (diagramEquivalences (qis ℤ) (Basis f)ᵒᵖ).Q.map (basisSectionCone I)

/-- Paper: Complete Lemma A.5.8.15, p. 555. A bounded below complex of abelian sheaves on
`(V₀)ét` admits a K-injective resolution, as used to compute the section diagrams. -/
theorem exists_basisSectionResolution (M : SheafComplex(f)) (hM : ∃ n, M.IsStrictlyGE n) :
    ∃ (I : SheafComplex(f)) (ι : M ⟶ I), QuasiIso ι ∧ I.IsKInjective := by
  obtain ⟨n, hn⟩ := hM
  let C := Sheaf (EtaleSite.thickening f 0).smallEtaleTopology Coeff
  let K : CochainComplex.Plus C := ⟨M, n, hn⟩
  have instStrictlyGEBasisResolution : K.obj.IsStrictlyGE n := hn
  have instEnoughInjectivesBasisResolution : EnoughInjectives C :=
    IsGrothendieckAbelian.enoughInjectives
  obtain ⟨J, _, r, hr⟩ := CochainComplex.Plus.exists_quasiIso_injective K n
  exact ⟨_, r.hom, hr, inferInstanceAs
    (CochainComplex.IsKInjective (((InjectiveObject.ι C).mapHomologicalComplex (.up ℤ)).obj J.obj))⟩

section

open HomologicalComplex (pathObject)

/-- The path object identifies chain-homotopic maps in the localization of the whole
basis section diagram. -/
private theorem abds337_map_eq_of_homotopy {I J : SheafComplex(f)} {u v : I ⟶ J}
    (h : Homotopy u v) :
    (diagramEquivalences (qis ℤ) (Basis f)ᵒᵖ).Q.map
        (Functor.whiskerLeft (basisFibre f).op (secMap ℤ u)) =
      (diagramEquivalences (qis ℤ) (Basis f)ᵒᵖ).Q.map
        (Functor.whiskerLeft (basisFibre f).op (secMap ℤ v)) := by
  let F : SheafComplex(f) ⥤ (Basis f)ᵒᵖ ⥤ CochainComplex Coeff ℤ :=
    { obj K := (basisFibre f).op ⋙ secFunctor ℤ K
      map a := Functor.whiskerLeft (basisFibre f).op (secMap ℤ a)
      map_id K := NatTrans.ext (funext fun c ↦ CategoryTheory.Functor.map_id
        (((sheafSections _ _).obj ((basisFibre f).op.obj c)).mapHomologicalComplex (.up ℤ)) K)
      map_comp a b := NatTrans.ext (funext fun c ↦ Functor.map_comp
        (((sheafSections _ _).obj ((basisFibre f).op.obj c)).mapHomologicalComplex (.up ℤ)) a b) }
  let W := diagramEquivalences (qis ℤ) (Basis f)ᵒᵖ
  let L := F ⋙ W.Q
  have hι : W (F.map (pathObject.ι J)) := by
    intro c
    let W₀ := (basisFibre f).op.obj c
    let Γ := sheafToPresheaf (EtaleSite.thickening f 0).smallEtaleTopology Coeff ⋙
      (evaluation _ Coeff).obj W₀
    let e := Γ.mapHomotopyEquiv (pathObject.homotopyEquiv J (fun n ↦ ⟨n + 1, rfl⟩))
    exact (quasiIso_iff e.hom).mpr fun n ↦ e.quasiIsoAt_hom n
  have : IsIso (L.map (pathObject.ι J)) := W.Q_inverts _ hι
  have homEq : L.map (pathObject.π₀ J) = L.map (pathObject.π₁ J) := by
    apply (cancel_epi (L.map (pathObject.ι J))).mp
    rw [← L.map_comp, ← L.map_comp, pathObject.π₀_ι, pathObject.π₁_ι]
  have eq : L.map u = L.map v := calc
    L.map u = L.map (pathObject.lift u v h) ≫ L.map (pathObject.π₀ J) := by
      rw [← L.map_comp, pathObject.lift_π₀]
    _ = L.map (pathObject.lift u v h) ≫ L.map (pathObject.π₁ J) := by rw [homEq]
    _ = L.map v := by rw [← L.map_comp, pathObject.lift_π₁]
  exact eq

/-- The restriction square for a chain map remains commutative after localization. -/
private theorem abds337_cone_naturality {I J : SheafComplex(f)} (v : I ⟶ J) :
    (derivedConst (qis ℤ) (Basis f)ᵒᵖ).map ((qis ℤ).Q.map ((secMap ℤ v).app specialTop(f))) ≫
        derivedBasisSectionCone J =
      derivedBasisSectionCone I ≫ (diagramEquivalences (qis ℤ) (Basis f)ᵒᵖ).Q.map
        (Functor.whiskerLeft (basisFibre f).op (secMap ℤ v)) := by
  let W := diagramEquivalences (qis ℤ) (Basis f)ᵒᵖ
  let fac : (qis ℤ).Q ⋙ derivedConst (qis ℤ) (Basis f)ᵒᵖ = Functor.const (Basis f)ᵒᵖ ⋙ W.Q :=
    Localization.Construction.fac _ _
  let m := (secMap ℤ v).app specialTop(f)
  let d := Functor.whiskerLeft (basisFibre f).op (secMap ℤ v)
  have square : (Functor.const (Basis f)ᵒᵖ).map m ≫ basisSectionCone J = basisSectionCone I ≫ d := by
    apply NatTrans.ext
    funext c
    simpa only [m, d, basisSectionCone, NatTrans.comp_app, Functor.const_map_app,
      Functor.constComp_inv_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.const_obj_obj, Functor.comp_obj, Category.id_comp] using
      ((secMap ℤ v).naturality ((basisAug f).app c)).symm
  simp only [derivedBasisSectionCone, ← eqToHom_app fac, Category.assoc]
  have naturality := (eqToHom fac).naturality_assoc m (W.Q.map (basisSectionCone J))
  simp only [Functor.comp_map] at naturality
  rw [naturality, ← W.Q.map_comp, square, W.Q.map_comp]

end

/-- Paper: Complete Lemma A.5.8.15, p. 555. The equivalence (A.5.8.16) is natural in the
bounded below complex of abelian sheaves. On K-injective representatives, the induced map
of homotopy limits is the map of global section complexes. This holds for every derived
coefficient morphism and every chain map representing it. -/
theorem basis_sections_natural (_hf : Smooth f) {M N I J : SheafComplex(f)}
    (_hM : ∃ n, M.IsStrictlyGE n) (_hN : ∃ n, N.IsStrictlyGE n)
    (ι : M ⟶ I) (κ : N ⟶ J) (_hι : QuasiIso ι) (_hκ : QuasiIso κ)
    (_hI : I.IsKInjective) (_hJ : J.IsKInjective) :
    IsHomotopyLimitCone (qis ℤ) (basisSectionCone I) ∧
    IsHomotopyLimitCone (qis ℤ) (basisSectionCone J) ∧
    ∀ (φ : DerivedCategory.Q.obj M ⟶ DerivedCategory.Q.obj N),
      let Represents := fun (u : I ⟶ J) ↦
        DerivedCategory.Q.map ι ≫ DerivedCategory.Q.map u = φ ≫ DerivedCategory.Q.map κ
      let mapDiagram := fun (u : I ⟶ J) ↦
        (diagramEquivalences (qis ℤ) (Basis f)ᵒᵖ).Q.map
          (Functor.whiskerLeft (basisFibre f).op (secMap ℤ u))
      ∃ u : I ⟶ J, Represents u ∧
        ∀ v : I ⟶ J, Represents v → mapDiagram v = mapDiagram u ∧
          ∀ (g : (qis ℤ).Q.obj ((secFunctor ℤ I).obj specialTop(f)) ⟶
            (qis ℤ).Q.obj ((secFunctor ℤ J).obj specialTop(f))),
            (derivedConst (qis ℤ) (Basis f)ᵒᵖ).map g ≫ derivedBasisSectionCone J =
              derivedBasisSectionCone I ≫ mapDiagram v ↔
            g = (qis ℤ).Q.map ((secMap ℤ v).app specialTop(f)) := by
  have hI : IsHomotopyLimitCone (qis ℤ) (basisSectionCone I) :=
    basis_sections f _hf ℤ M I _hM ι _hι _hI
  have hJ : IsHomotopyLimitCone (qis ℤ) (basisSectionCone J) :=
    basis_sections f _hf ℤ N J _hN κ _hκ _hJ
  have : QuasiIso ι := _hι
  have : J.IsKInjective := _hJ
  refine ⟨hI, hJ, fun φ ↦ ?_⟩
  let C := Sheaf (EtaleSite.thickening f 0).smallEtaleTopology Coeff
  let Q := DerivedCategory.Q (C := C)
  let P := HomotopyCategory.quotient C (.up ℤ)
  let e := DerivedCategory.quotientCompQhIso C
  let ψ := e.hom.app I ≫ inv (Q.map ι) ≫ φ ≫ Q.map κ ≫ e.inv.app J
  have bij := CochainComplex.IsKInjective.Qh_map_bijective (P.obj I) J
  obtain ⟨a, ha⟩ := bij.surjective ψ
  obtain ⟨u, hu⟩ := P.map_surjective a
  have represents : Q.map ι ≫ Q.map u = φ ≫ Q.map κ := by
    have nat : DerivedCategory.Qh.map (P.map u) ≫ e.hom.app J = e.hom.app I ≫ Q.map u :=
      DerivedCategory.quotientCompQhIso_hom_naturality u
    have hu' : DerivedCategory.Qh.map (P.map u) = ψ :=
      (congrArg DerivedCategory.Qh.map hu).trans ha
    rw [hu'] at nat
    simp only [ψ, Category.assoc, Iso.inv_hom_id_app] at nat
    have eq := (cancel_epi (e.hom.app I)).mp nat
    rw [← eq, IsIso.hom_inv_id_assoc]
    exact congrArg (φ ≫ ·) (Category.comp_id (Q.map κ))
  refine ⟨u, represents, fun v hv ↦ ⟨?_, ?_⟩⟩
  · have hvu : Q.map v = Q.map u := (cancel_epi (Q.map ι)).mp (hv.trans represents.symm)
    have heq : P.map v = P.map u := by
      apply bij.injective
      apply (cancel_mono (e.hom.app J)).mp
      exact (DerivedCategory.quotientCompQhIso_hom_naturality v).trans
        ((congrArg (e.hom.app I ≫ ·) hvu).trans
          (DerivedCategory.quotientCompQhIso_hom_naturality u).symm)
    exact abds337_map_eq_of_homotopy (HomotopyCategory.homotopyOfEq _ _ heq)
  · intro g
    rw [← abds337_cone_naturality v]
    simp only [derivedBasisSectionCone]
    exact ⟨fun eq ↦ (hJ ((secFunctor ℤ I).obj specialTop(f))).injective eq,
      fun eq ↦ by rw [eq]⟩

section

open HomologicalComplex

local notation "Ints" => ModuleCat.of ℤ ℤ
local notation "Γ₀(" Z ")" =>
  CategoryTheory.Functor.obj (sheafSections (Scheme.smallEtaleTopology Z) Coeff) (op (topEtale Z))
local notation "F₀(" Z ")" =>
  CategoryTheory.Functor.obj (constantSheaf (Scheme.smallEtaleTopology Z) Coeff) Ints

/-- Distinct constant integers stay distinct after sheafification over a nonempty scheme. -/
private theorem abd342_constant_sections_mono (Z : Scheme.{0}) (z : Z) :
    ∃ a : Ints ⟶ (Γ₀(Z)).obj (F₀(Z)), Mono a := by
  let J := Z.smallEtaleTopology
  let P := (Functor.const Z.Etaleᵒᵖ).obj Ints
  let a := (toSheafify J P).app (op (topEtale Z))
  refine ⟨a, (ModuleCat.mono_iff_injective a).mpr ?_⟩
  intro x y h
  have hR := Presheaf.equalizerSieve_mem J (toSheafify J P) x y h
  obtain ⟨ι, W, g, hg⟩ := (Presheaf.equalizerSieve (F := P) x y).exists_eq_ofArrows
  have hcover := (Scheme.ofArrows_mem_smallEtaleTopology_iff g).mp (hg ▸ hR)
  have hz : z ∈ ⋃ i : ι, Set.range (g i).left := hcover.symm ▸ Set.mem_univ z
  obtain ⟨i, _⟩ := Set.mem_iUnion.mp hz
  have heq : Presheaf.equalizerSieve (F := P) x y (g i) :=
    hg.symm ▸ Sieve.ofArrows_mk W g i
  exact (show (𝟙 Ints) x = (𝟙 Ints) y from heq)

/-- A resolution of an object in degree zero that starts in degree zero is monic there. -/
private theorem abd342_resolution_mono_zero {C : Type*} [Category* C] [Abelian C]
    (F : C) {I : CochainComplex C ℤ} [I.IsStrictlyGE 0]
    (ι : (CochainComplex.singleFunctor C 0).obj F ⟶ I) [QuasiIso ι] :
    Mono (ι.f 0) := by
  let M := (CochainComplex.singleFunctor C 0).obj F
  have hprev : (ComplexShape.up ℤ).prev 0 = -1 := (ComplexShape.up ℤ).prev_eq' (by rfl)
  have hMπ : IsIso (M.homologyπ 0) :=
    M.isIso_homologyπ (-1) 0 hprev (single_obj_d (.up ℤ) 0 F (-1) 0)
  have hIπ : IsIso (I.homologyπ 0) :=
    I.isIso_homologyπ (-1) 0 hprev ((I.isZero_of_isStrictlyGE 0 (-1) (by decide)).eq_of_src _ _)
  have hMi : IsIso (M.iCycles 0) :=
    M.isIso_iCycles 0 1 ((ComplexShape.up ℤ).next_eq' (by rfl)) (single_obj_d (.up ℤ) 0 F 0 1)
  have hcycles : IsIso (cyclesMap ι 0) := by
    have hcomp : IsIso (cyclesMap ι 0 ≫ I.homologyπ 0) := by
      rw [← homologyπ_naturality]
      infer_instance
    exact IsIso.of_isIso_comp_right (cyclesMap ι 0) (I.homologyπ 0)
  have h : Mono (M.iCycles 0 ≫ ι.f 0) := by
    rw [← cyclesMap_i]
    infer_instance
  have hfac : inv (M.iCycles 0) ≫ (M.iCycles 0 ≫ ι.f 0) = ι.f 0 :=
    IsIso.inv_hom_id_assoc _ _
  exact hfac ▸ mono_comp _ _

/-- The constant integer sections embed in degree-zero cohomology of the section complex. -/
private theorem abd342_ints_in_homology (Z : Scheme.{0}) (z : Z)
    {I : CochainComplex (Sheaf Z.smallEtaleTopology Coeff) ℤ} (hI : I.IsStrictlyGE 0)
    (ι : (CochainComplex.singleFunctor _ 0).obj (F₀(Z)) ⟶ I) (hι : QuasiIso ι) :
    ∃ a : Ints ⟶ ((secFunctor ℤ I).obj (op (topEtale Z))).homology 0, Mono a := by
  let Γ := sheafToPresheaf Z.smallEtaleTopology Coeff ⋙ (evaluation _ _).obj (op (topEtale Z))
  let K := (Γ.mapHomologicalComplex (.up ℤ)).obj I
  obtain ⟨a, ha⟩ := abd342_constant_sections_mono Z z
  have hm : Mono (ι.f 0) := abd342_resolution_mono_zero (F₀(Z)) ι
  let e := singleObjXSelf (.up ℤ) 0 (F₀(Z))
  let k := a ≫ Γ.map e.inv ≫ Γ.map (ι.f 0)
  have hmapped : Mono (Γ.map (ι.f 0)) := by dsimp only [Γ]; infer_instance
  have hk : Mono k := mono_comp _ _
  have hιd : ι.f 0 ≫ I.d 0 1 = 0 := by
    rw [ι.comm 0 1, single_obj_d, zero_comp]
  have hk₀ : k ≫ K.d 0 1 = 0 := by
    rw [Functor.mapHomologicalComplex_obj_d]
    simp only [k, Category.assoc, ← Γ.map_comp (ι.f 0), hιd, Γ.map_zero, comp_zero]
  let b := K.liftCycles k 1 ((ComplexShape.up ℤ).next_eq' (by rfl)) hk₀
  have hb : Mono b :=
    mono_of_mono_fac (K.liftCycles_i k 1 ((ComplexShape.up ℤ).next_eq' (by rfl)) hk₀)
  have hd : K.d (-1) 0 = 0 := by
    rw [Functor.mapHomologicalComplex_obj_d, (I.isZero_of_isStrictlyGE 0 (-1) (by decide)).eq_of_src
      (I.d (-1) 0) 0, Γ.map_zero]
  let π := K.isoHomologyπ (-1) 0 ((ComplexShape.up ℤ).prev_eq' (by rfl)) hd
  exact ⟨b ≫ π.hom, mono_comp b π.hom⟩

/-- A copy of the integers in degree-zero homology distinguishes doubling after localization. -/
private theorem abd342_double_distinct (K : CochainComplex Coeff ℤ)
    (a : Ints ⟶ K.homology 0) [Mono a] :
    (qis ℤ).Q.map ((2 : ℕ) • 𝟙 K) ≠ (qis ℤ).Q.map 0 ∧
    (qis ℤ).Q.map ((2 : ℕ) • 𝟙 K) ≠ 𝟙 _ := by
  let H := homologyFunctor Coeff (.up ℤ) 0
  let hH : (qis ℤ).IsInvertedBy H := homologyFunctor_inverts_quasiIso _ _ _
  let L := Localization.Construction.lift H hH
  let fac : (qis ℤ).Q ⋙ L = H := Localization.Construction.fac H hH
  have detect {v w : K ⟶ K} (h : (qis ℤ).Q.map v = (qis ℤ).Q.map w) :
      H.map v = H.map w := by
    have eq := congrArg L.map h
    change ((qis ℤ).Q ⋙ L).map v = ((qis ℤ).Q ⋙ L).map w at eq
    rwa [fac] at eq
  have distinct (n : ℕ) (hn : (2 : ℤ) ≠ n)
      (h : (qis ℤ).Q.map ((2 : ℕ) • 𝟙 K) = (qis ℤ).Q.map (n • 𝟙 K)) : False := by
    have e := detect h
    simp only [Functor.map_nsmul, CategoryTheory.Functor.map_id] at e
    change (2 : ℕ) • 𝟙 (K.homology 0) = n • 𝟙 (K.homology 0) at e
    have eq : (2 : ℕ) • 𝟙 Ints = n • 𝟙 Ints := by
      apply (cancel_mono a).mp
      simpa only [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp,
        Category.comp_id] using congrArg (a ≫ ·) e
    have eval := congrArg (fun u : Ints ⟶ Ints ↦ u (1 : ℤ)) eq
    change (2 : ℕ) • (1 : ℤ) = n • (1 : ℤ) at eval
    rw [nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at eval
    exact hn eval
  constructor
  · intro he
    exact distinct 0 (by decide) (by simpa only [zero_nsmul] using he)
  · intro he
    exact distinct 1 (by decide) (by simpa only [one_nsmul, CategoryTheory.Functor.map_id] using he)

end

/-- On the affine line over `S`, the identity chart and the constant integral sheaf in degree
zero give an instance with a nonzero, nonidentity coefficient map and nonzero global sections. -/
theorem basis_sections_natural_witness :
    let R := MvPolynomial (Fin 1) S
    let f := Spec.map (CommRingCat.ofHom (algebraMap S R))
    let M : SheafComplex(f) := (CochainComplex.singleFunctor _ 0).obj
      ((constantSheaf (EtaleSite.thickening f 0).smallEtaleTopology Coeff).obj (ModuleCat.of ℤ ℤ))
    ∃ (c : Basis f) (I : SheafComplex(f)) (ι : M ⟶ I) (u : I ⟶ I),
      Smooth f ∧ IsIso c.map ∧ M.IsStrictlyGE 0 ∧ QuasiIso ι ∧ I.IsKInjective ∧
      DerivedCategory.Q.map ι ≫ DerivedCategory.Q.map u =
        ((2 : ℕ) • 𝟙 (DerivedCategory.Q.obj M)) ≫ DerivedCategory.Q.map ι ∧
      (qis ℤ).Q.map ((secMap ℤ u).app specialTop(f)) ≠ (qis ℤ).Q.map 0 ∧
      (qis ℤ).Q.map ((secMap ℤ u).app specialTop(f)) ≠ 𝟙 _ := by
  intro R f M
  have hf : Smooth f := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth), CommRingCat.hom_ofHom,
      RingHom.smooth_algebraMap]
    exact ⟨inferInstance, inferInstance⟩
  let c : Basis f :=
    ⟨CommAlgCat.of S R, 1, Graph.identityChart 1, 𝟙 _, inferInstance, Category.id_comp _⟩
  have hc : IsIso c.map := inferInstanceAs (IsIso (𝟙 _))
  have hM : M.IsStrictlyGE 0 := by dsimp only [M]; infer_instance
  have : EnoughInjectives (Sheaf (EtaleSite.thickening f 0).smallEtaleTopology Coeff) :=
    IsGrothendieckAbelian.enoughInjectives
  obtain ⟨I, ι, hι, hI, hI₀⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective M 0
  let u : I ⟶ I := (2 : ℕ) • 𝟙 I
  refine ⟨c, I, ι, u, hf, hc, hM, hι, CochainComplex.isKInjective_of_injective I 0, ?_, ?_⟩
  · simp only [u, Functor.map_nsmul, CategoryTheory.Functor.map_id, Preadditive.comp_nsmul,
      Preadditive.nsmul_comp, Category.id_comp, Category.comp_id]
  · let ev : R →+* ℤ := MvPolynomial.eval₂Hom (Polynomial.evalRingHom 1) (fun _ ↦ 0)
    obtain ⟨p, hp⟩ := basisSpecialFibre_isPullback f
    have hs : Spec.map (CommRingCat.ofHom ev) ≫ f =
        𝟙 _ ≫ Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (1 : ℤ))) := by
      simp only [f, Category.id_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro t
      exact MvPolynomial.eval₂Hom_C _ _ t
    let z := hp.lift _ _ hs (Nonempty.some (inferInstance : Nonempty (Spec (CommRingCat.of ℤ))))
    obtain ⟨a, ha⟩ := abd342_ints_in_homology (EtaleSite.thickening f 0) z hI₀ ι hι
    let Z := EtaleSite.thickening f 0
    let Γ := sheafToPresheaf Z.smallEtaleTopology Coeff ⋙ (evaluation _ _).obj specialTop(f)
    have : Γ.Additive := by dsimp only [Γ]; infer_instance
    let G := Γ.mapHomologicalComplex (.up ℤ)
    have hu : G.map u = (2 : ℕ) • 𝟙 (G.obj I) := by
      simp only [G, u, Functor.map_nsmul, CategoryTheory.Functor.map_id]
    change (qis ℤ).Q.map (G.map u) ≠ (qis ℤ).Q.map 0 ∧ (qis ℤ).Q.map (G.map u) ≠ 𝟙 _
    rw [hu]
    exact @abd342_double_distinct (G.obj I) a ha

end Masullo.ADI.Globalization
