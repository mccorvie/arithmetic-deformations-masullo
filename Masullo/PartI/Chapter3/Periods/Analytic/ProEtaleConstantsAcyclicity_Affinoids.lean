module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleConstantsAcyclicity_Charts
import Masullo.PartI.Chapter3.Periods.Analytic.ProEtaleConstantsAcyclicity_Affinoids_Imports

/-!
# Ordinary charts for the analytic pro-étale site

Paper: Scholze1, Lemmas 3.10 and 3.16, pp. 21 and 27. On the étale site we use
strongly noetherian Tate affinoids. A map to a chart is refined on the
source by a chart topologically of finite type over that target.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.ProEtaleAcyclicity

open CategoryTheory CategoryTheory.Limits Opposite ProEtale

open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open TauCeti.PreAdicSpace (IsOpenImmersion CompleteAffinoidOpen)
open AnalyticSite AnalyticEtale TopologicalSpace

variable {X Y Z : AdicSpace.{0}}

/-- Strongly noetherian Tate affinoids, allowing a change of presentation. -/
@[expose] def Affinoid (Y : AdicSpace.{0}) : Prop :=
  ∃ T : TateChart.{0}, IsStronglyNoetherian T.R ∧ Nonempty (T.space ≅ Y)

/-- The ordinary chart objects over the given base. -/
@[expose] def affinoids (X : AdicSpace.{0}) : Set (AnalyticEtale X) :=
  {U | Affinoid ((toAdic X).obj U)}

private theorem spectral (h : Affinoid Y) : SpectralSpace Y.obj := by
  obtain ⟨T, _, ⟨e⟩⟩ := h
  exact PreAdicSpace.spectralSpace_of_isAffinoid
    (PreAdicSpace.isAffinoid.prop_of_iso (PreAdicSpace.isAdic.ι.mapIso e)
      (isAffinoid_ofPair T.pair T.sheaf))

private theorem spectral_pair {A B : TateChart.{0}} (f : A.space ⟶ B.space) :
    IsSpectralMap f.hom.base := by
  let φ := ofPairHomEquiv B.sheaf A.sheaf f
  have e : ⇑f.hom.base = ⇑(ofPairHomeomorph B.pair B.sheaf).symm ∘
      φ.spaComap ∘ ⇑(ofPairHomeomorph A.pair A.sheaf) := by
    funext x
    have h := ofPairHomeomorph_comapOfPair_apply B.sheaf A.sheaf φ x
    rw [show comapOfPair B.sheaf A.sheaf φ = f from
      comapOfPair_ofPairHomEquiv B.sheaf A.sheaf f] at h
    exact (ofPairHomeomorph B.pair B.sheaf).eq_symm_apply.mpr h
  rw [e]
  exact (ofPairHomeomorph B.pair B.sheaf).symm.isProperMap.isSpectralMap.comp
    (φ.isSpectralMap_spaComap_of_isTateRing.comp
      (ofPairHomeomorph A.pair A.sheaf).isProperMap.isSpectralMap)

private theorem spectral_map (f : Y ⟶ Z) (hy : Affinoid Y) (hz : Affinoid Z) :
    IsSpectralMap f.hom.base := by
  obtain ⟨A, _, ⟨a⟩⟩ := hy
  obtain ⟨B, _, ⟨b⟩⟩ := hz
  have h := spectral_pair (A := A) (B := B) (a.hom ≫ f ≫ b.inv)
  have e : f = a.inv ≫ (a.hom ≫ f ≫ b.inv) ≫ b.hom := by simp
  rw [e]
  exact (isHomeomorph_hom_base_of_isIso b.hom).isProperMap.isSpectralMap.comp
    (h.comp (isHomeomorph_hom_base_of_isIso a.inv).isProperMap.isSpectralMap)

private theorem finite_source (f : Y ⟶ Z) (hf : AffinoidFiniteEtale f)
    (hz : Affinoid Z) : Affinoid Y := by
  obtain ⟨A, ha, ⟨e⟩⟩ := hz
  obtain ⟨B, p, q, h, hp⟩ := hf A ha e.hom
  have := h.isIso_snd_of_isIso
  exact ⟨B, (Pair.Hom.IsFiniteEtale.isFinite hp).isTopologicallyFiniteType
    |>.isTopologicallyFiniteType_toRingHom.isStronglyNoetherian, ⟨asIso q⟩⟩

private theorem cover_affinoids (hX : X.IsLocallyNoetherianAnalytic) (V : AnalyticEtale X)
    (x : ((toAdic X).obj V).obj) :
    ∃ (U : AnalyticEtale X) (f : U ⟶ V), U ∈ affinoids X ∧ Mono f ∧
      x ∈ Set.range ((toAdic X).map f).hom.base := by
  let Y := (toAdic X).obj V
  have hY := V.etale.isLocallyNoetherianAnalytic_source hX
  obtain ⟨W, hW, hx, _⟩ := Opens.isBasis_iff_nbhd.mp
    hY.isBasis_stronglyNoetherianAffinoidOpens (U := ⊤) (Opens.mem_top x)
  let i := Y.ofRestrict W
  let U := AnalyticEtale.mk (i ≫ V.π) (V.etale.isOpenImmersion_comp i)
  refine ⟨U, AnalyticEtale.homMk i rfl, ?_,
    (toAdic X).mono_of_mono_map (inferInstanceAs (Mono i)), ⟨⟨x, hx⟩, ofRestrict_base_apply Y W _⟩⟩
  obtain ⟨R, _, _, _, _, _, _, _, _, T, P, hP, ⟨e⟩⟩ :=
    (PreAdicSpace.isStronglyNoetherianAffinoid_iff _).mp
      ((PreAdicSpace.mem_propOpens_iff _).mp hW)
  have hR : IsStablySheafyRing.{0,0} R := isStablySheafyRing_of_isStronglyNoetherian
  have hT := hR.isSheafyRing.isSheafyForEveryPresentation T.isRingOfIntegralElements
  let A : TateChart.{0} := { R := R, pair := T, sheaf := hT }
  exact ⟨A, inferInstanceAs (IsStronglyNoetherian R), ⟨(ofPairIsoOfPresentation T hT P hP) ≪≫
    ObjectProperty.isoMk PreAdicSpace.isAdic e.symm⟩⟩

section

private theorem tensor_chart {A B T : TateChart.{0}} [IsStronglyNoetherian B.R]
    (f : B.space ⟶ A.space) (ψ : Pair.Hom A.pair T.pair)
    (hψ : ψ.IsTopologicallyFiniteType) :
    ∃ (D : TateChart.{0}) (p : D.space ⟶ B.space) (q : D.space ⟶ T.space),
      IsStronglyNoetherian D.R ∧ IsPullback p q f (comapOfPair A.sheaf T.sheaf ψ) := by
  let φ := ofPairHomEquiv A.sheaf B.sheaf f
  let := φ.toRingHom.toAlgebra
  let := ψ.toRingHom.toAlgebra
  have hφ : φ.toRingHom = algebraMap A.R B.R := rfl
  have he : ψ.toRingHom = algebraMap A.R T.R := rfl
  have : IsAdicHom (algebraMap A.R B.R) :=
    IsAdicHom.of_isTateRing (f := φ.toRingHom) φ.continuous_toRingHom
  have ht : IsTopologicallyFiniteType (algebraMap A.R T.R) := hψ.isTopologicallyFiniteType_toRingHom
  have := ht.isAdicHom
  let L := B.pair.completedTensor A.R T.pair
  have hL := isSheafyForEveryPresentation_completedTensor_of_isStablySheafyRing_left
    B.pair T.pair isStablySheafyRing_of_isStronglyNoetherian ht
  have : IsTateRing (CompletedTensor A.R B.R T.R) :=
    IsTateRing.of_continuous (φ := (Pair.completedTensor.inl A.R B.pair T.pair).toRingHom)
      (Pair.completedTensor.inl A.R B.pair T.pair).continuous_toRingHom
  let D : TateChart.{0} := { R := CompletedTensor A.R B.R T.R, pair := L, sheaf := hL }
  let p := comapOfPair B.sheaf hL (Pair.completedTensor.inl A.R B.pair T.pair)
  let q := comapOfPair T.sheaf hL (Pair.completedTensor.inr A.R B.pair T.pair)
  have hi : IsTopologicallyFiniteType (CompletedTensor.inl A.R B.R T.R) :=
    CompletedTensor.isTopologicallyFiniteType_inl ht
  refine ⟨D, p, q, hi.isStronglyNoetherian, ?_⟩
  simpa only [φ, comapOfPair_ofPairHomEquiv A.sheaf B.sheaf f] using!
    affinoid_isPullback A.sheaf B.sheaf T.sheaf hL φ ψ hφ he

private theorem pull_chart {A T : TateChart.{0}} (e : A.space ≅ X)
    (ψ : Pair.Hom A.pair T.pair) (hψ : ψ.IsTopologicallyFiniteType)
    (f : Y ⟶ X) (p : Z ⟶ T.space) (q : Z ⟶ Y)
    (h : IsPullback p q (comapOfPair A.sheaf T.sheaf ψ ≫ e.hom) f)
    (hy : Affinoid Y) : Affinoid Z := by
  obtain ⟨B, hb, ⟨i⟩⟩ := hy
  obtain ⟨D, r, s, hd, k⟩ := tensor_chart (A := A) (B := B) (T := T)
    (i.hom ≫ f ≫ e.inv) ψ hψ
  have k' : IsPullback s (r ≫ i.hom) (comapOfPair A.sheaf T.sheaf ψ ≫ e.hom) f :=
    k.flip.of_iso (Iso.refl _) (Iso.refl _) i e (by simp) (by simp) (by simp; rfl) (by simp)
  exact ⟨D, hd, ⟨k'.isoIsPullback _ _ h⟩⟩

end

section

open TauCeti.PreAdicSpace.CompleteAffinoidOpen

private def inChart (B : CompleteAffinoidOpen X.obj) :
    ofPair B.pair B.isSheafyForEveryPresentation ⟶ X :=
  (ofPairIsoOfPresentation B.pair B.isSheafyForEveryPresentation
    B.pairOfDefinition B.le_plus).hom ≫ ObjectProperty.homMk B.hom

private theorem inChart_open (B : CompleteAffinoidOpen X.obj) :
    IsOpenImmersion (inChart B).hom := by
  unfold inChart
  infer_instance

private theorem inChart_hit (B : CompleteAffinoidOpen X.obj) (b : B.space) :
    B.hom.base b ∈ Set.range (inChart B).hom.base := by
  let e := ofPairIsoOfPresentation B.pair B.isSheafyForEveryPresentation
    B.pairOfDefinition B.le_plus
  let i : ofPresentation B.pair B.pairOfDefinition B.le_plus B.isSheaf ⟶ X :=
    ObjectProperty.homMk B.hom
  refine ⟨e.inv.hom.base b, ?_⟩
  exact congrArg (fun g => g.hom.base b) (e.inv_hom_id_assoc i)

private theorem inChart_fac (A : CompleteAffinoidOpen X.obj) (B : CompleteAffinoidOpen Y.obj)
    (ψ : Pair.Hom A.pair B.pair) (f : Y ⟶ X)
    (h : A.pairComap B ψ ≫ A.hom = B.hom ≫ f.hom) :
    inChart B ≫ f = comapOfPair A.isSheafyForEveryPresentation B.isSheafyForEveryPresentation ψ ≫
      inChart A := by
  unfold inChart
  rw [Category.assoc, ← ofPairIsoOfPresentation_hom_comapOfPresentation_assoc
    A.isSheafyForEveryPresentation B.isSheafyForEveryPresentation
    A.pairOfDefinition A.le_plus B.pairOfDefinition B.le_plus ψ]
  apply congrArg (_ ≫ ·)
  apply PreAdicSpace.isAdic.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, comapOfPresentation_hom]
  exact h.symm

private theorem chart_map (f : Y ⟶ X) (hf : LocallyOfFiniteType f)
    (A : CompleteAffinoidOpen X.obj) (x : Y.obj) (hx : f.hom.base x ∈ Set.range A.hom.base) :
    ∃ (B : CompleteAffinoidOpen Y.obj) (ψ : Pair.Hom A.pair B.pair),
      ψ.IsTopologicallyFiniteType ∧ x ∈ Set.range (inChart B).hom.base ∧
      inChart B ≫ f = comapOfPair A.isSheafyForEveryPresentation B.isSheafyForEveryPresentation ψ ≫
        inChart A := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨T, s, ht, _, B, β, hβ, b, hb, he⟩ :=
    hf.exists_openImmersion_over_rationalLocalization A x ha
  refine ⟨B, β.comp (A.rationalLocalizationHom T s ht),
    hβ.comp (isTopologicallyFiniteType_toRationalLocalizationHom
      A.pairOfDefinition A.le_plus A.isSheaf A.hom T s ht), hb ▸ inChart_hit B b,
    inChart_fac A B _ f ?_⟩
  exact (A.pairComap_comp_rationalLocalizationHom_comp_hom B β).trans he

end

section

private theorem whole_chart (h : Affinoid Y) :
    ∃ A : CompleteAffinoidOpen Y.obj, IsTateRing A.Ring ∧ IsIso A.hom ∧ IsIso (inChart A) := by
  obtain ⟨B, _, ⟨e⟩⟩ := h
  obtain ⟨P, hP, hs⟩ := B.sheaf.exists_compatible_isSheaf
  let i := (ofPairIsoOfPresentation B.pair B.sheaf P hP).symm ≪≫ e
  have hi : IsIso i.hom.hom := (PreAdicSpace.isAdic.ι.mapIso i).isIso_hom
  let A : CompleteAffinoidOpen Y.obj :=
    { Ring := B.R
      pair := B.pair
      pairOfDefinition := P
      le_plus := hP
      isSheaf := hs
      hom := i.hom.hom }
  exact ⟨A, inferInstanceAs (IsTateRing B.R), hi,
    inferInstanceAs (IsIso ((ofPairIsoOfPresentation B.pair B.sheaf P hP).hom ≫ i.hom))⟩

private theorem refine_affinoids (hX : X.IsLocallyNoetherianAnalytic)
    {U V : AnalyticEtale X} (f : U ⟶ V) (hv : V ∈ affinoids X)
    (x : ((toAdic X).obj U).obj) :
    ∃ (T : AnalyticEtale X) (d : T ⟶ U), SmallMap (affinoids X) (d ≫ f) ∧
      x ∈ Set.range ((toAdic X).map d).hom.base := by
  obtain ⟨A, _, hi, he⟩ := whole_chart hv
  obtain ⟨B, ψ, hψ, hx, e⟩ := chart_map ((toAdic X).map f)
    (etale_map hX f).locallyOfFiniteType A x ((PreAdicSpace.isHomeomorph_base_of_isIso
      A.hom).surjective _)
  have := inChart_open B
  let T := AnalyticEtale.mk (inChart B ≫ U.π) (U.etale.isOpenImmersion_comp (inChart B))
  let d : T ⟶ U := AnalyticEtale.homMk (inChart B) rfl
  refine ⟨T, d, ?_, hx⟩
  intro Z W p q g sq hw
  have := toAdic_preservesPullbacks hX
  have H := sq.map (toAdic X)
  erw [Functor.map_comp, show (toAdic X).map d = inChart B from rfl, e] at H
  have : IsTateRing B.Ring :=
    IsTateRing.of_continuous (φ := ψ.toRingHom) ψ.continuous_toRingHom
  let A' : TateChart.{0} := { R := A.Ring, pair := A.pair, sheaf := A.isSheafyForEveryPresentation }
  let B' : TateChart.{0} := { R := B.Ring, pair := B.pair, sheaf := B.isSheafyForEveryPresentation }
  exact pull_chart (A := A') (T := B') (@asIso _ _ _ _ _ he) ψ hψ
    ((toAdic X).map g) ((toAdic X).map p) ((toAdic X).map q) H hw

/-- The strongly noetherian affinoid charts satisfy the ordinary geometric
conditions needed in the pro-étale covering argument. -/
theorem analytic_charts (X : AdicSpace.{0}) (hX : X.IsLocallyNoetherianAnalytic) :
    letI := AnalyticEtale.finiteLimits hX
    Charts (analyticData X hX) (affinoids X) := by
  let := AnalyticEtale.finiteLimits hX
  refine ⟨?_, fun _ h => spectral h, fun f => spectral_map ((toAdic X).map f),
    fun f => AnalyticEtale.isOpenMap hX f, fun f hf => finite_source ((toAdic X).map f) hf.1,
    cover_affinoids hX, fun f => refine_affinoids hX f⟩
  constructor
  · intro A B D d m h
    let S := analyticData X hX
    apply (S.covering_iff d.unop).mpr
    have hs := (S.covering_iff (m.unop ≫ d.unop)).mp h.2
    rw [Functor.map_comp] at hs
    intro x
    obtain ⟨z, hz⟩ := hs x
    exact ⟨S.space.map m.unop z, hz⟩
  · intro A B D d m hd h hm
    exact ⟨analyticFiniteCancel X (f := m.unop) (g := d.unop) hd.1 h.1, hm⟩

end

end Masullo.Foundations.PrismaticSite.AOmega.ProEtaleAcyclicity
