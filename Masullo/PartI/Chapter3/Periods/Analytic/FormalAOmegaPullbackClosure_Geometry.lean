module

public import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite_Geometry
import Masullo.PartI.Chapter3.Periods.Analytic.FormalAOmegaPullbackClosure_Geometry_Imports

/-!
# Pruning finite étale systems on the analytic site

Paper: Complete, Theorem I.3.5.3.1, p. 102. Scholze1, Proposition 3.13.
Images are tested on strongly noetherian affinoids. On each test the
intersection is already cut out by finitely many of the given images.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.PullbackClosure
open CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open TauCeti.PreAdicSpace (IsOpenImmersion)
open ProEtale AnalyticSite AnalyticEtale

section

private theorem double (A : TateChart.{0}) [IsStronglyNoetherian A.R] :
    ∃ (B : AdicSpace.{0}) (s t : A.space ⟶ B),
      AffinoidFiniteEtale s ∧ Mono s ∧ ∀ x y, s.hom.base x ≠ t.hom.base y := by
  let R := A.R × A.R
  have : IsHuberRing R := IsHuberRing.of_isModuleTopology (A := A.R)
  let φ := Pair.finiteAlgebra.algebraHom A.pair R
  have hφ := Pair.finiteAlgebra.isFiniteEtale_algebraHom A.pair R
  have : IsTateRing R := IsTateRing.of_continuous (φ := φ.toRingHom) φ.continuous_toRingHom
  have : IsStronglyNoetherian R :=
    hφ.isFinite.isTopologicallyFiniteType.isTopologicallyFiniteType_toRingHom.isStronglyNoetherian
  let P := A.pair.finiteAlgebra R
  have hR : IsStablySheafyRing.{0,0} R := isStablySheafyRing_of_isStronglyNoetherian
  have h := hR.isSheafyRing.isSheafyForEveryPresentation P.isRingOfIntegralElements
  let B : TateChart.{0} := { R := R, pair := P, sheaf := h }
  let a : P.Hom A.pair :=
    Pair.finiteAlgebra.lift (Pair.Hom.id A.pair) (Pair.Hom.toRingHom_id _) (AlgHom.fst _ _ _)
  let b : P.Hom A.pair :=
    Pair.finiteAlgebra.lift (Pair.Hom.id A.pair) (Pair.Hom.toRingHom_id _) (AlgHom.snd _ _ _)
  let s : A.space ⟶ B.space := comapOfPair h A.sheaf a
  let t : A.space ⟶ B.space := comapOfPair h A.sheaf b
  let p : B.space ⟶ A.space := comapOfPair A.sheaf h φ
  have hs : s ≫ p = 𝟙 A.space := by
    erw [← comapOfPair_comp, show a.comp φ = Pair.Hom.id A.pair from
      Pair.finiteAlgebra.lift_comp_algebraHom _ _ _, comapOfPair_id]
    rfl
  have hp : AffinoidFiniteEtale p := by
    apply affinoidFiniteEtale_of_chart (A := A) (C := B)
    change (ofPairHomEquiv A.sheaf h p).IsFiniteEtale
    erw [ofPairHomEquiv_comapOfPair]
    exact hφ
  refine ⟨B.space, s, t, AffinoidFiniteEtale.of_comp hp (by
    rw [hs]; exact affinoidFiniteEtale_id _), mono_of_mono_fac hs, ?_⟩
  intro x y e
  have he := congrArg (ofPairHomeomorph P h) e
  erw [ofPairHomeomorph_comapOfPair_apply, ofPairHomeomorph_comapOfPair_apply] at he
  have hmem : ((1, 0) : R) ∈ (a.spaComap (ofPairHomeomorph A.pair A.sheaf x)).val.supp := by
    rw [he, Pair.Hom.spaComap_val, supp_comap, Ideal.mem_comap]
    dsimp only [b]
    erw [Pair.finiteAlgebra.lift_toRingHom]
    exact Ideal.zero_mem _
  rw [Pair.Hom.spaComap_val, supp_comap, Ideal.mem_comap] at hmem
  dsimp only [a] at hmem
  erw [Pair.finiteAlgebra.lift_toRingHom] at hmem
  exact (Ideal.IsPrime.ne_top inferInstance) ((Ideal.eq_top_iff_one _).mpr hmem)

private theorem splitOpen {X B : AdicSpace.{0}} (U : Opens X.obj) (hU : IsClosed (U : Set X.obj))
    (s t : X ⟶ B) (hne : ∀ x y, s.hom.base x ≠ t.hom.base y) :
    ∃ f : X ⟶ B, X.ofRestrict U ≫ f = X.ofRestrict U ≫ s ∧
      ∀ x y, f.hom.base x = s.hom.base y → x ∈ U := by
  let O : Bool → Opens X.obj := fun i => if i then U else ⟨_, hU.isOpen_compl⟩
  let j := fun i => X.ofRestrict (O i)
  let d : Bool → (X ⟶ B) := fun i => if i then s else t
  have cover : ∀ x : X.obj, ∃ i, x ∈ Set.range (j i).hom.base := by
    intro x
    have mem (i) : x ∈ O i → x ∈ Set.range (j i).hom.base := by rw [range_ofRestrict]; exact id
    by_cases hx : x ∈ U
    · exact ⟨true, mem _ hx⟩
    · exact ⟨false, mem _ hx⟩
  have eq : ∀ i j' (T : PreAdicSpace.{0}), PreAdicSpace.isAdic T →
      ∀ (a : T ⟶ (X.restrict (O i)).obj) (b : T ⟶ (X.restrict (O j')).obj),
        a ≫ (j i).hom = b ≫ (j j').hom →
        a ≫ (j i ≫ d i).hom = b ≫ (j j' ≫ d j').hom := by
    intro i k T hT a b e
    by_cases hik : i = k
    · subst k
      rw [ObjectProperty.FullSubcategory.comp_hom, ← Category.assoc, e, Category.assoc]
    apply PreAdicSpace.hom_ext_of_forall_exists_isOpenImmersion hT.isSheafy
    intro x
    exfalso
    have hi : (a ≫ (j i).hom).base x ∈ O i :=
      (Set.ext_iff.mp (range_ofRestrict X (O i)) _).mp ⟨a.base x, rfl⟩
    have hk : (b ≫ (j k).hom).base x ∈ O k :=
      (Set.ext_iff.mp (range_ofRestrict X (O k)) _).mp ⟨b.base x, rfl⟩
    rw [e] at hi
    cases i <;> cases k
    · exact hik rfl
    · exact hi hk
    · exact hk hi
    · exact hik rfl
  obtain ⟨v, hv⟩ := Analytification.Local.glue X.property (fun i => (j i).hom)
    (fun i => (j i ≫ d i).hom) cover eq
  let f : X ⟶ B := ObjectProperty.homMk v
  have hf (i) : j i ≫ f = j i ≫ d i := ObjectProperty.hom_ext _ (hv i)
  refine ⟨f, hf true, ?_⟩
  intro x y hy
  by_contra hx
  have hmem : x ∈ Set.range (j false).hom.base := by rw [range_ofRestrict]; exact hx
  obtain ⟨z, rfl⟩ := hmem
  apply hne y ((j false).hom.base z)
  rw [← hy, ← comp_hom_base_apply, hf]
  rfl

private theorem openFinite (A : TateChart.{0}) [IsStronglyNoetherian A.R]
    (U : Opens A.space.obj) (hU : IsClosed (U : Set A.space.obj)) :
    AffinoidFiniteEtale (A.space.ofRestrict U) := by
  obtain ⟨B, s, t, hs, _, hne⟩ := double A
  obtain ⟨f, he, hf⟩ := splitOpen U hU s t hne
  let j := A.space.ofRestrict U
  have fac (c : PullbackCone f s) : ∃ m, m ≫ j = c.fst := by
    apply (exists_comp_ofRestrict_eq_iff U c.fst).mpr
    rintro _ ⟨x, rfl⟩
    exact hf _ (c.snd.hom.base x)
      (congrArg (fun u => u.hom.base x) c.condition)
  choose l hl using fac
  have hr (c : PullbackCone f s) : l c ≫ j = c.snd := by
    apply (cancel_mono s).mp
    rw [Category.assoc, ← he, ← Category.assoc, hl, c.condition]
  have sq : IsPullback j j f s :=
    IsPullback.of_isLimit' ⟨he⟩ (PullbackCone.IsLimit.mk _ l hl hr
      (fun c m hm _ => (cancel_mono j).mp (hm.trans (hl c).symm)))
  exact hs.baseChange sq

end

section

private theorem chartAnalytic (A : TateChart.{0}) [IsStronglyNoetherian A.R] :
    A.space.IsLocallyNoetherianAnalytic := by
  obtain ⟨P, hP, _⟩ := A.sheaf.exists_compatible_isSheaf
  have hs : PreAdicSpace.isStronglyNoetherianAffinoid A.space.obj :=
    (PreAdicSpace.isStronglyNoetherianAffinoid_iff _).mpr
      ⟨A.R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, A.pair, P, hP,
        ⟨PreAdicSpace.isAdic.ι.mapIso (ofPairIsoOfPresentation A.pair A.sheaf P hP)⟩⟩
  exact isLocallyNoetherianAnalytic_iff_isBasis_stronglyNoetherianAffinoidOpens.mpr
    hs.isBasis_stronglyNoetherianAffinoidOpens

private theorem chartImage {A B : TateChart.{0}} {f : B.space ⟶ A.space} (hf : FiniteChart f) :
    ∃ e : A.R, ∀ x : A.space.obj, x ∈ Set.range f.hom.base ↔
      e ∈ (ofPairHomeomorph A.pair A.sheaf x).val.supp := by
  let φ := ofPairHomEquiv A.sheaf B.sheaf f
  obtain ⟨d, hd, he⟩ := Pair.Hom.IsFiniteEtale.exists_isIdempotentElem_range_spaComap hf
  refine ⟨1 - d, fun x => ?_⟩
  have eq (y) : ofPairHomeomorph A.pair A.sheaf (f.hom.base y) =
      φ.spaComap (ofPairHomeomorph B.pair B.sheaf y) := by
    have h := ofPairHomeomorph_comapOfPair_apply A.sheaf B.sheaf φ y
    erw [comapOfPair_ofPairHomEquiv] at h
    exact h
  let v := ofPairHomeomorph A.pair A.sheaf x
  have hr : x ∈ Set.range f.hom.base ↔ v ∈ Set.range φ.spaComap := by
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨_, (eq y).symm⟩
    · rintro ⟨z, hz⟩
      obtain ⟨y, rfl⟩ := (ofPairHomeomorph B.pair B.sheaf).surjective z
      exact ⟨y, (ofPairHomeomorph A.pair A.sheaf).injective ((eq y).trans hz)⟩
  erw [hr, he]
  change d ∉ v.val.supp ↔ 1 - d ∈ v.val.supp
  have hm : d * (1 - d) ∈ v.val.supp := by rw [mul_sub, mul_one, hd.eq, sub_self]; exact Ideal.zero_mem _
  refine ⟨fun h => ((inferInstance : v.val.supp.IsPrime).mem_or_mem hm).resolve_left h, fun h h' => ?_⟩
  have ho := v.val.supp.add_mem h h'
  rw [sub_add_cancel] at ho
  exact (Ideal.IsPrime.ne_top inferInstance) ((Ideal.eq_top_iff_one _).mpr ho)

private theorem cutOpen {X : AdicSpace.{0}} (U : Opens X.obj) (hc : IsClosed (U : Set X.obj)) :
    AffinoidFiniteEtale (X.ofRestrict U) := by
  intro A hA a
  let V := (Opens.map a.hom.base).obj U
  have hV : IsClosed (V : Set A.space.obj) := hc.preimage a.hom.base.hom.continuous
  obtain ⟨B, p, q, sq, hp⟩ := openFinite A V hV A hA (𝟙 A.space)
  have h := (sq.flip.paste_horiz (isPullback_restrictPreimage a U)).flip
  rw [Category.id_comp] at h
  exact ⟨B, p, _, h, hp⟩

private theorem localIntersection (A : TateChart.{0}) [IsStronglyNoetherian A.R]
    {ι : Type*} (S : ι → Set A.space.obj) (ho : ∀ i, IsOpen (S i))
    (h : ∀ i, ∃ e : A.R, ∀ x : A.space.obj, x ∈ S i ↔
      e ∈ (ofPairHomeomorph A.pair A.sheaf x).val.supp) :
    IsOpen (⋂ i, S i) := by
  choose e he using h
  have : IsNoetherianRing A.R := isNoetherianRing_of_isStronglyNoetherian (by
    rw [IsUniformAddGroup.rightUniformSpace_eq]; exact A.complete)
  obtain ⟨s, hs, eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := A.R)
    (Set.range e)).mp (IsNoetherian.noetherian _)
  have repr (b : ↥s) : ∃ i, e i = b.val := hs b.property
  choose t ht using repr
  have cut : ⋂ i, S i = ⋂ b : ↥s, S (t b) := by
    ext x
    simp only [Set.mem_iInter, he]
    refine ⟨fun hx b => hx _, fun hx i => ?_⟩
    have hle : Ideal.span (s : Set A.R) ≤ (ofPairHomeomorph A.pair A.sheaf x).val.supp := by
      apply Ideal.span_le.mpr
      intro b hb
      have hb' := hx ⟨b, hb⟩
      rw [ht] at hb'
      exact hb'
    apply hle
    change e i ∈ Submodule.span A.R (s : Set A.R)
    rw [← eq]
    exact Submodule.subset_span (Set.mem_range_self _)
  rw [cut]
  exact isOpen_iInter_of_finite fun b => ho _

variable {X : AdicSpace.{0}}

private theorem imageClopen (hX : X.IsLocallyNoetherianAnalytic)
    {ι : Type*} {Y : ι → AdicSpace.{0}} (f : ∀ i, Y i ⟶ X)
    (hf : ∀ i, AffinoidFiniteEtale (f i)) (hg : ∀ i, IsEtaleLocalDescription (f i)) :
    IsClopen (⋂ i, Set.range (f i).hom.base) := by
  have hc (i) := ((hf i).geom hX).isClopen_range
  refine ⟨isClosed_iInter fun i => (hc i).isClosed, ?_⟩
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨W, hW, hxW, _⟩ := Opens.isBasis_iff_nbhd.mp
    hX.isBasis_stronglyNoetherianAffinoidOpens (U := ⊤) (Opens.mem_top x)
  obtain ⟨R, _, _, _, _, _, _, _, _, T, P, hP, ⟨e⟩⟩ :=
    (PreAdicSpace.isStronglyNoetherianAffinoid_iff _).mp
      ((PreAdicSpace.mem_propOpens_iff _).mp hW)
  have hR : IsStablySheafyRing.{0,0} R := isStablySheafyRing_of_isStronglyNoetherian
  have hT := hR.isSheafyRing.isSheafyForEveryPresentation T.isRingOfIntegralElements
  let A : TateChart.{0} := { R := R, pair := T, sheaf := hT }
  let E : A.space ≅ X.restrict W := (ofPairIsoOfPresentation T hT P hP) ≪≫
    ObjectProperty.isoMk PreAdicSpace.isAdic e.symm
  let a : A.space ⟶ X := E.hom ≫ X.ofRestrict W
  have ha : x ∈ Set.range a.hom.base :=
    ⟨E.inv.hom.base ⟨x, hxW⟩, Eq.trans (congrArg (fun k : X.restrict W ⟶ X ↦ k.hom.base ⟨x, hxW⟩)
      (E.inv_hom_id_assoc (X.ofRestrict W))) (ofRestrict_base_apply X W _)⟩
  refine ⟨_, Set.image_preimage_subset a.hom.base _, a.hom.isOpenEmbedding.isOpenMap _ ?_,
    ⟨ha.choose, Set.mem_preimage.mpr (ha.choose_spec.symm ▸ hx), ha.choose_spec⟩⟩
  rw [Set.preimage_iInter]
  have : IsStronglyNoetherian A.R := inferInstanceAs (IsStronglyNoetherian R)
  apply localIntersection A _ (fun i => (hc i).isOpen.preimage a.hom.base.hom.continuous)
  intro i
  obtain ⟨B, p, q, sq, hp⟩ := hf i A this a
  obtain ⟨d, hd⟩ := chartImage hp
  refine ⟨d, fun z => Iff.trans ?_ (hd z)⟩
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨w, hw, _⟩ := exists_pullback_point sq (chartAnalytic A) (hg i) z y hy.symm
    exact ⟨w, hw⟩
  · rintro ⟨w, rfl⟩
    exact ⟨q.hom.base w, congrArg (fun m => m.hom.base w) sq.w.symm⟩

end

section

variable {X Y : AdicSpace.{0}}

/-- The intersection of any family of finite étale images exists as a
finite étale open subspace. After base change, any chart mapping into
this locus on points factors through its base change. -/
theorem pruneChart (m : Y ⟶ X) (hX : X.IsLocallyNoetherianAnalytic)
    (hY : Y.IsLocallyNoetherianAnalytic) {ι : Type} {U : AnalyticEtale X}
    {V : ι → AnalyticEtale X} (f : ∀ i, V i ⟶ U) (hf : ∀ i, analyticFiniteEtale X (f i)) :
    ∃ (W : AnalyticEtale X) (j : W ⟶ U), Mono j ∧ analyticFiniteEtale X j ∧
      Function.Injective ((toAdic X).map j).hom.base ∧
      (Set.range ((toAdic X).map j).hom.base =
        ⋂ i, Set.range ((toAdic X).map (f i)).hom.base) ∧
      (∀ {T : AnalyticEtale X} (a : T ⟶ U), Set.range ((toAdic X).map a).hom.base ⊆
        Set.range ((toAdic X).map j).hom.base → ∃ b, b ≫ j = a) ∧
      (∀ {T : AnalyticEtale Y} (a : T ⟶ (baseChange m hY).obj U),
        Set.range ((toAdic Y).map a ≫ proj m hY U).hom.base ⊆
        Set.range ((toAdic X).map j).hom.base → ∃ b, b ≫ (baseChange m hY).map j = a) := by
  let R := ⋂ i, Set.range ((toAdic X).map (f i)).hom.base
  have hc : IsClopen R := imageClopen (U.etale.isLocallyNoetherianAnalytic_source hX)
    (fun i => (toAdic X).map (f i)) hf (fun i => etale_map hX (f i))
  let O : Opens ((toAdic X).obj U).obj := ⟨R, hc.isOpen⟩
  let r := ((toAdic X).obj U).ofRestrict O
  let W := AnalyticEtale.mk (r ≫ U.π) (U.etale.isOpenImmersion_comp r)
  let j : W ⟶ U := AnalyticEtale.homMk r rfl
  have hj : (toAdic X).map j = r := rfl
  have hm : Mono ((toAdic X).map j) := inferInstanceAs (Mono (((toAdic X).obj U).ofRestrict O))
  refine ⟨W, j, (toAdic X).mono_of_mono_map hm, cutOpen O hc.isClosed,
    r.hom.isOpenEmbedding.injective, range_ofRestrict _ O, ?_, ?_⟩
  · intro T a ha
    obtain ⟨b, hb⟩ := (exists_comp_ofRestrict_eq_iff O ((toAdic X).map a)).mpr
      (ha.trans (range_ofRestrict _ O).le)
    refine ⟨AnalyticEtale.homMk b (by
      change b ≫ r ≫ U.π = _
      rw [← Category.assoc, show b ≫ r = _ from hb, AnalyticEtale.w]), ?_⟩
    apply (toAdic X).map_injective
    rw [Functor.map_comp]
    exact hb
  · intro T a ha
    obtain ⟨b, hb⟩ := (exists_comp_ofRestrict_eq_iff O ((toAdic Y).map a ≫ proj m hY U)).mpr
      (ha.trans (range_ofRestrict _ O).le)
    let sq := mapSquare m hY j
    let k := sq.lift ((toAdic Y).map a) b hb.symm
    have hk : k ≫ (toAdic Y).map ((baseChange m hY).map j) = (toAdic Y).map a :=
      sq.lift_fst _ _ _
    refine ⟨AnalyticEtale.homMk k (by rw [← AnalyticEtale.w ((baseChange m hY).map j),
      ← Category.assoc, hk, AnalyticEtale.w]), ?_⟩
    apply (toAdic Y).map_injective
    rw [Functor.map_comp]
    exact hk

end

end Masullo.Foundations.PrismaticSite.AOmega.PullbackClosure
