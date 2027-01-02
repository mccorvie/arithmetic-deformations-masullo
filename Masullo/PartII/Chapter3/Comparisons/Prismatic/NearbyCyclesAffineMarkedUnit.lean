module

public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.FixedNaturalMarked
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericNatural

/-!
# The integral section on tilted marked tests

Complete II.3.8.4.1, p. 211. Use the same constant function on every tilted
spectrum before sheafification and derived reduction.
-/

public section
noncomputable section
namespace Masullo.ADIV.Interpolation.NearbyCycles.Descent.MarkedUnit

open CategoryTheory Category Limits Opposite HomologicalComplex CochainComplex
open TauCeti (DeltaRing Prism)
open Reflection LiftConstants GenericZero DerivedCategory PrimeComparison
attribute [local instance] HasDerivedCategory.standard ResidueFibre.enough
universe u

local notation "N" => ComplexShape.embeddingUpNat
local notation "Z" => ComplexShape.up ℤ

section
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
    (G : C ⥤ D) [G.Additive] {K L : CochainComplex.Plus C}

private theorem derive_map (t : K ⟶ L) :
    GenericUnit.derive G K ≫ (DerivedCategory.Plus.Q ⋙ G.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.ι).map t =
      Q.map ((G.mapHomologicalComplex Z).map t.hom) ≫ GenericUnit.derive G L := by
  have h := congrArg DerivedCategory.Plus.ι.map (G.rightDerivedFunctorPlusUnit.naturality t)
  rw [Functor.map_comp, Functor.map_comp] at h
  exact h.symm
end

section
open FixedNatural HomComplex
attribute [local implicit_reducible] mappingCocone
variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    (G : C ⥤ D) [G.Additive]
    {K L : CochainComplex C ℤ} (f : K ⟶ K) (g : L ⟶ L)
local notation "Gz" => G.mapHomologicalComplex Z

private theorem square_fst (x : K ⟶ L) (h : f ≫ x = x ≫ g) :
    (mappingCone.map f g x x h)⟦(-1 : ℤ)⟧' ≫ mappingCocone.fst g =
      mappingCocone.fst f ≫ x := by
  ext i
  change (mappingCone.map f g x x h).f (i + -1) ≫ (mappingCocone.fst g).f i =
    (mappingCocone.fst f).f i ≫ x.f i
  erw [mappingCone.ext_from_iff f i (i + -1) (by omega)]
  simp [mappingCocone.fst, Cochain.leftShift_v (n := 1) _ _ _ _ _ i _ (i + -1)
    (by omega), mappingCone.map]

private theorem fst_zero (φ : K ⟶ K) :
    (mappingCocone.fst φ).f 0 = (mappingCone.fst φ).val.v (-1) 0 (by omega) := by
  simp [mappingCocone.fst, Cochain.leftShift_v (n := 1) _ _ _ _ _ 0 _ (-1) (by omega)]

private theorem exchange_zero :
    ((mapCone G f).inv ≫ (Gz).map (mappingCocone.fst f)).f 0 =
      (mappingCocone.fst ((Gz).map f)).f 0 := by
  change ((mappingCone.mapHomologicalComplexIso f G).inv.f (-1) ≫ 𝟙 _) ≫
    G.map ((mappingCocone.fst f).f 0) = _
  erw [comp_id, fst_zero, fst_zero]
  change (mappingCone.mapHomologicalComplexXIso f G (-1)).inv ≫ _ = _
  rw [mappingCone.mapHomologicalComplexXIso_eq f G _ 0 (by omega),
    mappingCone.mapHomologicalComplexXIso'_inv, Preadditive.add_comp, assoc,
    assoc, ← G.map_comp, ← G.map_comp, mappingCone.inl_v_fst_v, mappingCone.inr_f_fst_v,
    G.map_id, G.map_zero]
  erw [comp_id, comp_zero, add_zero]

private theorem sections_ext [K.IsStrictlyGE 0] {A : D}
    {x y : ((single₀ D).obj A).extend N ⟶ (Gz).obj (mappingCocone f)}
    (h : (x ≫ (Gz).map (mappingCocone.fst f)).f 0 =
      (y ≫ (Gz).map (mappingCocone.fst f)).f 0) : x = y := by
  apply Hom.ext
  funext j
  by_cases hj : j = 0
  · subst j
    let l := (mappingCocone.inl f).v 0 0 (add_zero _)
    have t : (mappingCocone.fst f).f 0 ≫ l = 𝟙 _ := by
      have u := mappingCocone.id_X f 0 (-1) rfl
      rw [(isZero_of_isStrictlyGE K 0 (-1) (by omega)).eq_of_tgt
        ((mappingCocone.snd f).v 0 (-1) rfl) 0, zero_comp, add_zero] at u
      exact u
    have z := congrArg (· ≫ G.map l) h
    change (x.f 0 ≫ G.map ((mappingCocone.fst f).f 0)) ≫ G.map l =
      (y.f 0 ≫ G.map ((mappingCocone.fst f).f 0)) ≫ G.map l at z
    erw [assoc, assoc, ← G.map_comp, t, G.map_id, comp_id, comp_id] at z
    exact z
  · exact ((isZero_single_obj_X Z 0 A j hj).of_iso
      (Hom.isoApp (extendSingleIso N A 0 0 rfl) j)).eq_of_src _ _
end

section
open FixedNatural
variable {C : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
    (G : C ⥤ AddCommGrpCat.{u+1}) [G.Additive] {M : C} {g : M ⟶ M}
    {I : InjectiveResolution M} (v : InjectiveResolution.Hom I I g)
    {d : M ⟶ M} {A : C} (a : A ⟶ M)
local notation "H" => G.mapHomologicalComplex Z
local notation "U" => 𝟙 I.cochainComplex - v.hom'
local notation "S" => CategoryTheory.Functor.map (CochainComplex.singleFunctor C 0) d
local notation "V" => CategoryTheory.Functor.map (G.mapHomologicalComplex (ComplexShape.up ℕ)) v.hom
local notation "W" => extendMap (V) ComplexShape.embeddingUpNat

/-- The resolution comparison after composing with the augmentation.
The change of extension is recorded in degree zero. -/
@[expose] def ResolutionFormula (ha : a ≫ d = 0) (hd : d = 𝟙 M - g) : Prop :=
    ∃ (i : ((G.mapHomologicalComplex _).obj I.cocomplex).extend
          ComplexShape.embeddingUpNat ⟶ (H).obj I.cochainComplex)
      (k : (𝟙 _ - (W)) ≫ i = i ≫ (H).map (U))
      (l : (S) ≫ I.ι' = I.ι' ≫ (U)),
      i.f 0 = (((G.mapHomologicalComplex _).obj I.cocomplex).extendXIso
          ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl).hom ≫
        G.map (I.cochainComplexXIso 0 0 rfl).inv ∧
      (compute G v a ha hd).hom ≫
          (DerivedCategory.Plus.Q ⋙ G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).map
            (ObjectProperty.homMk
              ((mappingCone.map (S) (U) I.ι' I.ι' l)⟦(-1 : ℤ)⟧') :
              ResidueFibre.fibre (ShortComplex.mk a d ha) ⟶ resolved v) =
        Q.map ((mappingCone.map _ _ i i k)⟦(-1 : ℤ)⟧' ≫ (mapCone G (U)).inv) ≫
          DerivedCategory.Plus.ι.map (G.rightDerivedFunctorPlusUnit.app (resolved v))

/-- The section of an invariant integer cocycle is induced from the
identity using the trivial homotopy. -/
@[expose] def SectionFormula : Prop :=
  ∀ {K : CochainComplex AddCommGrpCat.{u+1} ℕ} {a : K ⟶ K}
    {x : (single₀ _).obj integers.{u} ⟶ K} (h : x ≫ a = x),
    sectionOf h = Q.map (mappingCocone.lift
      (𝟙 _ - extendMap (𝟙 ((single₀ _).obj integers.{u})) ComplexShape.embeddingUpNat)
      (𝟙 _) 0 (by rw [extendMap_id, sub_self]; simp)) ≫
      induced (show 𝟙 _ ≫ x = x ≫ a from (id_comp x).trans h.symm)

local notation "L" => CategoryTheory.Functor.obj (G.mapHomologicalComplex
  (ComplexShape.up ℕ)) I.cocomplex

private theorem representative (hs : SectionFormula.{u})
    {K : CochainComplex AddCommGrpCat.{u+1} ℕ} {b : K ⟶ K}
    {x : (single₀ _).obj integers.{u} ⟶ K} (h : x ≫ b = x) :
    ∃ y : ((single₀ _).obj integers.{u}).extend N ⟶ mappingCocone (𝟙 _ - extendMap b N),
      sectionOf h = Q.map y ∧ y ≫ mappingCocone.fst _ = extendMap x N := by
  erw [hs h, induced, ← Q.map_comp]
  refine ⟨_, rfl, ?_⟩
  erw [assoc, FiniteFixed.fibreMap, square_fst, ← assoc, mappingCocone.lift_fst, id_comp]

private theorem first_component {x : (single₀ _).obj integers.{u} ⟶ (L)}
    {y : ((single₀ _).obj integers.{u}).extend N ⟶ mappingCocone (𝟙 _ - (W))}
    (hy : y ≫ mappingCocone.fst _ = extendMap x N)
    (i : (L).extend N ⟶ (H).obj I.cochainComplex)
    (k : (𝟙 _ - (W)) ≫ i = i ≫ (H).map (U))
    (hi : i.f 0 = ((L).extendXIso N (i := 0) (i' := 0) rfl).hom ≫
        G.map (I.cochainComplexXIso 0 0 rfl).inv) :
    ((y ≫ (mappingCone.map _ _ i i k)⟦(-1 : ℤ)⟧' ≫ (mapCone G (U)).inv) ≫
      (H).map (mappingCocone.fst (U))).f 0 =
      (GenericNatural.integers.extendXIso N (i := 0) (i' := 0) rfl).hom ≫ x.f 0 ≫
        G.map (I.cochainComplexXIso 0 0 rfl).inv := by
  erw [assoc, assoc, comp_f, comp_f, exchange_zero,
    ← comp_f, square_fst, ← comp_f, ← assoc, hy, comp_f, hi,
    extendMap_f _ N (i := 0) (i' := 0) rfl, assoc, assoc, Iso.inv_hom_id_assoc]
  rfl

local notation "D" => DerivedCategory.Plus.Q ⋙ G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι

private theorem resolved_eq (ha : a ≫ d = 0) (hd : d = 𝟙 M - g)
    (hr : ResolutionFormula G v a ha hd) (hs : SectionFormula.{u})
    (c : GenericNatural.integers.extend N ⟶ (H).obj ((CochainComplex.singleFunctor C 0).obj A))
    {x : (single₀ _).obj integers.{u} ⟶ (L)} (hx : x ≫ (V) = x)
    (h : c.f 0 ≫ G.map (singleObjXSelf Z 0 A).hom ≫ G.map a ≫ G.map (I.ι.f 0) =
      (GenericNatural.integers.extendXIso N (i := 0) (i' := 0) rfl).hom ≫ x.f 0) :
    (Q.map c ≫ GenericUnit.derive G (ResidueFibre.source (ShortComplex.mk a d ha))) ≫
      (D).map (ResidueFibre.comparison (ShortComplex.mk a d ha)) =
        sectionOf hx ≫ (compute G v a ha hd).hom := by
  obtain ⟨i, k, l, hi, hc⟩ := hr
  obtain ⟨y, hy, hyf⟩ := representative hs hx
  let t : ResidueFibre.fibre (ShortComplex.mk a d ha) ⟶ resolved v :=
    ObjectProperty.homMk ((mappingCone.map (S) (U) I.ι' I.ι' l)⟦(-1 : ℤ)⟧')
  have ht : IsIso (DerivedCategory.Plus.Q.map t) := by
    have : IsIso (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map t)) :=
      (isIso_Q_map_iff_quasiIso C _).mpr
        (BaseOpen.quasiIso_cocone (S) (U) I.ι' l inferInstance)
    exact isIso_of_reflects_iso _ DerivedCategory.Plus.ι
  have htD : IsIso ((D).map t) := inferInstanceAs
    (IsIso ((G.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).map
      (DerivedCategory.Plus.Q.map t)))
  apply (cancel_mono ((D).map t)).mp
  let s := ResidueFibre.comparison (ShortComplex.mk a d ha)
  erw [assoc, assoc (sectionOf hx), hc, hy, ← assoc (Q.map y), ← Q.map_comp, ← (D).map_comp s t,
    assoc, derive_map G (s ≫ t), ← assoc, ← Q.map_comp]
  refine congrArg (fun z ↦ Q.map z ≫ GenericUnit.derive G (resolved v)) ?_
  refine sections_ext G (U) (A := integers.{u}) ?_
  erw [first_component G v hyf i k hi, assoc, ← Functor.map_comp]
  have j : (s ≫ t).hom ≫ mappingCocone.fst (U) =
      (CochainComplex.singleFunctor C 0).map a ≫ I.ι' := by
    change (ResidueFibre.into ((ShortComplex.mk a d ha).map (CochainComplex.singleFunctor C 0)) ≫
      (mappingCone.map (S) (U) I.ι' I.ι' l)⟦(-1 : ℤ)⟧') ≫ _ = _
    erw [assoc, square_fst, ← assoc, ResidueFibre.into_fst]
    rfl
  erw [j, comp_f, Functor.mapHomologicalComplex_map_f, comp_f, InjectiveResolution.ι'_f_zero,
    single_map_f_self Z 0 a, assoc, assoc,
    Iso.inv_hom_id_assoc, G.map_comp, G.map_comp, G.map_comp]
  erw [← assoc _ (x.f 0), ← h, assoc, assoc, assoc]
  rfl

end

variable {p : Nat.Primes} [Fact p.val.Prime] {T : Type u} [CommRing T] [DeltaRing p.val T]
    {H : Ideal T} {R : CommAlgCat.{u} (T ⧸ H)} {e : T}
local notation "J" => testTopology p R
local notation "G" => ResidueFibre.sections p R
local notation "Δ" => ResidueFibre.sheafSequence p R e
local notation "𝒯" => (ObjectProperty.FullSubcategory (tests p R))ᵒᵖᵒᵖ
local notation "F" => ShortComplex.X₁ (integralSequence p R e)
local notation "Collected" => collect ((F) ⋙ single₀ _)

variable (p R e)

/-- The family of constant functions on the tilted tests. -/
@[expose] def family : (Functor.const 𝒯).obj FixedNatural.integers.{u} ⟶ F where
  app i := AddCommGrpCat.ofHom (LocallyConstant.constAddMonoidHom
    (X := PrimeSpectrum ((Sharp.tilt p R e).obj i.unop.unop)))
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro z
    rfl

private def collected :
    ((Functor.const 𝒯).mapHomologicalComplex Z).obj (GenericNatural.integers.extend N) ⟶ Collected where
  f i := {
    app := fun X ↦ (extendMap ((single₀ _).map ((family p R e).app X)) N).f i
    naturality := by
      intro X Y f
      have h := (family p R e).naturality f
      change 𝟙 _ ≫ (family p R e).app Y = _ at h
      rw [id_comp] at h
      change 𝟙 _ ≫ (extendMap ((single₀ _).map ((family p R e).app Y)) N).f i = _ ≫ _
      erw [id_comp, h, Functor.map_comp, extendMap_comp, comp_f]
      rfl }
  comm' i j _ := NatTrans.ext (funext fun X ↦
    (extendMap ((single₀ _).map ((family p R e).app X)) N).comm i j)

private def cycle : GenericNatural.integers.extend N ⟶
    ((G).mapHomologicalComplex Z).obj (ResidueFibre.source Δ).obj :=
  GenericUnit.assemble p R (collected p R e ≫ (NatTrans.mapHomologicalComplex
      (sheafificationAdjunction J AddCommGrpCat.{u+1}).unit Z).app Collected ≫
    ((sheafToPresheaf J AddCommGrpCat.{u+1}).mapHomologicalComplex Z).map (sourceIso p R e).hom)

/-- The integral section of the derived tilted constants. -/
def unit : FixedNatural.scalar.{u} ⟶ ResidueFibre.constants p R e :=
  Q.map (cycle p R e) ≫ GenericUnit.derive G (ResidueFibre.source Δ)

variable {p R e}

private theorem collected_lift (he : H = Ideal.span {e}) :
    collected p R e ≫ collectMap (Functor.whiskerLeft (unopUnop _)
      (genericLift he)) = GenericNatural.testOne p R := by
  apply Hom.ext
  funext i
  apply NatTrans.ext
  funext X
  have h := congrArg (fun f ↦ (extendMap f N).f i) (genericLift_const he X.unop.unop)
  erw [extendMap_comp, comp_f] at h
  refine h.trans ?_
  change _ = (𝟙 _ ≫ extendMap (𝟙 _ ≫ _ ≫ _) N).f i
  rw [id_comp, id_comp]
  rfl

private theorem cycle_lift (he : H = Ideal.span {e}) :
    cycle p R e ≫ ((G).mapHomologicalComplex Z).map (GenericZero.comparison (p := p) (R := R) he).hom =
      GenericNatural.markedCycle p R := by
  let f := collectMap (Functor.whiskerLeft (unopUnop _) (genericLift (p := p) (R := R) he))
  let t := GenericZero.comparison (p := p) (R := R) he
  have k : (sourceIso p R e).hom ≫ t.hom =
      ((presheafToSheaf J AddCommGrpCat.{u+1}).mapHomologicalComplex Z).map f :=
    Iso.hom_inv_id_assoc _ _
  have h : (collected p R e ≫ (NatTrans.mapHomologicalComplex
      (sheafificationAdjunction J AddCommGrpCat.{u+1}).unit Z).app Collected ≫
      ((sheafToPresheaf J AddCommGrpCat.{u+1}).mapHomologicalComplex Z).map (sourceIso p R e).hom) ≫
        ((sheafToPresheaf J AddCommGrpCat.{u+1}).mapHomologicalComplex Z).map t.hom =
      GenericNatural.testOne p R ≫ (NatTrans.mapHomologicalComplex
      (sheafificationAdjunction J AddCommGrpCat.{u+1}).unit Z).app (presheaves p R) := by
    erw [assoc, assoc, ← Functor.map_comp, k, ← (NatTrans.mapHomologicalComplex
      (sheafificationAdjunction J AddCommGrpCat.{u+1}).unit Z).naturality f, ← assoc, collected_lift]
    rfl
  apply Hom.ext
  funext i
  apply limit.hom_ext
  intro X
  erw [comp_f, assoc, limMap_π (t.hom.f i).hom, ← assoc,
    cycle, GenericUnit.assemble, limit.lift_π, GenericNatural.markedCycle,
    GenericUnit.assemble, limit.lift_π]
  exact NatTrans.congr_app (congrArg (fun a ↦ a.f i) h) X

/-- The generic lift takes the integral section to the marked étale unit. -/
theorem unit_lift (he : H = Ideal.span {e}) :
    unit p R e ≫ GenericZero.lift he = GenericNatural.markedOne p R := by
  erw [unit, assoc, derive_map G (GenericZero.comparison (p := p) (R := R) he),
    ← assoc, ← Q.map_comp, cycle_lift]
  rfl

variable (p R e) in
/-- Degree-zero computation for collection of a single presheaf. -/
@[expose] def Collection : Prop :=
  ∀ i, ((collectSingle F).hom.f 0).app i ≫ (singleObjXSelf Z 0 F).hom.app i =
    (((single₀ _).obj ((F).obj i)).extendXIso N (i := 0) (i' := 0) rfl).hom

private theorem cycle_zero (hc : Collection p R e) (i : 𝒯) :
    (cycle p R e).f 0 ≫ (G).map (singleObjXSelf Z 0 (Δ).X₁).hom ≫
      limit.π (Δ).X₁.obj i =
        (GenericNatural.integers.extendXIso N (i := 0) (i' := 0) rfl).hom ≫
          (family p R e).app i ≫ ((sheafificationAdjunction J AddCommGrpCat.{u+1}).unit.app F).app i := by
  have h : (sourceIso p R e).hom.f 0 ≫ (singleObjXSelf Z 0 (Δ).X₁).hom =
      (presheafToSheaf J AddCommGrpCat.{u+1}).map
        ((collectSingle F).hom.f 0 ≫ (singleObjXSelf Z 0 F).hom) := by
    erw [sourceIso_hom, comp_f, singleMapHomologicalComplex_hom_app_self,
      assoc, assoc, Iso.inv_hom_id, comp_id, Functor.map_comp]
    rfl
  let x := (collectSingle F).hom.f 0 ≫ (singleObjXSelf Z 0 F).hom
  erw [limMap_π (singleObjXSelf Z 0 (Δ).X₁).hom.hom, ← assoc, cycle,
    GenericUnit.assemble, limit.lift_π, comp_f, comp_f, NatTrans.comp_app,
    NatTrans.comp_app, assoc, assoc]
  change _ ≫ ((sheafificationAdjunction J AddCommGrpCat.{u+1}).unit.app ((Collected).X 0)).app i ≫
    ((sourceIso p R e).hom.f 0).hom.app i ≫
    (singleObjXSelf Z 0 (Δ).X₁).hom.hom.app i = _
  have k := congrArg (fun g ↦ g.hom.app i) h
  erw [k, ← NatTrans.comp_app, ← (sheafificationAdjunction J AddCommGrpCat.{u+1}).unit.naturality x,
    NatTrans.comp_app, ← assoc]
  change ((extendMap ((single₀ _).map ((family p R e).app i)) N).f 0 ≫ x.app i) ≫ _ = _
  erw [extendMap_f _ N (i := 0) (i' := 0) rfl, single₀_map_f_zero, show x.app i = _ from hc i,
    assoc, assoc, assoc, Iso.inv_hom_id_assoc]
  rfl

private theorem lift_family (i : 𝒯) :
    (family p R e).app i ≫ (integralSequence p R e).f.app i =
      FixedNatural.one ((laurentDiagram p R e ⋙ completion p.val).obj i) := by
  apply ConcreteCategory.hom_ext
  intro z
  let A := (laurentDiagram p R e).obj i
  let h := first_lifting p.val A
  let a := scalar ((completion p.val).obj A)
  refine congrArg ULift.up ((specification h a (LocallyConstant.const _ z)).unique
    ?_ h.surj h.radical)
  intro x
  exact ⟨1, by rw [map_one]; exact x.isPrime.one_notMem, rfl⟩

variable (W : FixedNatural.Model p R e)

local notation "M" => FixedRecovery.coefficients p R e
local notation "X" => laurentDiagram p R e ⋙ completion p.val
local notation "L" => CategoryTheory.Functor.obj (CategoryTheory.Functor.mapHomologicalComplex
  G (ComplexShape.up ℕ)) W.I.cocomplex

private theorem resolution_zero (hc : Collection p R e)
    (x : (single₀ _).obj FixedNatural.integers.{u} ⟶ (L))
    (hx : ∀ i, x.f 0 ≫ limit.π (W.I.cocomplex.X 0).obj i =
      FixedNatural.one ((X).obj i) ≫ ((FixedRecovery.unit J M W.I).f 0).app i) :
    (cycle p R e).f 0 ≫ (G).map (singleObjXSelf Z 0 (Δ).X₁).hom ≫
      (G).map (Δ).f ≫ (G).map (W.I.ι.f 0) =
        (GenericNatural.integers.extendXIso N (i := 0) (i' := 0) rfl).hom ≫ x.f 0 := by
  apply limit.hom_ext
  intro i
  let adj := sheafificationAdjunction J AddCommGrpCat.{u+1}
  have h : (integralSequence p R e).f.app i ≫ (adj.unit.app M).app i =
      (adj.unit.app F).app i ≫ (Δ).f.hom.app i :=
    NatTrans.congr_app (adj.unit.naturality (integralSequence p R e).f) i
  erw [assoc, assoc, assoc, limMap_π (W.I.ι.f 0).hom, ← assoc ((G).map (Δ).f),
    limMap_π (Δ).f.hom, assoc _ (x.f 0), hx i, FixedRecovery.unit_zero, NatTrans.comp_app]
  have t := cycle_zero hc i
  erw [assoc (limit.π (Δ).X₁.obj i), ← assoc _ (limit.π (Δ).X₁.obj i),
    ← assoc ((cycle p R e).f 0), t, assoc, assoc, ← assoc ((adj.unit.app F).app i), ← h,
    assoc ((integralSequence p R e).f.app i), ← assoc ((family p R e).app i), lift_family]
  rfl

/-- The computation of the cone comparison on the specified resolution. -/
@[expose] def RealizationFormula : Prop :=
  ResolutionFormula G W.v (d := (Δ).g) (Δ).f (Δ).zero (by
    change (presheafToSheaf J AddCommGrpCat.{u+1}).map (𝟙 M - FixedNatural.operator p R e) =
      𝟙 _ - (presheafToSheaf J AddCommGrpCat.{u+1}).map (FixedNatural.operator p R e)
    erw [Functor.map_sub, CategoryTheory.Functor.map_id])

/-- The restriction to the integral Frobenius fibre is represented by
the resolution unit on the same constant functions. -/
theorem unit_restriction (hc : Collection p R e) (hr : RealizationFormula W)
    (hs : SectionFormula.{u}) :
    unit p R e ≫ ResidueFibre.restriction p R e = FixedNatural.markedOne W := by
  obtain ⟨x, hx, hm, h⟩ := FixedNatural.markedOne_rep W
  rw [hm]
  exact resolved_eq G W.v (Δ).f (Δ).zero _ hr hs (cycle p R e) hx (resolution_zero W hc x h)

section
variable (P : Prism p.val T) (A : CommAlgCat.{u} (T ⧸ P.ideal))
local notation:max "red" r:arg => FiniteFixed.derivedReduction ((Subtype.val p) ^ r)

/-- At each precision the specified tilted unit is the reduction of the
single integral section. -/
theorem constantsOne_eq (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (r : ℕ) :
    GenericNatural.constantsOne P A he hp r = (red r).map (unit p A e) := by
  have := GenericZero.lift_pow (B := A) P he hp r
  apply (cancel_mono ((red r).map (GenericZero.lift (p := p) (R := A) he))).mp
  erw [GenericNatural.constantsOne_lift, ← Functor.map_comp, unit_lift]
  rfl

/-- Paper: Complete II.3.8.4.1, p. 211. The marked unit equation in the
affine comparison, for any resolution and any precision. -/
theorem hmark (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (r : ℕ)
    (Y : FixedNatural.Model p A e) (hc : Collection p A e) (hr : RealizationFormula Y)
    (hs : SectionFormula.{u}) :
    GenericNatural.constantsOne P A he hp r ≫ (red r).map (ResidueFibre.restriction p A e) =
      (red r).map (FixedNatural.markedOne Y) := by
  erw [constantsOne_eq, ← Functor.map_comp, unit_restriction Y hc hr hs]

/-- Integral compatibility with the fixed comparison for any chosen resolution. -/
theorem unit_restriction_eq (Y : FixedNatural.Model p A e) :
    unit p A e ≫ ResidueFibre.restriction p A e = FixedNatural.markedOne Y := by
  apply unit_restriction Y
  · exact collectSingle_zero _
  · unfold RealizationFormula
    exact FixedNatural.compute_map _ _ _ _ _
  · exact fun h ↦ FixedNatural.sectionOf_trivial_eq h

/-- Paper: Complete II.3.8.4.1, p. 211. Compatibility of the two marked units. -/
theorem constantsOne_restriction (he : P.ideal = Ideal.span {e})
    (hp : Function.Bijective (DeltaRing.frobenius p.val T)) (r : ℕ)
    (Y : FixedNatural.Model p A e) :
    GenericNatural.constantsOne P A he hp r ≫ (red r).map (ResidueFibre.restriction p A e) =
      (red r).map (FixedNatural.markedOne Y) := by
  erw [constantsOne_eq, ← Functor.map_comp, unit_restriction_eq P A Y]
end

end Masullo.ADIV.Interpolation.NearbyCycles.Descent.MarkedUnit
