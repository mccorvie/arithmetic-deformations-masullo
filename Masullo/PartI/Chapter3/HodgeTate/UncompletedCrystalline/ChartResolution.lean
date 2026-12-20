module

public import Masullo.PartI.Chapter2.Globalisation.ThreeValues

import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.ChartResolution_Imports

/-! # Comparing a diagram with injective resolutions on charts

The local cohomological bound suffices for a bounded below model, even
when the input complex is unbounded. To compare cones on charts, first
lift the map between resolutions up to homotopy on presheaves, then
check it is a homotopy equivalence after sheafification.
-/

noncomputable section
namespace Masullo.Complete.UncompletedCrystalline.ChartResolution

open CategoryTheory Limits Opposite Masullo.ADII Masullo.ADII.Hab Masullo.Complete.Globalisation
open DerivedCategory CochainComplex
attribute [local instance] HasDerivedCategory.standard

local notation "ModH" => (ModuleCat Habiro : Type 1)
local notation "upZ" => ComplexShape.up ℤ
local notation "Cx" => (CochainComplex (ModuleCat Habiro) ℤ : Type 1)

variable {C : Type*} [Category.{0} C]

/-- Read a presheaf of complexes as a complex of presheaves, degree by degree. -/
private def diagram :
    (Cᵒᵖ ⥤ Cx) ⥤ CochainComplex (Cᵒᵖ ⥤ ModH) ℤ where
  obj F := {
    X := termPresheaf F
    d := fun i j => Functor.whiskerLeft F (HomologicalComplex.dNatTrans _ _ i j)
    shape := fun i j h => NatTrans.ext (funext fun U => (F.obj U).shape i j h)
    d_comp_d' := fun i j k _ _ => NatTrans.ext (funext fun U => (F.obj U).d_comp_d i j k) }
  map f := {
    f := fun i => Functor.whiskerRight f (HomologicalComplex.eval _ _ i)
    comm' := fun i j _ => NatTrans.ext (funext fun U => (f.app U).comm i j) }
  map_id _ := by rfl
  map_comp _ _ := by rfl

/-- Compare the two ways of computing homology in a diagram. -/
private def diagramHomologyIso (F : Cᵒᵖ ⥤ Cx) (n : ℤ) :
    (F ⋙ HomologicalComplex.homologyFunctor ModH upZ n) ≅
      (diagram.obj F).homology n :=
  NatIso.ofComponents
    (fun U => ((diagram.obj F).sc n).mapHomologyIso ((evaluation _ ModH).obj U))
    (fun {X Y} f => by
      let short := (diagram.obj F).sc n
      let t := (evaluation _ ModH).map f
      change ShortComplex.homologyMap (short.mapNatTrans t) ≫
        (short.mapHomologyIso ((evaluation _ ModH).obj Y)).hom =
        (short.mapHomologyIso ((evaluation _ ModH).obj X)).hom ≫ t.app short.homology
      rw [ShortComplex.homologyMap_mapNatTrans, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id])

private theorem localQuasiIso_iff_sheafify (J : GrothendieckTopology C)
    [HasSheafify J ModH] {F G : Cᵒᵖ ⥤ Cx} (f : F ⟶ G) :
    IsLocalQuasiIso J f ↔ QuasiIso
      (((presheafToSheaf J ModH).mapHomologicalComplex upZ).map
        (diagram.map f)) := by
  simp only [IsLocalQuasiIso]
  rw [quasiIso_iff]
  apply forall_congr'
  intro n
  rw [GrothendieckTopology.W_iff, quasiIsoAt_iff, ShortComplex.quasiIso_iff]
  let a := presheafToSheaf J ModH
  let H := HomologicalComplex.homologyFunctor ModH upZ n
  let sc := HomologicalComplex.shortComplexFunctor (Cᵒᵖ ⥤ ModH) upZ n
  let φ := sc.map (diagram.map f)
  have hn : (Functor.whiskerRight f H) ≫ (diagramHomologyIso G n).hom =
      (diagramHomologyIso F n).hom ≫ ShortComplex.homologyMap φ := by
    apply NatTrans.ext
    funext U
    exact ShortComplex.mapHomologyIso_hom_naturality φ ((evaluation _ ModH).obj U)
  change IsIso (a.map (Functor.whiskerRight f H)) ↔
    IsIso (ShortComplex.homologyMap (a.mapShortComplex.map φ))
  rw [← isIso_comp_right_iff _ (a.map (diagramHomologyIso G n).hom),
    ← a.map_comp, hn, a.map_comp, isIso_comp_left_iff,
    ← isIso_comp_right_iff (ShortComplex.homologyMap (a.mapShortComplex.map φ))
      (((diagram.obj G).sc n).mapHomologyIso a).hom,
    ShortComplex.mapHomologyIso_hom_naturality, isIso_comp_left_iff]

local notation "S(" J ")" => Functor.mapHomologicalComplex (presheafToSheaf J ModH) upZ

private theorem from_resolution (J : GrothendieckTopology C) [HasSheafify J ModH]
    (F : Cᵒᵖ ⥤ Cx) (I : CochainComplex (Sheaf J ModH) ℤ)
    (j : (S(J)).obj (diagram.obj F) ⟶ I) (hj : QuasiIso j)
    (hI : ∀ n, Injective (I.X n)) (m : ℤ) (hge : I.IsStrictlyGE m) :
    ∃ M : HyperModel J F, Mono j →
      ∀ n, Mono ((presheafToSheaf J ModH).map ((diagram.map M.unit).f n)) := by
  let P := diagram.obj F
  let S := presheafToSheaf J ModH
  let R := (sheafToPresheaf J ModH).mapHomologicalComplex upZ
  let A := (sheafificationAdjunction J ModH).mapHomologicalComplexAdjunction upZ
  let f := A.homEquiv P I j
  let B := HomologicalComplex.complexOfFunctorsToFunctorToComplex
      (T := Cᵒᵖ) (V := ModH) (c := upZ)
  let u : F ⟶ B.obj (R.obj I) := B.map f
  have hc : IsIso (A.counit.app I) := by
    refine @HomologicalComplex.Hom.isIso_of_components _ _ _ _ _ _ _ _ (fun n => ?_)
    exact inferInstanceAs (IsIso ((sheafificationAdjunction J ModH).counit.app (I.X n)))
  have hf : (S.mapHomologicalComplex upZ).map f ≫ A.counit.app I = j :=
    (A.homEquiv_counit P I f).symm.trans ((A.homEquiv P I).symm_apply_apply j)
  refine ⟨⟨B.obj (R.obj I), fun n => (I.X n).property, hI, ⟨m, fun n hn U => ?_⟩, u, ?_⟩, ?_⟩
  · exact ((evaluation _ ModH).obj U).map_isZero
      ((sheafToPresheaf J ModH).map_isZero (I.isZero_of_isStrictlyGE m n hn))
  · apply (localQuasiIso_iff_sheafify J u).mpr
    change QuasiIso ((S.mapHomologicalComplex upZ).map f)
    rw [← quasiIso_iff_comp_right _ (A.counit.app I), hf]
    exact hj
  · intro hmono n
    change Mono (((S(J)).map f).f n)
    have he := HomologicalComplex.congr_hom hf n
    have := ((HomologicalComplex.eval _ _ n).map_mono j)
    exact mono_of_mono_fac he

/-- Resolve a termwise bounded diagram with a monomorphism after sheafification. -/
public theorem resolve_mono (J : GrothendieckTopology C) [HasSheafify J ModH]
    [EnoughInjectives (Sheaf J ModH)] (F : Cᵒᵖ ⥤ Cx) (m : ℤ)
    (h : ∀ n < m, ∀ x, IsZero ((F.obj x).X n)) :
    ∃ M : HyperModel J F, ∀ n, Mono ((presheafToSheaf J ModH).map
      (Functor.whiskerRight M.unit (HomologicalComplex.eval _ _ n))) := by
  let K : CochainComplex (Sheaf J ModH) ℤ := (S(J)).obj (diagram.obj F)
  have : K.IsStrictlyGE m := (K.isStrictlyGE_iff _).mpr fun n hn =>
    (presheafToSheaf J ModH).map_isZero
      ((Functor.isZero_iff ((diagram.obj F).X n)).mpr (h n hn))
  obtain ⟨I, j, hm, hj, hI, hge⟩ :=
    Plus.modelCategoryQuillen.exists_mono_quasiIso_injective K (m - 1) m
  obtain ⟨M, hM⟩ := from_resolution J F I j hj hI _ hge
  exact ⟨M, hM hm⟩

/-- Resolve after truncation at a lower bound on the sheaves of cohomology. -/
public theorem resolve (J : GrothendieckTopology C) [HasSheafify J ModH]
    [EnoughInjectives (Sheaf J ModH)] (F : Cᵒᵖ ⥤ Cx) (m : ℤ)
    (h : ∀ n < m, J.W (0 : homologyPresheaf F n ⟶ homologyPresheaf F n)) :
    Nonempty (HyperModel J F) := by
  let P := diagram.obj F
  let S := presheafToSheaf J ModH
  let K : CochainComplex (Sheaf J ModH) ℤ := (S.mapHomologicalComplex upZ).obj P
  have hK : K.IsGE m := by
    rw [CochainComplex.isGE_iff]
    intro n hn
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    have hi := (GrothendieckTopology.W_iff _ _).mp (h n hn)
    have hz : IsZero (S.obj (homologyPresheaf F n)) := by
      rw [Functor.map_zero] at hi
      exact ((isIsoZero_iff_source_target_isZero _ _).mp hi).1
    exact hz.of_iso (((P.sc n).mapHomologyIso S) ≪≫ S.mapIso (diagramHomologyIso F n).symm)
  have := (K.quasiIso_πTruncGE_iff m).mpr hK
  obtain ⟨I, i, hi, hI, hge⟩ :=
    Plus.modelCategoryQuillen.exists_quasiIso_injective (K.truncGE m) m
  let j := K.πTruncGE m ≫ i
  exact ⟨(from_resolution J F I j (by dsimp only [j]; infer_instance) hI m hge).choose⟩

section Compare

variable {J : GrothendieckTopology C} [HasSheafify J ModH] {P F : Cᵒᵖ ⥤ Cx}

private theorem sheaf_injective (M : HyperModel J P) :
    CochainComplex.IsKInjective ((S(J)).obj (diagram.obj M.val)) := by
  let K := diagram.obj M.val
  let L := presheafToSheaf J ModH
  let I : CochainComplex (Sheaf J ModH) ℤ := (S(J)).obj K
  obtain ⟨m, hm⟩ := M.bounded
  have (n : ℤ) : Injective (I.X n) :=
    Injective.of_iso (asIso ((sheafificationAdjunction J ModH).counit.app
      ⟨_, M.isSheaf n⟩)).symm (M.injective n)
  have : I.IsStrictlyGE m := (I.isStrictlyGE_iff m).mpr fun n hn =>
    L.map_isZero ((Functor.isZero_iff (K.X n)).mpr (hm n hn))
  exact isKInjective_of_injective I m

private theorem presheaf_injective (M : HyperModel J P) : (diagram.obj M.val).IsKInjective := by
  have := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (sheafificationAdjunction J ModH)
  let K := diagram.obj M.val
  obtain ⟨m, hm⟩ := M.bounded
  have (n : ℤ) : Injective (K.X n) :=
    (sheafToPresheaf J ModH).injective_obj_of_injective (M.injective n)
  have : K.IsStrictlyGE m := (K.isStrictlyGE_iff m).mpr fun n hn =>
    (Functor.isZero_iff (K.X n)).mpr (hm n hn)
  exact isKInjective_of_injective K m

private theorem invert_unit (M : HyperModel J P) :
    IsIso ((NatTrans.mapHomologicalComplex (sheafificationAdjunction J ModH).unit upZ).app
      (diagram.obj M.val)) := by
  apply +allowSynthFailures HomologicalComplex.Hom.isIso_of_components
  intro n
  exact isIso_toSheafify _ (M.isSheaf n)

private theorem reflect (M : HyperModel J P) (N : HyperModel J F)
    (g : diagram.obj M.val ⟶ diagram.obj N.val)
    (hq : QuasiIso ((S(J)).map g)) : QuasiIso g := by
  let R := sheafToPresheaf J ModH
  let u := NatTrans.mapHomologicalComplex (sheafificationAdjunction J ModH).unit upZ
  have := sheaf_injective M
  have := sheaf_injective N
  obtain ⟨e, he⟩ := (IsKInjective.quasiIso_iff _).mp hq
  have := invert_unit M
  have := invert_unit N
  have eq : g ≫ u.app (diagram.obj N.val) = u.app (diagram.obj M.val) ≫
      (R.mapHomologicalComplex upZ).map ((S(J)).map g) := u.naturality g
  rw [← quasiIso_iff_comp_right g (u.app (diagram.obj N.val)), eq, quasiIso_iff_comp_left]
  change QuasiIso ((R.mapHomologicalComplex upZ).map ((S(J)).map g))
  rw [← he]
  exact (R.mapHomotopyEquiv e).quasiIso_hom

private theorem compare (M : HyperModel J P) (N : HyperModel J F) (b : F ⟶ M.val)
    (hb : ∀ x, QuasiIso (b.app x)) :
    ∃ f : M.val ⟶ N.val, QuasiIso (diagram.map f) ∧
      Nonempty (Homotopy (diagram.map (b ≫ f)) (diagram.map N.unit)) := by
  have := presheaf_injective N
  have hb' : QuasiIso (diagram.map b) := (HomologicalComplex.quasiIso_iff_evaluation _).mpr hb
  obtain ⟨g, ⟨hg⟩⟩ := (IsKInjective.exists_factorization_of_quasiIso
    (diagram.map b) (diagram.map N.unit)).1
  refine ⟨HomologicalComplex.complexOfFunctorsToFunctorToComplex.map g, ?_, ⟨hg⟩⟩
  let L := presheafToSheaf J ModH
  have hq : QuasiIso ((S(J)).map g) := by
    have h₀ : QuasiIso ((S(J)).map (diagram.map b)) :=
      HomologicalComplex.quasiIso_map_of_preservesHomology _ L
    rw [← quasiIso_iff_comp_left ((S(J)).map (diagram.map b)), ← Functor.map_comp,
      ← isIso_Q_map_iff_quasiIso (Sheaf J ModH), Q_map_eq_of_homotopy _ (L.mapHomotopy hg)]
    exact (isIso_Q_map_iff_quasiIso _ _).mpr ((localQuasiIso_iff_sheafify J _).mp N.isLocal)
  exact reflect M N g hq

/-- A monic local resolution admits a strict comparison under the input
with any bounded below injective resolution. -/
public theorem factor_mono (t : P ⟶ F) (ht : IsLocalQuasiIso J t)
    (hm : ∀ n, Mono ((presheafToSheaf J ModH).map
      (Functor.whiskerRight t (HomologicalComplex.eval _ _ n)))) (N : HyperModel J P) :
    ∃ f : F ⟶ N.val, t ≫ f = N.unit := by
  let R := (sheafToPresheaf J ModH).mapHomologicalComplex upZ
  let u := NatTrans.mapHomologicalComplex (sheafificationAdjunction J ModH).unit upZ
  let a := (S(J)).map (diagram.map t)
  let b := (S(J)).map (diagram.map N.unit)
  have ha : QuasiIso a := (localQuasiIso_iff_sheafify J _).mp ht
  have hma (n : ℤ) : Mono (a.f n) := hm n
  have hi (n : ℤ) : Injective (((S(J)).obj (diagram.obj N.val)).X n) :=
    Injective.of_iso (asIso ((sheafificationAdjunction J ModH).counit.app
      ⟨_, N.isSheaf n⟩)).symm (N.injective n)
  have := sheaf_injective N
  obtain ⟨k, hk⟩ := (IsKInjective.exists_factorization_of_quasiIso a b).2
  have := invert_unit N
  let g : diagram.obj F ⟶ diagram.obj N.val :=
    u.app (diagram.obj F) ≫ R.map k ≫ inv (u.app (diagram.obj N.val))
  have hg : diagram.map t ≫ g = diagram.map N.unit := by
    have eq {G : Cᵒᵖ ⥤ Cx} (v : P ⟶ G) : diagram.map v ≫ u.app (diagram.obj G) =
        u.app (diagram.obj P) ≫ R.map ((S(J)).map (diagram.map v)) := u.naturality (diagram.map v)
    dsimp only [g]
    erw [← Category.assoc, eq, Category.assoc, ← Category.assoc (R.map a),
      ← R.map_comp, hk, ← Category.assoc, ← eq N.unit, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  let B := HomologicalComplex.complexOfFunctorsToFunctorToComplex
      (T := Cᵒᵖ) (V := ModH) (c := upZ)
  exact ⟨B.map g, congrArg B.map hg⟩

variable [HasLimitsOfShape Cᵒᵖ ModH] [HasLimitsOfShape Cᵒᵖ Cx]

private theorem sections (M : HyperModel J P) (N : HyperModel J F) (f : M.val ⟶ N.val)
    (hf : QuasiIso (diagram.map f)) : QuasiIso (limMap f) := by
  have := presheaf_injective M
  have := presheaf_injective N
  let L : (Cᵒᵖ ⥤ ModH) ⥤ ModH := lim
  have : L.Additive := Functor.additive_of_preserves_binary_products L
  let E := L.mapHomologicalComplex upZ
  let a (B : Cᵒᵖ ⥤ Cx) : limit B ≅ E.obj (diagram.obj B) :=
    (limit.isLimit B).conePointUniqueUpToIso (HomologicalComplex.isLimitConeOfHasLimitEval B)
  have hn {B D : Cᵒᵖ ⥤ Cx} (g : B ⟶ D) :
      limMap g ≫ (a D).hom = (a B).hom ≫ E.map (diagram.map g) := by
    apply HomologicalComplex.hom_ext
    intro n
    exact (preservesLimitNatIso (HomologicalComplex.eval ModH upZ n)).hom.naturality g
  rw [← quasiIso_iff_comp_right _ (a N.val).hom, hn, quasiIso_iff_comp_left]
  obtain ⟨e, he⟩ := (IsKInjective.quasiIso_iff _).mp hf
  rw [← he]
  exact (L.mapHomotopyEquiv e).quasiIso_hom

/-- Lift a map under the unit strictly using a monic resolution. The
result is an equivalence both on charts and on the limit. -/
public theorem strict_comparison (M N : HyperModel J P)
    (hm : ∀ n, Mono ((presheafToSheaf J ModH).map
      (Functor.whiskerRight M.unit (HomologicalComplex.eval _ _ n)))) :
    ∃ f : M.val ⟶ N.val, M.unit ≫ f = N.unit ∧ (∀ x, QuasiIso (f.app x)) ∧
      QuasiIso (limMap f) := by
  obtain ⟨g, hg⟩ := factor_mono M.unit M.isLocal hm N
  have hq : QuasiIso (diagram.map g) := by
    apply reflect M N
    have ha := (localQuasiIso_iff_sheafify J _).mp M.isLocal
    rw [← quasiIso_iff_comp_left ((S(J)).map (diagram.map M.unit)), ← Functor.map_comp,
      ← diagram.map_comp, hg]
    exact (localQuasiIso_iff_sheafify J _).mp N.isLocal
  exact ⟨g, hg, (HomologicalComplex.quasiIso_iff_evaluation _).mp hq, sections M N g hq⟩

/-- The map on sections computed by either of two resolution cones is a
quasi-isomorphism if the first cone is, provided the comparison to that
resolution was already objectwise a quasi-isomorphism. -/
public theorem compare_sections (M : HyperModel J P) (N : HyperModel J F)
    (b : F ⟶ M.val) (hb : ∀ x, QuasiIso (b.app x)) {K : Cx}
    (u : K ⟶ limit F) (hu : QuasiIso (u ≫ limMap b)) :
    QuasiIso (u ≫ limMap N.unit) := by
  obtain ⟨f, hf, ⟨h⟩⟩ := compare M N b hb
  let L : (Cᵒᵖ ⥤ ModH) ⥤ ModH := lim
  have : L.Additive := Functor.additive_of_preserves_binary_products L
  let E := L.mapHomologicalComplex upZ
  let a (B : Cᵒᵖ ⥤ Cx) : limit B ≅ E.obj (diagram.obj B) :=
    (limit.isLimit B).conePointUniqueUpToIso (HomologicalComplex.isLimitConeOfHasLimitEval B)
  have hn {B D : Cᵒᵖ ⥤ Cx} (g : B ⟶ D) :
      limMap g ≫ (a D).hom = (a B).hom ≫ E.map (diagram.map g) := by
    apply HomologicalComplex.hom_ext
    intro n
    exact (preservesLimitNatIso (HomologicalComplex.eval ModH upZ n)).hom.naturality g
  have hi := sections M N f hf
  have eq : Q.map (limMap (b ≫ f)) = Q.map (limMap N.unit) := by
    rw [← cancel_mono (Q.map (a N.val).hom), ← Q.map_comp, ← Q.map_comp, hn, hn,
      Q.map_comp, Q.map_comp, Q_map_eq_of_homotopy _ (L.mapHomotopy h)]
  rw [← isIso_Q_map_iff_quasiIso ModH, Q.map_comp, ← eq, ← Q.map_comp,
    isIso_Q_map_iff_quasiIso, show limMap (b ≫ f) = limMap b ≫ limMap f from
      (lim : (Cᵒᵖ ⥤ Cx) ⥤ Cx).map_comp b f, ← Category.assoc]
  infer_instance

/-- Two comparisons into an injective model that agree after a local
quasi-isomorphism give the same morphism of derived sections. -/
public theorem agree_sections {G : Cᵒᵖ ⥤ Cx} (a : P ⟶ F) (ha : IsLocalQuasiIso J a)
    (N : HyperModel J G) (f g : F ⟶ N.val) (h : a ≫ f = a ≫ g) :
    sectionsMap f = sectionsMap g := by
  let R := sheafToPresheaf J ModH
  let u := NatTrans.mapHomologicalComplex (sheafificationAdjunction J ModH).unit upZ
  have := (localQuasiIso_iff_sheafify J _).mp ha
  have := sheaf_injective N
  have := invert_unit N
  have hh : (S(J)).map (diagram.map a) ≫ (S(J)).map (diagram.map f) =
      (S(J)).map (diagram.map a) ≫ (S(J)).map (diagram.map g) := by
    rw [← Functor.map_comp, ← diagram.map_comp, ← Functor.map_comp, ← diagram.map_comp, h]
  obtain ⟨k⟩ := IsKInjective.nonempty_homotopy_of_precomp_quasiIso
    ((S(J)).map (diagram.map a)) (Homotopy.ofEq hh)
  let w := u.app (diagram.obj N.val)
  let z := u.app (diagram.obj F)
  let U := R.mapHomologicalComplex upZ
  have eq (v : F ⟶ N.val) :
      (z ≫ U.map ((S(J)).map (diagram.map v))) ≫ inv w = diagram.map v := by
    have e : diagram.map v ≫ w = z ≫ U.map ((S(J)).map (diagram.map v)) := u.naturality (diagram.map v)
    rw [← e, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have kk : Homotopy ((z ≫ U.map ((S(J)).map (diagram.map f))) ≫ inv w)
      ((z ≫ U.map ((S(J)).map (diagram.map g))) ≫ inv w) :=
    ((R.mapHomotopy k).compLeft z).compRight (inv w)
  rw [eq, eq] at kk
  let L : (Cᵒᵖ ⥤ ModH) ⥤ ModH := lim
  have : L.Additive := Functor.additive_of_preserves_binary_products L
  let E := L.mapHomologicalComplex upZ
  let e (B : Cᵒᵖ ⥤ Cx) : limit B ≅ E.obj (diagram.obj B) :=
    (limit.isLimit B).conePointUniqueUpToIso (HomologicalComplex.isLimitConeOfHasLimitEval B)
  have hn (v : F ⟶ N.val) :
      limMap v ≫ (e N.val).hom = (e F).hom ≫ E.map (diagram.map v) := by
    apply HomologicalComplex.hom_ext
    intro n
    exact (preservesLimitNatIso (HomologicalComplex.eval ModH upZ n)).hom.naturality v
  change Q.map (limMap f) = Q.map (limMap g)
  rw [← cancel_mono (Q.map (e N.val).hom), ← Q.map_comp, ← Q.map_comp, hn, hn,
    Q.map_comp, Q.map_comp, Q_map_eq_of_homotopy ModH (L.mapHomotopy kk)]

end Compare

/-- A local bound on the given rule transfers back along the chartwise
comparison with a resolution. -/
public theorem zero_local {J : GrothendieckTopology C} [HasSheafify J ModH]
    {P F : Cᵒᵖ ⥤ Cx} (M : HyperModel J P) (b : F ⟶ M.val) (hb : ∀ x, QuasiIso (b.app x))
    (n : ℤ) (h : ∀ x, IsZero ((P.obj x).homology n)) :
    J.W (0 : homologyPresheaf F n ⟶ homologyPresheaf F n) := by
  let H := HomologicalComplex.homologyFunctor ModH upZ n
  let S := presheafToSheaf J ModH
  have h₁ : IsIso (Functor.whiskerRight b H) := by
    apply +allowSynthFailures NatIso.isIso_of_isIso_app
    intro x
    exact (quasiIsoAt_iff_isIso_homologyMap _ _).mp ((quasiIso_iff _).mp (hb x) n)
  have h₂ := (GrothendieckTopology.W_iff _ _).mp (M.isLocal n)
  let e : S.obj (homologyPresheaf F n) ≅ S.obj (homologyPresheaf P n) :=
    S.mapIso (@asIso _ _ _ _ _ h₁) ≪≫ (@asIso _ _ _ _ _ h₂).symm
  have hz := (S.map_isZero ((Functor.isZero_iff (homologyPresheaf P n)).mpr h)).of_iso e
  rw [GrothendieckTopology.W_iff, Functor.map_zero, isIsoZero_iff_source_target_isZero]
  exact ⟨hz, hz⟩

section ConeEvaluation

open CochainComplex.HomComplex HomologicalComplex

variable (r : Habiro) (P : Cᵒᵖ ⥤ Cx)

private def evalScalarCone (x : Cᵒᵖ) :
    (P ⋙ scalarConeFunctor r).obj x ≅
      (((evaluation _ ModH).obj x).mapHomologicalComplex upZ).obj
        (mappingCone (diagram.map (r • 𝟙 P))) :=
  (mappingCone.mapHomologicalComplexIso (diagram.map (r • 𝟙 P))
    ((evaluation _ ModH).obj x)).symm

private theorem evalScalarCone_natural {x y : Cᵒᵖ} (g : x ⟶ y) (i : ℤ) :
    ((P ⋙ scalarConeFunctor r).map g).f i ≫ (evalScalarCone r P y).hom.f i =
    (evalScalarCone r P x).hom.f i ≫ ((mappingCone (diagram.map (r • 𝟙 P))).X i).map g := by
  let p := diagram.map (r • 𝟙 P)
  let a := (mappingCone.inl p).v (i + 1) i (by omega)
  let b := (mappingCone.inr p).f i
  have he (z : Cᵒᵖ) : (evalScalarCone r P z).hom.f i =
      (mappingCone.fst (r • 𝟙 (P.obj z))).val.v i (i + 1) rfl ≫ a.app z +
        (mappingCone.snd (r • 𝟙 (P.obj z))).v i i (add_zero i) ≫ b.app z := by rfl
  rw [he, he]
  change (mappingCone.map _ _ (P.map g) (P.map g) ((r • 𝟙 P).naturality g).symm).f i ≫ _ = _
  apply mappingCone.ext_from (r • 𝟙 (P.obj x)) (i + 1) i rfl
  · erw [mappingCone.map, mappingCone.inl_v_desc_f_assoc, Cochain.zero_cochain_comp_v,
      Cochain.ofHom_v, Category.assoc, Preadditive.comp_add, mappingCone.inl_v_fst_v_assoc,
      mappingCone.inl_v_snd_v_assoc, zero_comp, add_zero,
      ← Category.assoc _ (_ + _) _, Preadditive.comp_add, mappingCone.inl_v_fst_v_assoc,
      mappingCone.inl_v_snd_v_assoc, zero_comp, add_zero]
    exact a.naturality g
  · erw [mappingCone.map, mappingCone.inr_f_desc_f_assoc, comp_f, Category.assoc,
      Preadditive.comp_add, mappingCone.inr_f_fst_v_assoc, mappingCone.inr_f_snd_v_assoc,
      zero_comp, zero_add, ← Category.assoc _ (_ + _) _,
      Preadditive.comp_add, mappingCone.inr_f_fst_v_assoc, mappingCone.inr_f_snd_v_assoc,
      zero_comp, zero_add]
    exact b.naturality g

private def diagramScalarConeIso :
    diagram.obj (P ⋙ scalarConeFunctor r) ≅ mappingCone (diagram.map (r • 𝟙 P)) :=
  Hom.isoOfComponents (fun i => NatIso.ofComponents
    (fun x => Hom.isoApp (evalScalarCone r P x) i) (fun g => evalScalarCone_natural r P g i))
    (fun i j _ => by
      apply NatTrans.ext
      funext x
      exact (evalScalarCone r P x).hom.comm i j)

end ConeEvaluation

/-- The degree n term of the cone is a biproduct of two injective sheaves. -/
public theorem scalarCone_terms {J : GrothendieckTopology C} [HasSheafify J ModH]
    {F : Cᵒᵖ ⥤ Cx} (M : HyperModel J F) (r : Habiro) (n : ℤ) :
    ∃ h : Presheaf.IsSheaf J (termPresheaf (M.val ⋙ scalarConeFunctor r) n),
      Injective (⟨_, h⟩ : Sheaf J ModH) := by
  let X (i : ℤ) : Sheaf J ModH := ⟨_, M.isSheaf i⟩
  have hX (i : ℤ) : Injective (X i) := M.injective i
  let L := sheafToPresheaf J ModH
  have := preservesBinaryBiproducts_of_preservesBinaryProducts L
  let a := diagram.map (r • 𝟙 M.val)
  let e : L.obj (X (n + 1) ⊞ X n) ≅ termPresheaf (M.val ⋙ scalarConeFunctor r) n :=
    L.mapBiprod _ _ ≪≫ (HomologicalComplex.homotopyCofiber.XIsoBiprod a n (n + 1) rfl).symm ≪≫
      (HomologicalComplex.Hom.isoApp (diagramScalarConeIso r M.val) n).symm
  refine ⟨(Presheaf.isSheaf_of_iso_iff e).mp (X (n + 1) ⊞ X n).property, ?_⟩
  exact Injective.of_iso (ObjectProperty.isoMk _ e) (inferInstanceAs (Injective (X (n + 1) ⊞ X n)))

/-- An objectwise quasi-isomorphism stays one after taking the scalar cone. -/
public theorem cone_map (r : Habiro) {K L : Cx} (f : K ⟶ L) (hf : QuasiIso f) :
    QuasiIso ((scalarConeFunctor r).map f) := by
  have e : (r • 𝟙 K) ≫ f = f ≫ (r • 𝟙 L) := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  rw [← isIso_Q_map_iff_quasiIso ModH]
  exact CategoryTheory.Pretriangulated.isIso₃_of_isIso₁₂
    (Q.mapTriangle.map (mappingCone.triangleMap _ _ _ _ e))
    (mappingCone_triangle_distinguished _) (mappingCone_triangle_distinguished _)
    ((isIso_Q_map_iff_quasiIso _ _).mpr hf) ((isIso_Q_map_iff_quasiIso _ _).mpr hf)

end Masullo.Complete.UncompletedCrystalline.ChartResolution
