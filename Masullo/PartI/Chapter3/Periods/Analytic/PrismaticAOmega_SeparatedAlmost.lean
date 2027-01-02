module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_SeparatedAlmost_Columns
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_SeparatedAlmost_Total
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_SeparatedAlmost_Unit
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmegaFrameNormalization

/-!
# The Čech complex of `𝔸_inf` computes the derived sections up to almost isomorphism

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Lemma 5.6, p. 47, and Proposition 9.14, pp. 77–80. Let
`F` be a very small frame of `E`. The map `cechAinfArrow` goes from the Čech complex of `𝔸_inf` on the
localized Kummer towers to `principalSections`. We prove that it is an almost isomorphism modulo `p` at
every principal open. This is the field `almost` of `SeparatedModel` for this map. The only analytic input
is an explicit premise, either `AdmissibleTiltedAcyclicity` or `PerfectoidCechObligation`.

* `almost_unit`: on every object of the site where the condition `AlmostAt` holds, the chosen representative
  of `completionUnit` is almost invertible modulo `p`.
* `cechComparison_almost`: the comparison in every simplicial degree.
* `cechAinfArrow_almost`, `cechModelMap_almost`: the comparison on the total complexes.
* `cechComparison_almost_of_obligation`, `cechAinfArrow_almost_of_obligation`,
  `cechModelMap_almost_of_obligation`: the same conclusions from the obligation modulo `p`.

Proof: let `I` be an injective resolution of the Witt sheaf in nonnegative degrees. The representative of
`completionUnit` factors through `I` up to homotopy. The map to `I` is treated degree by degree. The map from
`I` to the resolution of the completed complex is invertible modulo `p`, by descent for both complexes.

Scope: the other fields of `SeparatedModel` are not treated here. The premise is not proved.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech

open CategoryTheory CategoryTheory.Limits Opposite Simplicial TauCeti TauCeti.AdicSpace Huber
open TopologicalSpace DerivedCategory Stacks.DerivedFunctor Masullo.ADI.Scholze
open Analytification AnalyticSite AnalyticEtale ProEtale EnlargedKummer KummerTorus EtaleKummerTower
open AOmega.GlobalComparison AOmega.FormalLeg LocalizedTower PrincipalOpens affineGeneric DerivedCech
open ProperPullback ModMuBypass AlmostCech FixedCech
open Masullo.ADIV.PrimeComparison.FiniteFixed
open scoped TensorProduct NormedField Valued

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance 10000] directSheafify
attribute [local instance] legSheafGrothendieck

section Squares

/-- Invertibility of the image of an arrow under a functor is invariant under isomorphisms of arrows. -/
private theorem map_isIso_of_square {V W : Type*} [Category* V] [Category* W] (G : V ⥤ W)
    {X Y X' Y' : V} {f : X ⟶ Y} {g : X' ⟶ Y'} {i : X ⟶ X'} {j : Y ⟶ Y'} (hi : IsIso i) (hj : IsIso j)
    (h : f ≫ j = i ≫ g) (hg : IsIso (G.map g)) : IsIso (G.map f) := by
  have e := congrArg G.map h
  rw [G.map_comp, G.map_comp] at e
  rw [← isIso_comp_right_iff _ (G.map j), e]
  infer_instance

/-- The case of a square with an isomorphism on the left and a composite on the right. -/
private theorem map_isIso_of_square_comp {V W : Type*} [Category* V] [Category* W] (G : V ⥤ W)
    {X Y Z Z' : V} {i : X ⟶ Y} {f : Y ⟶ Z} {g : X ⟶ Z'} {j : Z' ⟶ Z} (hi : IsIso i) (hj : IsIso j)
    (h : i ≫ f = g ≫ j) (hg : IsIso (G.map g)) : IsIso (G.map f) := by
  have e := congrArg G.map h
  rw [G.map_comp, G.map_comp] at e
  rw [← isIso_comp_left_iff (G.map i), e]
  infer_instance

variable {R : Type 1} [CommRing R] (p : ℕ) (a : ℕ → R)

/-- An almost isomorphism modulo `p` preceded by an isomorphism. -/
private theorem almost_iso_comp {V : Type*} [Category* V] (G : V ⥤ DerivedCategory (ModuleCat.{1} R))
    {X Y Z : V} (i : X ⟶ Y) (hi : IsIso i) (f : Y ⟶ Z) (h : Coefficient.Almost p a (G.map f)) :
    Coefficient.Almost p a (G.map (i ≫ f)) := by
  rw [G.map_comp]
  exact Coefficient.almost_pre p a _ _ inferInstance h

/-- An isomorphism, an almost isomorphism modulo `p` and a map invertible modulo `p`. -/
private theorem almost_three {V : Type*} [Category* V] (G : V ⥤ DerivedCategory (ModuleCat.{1} R))
    {X Y Z T : V} (i : X ⟶ Y) (hi : IsIso i) (f : Y ⟶ Z) (h : Coefficient.Almost p a (G.map f))
    (g : Z ⟶ T) (hg : IsIso ((derivedReduction p).map (G.map g))) :
    Coefficient.Almost p a (G.map (i ≫ f ≫ g)) := by
  refine almost_iso_comp p a G i hi _ ?_
  rw [G.map_comp]
  exact Coefficient.almost_post p a _ _ h hg

end Squares

section Generic

variable {D C : Type 1} [Category.{0} D] [Category.{0} C] {R : Type 1} [CommRing R]

local notation "ev" d:max => Functor.mapHomologicalComplex
  (Functor.obj (evaluation (Opposite D) (ModuleCat R : Type 2)) (op d)) (ComplexShape.up ℤ)

/-- The value of a map of complexes of presheaves in the derived category. -/
private theorem valueAt_square (d : D) {K L : CochainComplex (Dᵒᵖ ⥤ ModuleCat.{1} R) ℤ} (f : K ⟶ L) :
    (valueAt d).map (Q.map f) ≫
        (((evaluation Dᵒᵖ (ModuleCat.{1} R)).obj (op d)).mapDerivedCategoryFactors.app L).hom =
      (((evaluation Dᵒᵖ (ModuleCat.{1} R)).obj (op d)).mapDerivedCategoryFactors.app K).hom ≫
        Q.map ((ev d).map f) :=
  ((evaluation Dᵒᵖ (ModuleCat.{1} R)).obj (op d)).mapDerivedCategoryFactors.hom.naturality f

private theorem almost_valueAt (p : ℕ) (a : ℕ → R) (d : D)
    {K L : CochainComplex (Dᵒᵖ ⥤ ModuleCat.{1} R) ℤ} (f : K ⟶ L)
    (h : Coefficient.Almost p a (Q.map ((ev d).map f))) :
    Coefficient.Almost p a ((valueAt d).map (Q.map f)) :=
  Coefficient.almost_iso p a _ _
    (((evaluation Dᵒᵖ (ModuleCat.{1} R)).obj (op d)).mapDerivedCategoryFactors.app K).symm
    (((evaluation Dᵒᵖ (ModuleCat.{1} R)).obj (op d)).mapDerivedCategoryFactors.app L).symm
    ((Iso.eq_inv_comp _).mpr ((Category.assoc _ _ _).symm.trans
      ((Iso.comp_inv_eq _).mpr (valueAt_square d f).symm))) h

private theorem modP_valueAt (p : ℕ) (d : D)
    {K L : CochainComplex (Dᵒᵖ ⥤ ModuleCat.{1} R) ℤ} (f : K ⟶ L)
    (h : IsIso ((derivedReduction p).map (Q.map ((ev d).map f)))) :
    IsIso ((derivedReduction p).map ((valueAt d).map (Q.map f))) :=
  map_isIso_of_square (derivedReduction p) (Iso.isIso_hom _) (Iso.isIso_hom _) (valueAt_square d f) h

variable {J : GrothendieckTopology C}

/-- The map `presheafLift` is the map of underlying presheaves, after the identification of the sections of
a sheaf in degree zero. -/
private theorem presheafLift_eq {M : Sheaf J (ModuleCat.{1} R)}
    {I : CochainComplex (Sheaf J (ModuleCat.{1} R)) ℤ}
    (φ : (HomologicalComplex.single _ (.up ℤ) 0).obj M ⟶ I) :
    presheafLift φ = (HomologicalComplex.singleMapHomologicalComplex
      (sheafToPresheaf J (ModuleCat.{1} R)) (.up ℤ) 0).inv.app M ≫
        ((sheafToPresheaf J (ModuleCat.{1} R)).mapHomologicalComplex (.up ℤ)).map φ := by
  refine HomologicalComplex.from_single_hom_ext ?_
  refine (cancel_epi (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M.obj).inv).mp ?_
  refine (presheafLift_f φ).trans ?_
  have h := HomologicalComplex.singleMapHomologicalComplex_inv_app_self
    (sheafToPresheaf J (ModuleCat.{1} R)) (.up ℤ) 0 M
  refine Eq.symm ((congrArg (fun t => (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M.obj).inv ≫ t ≫
    (sheafToPresheaf J (ModuleCat.{1} R)).map (φ.f 0)) h).trans ?_)
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ((Iso.inv_hom_id_assoc _ _).trans ?_)
  exact ((sheafToPresheaf J (ModuleCat.{1} R)).map_comp _ _).symm

private theorem nerveSectionsMap_id (N : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{1} R) ℤ)
    (P : SimplicialObject (D ⥤ C)) : nerveSectionsMap P (𝟙 N) = 𝟙 (nerveSections N P) :=
  NatTrans.ext (funext fun n => (((Functor.whiskeringLeft Dᵒᵖ Cᵒᵖ (ModuleCat.{1} R)).obj
    (P.obj (op n)).op).mapHomologicalComplex (.up ℤ)).map_id N)

private def nerveSectionsIso {N N' : CochainComplex (Cᵒᵖ ⥤ ModuleCat.{1} R) ℤ} (e : N ≅ N')
    (P : SimplicialObject (D ⥤ C)) : nerveSections N P ≅ nerveSections N' P where
  hom := nerveSectionsMap P e.hom
  inv := nerveSectionsMap P e.inv
  hom_inv_id := by rw [← nerveSectionsMap_comp, e.hom_inv_id, nerveSectionsMap_id]
  inv_hom_id := by rw [← nerveSectionsMap_comp, e.inv_hom_id, nerveSectionsMap_id]

local notation "ps" => Functor.mapHomologicalComplex
  (sheafToPresheaf J (ModuleCat R : Type 2)) (ComplexShape.up ℤ)

/-- The sections over a simplicial diagram of a sheaf in degree zero, in two forms. -/
private def nerveLiftIso (M : Sheaf J (ModuleCat.{1} R)) (P : SimplicialObject (D ⥤ C)) :
    degreeZero.obj (nerveModules M.obj P) ≅
      nerveSections ((ps).obj ((HomologicalComplex.single _ (.up ℤ) 0).obj M)) P :=
  nerveSingle M.obj P ≪≫ nerveSectionsIso ((HomologicalComplex.singleMapHomologicalComplex
    (sheafToPresheaf J (ModuleCat.{1} R)) (.up ℤ) 0).symm.app M) P

private theorem nerveLift_eq {M : Sheaf J (ModuleCat.{1} R)}
    {I : CochainComplex (Sheaf J (ModuleCat.{1} R)) ℤ}
    (φ : (HomologicalComplex.single _ (.up ℤ) 0).obj M ⟶ I) (P : SimplicialObject (D ⥤ C)) :
    (nerveSingle M.obj P).hom ≫ nerveSectionsMap P (presheafLift φ) =
      (nerveLiftIso M P).hom ≫ nerveSectionsMap P ((ps).map φ) := by
  rw [presheafLift_eq, nerveSectionsMap_comp]
  exact (Category.assoc _ _ _).symm

/-- A homotopy factorization gives a factorization of the map of total complexes. -/
private theorem total_factor {X : CosimplicialObject (CochainComplex (Dᵒᵖ ⥤ ModuleCat.{1} R) ℤ)}
    {K I L : CochainComplex (Sheaf J (ModuleCat.{1} R)) ℤ} (P : SimplicialObject (D ⥤ C))
    (κ : X ⟶ nerveSections ((ps).obj K) P) (φ : K ⟶ L) (u : K ⟶ I) (w : I ⟶ L) (h : Homotopy φ (u ≫ w)) :
    Q.map (cechTotal.map (κ ≫ nerveSectionsMap P ((ps).map φ))) =
      Q.map (cechTotal.map κ) ≫ Q.map (cechTotal.map (nerveSectionsMap P ((ps).map u))) ≫
        Q.map (cechTotal.map (nerveSectionsMap P ((ps).map w))) := by
  have e : Q.map (cechTotal.map (nerveSectionsMap P ((ps).map φ))) =
      Q.map (cechTotal.map (nerveSectionsMap P ((ps).map u))) ≫
        Q.map (cechTotal.map (nerveSectionsMap P ((ps).map w))) := by
    refine (DerivedCategory.Q_map_eq_of_homotopy _ (nerveSectionsHomotopy
      ((sheafToPresheaf J (ModuleCat.{1} R)).mapHomotopy h) P)).trans ?_
    rw [(ps).map_comp, nerveSectionsMap_comp, cechTotal.map_comp, Q.map_comp]
  rw [cechTotal.map_comp, Q.map_comp, e]

end Generic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  (E : smoothZ.FullSubcategory)

local notation "q" => (p : ℕ)
local notation "A" => LargeRing (Ainf c)
local notation "𝓑" => principalOpens (algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] E.obj))
local notation "hX" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "JX" => ProEtale.analyticTopology (affineGeneric c E) hX
local notation "Mₓ" => wittModule c E
local notation "α" => almostElement c
local notation "ps" => Functor.mapHomologicalComplex
  (sheafToPresheaf JX (ModuleCat A : Type 2)) (ComplexShape.up ℤ)

section Factor

/-- A factorization of the representative of `completionUnit` through an injective resolution of the Witt
sheaf in nonnegative degrees. -/
private structure Factorization : Type 2 where
  I : CochainComplex (Sheaf JX (ModuleCat.{1} A)) ℤ
  nonneg : I.IsStrictlyGE 0
  inj : ∀ i, Injective (I.X i)
  u : (HomologicalComplex.single _ (.up ℤ) 0).obj (Mₓ) ⟶ I
  quasi : QuasiIso u
  w : I ⟶ (periodModel c E).complex
  spec : Q.map u ≫ Q.map w ≫ (periodModel c E).iso.hom = unitMap c E
  homotopy : Nonempty (Homotopy (unitRepresentative c E) (u ≫ w))

private theorem exists_factorization : Nonempty (Factorization c E) := by
  let K := (CochainComplex.singleFunctor (Sheaf JX (ModuleCat.{1} A)) 0).obj (Mₓ)
  obtain ⟨I, u, hu, hi, hI⟩ := CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K 0
  have hq : IsIso (Q.map u) := inferInstance
  let w := (periodModel c E).lift I (inv (Q.map u) ≫ unitMap c E)
  have hw : Q.map u ≫ Q.map w ≫ (periodModel c E).iso.hom = unitMap c E :=
    (congrArg (Q.map u ≫ ·) ((periodModel c E).lift_spec _ _)).trans (IsIso.hom_inv_id_assoc _ _)
  refine ⟨⟨I, inferInstance, inferInstance, u, inferInstance, w, hw, ?_⟩⟩
  refine (periodModel c E).lift_homotopy _ _ ((unitRepresentative_spec c E).trans ?_)
  rw [Q.map_comp, Category.assoc]
  exact hw.symm

variable {c E}

/-- The second map of a factorization is invertible modulo `p` under every additive functor to modules. -/
private theorem Factorization.modP (T : Factorization c E)
    (G : Sheaf JX (ModuleCat.{1} A) ⥤ ModuleCat.{1} A) [G.Additive] :
    IsIso ((derivedReduction q).map (Q.map ((G.mapHomologicalComplex (.up ℤ)).map T.w))) := by
  have := T.nonneg
  have := T.inj
  exact model_modP G q (Mₓ) (periodModel c E) (CochainComplex.isKInjective_of_injective T.I 0) T.u T.quasi T.w
    ((congrArg (_ ≫ ·) T.spec).trans (unitMap_eq c E))

end Factor

section Objects

/-- Paper: BMS Lemma 5.6, p. 47, and Definition 5.4(vi), p. 46. Let `Y` be an object of the pro-étale site at
which the derived sections of the Witt sheaf are almost its sections. Then on `Y` the chosen representative
of `completionUnit` is an almost isomorphism modulo `p`. -/
theorem almost_unit (Y : (AnalyticProEtale (affineGeneric c E) hX)ᵒᵖ)
    (h : AlmostAt q α JX (Mₓ) Y) :
    Coefficient.Almost q α (Q.map (((sheafToPresheaf JX (ModuleCat.{1} A) ⋙
      (evaluation _ (ModuleCat.{1} A)).obj Y).mapHomologicalComplex (.up ℤ)).map
        (unitRepresentative c E))) := by
  obtain ⟨T⟩ := exists_factorization c E
  have := T.nonneg
  have := T.inj
  have := T.quasi
  let G := sheafToPresheaf JX (ModuleCat.{1} A) ⋙ (evaluation _ (ModuleCat.{1} A)).obj Y
  have e : Q.map ((G.mapHomologicalComplex (.up ℤ)).map (unitRepresentative c E)) =
      Q.map ((G.mapHomologicalComplex (.up ℤ)).map T.u) ≫
        Q.map ((G.mapHomologicalComplex (.up ℤ)).map T.w) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact DerivedCategory.Q_map_eq_of_homotopy _ (G.mapHomotopy T.homotopy.some)
  rw [e]
  exact Coefficient.almost_post q α _ _ (h T.I T.u) (T.modP G)

end Objects

variable {E} (F : VerySmallFrame E.obj)

section Columns

/-- The source of the comparison in terms of the Witt sheaf in degree zero. -/
private def sourceIso (hs : IsIso (cechAinfToSheaf c F)) :
    degreeZero.obj (cechAinfModules c F (periodCoefficients c)) ≅
      nerveSections ((ps).obj ((HomologicalComplex.single _ (.up ℤ) 0).obj (Mₓ))) (cechPower c F) :=
  degreeZero.mapIso (@asIso _ _ _ _ (cechAinfToSheaf c F) hs) ≪≫ nerveLiftIso (Mₓ) (cechPower c F)

/-- The comparison is, up to an isomorphism on the source, the map of sections given by the representative
of `completionUnit`. -/
private theorem comparison_eq (hs : IsIso (cechAinfToSheaf c F)) :
    cechComparison c F = (sourceIso c F hs).hom ≫
      nerveSectionsMap (cechPower c F) ((ps).map (unitRepresentative c E)) :=
  (congrArg (degreeZero.map (cechAinfToSheaf c F) ≫ ·)
    (nerveLift_eq (unitRepresentative c E) (cechPower c F))).trans (Category.assoc _ _ _).symm

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Lemma 5.6, p. 47, and Proposition 9.14. Given tilted
acyclicity, the comparison of the sections of `𝔸_inf` with the sections of the resolution is an almost
isomorphism modulo `p` at every principal open and in every simplicial degree. -/
theorem cechComparison_almost (ha : AdmissibleTiltedAcyclicity c hX (affineGenericBase c E))
    (b : BasisOpens 𝓑) (n : SimplexCategory) :
    Coefficient.Almost q α ((valueAt b).map (Q.map ((cechComparison c F).app n))) := by
  have hs := cechAinfToSheaf_isIso c F ha
  have e := congrArg (fun t => NatTrans.app t n) (comparison_eq c F hs)
  refine (congrArg (fun t => Coefficient.Almost q α ((valueAt b).map (Q.map t))) e).mpr ?_
  refine almost_iso_comp q α (Q ⋙ valueAt b) ((sourceIso c F hs).hom.app n) inferInstance _ ?_
  refine almost_valueAt q α b _ ?_
  exact almost_unit c E _ (almostAt_cechDiagram c F ha (b, op n))

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Lemma 5.6, p. 47. The same conclusion from almost
exactness modulo `p` of coverings by affinoid perfectoid objects. -/
theorem cechComparison_almost_of_obligation
    (h : PerfectoidCechObligation c hX (affineGenericBase c E)) (b : BasisOpens 𝓑) (n : SimplexCategory) :
    Coefficient.Almost q α ((valueAt b).map (Q.map ((cechComparison c F).app n))) :=
  cechComparison_almost c F (DirectComparison.FrameMap.tilted c h) b n

end Columns

section Total

/-- The total complex of the second map of a factorization, followed by descent, is invertible modulo `p`
at every principal open. -/
private theorem descent_modP (T : Factorization c E) (b : BasisOpens 𝓑) :
    IsIso ((derivedReduction q).map ((valueAt b).map
      (Q.map (cechTotal.map (nerveSectionsMap (cechPower c F) ((ps).map T.w))) ≫
        cechDescentInverse c F))) := by
  let δ := nerveToTotal ((ps).obj T.I) (powerAugmentation c F) (powerAugmentation_map c F)
  have hδ : QuasiIso δ := descent_quasiIso (cechCovering c F) (powerAugmentation c F)
    (powerAugmentation_map c F) T.I 0 T.nonneg T.inj
  have hq : IsIso (Q.map δ) := inferInstance
  have e : Q.map δ ≫ Q.map (cechTotal.map (nerveSectionsMap (cechPower c F) ((ps).map T.w))) ≫
      cechDescentInverse c F =
        Q.map (complexSectionsMap ((ps).map T.w) (chosenProDiagram c E)) ≫ (openComplexIso c E).hom := by
    have h := congrArg Q.map (nerveToTotal_naturality (powerAugmentation c F)
      (powerAugmentation_map c F) ((ps).map T.w))
    rw [Functor.map_comp, Functor.map_comp] at h
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (cechDescentInverse_augment c F))
  exact map_isIso_of_square_comp (valueAt b ⋙ derivedReduction q) hq (Iso.isIso_hom _) e
    (modP_valueAt q b _ (T.modP (sheafToPresheaf JX (ModuleCat.{1} A) ⋙
      (evaluation _ (ModuleCat.{1} A)).obj (op ((chosenProDiagram c E).obj b)))))

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Lemma 5.6, p. 47, and Proposition 9.14. Given tilted
acyclicity, the map to `principalSections` attached to the comparison of cosimplicial complexes is an almost
isomorphism modulo `p` at every principal open. -/
theorem cechModelMap_almost (ha : AdmissibleTiltedAcyclicity c hX (affineGenericBase c E))
    (b : BasisOpens 𝓑) :
    Coefficient.Almost q α ((valueAt b).map (cechModelMap c F (cechComparison c F))) := by
  have hs := cechAinfToSheaf_isIso c F ha
  obtain ⟨T⟩ := exists_factorization c E
  have f : cechModelMap c F (cechComparison c F) =
      Q.map (cechTotal.map (sourceIso c F hs).hom) ≫
        Q.map (cechTotal.map (nerveSectionsMap (cechPower c F) ((ps).map T.u))) ≫
          Q.map (cechTotal.map (nerveSectionsMap (cechPower c F) ((ps).map T.w))) ≫
            cechDescentInverse c F := by
    rw [cechModelMap_eq, comparison_eq c F hs]
    refine (congrArg (· ≫ cechDescentInverse c F) (total_factor (cechPower c F) (sourceIso c F hs).hom
      (unitRepresentative c E) T.u T.w T.homotopy.some)).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))
  rw [f]
  refine almost_three q α (valueAt b) _ inferInstance _ ?_ _ (descent_modP c F T b)
  refine almost_valueAt q α b _ ?_
  exact almost_nerve q α (almostElement_rec c) (Mₓ) (cechPower c F) b
    (fun n => almostAt_cechDiagram c F ha (b, op ⦋n⦌)) T.I T.nonneg T.inj T.u T.quasi

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Lemma 5.6, p. 47, and Proposition 9.14. Given tilted
acyclicity, the map from the Čech complex of `𝔸_inf` to `principalSections` is an almost isomorphism modulo
`p` at every principal open. This is the condition `almost` of `SeparatedModel` for `cechAinfArrow`. -/
theorem cechAinfArrow_almost (ha : AdmissibleTiltedAcyclicity c hX (affineGenericBase c E))
    (b : BasisOpens 𝓑) : Coefficient.Almost q α ((valueAt b).map (cechAinfArrow c F)) := by
  rw [cechAinfArrow]
  exact almost_iso_comp q α (valueAt b) _ inferInstance _ (cechModelMap_almost c F ha b)

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Lemma 5.6, p. 47. The statement of
`cechModelMap_almost` from almost exactness modulo `p` of coverings by affinoid perfectoid objects. -/
theorem cechModelMap_almost_of_obligation
    (h : PerfectoidCechObligation c hX (affineGenericBase c E)) (b : BasisOpens 𝓑) :
    Coefficient.Almost q α ((valueAt b).map (cechModelMap c F (cechComparison c F))) :=
  cechModelMap_almost c F (DirectComparison.FrameMap.tilted c h) b

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Lemma 5.6, p. 47, and Proposition 9.14. The condition
`almost` of `SeparatedModel` for `cechAinfArrow`, from almost exactness modulo `p` of coverings by affinoid
perfectoid objects. -/
theorem cechAinfArrow_almost_of_obligation
    (h : PerfectoidCechObligation c hX (affineGenericBase c E)) (b : BasisOpens 𝓑) :
    Coefficient.Almost q α ((valueAt b).map (cechAinfArrow c F)) :=
  cechAinfArrow_almost c F (DirectComparison.FrameMap.tilted c h) b

end Total

end Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech
