module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineProjectionDescent_Limit
import Masullo.Foundations.PrismaticSite.BaseChange.Scalars
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution
import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Functor

/-!
# The restriction square on strict section complexes

Complete, Theorem II.3.8.2.1, display (II.3.8.2.3), p. 208; BS Construction 4.4, p. 37.

Let `a : P ⟶ Q` be a map of prisms and `V` a diagram of formal targets over `X`. The four maps
between the section complexes over `X` and over `V`, for `P` and for `Q`, form a commutative square
of complexes (`family_square`). It is the strict form of the statement that the restriction map on
`X` is glued from the restriction maps on the entries of `V`. With the results on limits, a cofibre
comparison for every entry gives the one on `X` (`coneDesc_sections_quasiIso`).
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.ProjectionDescent

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.SectionModels
open DerivedCategory

universe u

attribute [local instance] HasDerivedCategory.standard

local notation "emb" => ComplexShape.embeddingUpNat
local notation:max "res" σ:arg => ModuleCat.restrictScalars σ
local notation:max "mc" F:arg => CategoryTheory.Functor.mapHomologicalComplex F (ComplexShape.up ℕ)
local notation:max "mz" F:arg => CategoryTheory.Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

section Transport

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E]

/-- Pasting two maps after extension by zero. -/
theorem extendAfter_paste (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]
    {K : CochainComplex E ℕ} {L : CochainComplex D ℕ} {M : CochainComplex C ℕ}
    (f : K ⟶ (mc G).obj L) (g : L ⟶ (mc F).obj M) :
    extendAfter G f ≫ (mz G).map (extendAfter F g) =
      extendAfter (F ⋙ G) (f ≫ (mc G).map g) := by
  apply SectionModels.ext_nat
  intro n
  rw [← cancel_mono ((F ⋙ G).map (M.extendXIso emb (i := n) rfl).hom), extendAfter_f,
    HomologicalComplex.comp_f, Category.assoc, Functor.comp_map,
    Functor.mapHomologicalComplex_map_f, ← G.map_comp, extendAfter_f, G.map_comp, ← Category.assoc,
    extendAfter_f, Category.assoc]
  rfl

/-- A natural transformation of the functors on the targets commutes with extension by zero. -/
theorem extendAfter_transform {F G : C ⥤ D} [F.Additive] [G.Additive] (t : F ⟶ G)
    {K : CochainComplex D ℕ} {L : CochainComplex C ℕ} (f : K ⟶ (mc F).obj L) :
    extendAfter F f ≫ (t.mapHomologicalComplex (.up ℤ)).app (L.extend emb) =
      extendAfter G (f ≫ (t.mapHomologicalComplex (.up ℕ)).app L) := by
  apply SectionModels.ext_nat
  intro n
  rw [← cancel_mono (G.map (L.extendXIso emb (i := n) rfl).hom), extendAfter_f,
    HomologicalComplex.comp_f, Category.assoc, NatTrans.mapHomologicalComplex_app_f, ← t.naturality,
    ← Category.assoc, extendAfter_f, Category.assoc]
  rfl

/-- Extension by zero turns an isomorphism into an isomorphism. -/
theorem extendAfter_isIso (F : C ⥤ D) [F.Additive] {K : CochainComplex D ℕ}
    {L : CochainComplex C ℕ} (f : K ⟶ (mc F).obj L) [IsIso f] : IsIso (extendAfter F f) := by
  have : IsIso (HomologicalComplex.extendMap f emb) :=
    Functor.map_isIso (ComplexShape.Embedding.extendFunctor emb D) f
  exact IsIso.comp_isIso' this inferInstance

/-- Cofibre comparisons are invariant under quasi-isomorphisms of the source and the target. -/
theorem coneDesc_transport {K K' L L' : CochainComplex C ℤ} (δ : K ⟶ K) (δ' : K' ⟶ K')
    (c : K ⟶ L) (c' : K' ⟶ L') (h : δ ≫ c = 0) (h' : δ' ≫ c' = 0) (α : K' ⟶ K) (β : L' ⟶ L)
    (hα : δ' ≫ α = α ≫ δ) (hs : α ≫ c = c' ≫ β) [QuasiIso α] [QuasiIso β] :
    QuasiIso (coneDesc δ' c' h') ↔ QuasiIso (coneDesc δ c h) := by
  have := coneMap_quasiIso δ' δ α hα
  rw [← quasiIso_iff_comp_right _ β, ← quasiIso_iff_comp_left (mappingCone.map δ' δ α α hα),
    map_coneDesc, coneDesc_comp]
  simp only [hs]

end Transport

section Limit

variable {R : Type u} [CommRing R] {J : Type (u + 1)} [SmallCategory J]

section Unit
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- A map to the limit of a nonnegative complex which is an isomorphism onto the derived limit
computes the derived limit. -/
theorem computesLimit_of_isIso {K : CochainComplex (ModuleCat.{u + 1} R) ℕ}
    {M : CochainComplex (J ⥤ ModuleCat.{u + 1} R) ℕ}
    (u : K ⟶ (mc (lim : (J ⥤ ModuleCat.{u + 1} R) ⥤ _)).obj M)
    [IsIso (Plus.Q.map (posAfter lim u) ≫ lim.rightDerivedFunctorPlusUnit.app (pos M))] :
    ComputesLimit (extendAfter lim u) := by
  have : (pos M).obj.IsStrictlyGE 0 := ⟨fun i hi =>
    M.isZero_extend_X emb i (fun n h => hi n ((zero_add (n : ℤ)).trans h))⟩
  obtain ⟨I, i, hi, hI, hI'⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (pos M).obj 0
  let T : CochainComplex.Plus (J ⥤ ModuleCat.{u + 1} R) := ⟨I, ⟨0, hI'⟩⟩
  let f : pos M ⟶ T := ObjectProperty.homMk i
  have h₁ : IsIso (Plus.Q.map f) :=
    Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso _) _ hi
  have h₂ : IsIso (lim.rightDerivedFunctorPlusUnit.app T) :=
    acyclicUnit lim T (fun n => lim.rightAcyclic_of_injective (I.X n))
  have h₃ : IsIso (Plus.Q.map (posAfter lim u ≫ lim.mapCochainComplexPlus.map f)) := by
    rw [← isIso_comp_right_iff _ (lim.rightDerivedFunctorPlusUnit.app T)]
    have e : Plus.Q.map (posAfter lim u ≫ lim.mapCochainComplexPlus.map f) ≫
        lim.rightDerivedFunctorPlusUnit.app T =
        (Plus.Q.map (posAfter lim u) ≫ lim.rightDerivedFunctorPlusUnit.app (pos M)) ≫
          lim.rightDerivedFunctorPlus.map (Plus.Q.map f) := by
      rw [Functor.map_comp, Category.assoc, Category.assoc]
      exact congrArg (_ ≫ ·) (lim.rightDerivedFunctorPlusUnit.naturality f)
    rw [e]
    infer_instance
  have h₄ : IsIso (Q.map (extendAfter lim u ≫ (mz lim).map i)) :=
    @Functor.map_isIso _ _ _ _ _ _ Plus.ι _ h₃
  exact ⟨I, i, 0, hi, fun q hq => I.isZero_of_isStrictlyGE 0 q hq,
    fun q => limitAcyclic_of_injective _, (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp h₄⟩

end Unit

variable {S : Type u} [CommRing S] (σ : R →+* S)

instance restrict_preservesLimits :
    PreservesLimitsOfShape J (ModuleCat.restrictScalars.{u + 1} σ) :=
  (ModuleCat.extendRestrictScalarsAdj.{u + 1} σ).rightAdjoint_preservesLimits.preservesLimitsOfShape

/-- Restriction of scalars commutes with limits. -/
@[expose] def limitRestrict : (lim : (J ⥤ ModuleCat.{u + 1} S) ⥤ _) ⋙
    ModuleCat.restrictScalars.{u + 1} σ ≅
    resDiagFunctor σ ⋙ lim :=
  preservesLimitNatIso (ModuleCat.restrictScalars.{u + 1} σ)

/-- The projections of the comparison between restriction of scalars and limits. -/
theorem limitRestrict_π (G : J ⥤ ModuleCat.{u + 1} S) (j : J) :
    (limitRestrict σ).hom.app G ≫ limit.π ((resDiagFunctor σ).obj G) j =
      (ModuleCat.restrictScalars.{u + 1} σ).map (limit.π G j) := by
  rw [limitRestrict, preservesLimitNatIso_hom_app]
  exact preservesLimitIso_hom_π _ _ _

/-- Restriction of scalars applied to a map to a limit. -/
@[expose] def restrictFamily {N : CochainComplex (ModuleCat.{u + 1} S) ℤ}
    {L : CochainComplex (J ⥤ ModuleCat.{u + 1} S) ℤ}
    (v : N ⟶ (mz (lim : (J ⥤ ModuleCat.{u + 1} S) ⥤ _)).obj L) :
    (mz (res σ)).obj N ⟶ (mz lim).obj ((mz (resDiagFunctor σ)).obj L) :=
  (mz (res σ)).map v ≫ ((NatIso.mapHomologicalComplex (limitRestrict σ) (.up ℤ)).hom.app L)

/-- Restriction of scalars preserves maps computing derived limits. -/
theorem ComputesLimit.restrict {N : CochainComplex (ModuleCat.{u + 1} S) ℤ}
    {L : CochainComplex (J ⥤ ModuleCat.{u + 1} S) ℤ}
    {v : N ⟶ (mz (lim : (J ⥤ ModuleCat.{u + 1} S) ⥤ _)).obj L} (h : ComputesLimit v) :
    ComputesLimit (restrictFamily σ v) := by
  obtain ⟨I, i, b, hi, hb, hI, hv⟩ := h
  refine ⟨(mz (resDiagFunctor σ)).obj I, (mz (resDiagFunctor σ)).map i, b, inferInstance,
    fun q hq => (resDiagFunctor σ).map_isZero (hb q hq), fun q => limitAcyclic_restrict σ _ (hI q),
    ?_⟩
  have e := (NatIso.mapHomologicalComplex (limitRestrict (J := J) σ) (.up ℤ)).hom.naturality i
  have e' : restrictFamily σ v ≫ (mz lim).map ((mz (resDiagFunctor σ)).map i) =
      (mz (res σ)).map (v ≫ (mz lim).map i) ≫
        (NatIso.mapHomologicalComplex (limitRestrict (J := J) σ) (.up ℤ)).hom.app I := by
    rw [restrictFamily, Category.assoc, Functor.map_comp, Category.assoc]
    exact congrArg (_ ≫ ·) e.symm
  rw [e']
  infer_instance

/-- A scalar in the kernel annihilates maps to restricted complexes. -/
theorem scalar_kill (r : R) (hr : σ r = 0) {K : CochainComplex (ModuleCat.{u + 1} R) ℤ}
    {N : CochainComplex (ModuleCat.{u + 1} S) ℤ} (f : K ⟶ (mz (res σ)).obj N) :
    (r • 𝟙 K) ≫ f = 0 := by
  rw [scalar_natural]
  have : (r • 𝟙 ((mz (res σ)).obj N)) = 0 := by
    ext n x
    exact (congrArg (· • (show N.X n from x)) hr).trans (zero_smul S _)
  rw [this, comp_zero]

/-- A scalar in the kernel annihilates maps to restricted complexes of diagrams. -/
theorem scalar_kill_diagram (r : R) (hr : σ r = 0)
    {K : CochainComplex (J ⥤ ModuleCat.{u + 1} R) ℤ}
    {N : CochainComplex (J ⥤ ModuleCat.{u + 1} S) ℤ} (f : K ⟶ (mz (resDiagFunctor σ)).obj N) :
    (r • 𝟙 K) ≫ f = 0 := by
  rw [scalar_natural]
  have : (r • 𝟙 ((mz (resDiagFunctor σ)).obj N)) = 0 := by
    ext n j x
    exact (congrArg (· • (show (N.X n).obj j from x)) hr).trans (zero_smul S _)
  rw [this, comp_zero]

end Limit

section Sections

variable {l : ℕ} [Fact l.Prime] {P Q' : BP.{u} l} (a : P ⟶ Q') {D₀ : Type (u + 1)}
  [SmallCategory D₀] (V : D₀ ⥤ (PadicFormalTarget P)ᵒᵖ) (X : PadicFormalTarget P)
  (c : (Functor.const D₀).obj (op X) ⟶ V)

private theorem changeTests_transition {i j : D₀} (g : i ⟶ j) (n : ℕ) :
    (sectionMapC P (V.map g).unop).f n ≫ (changeTestsAt a (V.obj j).unop).f n =
      (changeTestsAt a (V.obj i).unop).f n ≫
        (ModuleCat.restrictScalars.{u + 1} a.hom.toRingHom).map
          ((sectionMapC Q' (bcMap a (V.map g).unop)).f n) :=
  ((changeTestsComplex a V).f n).naturality g

/-- The change-of-prism maps commute with pullback along maps of targets. -/
theorem changeTestsAt_natural {X Y : PadicFormalTarget P} (f : X ⟶ Y) (n : ℕ) :
    (sectionMapC P f).f n ≫ (changeTestsAt a X).f n =
      (changeTestsAt a Y).f n ≫
        (ModuleCat.restrictScalars.{u + 1} a.hom.toRingHom).map
          ((sectionMapC Q' (bcMap a f)).f n) := by
  let W : AsSmall.{u + 1} WalkingParallelPair ⥤ (PadicFormalTarget P)ᵒᵖ :=
    AsSmall.down ⋙ parallelPair f.op f.op
  exact changeTests_transition a W (AsSmall.up.map WalkingParallelPairHom.left) n

private theorem lift_square {C : Type*} [Category* C] {A B B' L L' E E' : C} {f : A ⟶ L}
    {g : L ⟶ L'} {p : L' ⟶ E'} {q : L ⟶ E} {e : E ⟶ E'} {h : A ⟶ B} {k : B ⟶ B'} {m : B' ⟶ L'}
    {k' : B ⟶ E'} {t : B' ⟶ E'} {s : A ⟶ E} (h₁ : g ≫ p = q ≫ e) (h₂ : f ≫ q = s) (h₃ : m ≫ p = t)
    (h₄ : k ≫ t = k') (h₅ : s ≫ e = h ≫ k') : (f ≫ g) ≫ p = ((h ≫ k) ≫ m) ≫ p := by
  rw [Category.assoc, h₁, reassoc_of% h₂, h₅, Category.assoc, h₃, Category.assoc, h₄]

/-- The square of complexes behind the restriction square over `X` and a diagram over `X`. -/
theorem family_square_nat (c' : (Functor.const D₀).obj (op (bc a X)) ⟶ V ⋙ (bcFunctor a).op)
    (hc : ∀ i, (c'.app i).unop = bcMap a (c.app i).unop) :
    familyComplex P V X c ≫ (mc lim).map (changeTestsComplex a V) =
      (changeTestsAt a X ≫ (mc (res a.hom.toRingHom)).map (familyComplex Q' _ (bc a X) c')) ≫
        (((limitRestrict (J := D₀) a.hom.toRingHom).hom).mapHomologicalComplex (.up ℕ)).app
          (sectionComplex Q' (V ⋙ (bcFunctor a).op)) := by
  ext1 n
  refine limit.hom_ext fun i => ?_
  let ρ := ModuleCat.restrictScalars.{u + 1} a.hom.toRingHom
  let G := (sectionComplex Q' (V ⋙ (bcFunctor a).op)).X n
  exact lift_square (limMap_π ((changeTestsComplex a V).f n) i) (familyComplex_π P V X c n i)
    (limitRestrict_π a.hom.toRingHom G i)
    ((ρ.map_comp _ _).symm.trans (congrArg ρ.map ((familyComplex_π Q' _ (bc a X) c' n i).trans
      (congrArg (fun u => (sectionMapC Q' u).f n) (hc i)))))
    (changeTestsAt_natural a (c.app i).unop n)

/-- The restriction square, after extension by zero to complexes indexed by the integers. -/
theorem family_square (c' : (Functor.const D₀).obj (op (bc a X)) ⟶ V ⋙ (bcFunctor a).op)
    (hc : ∀ i, (c'.app i).unop = bcMap a (c.app i).unop) :
    extendAfter lim (familyComplex P V X c) ≫
        (mz lim).map (extendAfter (resDiagFunctor a.hom.toRingHom) (changeTestsComplex a V)) =
      extendAfter (ModuleCat.restrictScalars.{u + 1} a.hom.toRingHom) (changeTestsAt a X) ≫
        restrictFamily a.hom.toRingHom (extendAfter lim (familyComplex Q' _ (bc a X) c')) := by
  refine (extendAfter_paste _ _ _ _).trans ?_
  rw [family_square_nat a V X c c' hc, restrictFamily, ← Category.assoc]
  erw [extendAfter_paste]
  exact (extendAfter_transform (limitRestrict a.hom.toRingHom).hom _).symm

/-- The comparison over an entry of the diagram, seen inside the evaluation of the comparison of
diagrams. -/
theorem changeTestsComplex_eval (i : D₀) :
    extendAfter ((evaluation D₀ (ModuleCat.{u + 1} P.obj.carrier)).obj i)
        (evalSectionComplexIso P V i).inv ≫
      (mz ((evaluation D₀ (ModuleCat.{u + 1} P.obj.carrier)).obj i)).map
        (extendAfter (resDiagFunctor a.hom.toRingHom) (changeTestsComplex a V)) =
    extendAfter (ModuleCat.restrictScalars.{u + 1} a.hom.toRingHom)
        (changeTestsAt a (V.obj i).unop) ≫
      (mz (res a.hom.toRingHom)).map
        (extendAfter ((evaluation D₀ (ModuleCat.{u + 1} Q'.obj.carrier)).obj i)
          (evalSectionComplexIso Q' (V ⋙ (bcFunctor a).op) i).inv) := by
  let ev := (evaluation D₀ (ModuleCat.{u + 1} Q'.obj.carrier)).obj i
  let ρ := ModuleCat.restrictScalars.{u + 1} a.hom.toRingHom
  have h : (evalSectionComplexIso P V i).inv ≫
      (mc ((evaluation D₀ (ModuleCat.{u + 1} P.obj.carrier)).obj i)).map (changeTestsComplex a V) =
      changeTestsAt a (V.obj i).unop ≫ (mc (res a.hom.toRingHom)).map
        (evalSectionComplexIso Q' (V ⋙ (bcFunctor a).op) i).inv := by
    ext n : 1
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  exact (extendAfter_paste _ _ _ _).trans ((congrArg (extendAfter (ev ⋙ ρ)) h).trans
    (extendAfter_paste ev ρ (changeTestsAt a (V.obj i).unop) _).symm)

/-- The restriction map over a target, on complexes indexed by the integers. -/
@[expose] def restrictModel (X : PadicFormalTarget P) :
    (sectionObjC P X).extend emb ⟶
      (mz (ModuleCat.restrictScalars.{u + 1} a.hom.toRingHom)).obj
        ((sectionObjC Q' (bc a X)).extend emb) :=
  extendAfter (ModuleCat.restrictScalars.{u + 1} a.hom.toRingHom) (changeTestsAt a X)

/-- The restriction maps over a diagram of targets, on complexes indexed by the integers. -/
@[expose] def restrictDiagramModel :
    (sectionComplex P V).extend emb ⟶
      (mz (resDiagFunctor a.hom.toRingHom)).obj
        ((sectionComplex Q' (V ⋙ (bcFunctor a).op)).extend emb) :=
  extendAfter (resDiagFunctor a.hom.toRingHom) (changeTestsComplex a V)

variable {V X} in
/-- Sections over a target compute the derived limit over a diagram as soon as the canonical map is
an isomorphism. -/
theorem computesLimit_family [h : IsIso (toRlim P V X c)] :
    ComputesLimit (extendAfter lim (familyComplex P V X c)) := by
  have h₁ : IsIso (Plus.ι.map (Plus.Q.map (posAfter lim (familyComplex P V X c)) ≫
      lim.rightDerivedFunctorPlusUnit.app (sectionComplexPlus P V))) :=
    (isIso_comp_left_iff (roosToDelta P X).inv _).mp h
  have h₂ : IsIso (Plus.Q.map (posAfter lim (familyComplex P V X c)) ≫
      lim.rightDerivedFunctorPlusUnit.app (pos (sectionComplex P V))) :=
    @isIso_of_fully_faithful _ _ _ _ Plus.ι _ _ _ _ _ h₁
  exact computesLimit_of_isIso _

/-- The target of the comparison over an entry, inside the evaluation of the diagram. -/
private def evalTarget (i : D₀) :
    (mz (ModuleCat.restrictScalars.{u + 1} a.hom.toRingHom)).obj
        ((sectionObjC Q' (bc a (V.obj i).unop)).extend emb) ⟶
      (mz ((evaluation D₀ (ModuleCat.{u + 1} P.obj.carrier)).obj i)).obj
        ((mz (resDiagFunctor a.hom.toRingHom)).obj
          ((sectionComplex Q' (V ⋙ (bcFunctor a).op)).extend emb)) :=
  (mz (ModuleCat.restrictScalars.{u + 1} a.hom.toRingHom)).map
    (extendAfter ((evaluation D₀ (ModuleCat.{u + 1} Q'.obj.carrier)).obj i)
      (evalSectionComplexIso Q' (V ⋙ (bcFunctor a).op) i).inv)

private theorem evalTarget_quasiIso (i : D₀) : QuasiIso (evalTarget a V i) := by
  have h := extendAfter_isIso ((evaluation D₀ (ModuleCat.{u + 1} Q'.obj.carrier)).obj i)
    (evalSectionComplexIso Q' (V ⋙ (bcFunctor a).op) i).inv
  have h' : IsIso (evalTarget a V i) :=
    (mz (ModuleCat.restrictScalars.{u + 1} a.hom.toRingHom)).map_isIso
      (extendAfter ((evaluation D₀ (ModuleCat.{u + 1} Q'.obj.carrier)).obj i)
        (evalSectionComplexIso Q' (V ⋙ (bcFunctor a).op) i).inv)
  infer_instance

private theorem evalTarget_square (i : D₀) :
    extendAfter ((evaluation D₀ (ModuleCat.{u + 1} P.obj.carrier)).obj i)
        (evalSectionComplexIso P V i).inv ≫
      (mz ((evaluation D₀ (ModuleCat.{u + 1} P.obj.carrier)).obj i)).map
        (restrictDiagramModel a V) =
    restrictModel a (V.obj i).unop ≫ evalTarget a V i :=
  changeTestsComplex_eval a V i

/-- If the restriction map is a quasi-isomorphism over every entry of a diagram computing sections
over `X`, then it is one over `X`. -/
theorem restrictModel_quasiIso (c' : (Functor.const D₀).obj (op (bc a X)) ⟶ V ⋙ (bcFunctor a).op)
    (hc : ∀ i, (c'.app i).unop = bcMap a (c.app i).unop)
    [IsIso (toRlim P V X c)] [IsIso (toRlim Q' (V ⋙ (bcFunctor a).op) (bc a X) c')]
    (h : ∀ i, QuasiIso (restrictModel a (V.obj i).unop)) : QuasiIso (restrictModel a X) := by
  have hd : QuasiIso (restrictDiagramModel a V) := by
    rw [HomologicalComplex.quasiIso_iff_evaluation]
    intro i
    have h₁ := extendAfter_isIso ((evaluation D₀ (ModuleCat.{u + 1} P.obj.carrier)).obj i)
      (evalSectionComplexIso P V i).inv
    have h₂ := evalTarget_quasiIso a V i
    have h₃ := h i
    refine (quasiIso_iff_comp_left (extendAfter
      ((evaluation D₀ (ModuleCat.{u + 1} P.obj.carrier)).obj i)
        (evalSectionComplexIso P V i).inv) _).mp ?_
    rw [evalTarget_square]
    infer_instance
  exact (computesLimit_family c).quasiIso ((computesLimit_family c').restrict a.hom.toRingHom)
    (restrictDiagramModel a V) _ (family_square a V X c c' hc)

/-- For Complete Theorem II.3.8.2.1, display (II.3.8.2.3), p. 208. If `r` lies in the kernel and
the restriction map from the cofibre of `r` is a quasi-isomorphism over every entry of a diagram
computing sections over `X`, then it is one over `X`. -/
theorem coneDesc_restrictModel_quasiIso
    (c' : (Functor.const D₀).obj (op (bc a X)) ⟶ V ⋙ (bcFunctor a).op)
    (hc : ∀ i, (c'.app i).unop = bcMap a (c.app i).unop)
    [IsIso (toRlim P V X c)] [IsIso (toRlim Q' (V ⋙ (bcFunctor a).op) (bc a X) c')]
    (r : P.obj.carrier) (hr : a.hom.toRingHom r = 0)
    (h : ∀ i, QuasiIso (coneDesc (r • 𝟙 _) (restrictModel a (V.obj i).unop)
      (scalar_kill _ r hr _))) :
    QuasiIso (coneDesc (r • 𝟙 _) (restrictModel a X) (scalar_kill _ r hr _)) := by
  have hd : QuasiIso (coneDesc (r • 𝟙 _) (restrictDiagramModel a V)
      (scalar_kill_diagram _ r hr _)) := by
    rw [HomologicalComplex.quasiIso_iff_evaluation]
    intro i
    let ev := (evaluation D₀ (ModuleCat.{u + 1} P.obj.carrier)).obj i
    have h₁ := extendAfter_isIso ev (evalSectionComplexIso P V i).inv
    have h₂ := evalTarget_quasiIso a V i
    have h₃ := h i
    have e := coneDesc_functor ev (r • 𝟙 _) (restrictDiagramModel a V)
      (scalar_kill_diagram _ r hr _)
    refine (congrArg (fun t => QuasiIso t) e).mpr ?_
    have h₄ := (coneDesc_transport ((mz ev).map (r • 𝟙 _)) (r • 𝟙 _)
      ((mz ev).map (restrictDiagramModel a V)) (restrictModel a (V.obj i).unop)
      (by rw [← Functor.map_comp, scalar_kill_diagram _ r hr, Functor.map_zero])
      (scalar_kill _ r hr _) (extendAfter ev (evalSectionComplexIso P V i).inv)
      (evalTarget a V i)
      (by
        have t : (mz ev).map (r • 𝟙 ((sectionComplex P V).extend emb)) = r • 𝟙 _ := rfl
        rw [t, scalar_natural])
      (evalTarget_square a V i)).mp h₃
    infer_instance
  exact coneDesc_quasiIso r (computesLimit_family c)
    ((computesLimit_family c').restrict a.hom.toRingHom)
    (restrictDiagramModel a V) _ (family_square a V X c c' hc) _ _

end Sections

end Masullo.ADIV.PrimeComparison.ProjectionDescent
