module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PushComposition_Sites
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PushComposition_Periods
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_FormalSections_Functoriality

/-!
# Direct images of period complexes under composition of models

Paper: Complete, Theorem I.3.5.3.1, p. 102. BMS Proposition 9.14, first half.
The specialization squares of two composable maps of models paste. Together with the composition
law for completed period complexes this gives the composition law on derived direct images.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FormalLeg

open CategoryTheory CategoryTheory.Limits Opposite ProEtale TauCeti
open AnalyticSite Analytification AnalyticEtale PullbackClosure PullbackFinal ProperPullback
open PushComposition
open Stacks.DerivedFunctor
open scoped NormedField Valued
open AlgebraicGeometry (Scheme Spec)
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

attribute [local instance 10000] directSheafify

private theorem paste_squares {𝒞 : Type*} [Category* 𝒞] {A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ : 𝒞}
    {y : A₀ ≅ A₁} {d : A₁ ⟶ A₂} {s : A₀ ⟶ A₃} {yg : A₃ ≅ A₂} {xg : A₃ ⟶ A₄} {t : A₀ ⟶ A₅}
    {yf : A₅ ≅ A₄} {x : A₀ ⟶ A₆} {o : A₆ ⟶ A₇} {xf : A₅ ⟶ A₇}
    (h₁ : y.hom ≫ d = s ≫ yg.hom) (h₂ : t ≫ yf.hom = s ≫ xg) (h₃ : t ≫ xf = x ≫ o) :
    (y.inv ≫ x) ≫ o = d ≫ (yg.inv ≫ xg) ≫ yf.inv ≫ xf := by
  rw [← cancel_epi y.hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [reassoc_of% h₁, Iso.hom_inv_id_assoc, ← reassoc_of% h₂, Iso.hom_inv_id_assoc, h₃]

section Squares

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[K])} (D : ModelCover p)
    [AlgebraicGeometry.IsSeparated p]

/-- Maps between inverse images of opens in the pro-étale site are unique. -/
private theorem openMaps_unique {S S' : FormalOpens (formalSpace p)}
    (a b : (ν_formal D).obj S ⟶ (ν_formal D).obj S') : a = b := by
  apply InducedCategory.hom_ext
  let φ := constProFullyFaithful (AnalyticEtale D.rigid)
  rw [← φ.map_preimage a.hom, ← φ.map_preimage b.hom]
  exact congrArg (constPro _).map (openUnique (rigid_analytic D) (specialization D) _ _)

private theorem openMaps_unique_iso {S S' : FormalOpens (formalSpace p)}
    {V : AnalyticProEtale D.rigid (rigid_analytic D)} (e : V ≅ (ν_formal D).obj S')
    (a b : (ν_formal D).obj S ⟶ V) : a = b :=
  (cancel_mono e.hom).mp (openMaps_unique D _ _)

end Squares

private theorem refl_square {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] (T : 𝒞 ⥤ 𝒟) {X : 𝒞} {V : 𝒟}
    (a : T.obj X ⟶ V) : T.map (𝟙 X) ≫ a = a ≫ 𝟙 V := by
  rw [T.map_id, Category.id_comp, Category.comp_id]

section Coherence

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y Z W : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    {q : Z ⟶ Spec (CommRingCat.of 𝒪[c.C])} {r : W ⟶ Spec (CommRingCat.of 𝒪[c.C])}
    (D : ModelCover p) (E : ModelCover q) (F : ModelCover r)
    [AlgebraicGeometry.IsSeparated p] [AlgebraicGeometry.IsSeparated q]
    [AlgebraicGeometry.IsSeparated r]

local notation "A" => (ULift (Ainf c) : Type 1)
local notation "JP" D:max => ProEtale.analyticTopology (ModelCover.rigid D) (rigid_analytic D)
local notation "m" D:max E:max f:max h:max => (formalMap D E f h :
  ModelCover.rigid D ⟶ ModelCover.rigid E)
local notation "U" D:max E:max f:max h:max => proChange (X := ModelCover.rigid E)
  (Y := ModelCover.rigid D) (m D E f h) (rigid_analytic E) (rigid_analytic D)
local notation "κ[" D ", " E ", " F ", " f ", " hf ", " g ", " hg ", " hfg "]" =>
  proChangeOf (X := ModelCover.rigid F) (Y := ModelCover.rigid E) (Z := ModelCover.rigid D)
    (m E F g hg) (m D E f hf) (m D F (f ≫ g) hfg) (rigid_analytic F) (rigid_analytic E)
    (rigid_analytic D) (formalMap_comp D E F f g hf hg)

local instance composite_continuous (f : Y ⟶ Z) (hf : f ≫ q = p) :
    (ν_formal E ⋙ U D E f hf).IsContinuous (formalZariski q) (JP D) :=
  Functor.isContinuous_comp (ν_formal E) (U D E f hf) (formalZariski q) (JP E) (JP D)

/-- The comparison of specialization squares respects composition of maps of models. -/
theorem RνFormalChangeIso_comp (f : Y ⟶ Z) (hf : f ≫ q = p) (g : Z ⟶ W) (hg : g ≫ r = q)
    (hfg : (f ≫ g) ≫ r = p) (M : DerivedCategory (Sheaf (JP D) (ModuleCat.{1} A))) :
    (PullbackClosure.RνFormalChangeIso A D F (f ≫ g) hfg).inv.app M ≫
        (derivedPushTriangle (formalZariski r) (formalZariski q) (formalZariski p) A
          (formalOpenMap g hg) (formalOpenMap f hf) (formalOpenMap (f ≫ g) hfg)
          (Iso.refl _)).hom.app ((RνFormal A D).obj M) =
      (RνFormal A F).map ((derivedPushComparison (JP F) (JP E) (JP D) A (U E F g hg) (U D E f hf)
          (U D F (f ≫ g) hfg) κ[D, E, F, f, hf, g, hg, hfg]).app M) ≫
        (PullbackClosure.RνFormalChangeIso A E F g hg).inv.app
          ((derivedPush (JP E) (JP D) A (U D E f hf)).obj M) ≫
          (derivedPush (formalZariski r) (formalZariski q) A (formalOpenMap g hg)).map
            ((PullbackClosure.RνFormalChangeIso A D E f hf).inv.app M) := by
  let κ := κ[D, E, F, f, hf, g, hg, hfg]
  let e₃ : (ν_formal F ⋙ U E F g hg) ⋙ U D E f hf ≅ ν_formal F ⋙ U D F (f ≫ g) hfg :=
    Functor.isoWhiskerLeft (ν_formal F) κ
  let sg := (formalMap_νChange E F g hg).symm
  let sf := (formalMap_νChange D E f hf).symm
  let s := (formalMap_νChange D F (f ≫ g) hfg).symm
  let e₄ : formalOpenMap g hg ⋙ ν_formal E ⋙ U D E f hf ≅ ν_formal F ⋙ U D F (f ≫ g) hfg :=
    Functor.isoWhiskerRight sg (U D E f hf) ≪≫ e₃
  have a₁ := derivedPushComparison_assoc (formalZariski r) (JP F) (JP E) (JP D) A
    (ν_formal F) (U E F g hg) (U D E f hf) (ν_formal F ⋙ U E F g hg) (U D F (f ≫ g) hfg)
    (ν_formal F ⋙ U D F (f ≫ g) hfg) (Iso.refl _) κ e₃ (Iso.refl _)
    (fun X => refl_square (U D E f hf) (κ.hom.app ((ν_formal F).obj X))) M
  have a₂ := derivedPushComparison_assoc (formalZariski r) (formalZariski q) (JP E) (JP D) A
    (formalOpenMap g hg) (ν_formal E) (U D E f hf) (ν_formal F ⋙ U E F g hg)
    (ν_formal E ⋙ U D E f hf) (ν_formal F ⋙ U D F (f ≫ g) hfg) sg (Iso.refl _) e₃ e₄
    (fun X => (Category.id_comp _).symm) M
  have a₃ := derivedPushComparison_assoc (formalZariski r) (formalZariski q) (formalZariski p)
    (JP D) A (formalOpenMap g hg) (formalOpenMap f hf) (ν_formal D) (formalOpenMap (f ≫ g) hfg)
    (ν_formal E ⋙ U D E f hf) (ν_formal F ⋙ U D F (f ≫ g) hfg) (Iso.refl _) sf s e₄
    (fun X => openMaps_unique_iso D (s.symm.app X) _ _) M
  have i₁ := derivedPushComparison_isIso (formalZariski r) (JP F) (JP D) A (ν_formal F)
    (U D F (f ≫ g) hfg) (ν_formal F ⋙ U D F (f ≫ g) hfg) (Iso.refl _)
  have i₂ := derivedPushComparison_isIso (formalZariski r) (JP F) (JP E) A (ν_formal F)
    (U E F g hg) (ν_formal F ⋙ U E F g hg) (Iso.refl _)
  have i₃ := derivedPushComparison_isIso (formalZariski q) (JP E) (JP D) A (ν_formal E)
    (U D E f hf) (ν_formal E ⋙ U D E f hf) (Iso.refl _)
  let Rf := (derivedPush (JP E) (JP D) A (U D E f hf)).obj M
  let y := (asIso (derivedPushComparison (formalZariski r) (JP F) (JP D) A (ν_formal F)
    (U D F (f ≫ g) hfg) (ν_formal F ⋙ U D F (f ≫ g) hfg) (Iso.refl _))).app M
  let yg := (asIso (derivedPushComparison (formalZariski r) (JP F) (JP E) A (ν_formal F)
    (U E F g hg) (ν_formal F ⋙ U E F g hg) (Iso.refl _))).app Rf
  let yf := (derivedPush (formalZariski r) (formalZariski q) A (formalOpenMap g hg)).mapIso
    ((asIso (derivedPushComparison (formalZariski q) (JP E) (JP D) A (ν_formal E)
      (U D E f hf) (ν_formal E ⋙ U D E f hf) (Iso.refl _))).app M)
  have k := paste_squares (y := y) (yg := yg) (yf := yf) a₁ a₂ a₃
  refine k.trans ?_
  rw [show (PullbackClosure.RνFormalChangeIso A D E f hf).inv.app M = _ ≫ _ from rfl,
    Functor.map_comp]
  rfl

private theorem chain_push {𝒵 𝒬 : Type*} [Category* 𝒵] [Category* 𝒬] (G : 𝒬 ⥤ 𝒵)
    {A₁ A₂ A₃ A₄ A₅ : 𝒵} {B₁ B₂ B₃ : 𝒬} {k : A₁ ⟶ A₂} {c₁ : A₂ ⟶ A₃} {o : A₃ ⟶ G.obj B₃}
    {d : A₂ ⟶ A₅} {c₂ : A₅ ⟶ G.obj B₂} {b : B₂ ⟶ B₃} {kg : A₁ ⟶ A₄} {n : A₄ ⟶ A₅}
    {c₃ : A₄ ⟶ G.obj B₁} {a : B₁ ⟶ B₂} (hs : c₁ ≫ o = d ≫ c₂ ≫ G.map b)
    (hp : k ≫ d = kg ≫ n) (hn : n ≫ c₂ = c₃ ≫ G.map a) :
    (k ≫ c₁) ≫ o = (kg ≫ c₃) ≫ G.map (a ≫ b) := by
  rw [Category.assoc, hs, reassoc_of% hp, reassoc_of% hn, G.map_comp, Category.assoc]

/-- Paper: Complete, Theorem I.3.5.3.1, p. 102. BMS Proposition 9.14, first half.
The maps of completed period complexes into derived direct images respect composition of maps of
separated models. -/
theorem periodPushComposition (f : Y ⟶ Z) (hf : f ≫ q = p) (g : Z ⟶ W) (hg : g ≫ r = q)
    (hfg : (f ≫ g) ≫ r = p) : PeriodPushComposition c D E F f hf g hg hfg := by
  have hs := RνFormalChangeIso_comp c D E F f hf g hg hfg (formalPeriodComplex c D)
  have hp := congrArg (RνFormal A F).map (formalPeriodComplex_pullback_comp c D E F f hf g hg hfg)
  rw [Functor.map_comp, Functor.map_comp] at hp
  exact chain_push
    (derivedPush (formalZariski r) (formalZariski q) A (formalOpenMap g hg))
    (a := (RνFormal A E).map (formalPeriodComplex_pullback c D E f hf)) hs hp
    ((PullbackClosure.RνFormalChangeIso A E F g hg).inv.naturality
      (formalPeriodComplex_pullback c D E f hf))

end Coherence

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg
