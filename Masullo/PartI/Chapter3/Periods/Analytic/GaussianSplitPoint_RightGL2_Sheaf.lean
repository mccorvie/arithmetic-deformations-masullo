module

public import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_RightGL2_Cover
import Masullo.PartI.Chapter3.Periods.Analytic.GaussianSplitPoint_RightGL2_Sheaf_Imports

/-!
# A level-`1` section on the Gaussian model is determined by its two split values

Paper: Complete, Theorem I.3.5.3.2 c5, p. 104. A section of the constant sheaf `ℤ/3` on the rigid
analytic étale site of the formal generic fibre of the Gaussian model vanishes once its values at
the two split points vanish (`eq_zero_of_splitSectionValue`). The rigid chart maps of the split
points are open immersions that are jointly surjective (`splitMap_cover`), so they give a covering
family. On each member the constant sheaf has the sections of the point: every étale space over the
point with a point has a section, and every covering sieve contains every arrow out of that member.
Pullback along the chart map is then a surjection between two copies of `ℤ/3`, by the retraction
given by the structure map, hence a bijection; the sheaf condition concludes.

Generic facts about ordinary pullback of sections are recorded on the way: functoriality
(`pullSection_pullSection`, `pullSection_identity`) and additivity (`pullSection_add`,
`pullSection_zero`).
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.ProperBetaBMS57.FiniteStage.Chart

open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations.PrismaticSite.AnalyticSite AnalyticEtale ProperBeta

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

local notation "Ab₁" => (AddCommGrpCat : Type 2)

variable {V W : TauCeti.AdicSpace.{0}} (A : Chart V) (B : Chart W) (f : W ⟶ V) (Z : Ab₁)

local notation "Cst(" A ")" => Functor.obj (constantSheaf (Chart.J A) Ab₁) Z
local notation "Sec(" A ")" =>
  Functor.obj (Functor.obj (sheafSections (Chart.J A) Ab₁) (op (Chart.T A))) Cst(A)

/-- Ordinary pullback of a section along `f` factors through restriction of the section to any
object `U` of the site of `V` that receives a map from the terminal object of the site of `W`
after base change. -/
private theorem exists_pullSection_restrict (U : AnalyticEtale V) (ι : U ⟶ A.T)
    (s : B.T ⟶ (baseChange f B.analytic).obj U) :
    ∃ ρ : (Functor.obj (Cst(A)).obj (op U) : Ab₁) →+ (Sec(B) : Ab₁), ∀ x : (Sec(A) : Ab₁),
      A.pullSection B f Z x = ρ ((Cst(A)).obj.map ι.op x) := by
  have := finiteLimits A.analytic
  have := A.continuous B f
  have := baseChange_preservesFiniteLimits f A.analytic B.analytic
  let F := baseChange f B.analytic
  let a := (A.terminal.isTerminalObj F _).from B.T
  let g := (F.sheafAdjunctionContinuous Ab₁ A.J B.J).homEquiv _ _
    ((constantIso A.J B.J F A.terminal B.terminal).hom.app Z)
  have ha : a = s ≫ F.map ι := (A.terminal.isTerminalObj F _).hom_ext _ _
  refine ⟨(g.hom.app (op U) ≫ (Cst(B)).obj.map s.op).hom, fun x => ?_⟩
  have hn := congrArg (fun h => (ConcreteCategory.hom h) x) (g.hom.naturality ι.op)
  change (Cst(B)).obj.map a.op (g.hom.app (op A.T) x) = _
  rw [ha]
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hn
  have hn' : ConcreteCategory.hom ((Cst(B)).obj.map (F.map ι).op)
      (ConcreteCategory.hom (g.hom.app (op A.T)) x) =
      ConcreteCategory.hom (g.hom.app (op U)) (ConcreteCategory.hom ((Cst(A)).obj.map ι.op) x) :=
    hn.symm
  rw [op_comp, Functor.map_comp]
  erw [ConcreteCategory.comp_apply, hn']
  rfl

/-- Ordinary pullback of sections is functorial. -/
theorem pullSection_pullSection {X : TauCeti.AdicSpace.{0}} (D : Chart X) (g : X ⟶ W) (x : (Sec(A) : Ab₁)) :
    B.pullSection D g Z (A.pullSection B f Z x) = A.pullSection D (g ≫ f) Z x := by
  rw [← readZero_pull, ← readZero_pull, ← readZero_pull, AddEquiv.symm_apply_apply, ← A.comp]
  rfl

/-- Ordinary pullback of sections along the identity is the identity. -/
theorem pullSection_identity (x : (Sec(A) : Ab₁)) : A.pullSection A (𝟙 V) Z x = x := by
  rw [← readZero_pull, identity]
  exact AddEquiv.apply_symm_apply _ _

/-- Ordinary pullback of sections is additive. -/
theorem pullSection_add (x y : (Sec(A) : Ab₁)) :
    A.pullSection B f Z (x + y) = A.pullSection B f Z x + A.pullSection B f Z y := by
  rw [← readZero_pull, ← readZero_pull, ← readZero_pull, map_add, map_add, map_add]

/-- Ordinary pullback of sections sends zero to zero. -/
theorem pullSection_zero : A.pullSection B f Z 0 = 0 := by
  rw [← readZero_pull, map_zero, map_zero, map_zero]

/-- A section of a constant sheaf vanishing on every member of a jointly surjective family over
the terminal object vanishes. -/
private theorem eq_zero_of_family {ι : Type} (U : ι → AnalyticEtale V)
    (hcov : ∀ y : ((toAdic V).obj A.T).obj,
      ∃ i, y ∈ Set.range ((toAdic V).map (A.terminal.from (U i))).hom.base)
    (x : (Sec(A) : Ab₁)) (hx : ∀ i, (Cst(A)).obj.map (A.terminal.from (U i)).op x = 0) : x = 0 := by
  let S := Sieve.ofArrows U (fun i => A.terminal.from (U i))
  have hS : S ∈ A.J A.T := by
    rw [A.eq, mem_topology A.analytic]
    intro y
    obtain ⟨i, hi⟩ := hcov y
    exact ⟨U i, _, Sieve.ofArrows_mk _ _ i, hi⟩
  let E : Ab₁ := AddCommGrpCat.of (ULift.{1} ℤ)
  have hsep := Presieve.IsSheaf.isSeparated ((Cst(A)).property E) S hS
  let t : E ⟶ (Cst(A)).obj.obj (op A.T) :=
    AddCommGrpCat.ofHom ((zmultiplesHom _ x).comp AddEquiv.ulift.toAddMonoidHom)
  have ht : t = 0 := by
    refine hsep.ext (fun Y g hg => ?_)
    obtain ⟨_, h, _, ⟨i⟩, rfl⟩ := hg
    change t ≫ (Cst(A)).obj.map (h ≫ A.terminal.from (U i)).op =
      0 ≫ (Cst(A)).obj.map (h ≫ A.terminal.from (U i)).op
    rw [Limits.zero_comp]
    ext n
    rw [ConcreteCategory.comp_apply, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    change ConcreteCategory.hom ((Cst(A)).obj.map h.op)
      (ConcreteCategory.hom ((Cst(A)).obj.map (A.terminal.from (U i)).op) (n.down • x)) = 0
    rw [map_zsmul, hx i, smul_zero, map_zero]
  have h1 : t (ULift.up 1) = x := by
    change (zmultiplesHom _ x) 1 = x
    rw [zmultiplesHom_apply, one_zsmul]
  rw [← h1, ht]
  rfl

/-- If every étale space over `W` with a point has a section, then on the site of `V` every
covering sieve contains every arrow out of the object given by an étale map `m : W ⟶ V`. -/
private theorem sieve_mem_of_sections (hW : W.IsLocallyNoetherianAnalytic)
    (hm : TauCeti.AdicSpace.IsEtaleLocalDescription f)
    (w₀ : W.obj)
    (hsec : ∀ (V' : AnalyticEtale W) (_ : ((toAdic W).obj V').obj),
      Nonempty (AnalyticEtale.base hW ⟶ V')) :
    ∀ (U : AnalyticEtale V) (R : Sieve U), R ∈ A.J U → ∀ u : AnalyticEtale.mk f hm ⟶ U, R u := by
  intro U R hR u
  rw [A.eq] at hR
  have hT : R.pullback u ∈ topology V (AnalyticEtale.mk f hm) := (topology V).pullback_stable u hR
  obtain ⟨V', g, hg, ⟨v, -⟩⟩ := (mem_topology A.analytic).mp hT w₀
  let V'' : AnalyticEtale W := AnalyticEtale.mk ((toAdic V).map g) (etale_map A.analytic g)
  obtain ⟨σ⟩ := hsec V'' v
  let σ' : W ⟶ (toAdic V).obj V' := (toAdic W).map σ
  have hσ : σ' ≫ (toAdic V).map g = 𝟙 W := w σ
  let τ : AnalyticEtale.mk f hm ⟶ V' := homMk σ' (by
    rw [← w g]
    erw [← Category.assoc, hσ]
    exact Category.id_comp _)
  have hτ : τ ≫ g = 𝟙 _ := (toAdic V).map_injective (by
    rw [Functor.map_comp, CategoryTheory.Functor.map_id]
    exact hσ)
  have h := (R.pullback u).downward_closed hg τ
  rw [hτ, Sieve.pullback_apply, Category.id_comp] at h
  exact h

/-- The structure map of the terminal object of a chart is injective on points. -/
private theorem terminal_injective : Function.Injective ((A.T).π.hom.base) := by
  let e := (baseIsTerminal A.analytic).from A.T
  let e' := A.terminal.from (AnalyticEtale.base A.analytic)
  have h1 : e ≫ e' = 𝟙 _ := A.terminal.hom_ext _ _
  have h2 : (toAdic V).map e = A.T.π := (Category.comp_id _).symm.trans (w e)
  intro a b hab
  have h3 := congrArg (fun t => ((toAdic V).map e').hom.base t) hab
  dsimp only at h3
  rw [← h2] at h3
  have h4 (c) : ((toAdic V).map e').hom.base (((toAdic V).map e).hom.base c) = c := by
    rw [← TauCeti.PreAdicSpace.comp_base_apply, ← ObjectProperty.FullSubcategory.comp_hom,
      ← Functor.map_comp, h1, CategoryTheory.Functor.map_id]
    rfl
  exact (h4 a).symm.trans (h3.trans (h4 b))

/-- A section of a constant sheaf with finite value group vanishes once its pullbacks along a
jointly surjective family of étale maps with retractions vanish, provided the sections over every
member are those of a point. -/
private theorem eq_zero_of_pullSections {ι : Type} (m : ι → (W ⟶ V))
    (hm : ∀ i, TauCeti.AdicSpace.IsEtaleLocalDescription (m i))
    (hcov : ∀ v : V.obj, ∃ i, ∃ w : W.obj, (m i).hom.base w = v)
    (ρ : ι → (V ⟶ W)) (hρ : ∀ i, m i ≫ ρ i = 𝟙 W)
    (hpt : ∀ i (U : AnalyticEtale V) (R : Sieve U), R ∈ A.J U →
      ∀ u : AnalyticEtale.mk (m i) (hm i) ⟶ U, R u)
    [Finite Z] (hcard : Nat.card (Sec(B) : Ab₁) = Nat.card Z)
    (x : (Sec(A) : Ab₁)) (hx : ∀ i, A.pullSection B (m i) Z x = 0) : x = 0 := by
  refine A.eq_zero_of_family Z (fun i => AnalyticEtale.mk (m i) (hm i)) (fun y => ?_) x (fun i => ?_)
  · obtain ⟨i, w₁, hw⟩ := hcov ((A.T).π.hom.base y)
    refine ⟨i, w₁, A.terminal_injective ?_⟩
    rw [← hw]
    have h := congrArg (fun t => t.hom.base w₁)
      (AnalyticEtale.w (A.terminal.from (AnalyticEtale.mk (m i) (hm i))))
    simp only [ObjectProperty.FullSubcategory.comp_hom] at h
    exact h
  · let U := AnalyticEtale.mk (m i) (hm i)
    let ι' := A.terminal.from U
    have := hasPullback_etale (m i) B.analytic U.etale
    let s' : (toAdic W).obj B.T ⟶ pullback (m i) U.π := pullback.lift B.T.π B.T.π rfl
    let s : B.T ⟶ (baseChange (m i) B.analytic).obj U := homMk s' (pullback.lift_fst _ _ _)
    obtain ⟨ρ', hρ'⟩ := A.exists_pullSection_restrict B (m i) Z U ι' s
    have := Masullo.Foundations.PrismaticSite.AOmega.GaussianSplit.isIso_toSheafify_app_of_point A.J U (hpt i) ((Functor.const _).obj Z)
    let e : Z ≃+ ((Cst(A)).obj.obj (op U) : Ab₁) :=
      (asIso ((toSheafify A.J ((Functor.const _).obj Z)).app (op U))).addCommGroupIsoToAddEquiv
    have : Finite ((Cst(A)).obj.obj (op U) : Ab₁) := Finite.of_equiv _ e.toEquiv
    have hs : Function.Surjective ρ' := fun y =>
      ⟨(Cst(A)).obj.map ι'.op (B.pullSection A (ρ i) Z y), by
        rw [← hρ', pullSection_pullSection, hρ i, pullSection_identity]⟩
    have hb := hs.bijective_of_nat_card_le (by rw [hcard, ← Nat.card_congr e.toEquiv])
    apply hb.1
    rw [map_zero, ← hρ', hx i]
end Masullo.Complete.BettiLattices.ProperBetaBMS57.FiniteStage.Chart

namespace Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry (Scheme Spec Smooth IsProper)
open Masullo.Foundations.PrismaticSite
open Analytification TauCeti TauCeti.Huber
open scoped NormedField Valued TensorProduct

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section PointSections

open AnalyticSite AnalyticEtale AOmega.GaussianSplit ProEtale

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l)

/-- Every étale space over the ground affinoid with a point has a section. -/
private theorem ground_section (W : AnalyticEtale (ground c.C).space)
    (w : ((toAdic (ground c.C).space).obj W).obj) :
    Nonempty (AnalyticEtale.base (ground_isLocallyNoetherianAnalytic c.C) ⟶ W) := by
  let hG := ground_isLocallyNoetherianAnalytic c.C
  let Q : AnalyticEtale (AdicSpace.ofPair (Analytification.base c.C) (ground c.C).sheaf) :=
    AnalyticEtale.base hG
  let eQ : Q.obj.left ≅ (ground c.C).space := Iso.refl _
  have hid : eQ.inv ≫ Q.π = 𝟙 (ground c.C).space := Category.id_comp _
  have hsurj : Function.Surjective
      (AdicSpace.ofPairHomEquiv (ground c.C).sheaf (ground c.C).sheaf (eQ.inv ≫ Q.π)).toRingHom := by
    have h2 (y : c.C) : (AdicSpace.ofPairHomEquiv (ground c.C).sheaf (ground c.C).sheaf
        (eQ.inv ≫ Q.π)).toRingHom y = y := by
      erw [hid]
      exact RingHom.congr_fun (Test.pull_id (ground c.C)) y
    exact fun y => ⟨y, h2 y⟩
  obtain ⟨t, -, -⟩ := stage_existsUnique_lift c (ground c.C).sheaf Q eQ hsurj W w
    (((groundUnique c.C).uniq _).trans ((groundUnique c.C).uniq _).symm)
  exact ⟨t⟩

/-- Every étale space over the formal generic fibre of the point with a point has a section. -/
private theorem point_section (V : AnalyticEtale (pointModel c).rigid)
    (v : ((toAdic (pointModel c).rigid).obj V).obj) :
    Nonempty (AnalyticEtale.base (rigid_analytic (pointModel c)) ⟶ V) := by
  let φ := pointRigidIso c
  have hW : AdicSpace.IsEtaleLocalDescription (V.π ≫ φ.hom) :=
    MorphismProperty.RespectsIso.postcomp _ φ.hom _ V.etale
  let W : AnalyticEtale (ground c.C).space := mk (V.π ≫ φ.hom) hW
  obtain ⟨t⟩ := ground_section c W v
  let m : (ground c.C).space ⟶ (toAdic (pointModel c).rigid).obj V :=
    (toAdic (ground c.C).space).map t
  have hm : m ≫ V.π ≫ φ.hom = 𝟙 (ground c.C).space := w t
  have hm' : (φ.hom ≫ m) ≫ V.π = 𝟙 (pointModel c).rigid := by
    rw [← cancel_mono φ.hom, Category.assoc, Category.assoc, hm,
      Category.comp_id, Category.id_comp]
  exact ⟨homMk (U := AnalyticEtale.base (rigid_analytic (pointModel c))) (φ.hom ≫ m) hm'⟩

end PointSections

section SplitSeparation

open CategoryTheory.Abelian
open AOmega AOmega.InvertMu AOmega.ConstantsAssembly ConstantsArrow
open ProEtale AnalyticSite AnalyticEtale ProperBeta IntegralEtale FiniteStage EtaleComparison

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance 2000] NormedField.toValued
attribute [local instance] ConstantsArrow.enoughTowers enoughModuleTowers

local notation "three" => (Subtype.mk 3 Nat.prime_three : Nat.Primes)

local instance sheafPrimeThree : Fact (Nat.Prime (three).val) := ⟨Nat.prime_three⟩

variable (d : PeriodData 2 three)

attribute [local instance] coverField coverUltra coverComplete coverExtension

local notation "O₃" => 𝒪[ℂ_[3]]
local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "Sec(" D "," k ")" => Functor.obj
  (Functor.obj (sheafSections (Chart.J (rigidChart d D)) Ab₁) (op (Chart.T (rigidChart d D))))
  (Functor.obj (constantSheaf (Chart.J (rigidChart d D)) Ab₁) (coefficients three k))

/-- Paper: Complete I.3.5.3.2 c5, p. 104. A level-`1` section of the constant sheaf on the formal
generic fibre of the Gaussian model whose values at the two split points with coordinates `r` and
`-r` vanish is zero. -/
theorem eq_zero_of_splitSectionValue (r : O₃) (hr : r ^ 2 + 1 = 0)
    (x : (Sec(model d gaussian.hom gs,1) : Ab₁))
    (hx : ∀ b : Bool, splitSectionValue d (splitPoint d (cond b r (-r)) (splitCoord_sq r hr b))
      (splitPoint_over d _ _) x = 0) : x = 0 := by
  let := properStructure d gaussian.hom gp
  let P := pointModel (cyclo d)
  let M := model d gaussian.hom gs
  let m : Bool → (P.rigid ⟶ M.rigid) := fun b =>
    P.map M .formal (splitPoint d (cond b r (-r)) (splitCoord_sq r hr b)) (splitPoint_over d _ _)
  have hX : M.rigid.IsAnalytic := (rigid_analytic M).isAnalytic
  have hm (b : Bool) : AdicSpace.IsEtaleLocalDescription (m b) :=
    @AdicSpace.IsEtaleLocalDescription.of_isOpenImmersion _ _ (m b)
      (splitMap_isOpenImmersion d r hr b) hX
  let ρ : M.rigid ⟶ P.rigid :=
    @ModelCover.toBase _ _ _ _ _ _ M (properStructure d gaussian.hom gp) P .formal
  have hρ (b : Bool) : m b ≫ ρ = 𝟙 _ :=
    @ModelCover.map_toBase _ _ _ _ _ _ M (properStructure d gaussian.hom gp) P .formal _ _
  let w₀ := (pointRigidIso (cyclo d)).inv.hom.base (AOmega.GaussianSplit.groundPt (cyclo d).C)
  have hpt (b : Bool) := Chart.sieve_mem_of_sections (rigidChart d M) (m b) (rigid_analytic P) (hm b)
    w₀ (point_section (cyclo d))
  have : Finite (coefficients three 1 : Ab₁) := inferInstanceAs (Finite (ULift (ZMod (3 ^ 1))))
  have hcard : Nat.card (Sec(P,1) : Ab₁) = Nat.card (coefficients three 1 : Ab₁) :=
    Nat.card_congr ((pointSectionsIso (cyclo d) (rigidChart d P)
      (coefficients three 1)).addCommGroupIsoToAddEquiv.toEquiv.symm)
  refine Chart.eq_zero_of_pullSections (rigidChart d M) (rigidChart d P) (coefficients three 1) m hm
    (fun v => splitMap_cover d r hr v) (fun _ => ρ) hρ hpt hcard x (fun b => ?_)
  have h := (splitSectionValue_def d _ _ x).symm.trans (hx b)
  exact (pointValue d).injective (h.trans (map_zero _).symm)

end SplitSeparation

end Masullo.Complete.BettiLattices.ProperBetaBMS57.GaussianSplit
