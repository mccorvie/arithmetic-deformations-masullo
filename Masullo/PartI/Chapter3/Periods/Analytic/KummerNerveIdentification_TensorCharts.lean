module

public import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Charts
public import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Split
public import Masullo.PartI.Chapter3.Periods.Analytic.KummerNerveIdentification_Edges

/-!
# Analytic tensor charts

Paper: Complete I.3.5.3.1, p. 102. Identify actual finite analytic
products with the charts of the finite tensor algebras. The
identification records the normalized subring and each projection.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory CategoryTheory.Limits Opposite ProEtale PiTensorProduct
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open Ideal KummerTorus EtaleKummerTower EnlargedKummer AnalyticSite
open scoped NormedField Valued TensorProduct

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

section
variable {T : TateChart.{0}} {K L K' L' : Type} [CommRing K] [CommRing L]
  [CommRing K'] [CommRing L'] {i : T.R →+* K} {i' : T.R →+* K'}
  {k l : ℕ} (D : FiniteModel T i) (j : T.R →+* L) (N : Subring L)
  (t : Fin (k+1) → (K →+* L)) {Y : AnalyticEtale T.space}
  (w : Fin (k+1) → (Y ⟶ D.obj))

/-- A finite product chart with its normalization and all projections. -/
structure ProductCoordinates where
  model : FiniteModel T j
  iso : model.obj ≅ Y
  integral : ∀ x, model.coord x ∈ N ↔ x ∈ model.chart.pair.plus
  over : ∀ a, (t a).comp i = j
  leg : ∀ a, iso.hom ≫ w a = D.arrow model (t a) (over a)

variable {D j N t w}
  {D' : FiniteModel T i'} {j' : T.R →+* L'} {N' : Subring L'}
  {t' : Fin (l+1) → (K' →+* L')} {Z : AnalyticEtale T.space}
  {v : Fin (l+1) → (Z ⟶ D'.obj)}
  (Q : ProductCoordinates D j N t w) (Q' : ProductCoordinates D' j' N' t' v)

/-- The integral chart equivalence on the given geometric product. -/
def ProductCoordinates.sections :
    (analyticPlus T.space).obj (op Y) ≃+* N :=
  ((analyticPlus T.space).mapIso Q.iso.op).commRingCatIsoToRingEquiv.trans
    (chartIntegralEquiv Q.model _ Q.integral)

/-- The underlying global function of a section in product coordinates. -/
theorem ProductCoordinates.sections_apply (x : (analyticPlus T.space).obj (op Y)) :
    (Q.sections x).val = Q.model.functionsIso.hom
      (show Q.model.chart.space.obj.plusSubring ⊤ from
        (analyticPlus T.space).map Q.iso.hom.op x).val :=
  chartIntegralEquiv_val Q.model N Q.integral ((analyticPlus T.space).map Q.iso.hom.op x)

private theorem ProductCoordinates.sections_base (x : T.space.obj.plusSubring ⊤) :
    (Q.sections (adicPlus.map Y.π.op x)).val = j ((chartFunctions T).hom x.val) := by
  have h : (analyticPlus T.space).map Q.iso.hom.op (adicPlus.map Y.π.op x) =
      adicPlus.map Q.model.π.op x := by
    change adicPlus.map ((AnalyticEtale.toAdic T.space).map Q.iso.hom).op
        (adicPlus.map Y.π.op x) = _
    exact ConcreteCategory.congr_hom (show adicPlus.map Y.π.op ≫
        adicPlus.map ((AnalyticEtale.toAdic T.space).map Q.iso.hom).op =
        adicPlus.map Q.model.π.op from by
      erw [← adicPlus.map_comp, ← op_comp, AnalyticEtale.w]
      rfl) x
  exact (congrArg (fun z => (chartIntegralEquiv Q.model _ Q.integral z).val) h).trans (chartIntegralEquiv_base Q.model _ Q.integral x)

theorem ProductCoordinates.naturality (σ : Fin (k+1) → Fin (l+1)) (r : Z ⟶ Y)
    (g : K →+* K') (p : L →+* L') (hg : g.comp i = i') (hp : p.comp j = j')
    (hr : ∀ a, r ≫ w a = v (σ a) ≫ D.arrow D' g hg)
    (hc : ∀ a, p.comp (t a) = (t' (σ a)).comp g)
    (hw : IsPower w) (x : (analyticPlus T.space).obj (op Y)) :
    (Q'.sections ((analyticPlus _).map r.op x)).val = p (Q.sections x).val := by
  let a := Q.model.arrow Q'.model p hp
  have eq : Q'.iso.hom ≫ r = a ≫ Q.iso.hom := by
    apply hw.ext
    intro b
    rw [Category.assoc, hr, ← Category.assoc, Q'.leg, Category.assoc, Q.leg]
    have hv : (p.comp (t b)).comp i = j' := by rw [RingHom.comp_assoc, Q.over, hp]
    exact (realize_comp D D' Q'.model _ _ _ hg (Q'.over _) hv (hc b)).symm.trans
      (D.arrow_comp Q.model Q'.model _ _ (Q.over b) hp hv)
  let F := analyticPlus T.space
  have em : F.map r.op ≫ F.map Q'.iso.hom.op = F.map Q.iso.hom.op ≫ F.map a.op := by
    rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, eq]
  have hx := ConcreteCategory.congr_hom em x
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hx
  refine Eq.trans (congrArg (fun z => (chartIntegralEquiv Q'.model _ Q'.integral z).val) hx) ?_
  exact chartIntegralEquiv_nat Q.model Q'.model _ _ Q.integral Q'.integral _ hp _

end

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p)
    {A : Type} [CommRing A] [IsAdicComplete (span {(p.val : A)}) A]
    (b : 𝒪[c.C] →+* A) {d : ℕ} (U : Fin d → Aˣ)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "G" => gamma q d O
local notation "B" => Completed c b U
local notation "P" => plus c b U
local notation "W" => WittVector q (PreTilt B q)
local notation "H" k:max => (Fin k → G)
local notation "N" k:max => PComp(q, LocallyConstant (H k) ↥P)

local notation "K" n:max => Kn(q, c, b, U, n)
local notation "μ" n:max => (Fin d → rootsOfUnity (q ^ n) O)
local notation "J" k:max n:max => (Fin k → μ n)
local notation "L" => GenericLimit c b U
local instance chartPowerNonzero (n : ℕ) : NeZero (q ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
local instance chartAlgebra (n : ℕ) : Algebra (GenericRing q A) (K n) :=
  awayAlgebra q (GenericRing q A) (K n) (base c b U n)
local instance chartAction (n : ℕ) : MulSemiringAction (μ n) (K n) :=
  awayAction q (K n) (finiteTwist c b U n)

local notation "R" => GenericRing q A
local notation "Cₙ" k:max n:max => (⨂[R] _ : Fin (k+1), K n)

variable {k l m n : ℕ}

variable {T : TateChart.{0}}
variable (e : TateChart.R T ≃+* GenericRing p.val A)

local notation "β" k:max n:max => tensorBase («R» := R) («K» := K n) e k

private theorem base_split (k n : ℕ) (x : T.R) (a : J k n) :
    finiteCech c b U n k ((β k n) x) a = algebraMap R (K n) (e x) := by
  change finiteCech c b U n k (algebraMap R (Cₙ k n) (e x)) a = _
  rw [AlgEquiv.commutes]
  rfl

variable {i : TateChart.R T →+* Kn(p.val, c, b, U, n)}
variable (D : FiniteModel T i)
variable {Y : AnalyticEtale T.space}
variable (u : Fin (k+1) → (Y ⟶ D.obj))

local notation "ιₙ" k:max n:max t:max =>
  AlgHom.toRingHom (singleAlgHom («R» := R) (A := fun _ : Fin (k+1) => K n) t)


local notation "TC" k:max n:max D:max u:max =>
  ProductCoordinates D (β k n) (integralTensor c b U k n) (fun t => ιₙ k n t) u

/-- Construct the tensor chart from the universal property of the
analytic power and the finite Galois splitting. -/
def tensorChart [IsStronglyNoetherian T.R] (hi : i.Finite ∧ i.Etale)
    (he : ∀ x, algebraMap R (K n) (e x) = i x)
    (hd : ∀ x, ((intoK c b U n).comp D.coord.toRingHom) x ∈ P ↔ x ∈ D.chart.pair.plus)
    (hu : IsPower u) (hf : AffinoidFiniteEtale Y.π) : TC k n D u := by
  let s := (finiteCech c b U n k).toRingEquiv
  have hs (x : T.R) (a : J k n) : s ((β k n) x) a = i x :=
    (base_split c b U e k n x a).trans (he x)
  let M := splitModel (A := T) hi s hs
  have h := chartPower D M (fun t => ιₙ k n t) (single_over e i k he)
    (fun {_} [_] => tensor_universal e i k he) u hu hf
  refine ⟨M,h.choose,?_,single_over e i k he,h.choose_spec⟩
  intro x
  rw [split_mem D M s hs, mem_integralTensor]
  apply forall_congr'
  intro a
  rw [← hd, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply]
  rfl

private theorem tensor_over (h : m ≤ n) (σ : Fin (k+1) → Fin (l+1)) :
    (tensorChange c b U h σ).toRingHom.comp (β k m) = β l n := by
  ext x
  exact (tensorChange c b U h σ).commutes (e x)

variable {i₀ : TateChart.R T →+* Kn(p.val, c, b, U, m)}
variable (D₀ : FiniteModel T i₀)
variable {Z : AnalyticEtale T.space}
variable (v : Fin (l+1) → (Z ⟶ D.obj))
variable (w : Fin (k+1) → (Y ⟶ D₀.obj))

/-- Compatibility with any change of levels and map of vertex sets. -/
theorem tensorSections_nat (Q : TC k m D₀ w) (Q' : TC l n D v)
    (h : m ≤ n) (σ : Fin (k+1) → Fin (l+1)) (r : Z ⟶ Y)
    (ht : (transitionK c b U m n h).comp i₀ = i)
    (hr : ∀ t, r ≫ w t = v (σ t) ≫ D₀.arrow D (transitionK c b U m n h) ht)
    (hw : IsPower w) (x : (analyticPlus T.space).obj (op Y)) :
    (Q'.sections ((analyticPlus _).map r.op x)).val =
      tensorChange c b U h σ (Q.sections x).val :=
  Q.naturality Q' σ r _ _ ht (tensor_over c b U e h σ) hr
    (fun t => RingHom.ext (tensorChange_single c b U h σ t)) hw x

/-- The table on the finite quotient, retained in the locally constant
function ring via inflation and inclusion of finite coefficients. -/
def chartTables (Q : TC k n D u) :
    (analyticPlus T.space).obj (op Y) ≃+* (tableMap c b U k n).range :=
  Q.sections.trans (edgeTensorStage c b U k n)

/-- Evaluate the table of a section on a tuple of successive edges. -/
theorem chartTables_apply (Q : TC k n D u) (x : (analyticPlus T.space).obj (op Y)) (g : H k) :
    ((chartTables c b U e D u Q x).val g).val = tensorPoint c b U n g (Q.sections x).val :=
  edgeTensorStage_apply c b U (Q.sections x) g

/-- The finite table of a section pulled back from the base is constant. -/
theorem chartTables_base (Q : TC k n D u) (x : T.space.obj.plusSubring ⊤) (g : H k) :
    ((chartTables c b U e D u Q (adicPlus.map Y.π.op x)).val g).val =
      intoK c b U n (i ((chartFunctions T).hom x.val)) := by
  let y := (chartFunctions T).hom x.val
  have h₁ := Q.sections_base x
  have h₂ : (β k n) y = singleAlgHom (A := fun _ : Fin (k+1) => K n) («R» := R) 0 (i y) :=
    (DFunLike.congr_fun (Q.over 0) y).symm
  refine (edgeTensorStage_apply c b U (Q.sections (adicPlus.map Y.π.op x)) g).trans ?_
  refine (congrArg (tensorPoint c b U n g) (h₁.trans h₂)).trans ?_
  have e₁ := tensorPoint_single c b U n g 0 (i y)
  rw [Fin.partialProd_zero, map_one] at e₁
  exact e₁

/-- The initial vertex and relative vertex condition determine pullback
on normalized functions at every finite level. -/
theorem chartTables_nat (Q : TC k m D₀ w) (Q' : TC l n D v)
    (h : m ≤ n) (σ : Fin (k+1) → Fin (l+1)) (r : Z ⟶ Y)
    (ht : (transitionK c b U m n h).comp i₀ = i)
    (hr : ∀ t, r ≫ w t = v (σ t) ≫ D₀.arrow D (transitionK c b U m n h) ht)
    (hw : IsPower w) (x : (analyticPlus T.space).obj (op Y))
    (g : H k) (y : H l) (a : G) (ha : ∀ t, Fin.partialProd y (σ t) = a * Fin.partialProd g t) :
    (chartTables c b U e D v Q' ((analyticPlus _).map r.op x)).val y =
      plusAction c b U a ((chartTables c b U e D₀ w Q x).val g) := by
  have h₀ := tensorSections_nat c b U e D D₀ v w Q Q' h σ r ht hr hw x
  have h₁ := edgeTensorStage_apply c b U (Q'.sections ((analyticPlus _).map r.op x)) y
  have h₂ := edgeTensorStage_apply c b U (Q.sections x) g
  have h₃ := plusAction_val c b U a ((edgeTensorStage c b U k m (Q.sections x)).val g)
  have h₄ := tensorPoint_change c b U h σ g y a ha (Q.sections x).val
  exact Subtype.ext ((h₁.trans ((congrArg (tensorPoint c b U n y) h₀).trans h₄)).trans
    (h₃.trans (congrArg (genericAction c b U a) h₂)).symm)

end Masullo.Foundations.PrismaticSite.AOmega
