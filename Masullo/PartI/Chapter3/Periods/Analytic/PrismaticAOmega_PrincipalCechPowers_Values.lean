module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalCechPowers_Sections
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalCechPowers_Tables
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedSections_Presheaf
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedKoszul

/-!
# The completed, tilted and Witt vector sections on the localized Čech powers

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Definition 5.4, p. 46, and Proposition 9.14, pp.
77–80. We evaluate the completed integral presheaf, its tilt, the Witt vectors of the tilt and
`𝔸_inf`, before sheafification, on the Čech powers of the localized Kummer tower. The evaluations at
the maps `cechPoint` identify them with rings of functions on tuples of elements of the Kummer group.
For `𝔸_inf` these are the continuous functions for the weak topology.

* `integral_table`, `completed_table`, `tilt_table`, `witt_table`, `ainf_table`: an arbitrary `f`.
* `cechAinf`, `cechAinfMap`: the presheaves on the principal opens and the simplicial operators.
* `ainfEval`, `ainfEval_table`, `cechAinfEquiv`: the identification with continuous functions to the
  localized Kummer representation on each principal open.
* `presheaf_point_map`: the simplicial operators for the values of any presheaf of rings.
* `ainfEval_restrict`, `ainfEval_map`, `ainfEval_first`, `ainfEval_face`: restriction and the
  simplicial operators. The first face contains the Kummer action.

The empty open is allowed. There is no assumption on the characteristic.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech

open CategoryTheory CategoryTheory.Limits Opposite Ideal Topology
open TauCeti TauCeti.AdicSpace TauCeti.Huber affineGeneric AnalyticSite ProEtale
open Masullo.ADI.Scholze AOmega.FormalLeg
open KummerTorus EtaleKummerTower EnlargedKummer LocalizedTower AOmega.GlobalComparison
open scoped TensorProduct nonZeroDivisors NormedField Valued

section Pull

private theorem pull_comp {C : Type*} [Category* C] (P : Cᵒᵖ ⥤ CommRingCat.{0}) {X Y Z : C}
    (u : X ⟶ Y) (v : Y ⟶ Z) (x : P.obj (op Z)) :
    (P.map (u ≫ v).op).hom x = (P.map u.op).hom ((P.map v.op).hom x) :=
  ConcreteCategory.congr_hom (P.map_comp v.op u.op) x

end Pull

section Transport

variable {T : Type} [TopologicalSpace T] {A A' B : Type} [CommRing A] [CommRing A'] [CommRing B]

/-- A ring of functions after an isomorphism of the rings of values. -/
theorem IsTable.transport {ev : T → B →+* A} {P : (T → A) → Prop} (h : IsTable ev P) (e : A ≃+* A')
    {P' : (T → A') → Prop} (hP : ∀ φ, P φ ↔ P' fun t => e (φ t)) :
    IsTable (fun t => e.toRingHom.comp (ev t)) P' where
  separates x y i := h.separates x y fun t => e.injective (i t)
  admissible x := (hP _).mp (h.admissible x)
  fill φ hφ := by
    obtain ⟨x, hx⟩ := h.fill (fun t => e.symm (φ t)) ((hP _).mpr (by
      simpa only [RingEquiv.apply_symm_apply] using hφ))
    exact ⟨x, fun t => (congrArg e (hx t)).trans (e.apply_symm_apply _)⟩

/-- The ring of continuous functions given by the evaluation maps. -/
def IsTable.toContinuous [TopologicalSpace A] [IsTopologicalRing A] {ev : T → B →+* A}
    (h : IsTable ev Continuous) : B ≃+* C(T, A) :=
  RingEquiv.ofBijective
    ({ toFun := fun x => ⟨fun t => ev t x, h.admissible x⟩
       map_one' := ContinuousMap.ext fun t => map_one (ev t)
       map_mul' := fun x y => ContinuousMap.ext fun t => map_mul (ev t) x y
       map_zero' := ContinuousMap.ext fun t => map_zero (ev t)
       map_add' := fun x y => ContinuousMap.ext fun t => map_add (ev t) x y } : B →+* C(T, A))
    ⟨fun x y e => h.separates x y fun t => DFunLike.congr_fun e t, fun φ => by
      obtain ⟨x, hx⟩ := h.fill φ φ.continuous
      exact ⟨x, ContinuousMap.ext hx⟩⟩

theorem IsTable.toContinuous_apply [TopologicalSpace A] [IsTopologicalRing A] {ev : T → B →+* A}
    (h : IsTable ev Continuous) (x : B) (t : T) : h.toContinuous x t = ev t x := by rfl

end Transport

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory} (F : VerySmallFrame E.obj)

local notation "q" => (p : ℕ)
local notation "O" => 𝒪[Cyclo.C c]
local notation "ψ" => algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] E.obj)
local notation "𝓑" => principalOpens (algebraMap 𝒪[Cyclo.C c] (𝒪[Cyclo.C c] ⊗[ℤ] E.obj))
local notation "Γ" => gamma q (VerySmallFrame.d F) 𝒪[Cyclo.C c]
local notation "hX" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "Dₓ" => ProEtale.analyticData (affineGeneric c E) hX
local notation "Γₓ" => analyticPlus (affineGeneric c E)
local notation "Int" => integralPresheaf (ProEtale.analyticData (affineGeneric c E) hX) Γₓ
local notation "Ĉ" => completedColimit (ProEtale.analyticData (affineGeneric c E) hX) Γₓ (p : ℕ)
local notation "W₀" => WittVector q (PreTilt O q)
local notation "𝔸" => ainfPresheaf c (VerySmallFrame.d F) (VerySmallFrame.torus F)

/-- Finite limits in the étale site of the affine generic fibre. -/
local instance valueLimits : HasFiniteLimits (AnalyticEtale (affineGeneric c E)) :=
  AnalyticEtale.finiteLimits (affineGeneric_isLocallyNoetherianAnalytic c E)

section Presheaves

variable {f g : 𝒪[Cyclo.C c] ⊗[ℤ] E.obj} {k l : ℕ}

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS §5. The formula for restriction and every
simplicial operator on the values at tuples, for an arbitrary presheaf of rings on the pro-étale
site. It applies to the completed integral sections, the tilt and the Witt vectors. -/
theorem presheaf_point_map (P : (AnalyticProEtale (affineGeneric c E) hX)ᵒᵖ ⥤ CommRingCat.{0})
    (i : principalOpen ψ g ≤ principalOpen ψ f) (σ : Fin (k+1) → Fin (l+1)) (y : Fin l → Γ)
    (x : P.obj (op (cechObject c F f k))) :
    (P.map (cechPoint c F g y).op).hom ((P.map (cechMap c F i σ).op).hom x) =
      (P.map (overRestrict c F i).op).hom
        ((P.map (overTwist c F (Fin.partialProd y (σ 0))).op).hom
          ((P.map (cechPoint c F f (edgeTuple y σ)).op).hom x)) := by
  refine (pull_comp P _ _ x).symm.trans ?_
  refine (congrArg (fun u => (P.map (Quiver.Hom.op u)).hom x) (cechPoint_map c F i σ y)).trans ?_
  exact (pull_comp P _ _ x).trans (congrArg _ (pull_comp P _ _ x))

end Presheaves

section Arbitrary

variable (f : 𝒪[Cyclo.C c] ⊗[ℤ] E.obj) (k : ℕ)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Proposition 9.14. Before completion the integral
sections on the Čech power are the locally constant functions on tuples. -/
theorem integral_table : IsTable (fun y : Fin k → Γ => ((Int).map (cechPoint c F f y).op).hom)
    IsLocallyConstant where
  separates x y h := (cechIntegral c F f k).injective (LocallyConstant.ext fun g =>
    (cechIntegral_apply c F f k x g).trans ((h g).trans (cechIntegral_apply c F f k y g).symm))
  admissible x := (congrArg IsLocallyConstant (funext fun y =>
    cechIntegral_apply c F f k x y)).mp (cechIntegral c F f k x).isLocallyConstant
  fill φ hφ := by
    obtain ⟨x, hx⟩ := (cechIntegral c F f k).surjective ⟨φ, hφ⟩
    exact ⟨x, fun g => (cechIntegral_apply c F f k x g).symm.trans (DFunLike.congr_fun hx g)⟩

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Proposition 9.14. The completed integral sections
on the Čech power are the functions on tuples which are locally constant modulo every power of
`p`. -/
theorem completed_table : IsTable (fun y : Fin k → Γ => ((Ĉ).map (cechPoint c F f y).op).hom)
    fun φ => ∀ n, IsLocallyConstant fun y => Ideal.Quotient.mk
      (span {(q : (Ĉ).obj (op (overObject c F f))) ^ n}) (φ y) :=
  (integral_table c F f k).complete q

/-- The reduction modulo `p` of the completed integral sections on the Čech power. -/
theorem reduced_table : IsTable (fun y : Fin k → Γ =>
    ModP.map q ((Ĉ).map (cechPoint c F f y).op).hom) IsLocallyConstant :=
  (integral_table c F f k).modP q

/-- Paper: BMS Definition 5.4(v), p. 46, and Proposition 9.14. The tilt on the Čech power. -/
theorem tilt_table : IsTable (fun y : Fin k → Γ =>
    ((Ĉ ⋙ specialTilt q).map (cechPoint c F f y).op).hom)
    fun φ => ∀ j, IsLocallyConstant fun y => tiltCoeff j (φ y) :=
  (reduced_table c F f k).tilt q

/-- Paper: BMS Definition 5.4, p. 46, and Proposition 9.14. Witt vectors of length `n` of the tilt on
the Čech power. -/
theorem witt_table (n : ℕ) : IsTable (fun y : Fin k → Γ =>
    ((Ĉ ⋙ specialTilt q ⋙ truncatedWitt q n).map (cechPoint c F f y).op).hom)
    fun φ => ∀ i j, IsLocallyConstant fun y => tiltCoeff (p := q) j
      (TruncatedWittVector.coeff (p := q) (R := SpecialTilt q ((Ĉ).obj (op (overObject c F f)))) i
        (φ y)) :=
  (tilt_table c F f k).truncated q n

/-- Paper: BMS Definition 5.4(vi), p. 46, Lemma 7.3(ii) and Proposition 9.14. The sections of `𝔸_inf`
on the Čech power are the continuous functions on tuples for the weak topology. -/
theorem ainf_table : IsTable (fun y : Fin k → Γ =>
    ((Ĉ ⋙ specialTilt q ⋙ fullWitt q).map (cechPoint c F f y).op).hom)
    (@Continuous _ _ _ (tiltWeakTopology q ((Ĉ).obj (op (overObject c F f))))) :=
  (integral_table c F f k).weak q

end Arbitrary

section Constants

/-- The constants from `𝒪_C` in the completed integral sections on any pro-object. -/
@[expose] def completedBase (Y : (AnalyticProEtale (affineGeneric c E) hX)ᵒᵖ) : O →+* (Ĉ).obj Y :=
  (algebraMap _ PComp(q, (Int).obj Y)).comp
    ((integralBase Dₓ Γₓ c (analyticScalars c (affineGenericScalars c E) hX)).app Y).hom

theorem completedBase_map {Y Z : (AnalyticProEtale (affineGeneric c E) hX)ᵒᵖ} (u : Y ⟶ Z) :
    ((Ĉ).map u).hom.comp (completedBase c Y) = completedBase c Z := by
  refine RingHom.ext fun a => (extend_of q _ _).trans (congrArg (algebraMap _ _) ?_)
  exact (ConcreteCategory.congr_hom ((integralBase Dₓ Γₓ c
    (analyticScalars c (affineGenericScalars c E) hX)).naturality u) a).symm

/-- The constants from `𝔸_inf(𝒪_C)` in the sections of `𝔸_inf` on any pro-object. -/
@[expose] def ainfBase (Y : (AnalyticProEtale (affineGeneric c E) hX)ᵒᵖ) :
    W₀ →+* (Ĉ ⋙ specialTilt q ⋙ fullWitt q).obj Y :=
  WittVector.map ((tiltMap q (completedBase c Y)).comp (tiltEquiv q O).symm.toRingHom)

theorem ainfBase_map {Y Z : (AnalyticProEtale (affineGeneric c E) hX)ᵒᵖ} (u : Y ⟶ Z) :
    ((Ĉ ⋙ specialTilt q ⋙ fullWitt q).map u).hom.comp (ainfBase c Y) = ainfBase c Z := by
  change (WittVector.map (tiltMap q ((Ĉ).map u).hom)).comp (WittVector.map _) = _
  rw [← WittVector.map_comp, ← RingHom.comp_assoc, ← tiltMap_comp, completedBase_map]
  rfl

theorem ainfBase_over (b : BasisOpens 𝓑) :
    ainfBase c (op (overObject c F (equation c b))) = overAinfConstants c F b := by rfl

end Constants

section Diagram

/-- The completed integral presheaf, before sheafification, on the Čech powers with a fixed number of
factors, for all principal opens. -/
@[expose] def cechCompleted (n : SimplexCategory) : (BasisOpens 𝓑)ᵒᵖ ⥤ CommRingCat.{0} :=
  ((cechPower c F).obj (op n)).op ⋙ Ĉ

/-- The tilt of the completed integral presheaf on the Čech powers. -/
@[expose] def cechTilt (n : SimplexCategory) : (BasisOpens 𝓑)ᵒᵖ ⥤ CommRingCat.{0} :=
  ((cechPower c F).obj (op n)).op ⋙ Ĉ ⋙ specialTilt q

/-- Witt vectors of length `m` of the tilt on the Čech powers. -/
@[expose] def cechWitt (n : SimplexCategory) (m : ℕ) : (BasisOpens 𝓑)ᵒᵖ ⥤ CommRingCat.{0} :=
  ((cechPower c F).obj (op n)).op ⋙ Ĉ ⋙ specialTilt q ⋙ truncatedWitt q m

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Definition 5.4(vi), p. 46. The presheaf
`𝔸_inf` of the completed integral presheaf, before sheafification, on the Čech powers with a fixed
number of factors, for all principal opens. -/
@[expose] def cechAinf (n : SimplexCategory) : (BasisOpens 𝓑)ᵒᵖ ⥤ CommRingCat.{0} :=
  ((cechPower c F).obj (op n)).op ⋙ Ĉ ⋙ specialTilt q ⋙ fullWitt q

/-- The simplicial operators on the sections of `𝔸_inf`. -/
@[expose] def cechAinfMap {n m : SimplexCategory} (σ : n ⟶ m) : cechAinf c F n ⟶ cechAinf c F m :=
  Functor.whiskerRight (NatTrans.op ((cechPower c F).map σ.op)) (Ĉ ⋙ specialTilt q ⋙ fullWitt q)

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103. The sections of `𝔸_inf` on the Čech powers, as a
cosimplicial object in the presheaves of rings on the principal opens. -/
@[expose] def cechAinfCosimplicial :
    CosimplicialObject ((BasisOpens 𝓑)ᵒᵖ ⥤ CommRingCat.{0}) where
  obj n := cechAinf c F n
  map σ := cechAinfMap c F σ
  map_id n := NatTrans.ext (funext fun b => (congrArg (fun u =>
    (Ĉ ⋙ specialTilt q ⋙ fullWitt q).map (Quiver.Hom.op (NatTrans.app u b.unop)))
      ((cechPower c F).map_id (op n))).trans (CategoryTheory.Functor.map_id _ _))
  map_comp σ τ := NatTrans.ext (funext fun b => (congrArg (fun u =>
    (Ĉ ⋙ specialTilt q ⋙ fullWitt q).map (Quiver.Hom.op (NatTrans.app u b.unop)))
      ((cechPower c F).map_comp τ.op σ.op)).trans (CategoryTheory.Functor.map_comp _ _ _))

/-- The constants from `𝔸_inf(𝒪_C)` in the sections on the Čech powers. -/
@[expose] def cechAinfConstants (n : SimplexCategory) (b : (BasisOpens 𝓑)ᵒᵖ) :
    W₀ →+* (cechAinf c F n).obj b :=
  ainfBase c (op (((cechPower c F).obj (op n)).obj b.unop))

theorem cechAinfConstants_restrict (n : SimplexCategory) {b V : (BasisOpens 𝓑)ᵒᵖ} (i : b ⟶ V) :
    ((cechAinf c F n).map i).hom.comp (cechAinfConstants c F n b) = cechAinfConstants c F n V :=
  ainfBase_map c (((cechPower c F).obj (op n)).map i.unop).op

theorem cechAinfConstants_map {n m : SimplexCategory} (σ : n ⟶ m) (b : (BasisOpens 𝓑)ᵒᵖ) :
    ((cechAinfMap c F σ).app b).hom.comp (cechAinfConstants c F n b) = cechAinfConstants c F m b :=
  ainfBase_map c (((cechPower c F).map σ.op).app b.unop).op

end Diagram

section Evaluation

variable {n m : SimplexCategory}

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14. The value of a section of
`𝔸_inf` on the Čech power at a tuple of elements of the Kummer group. It is the pullback along
`cechPoint`, seen in `𝔸_inf` of the localized Kummer limit. -/
@[expose] def ainfEval (n : SimplexCategory) (b : (BasisOpens 𝓑)ᵒᵖ) (y : Fin n.len → Γ) :
    (cechAinf c F n).obj b →+* (𝔸).obj b :=
  ((overAinfIso c F).hom.app b).hom.comp ((Ĉ ⋙ specialTilt q ⋙ fullWitt q).map
    (cechPoint c F (equation c b.unop) y).op).hom

private theorem weak_iso (b : (BasisOpens 𝓑)ᵒᵖ) {T : Type} [TopologicalSpace T]
    (φ : T → (overAinf c F).obj b) :
    @Continuous _ _ _ (tiltWeakTopology q ((overPresheaf c F).obj b)) φ ↔
      @Continuous _ _ _ (ainfWeakTopology c F.d F.torus b)
        fun t => ((overAinfIso c F).hom.app b).hom (φ t) := by
  let e := ((overAinfIso c F).app b).commRingCatIsoToRingEquiv
  have h₁ : @Continuous _ _ (tiltWeakTopology q ((overPresheaf c F).obj b))
      (ainfWeakTopology c F.d F.torus b) e :=
    tiltWeak_continuous_map q ((overPresheafIso c F).hom.app b).hom
  have h₂ : @Continuous _ _ (ainfWeakTopology c F.d F.torus b)
      (tiltWeakTopology q ((overPresheaf c F).obj b)) e.symm :=
    tiltWeak_continuous_map q ((overPresheafIso c F).inv.app b).hom
  refine ⟨fun h => @Continuous.comp _ _ _ _ (_) (_) _ _ h₁ h, fun h => ?_⟩
  refine (congrArg (@Continuous _ _ _ (tiltWeakTopology q ((overPresheaf c F).obj b)))
    (funext fun t => ?_)).mp (@Continuous.comp _ _ _ _ (_) (_) _ _ h₂ h)
  exact e.symm_apply_apply (φ t)

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Lemma 7.3(ii) and Proposition 9.14. On every
principal open the evaluations identify the sections of `𝔸_inf` on the Čech power with `n + 1`
factors with the continuous functions from `Γⁿ` to `𝔸_inf` of the localized Kummer limit, for the
weak topology. -/
theorem ainfEval_table (n : SimplexCategory) (b : (BasisOpens 𝓑)ᵒᵖ) :
    IsTable (ainfEval c F n b) (@Continuous _ _ _ (ainfWeakTopology c F.d F.torus b)) :=
  (ainf_table c F (equation c b.unop) n.len).transport
    ((overAinfIso c F).app b).commRingCatIsoToRingEquiv (weak_iso c F b)

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14. The ring of sections of
`𝔸_inf` on the Čech power is the ring of continuous functions. -/
def cechAinfEquiv (n : SimplexCategory) (b : (BasisOpens 𝓑)ᵒᵖ) :
    letI := ainfWeakTopology c F.d F.torus b
    letI := ainfWeak_isTopologicalRing c F.d F.torus b
    (cechAinf c F n).obj b ≃+* C(Fin n.len → Γ, (𝔸).obj b) :=
  letI := ainfWeakTopology c F.d F.torus b
  letI := ainfWeak_isTopologicalRing c F.d F.torus b
  (ainfEval_table c F n b).toContinuous

theorem cechAinfEquiv_apply (n : SimplexCategory) (b : (BasisOpens 𝓑)ᵒᵖ)
    (x : (cechAinf c F n).obj b) (y : Fin n.len → Γ) :
    letI := ainfWeakTopology c F.d F.torus b
    letI := ainfWeak_isTopologicalRing c F.d F.torus b
    cechAinfEquiv c F n b x y = ainfEval c F n b y x := by rfl

/-- The values of the constants. -/
theorem ainfEval_constants (n : SimplexCategory) (b : (BasisOpens 𝓑)ᵒᵖ) (y : Fin n.len → Γ) :
    (ainfEval c F n b y).comp (cechAinfConstants c F n b) = ainfConstants c F.d F.torus b.unop :=
  (congrArg ((overAinfIso c F).hom.app b).hom.comp
    (ainfBase_map c (cechPoint c F (equation c b.unop) y).op)).trans
      (overAinfIso_constants c F b.unop)

/-- Restriction and a simplicial operator on the values, when the selected vertices are the
translates by `a` of the vertices of `z`. -/
theorem ainfEval_select (σ : n ⟶ m) {b V : (BasisOpens 𝓑)ᵒᵖ} (i : b ⟶ V) (y : Fin m.len → Γ)
    (a : Γ) (z : Fin n.len → Γ)
    (h : ∀ t, Fin.partialProd y (σ.toOrderHom t) = a * Fin.partialProd z t)
    (x : (cechAinf c F n).obj b) :
    ainfEval c F m V y (((cechAinfMap c F σ).app V).hom (((cechAinf c F n).map i).hom x)) =
      ((𝔸).map i).hom (((ainfAction c F.d F.torus a).app b).hom (ainfEval c F n b z x)) := by
  let P := Ĉ ⋙ specialTilt q ⋙ fullWitt q
  have e₁ := cechPoint_select c F (equation_le c i.unop) σ.toOrderHom y a z h
  have e₂ : (cechDiagram c F).map ((𝟙 V.unop, σ.op) :
      (V.unop, op m) ⟶ (V.unop, op n)) ≫ (cechDiagram c F).map ((i.unop, 𝟙 (op n)) :
        (V.unop, op n) ⟶ (b.unop, op n)) = cechMap c F (equation_le c i.unop) σ.toOrderHom := by
    rw [← Functor.map_comp]; rfl
  have e₃ := congrArg (fun u => ((overAinfIso c F).hom.app V).hom ((P.map (Quiver.Hom.op u)).hom x))
    ((congrArg (cechPoint c F (equation c V.unop) y ≫ ·) e₂).trans e₁)
  have n₁ (w : (overAinf c F).obj b) : ((overAinfIso c F).hom.app V).hom
      ((P.map (overRestrict c F (equation_le c i.unop)).op).hom w) =
        ((𝔸).map i).hom (((overAinfIso c F).hom.app b).hom w) :=
    ConcreteCategory.congr_hom ((overAinfIso c F).hom.naturality i) w
  have n₂ (w : (overAinf c F).obj b) : ((overAinfIso c F).hom.app b).hom
      ((P.map (overTwist c F (f := equation c b.unop) a).op).hom w) =
        ((ainfAction c F.d F.torus a).app b).hom (((overAinfIso c F).hom.app b).hom w) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (overAinfIso_action c F a) b) w
  refine Eq.trans (congrArg ((overAinfIso c F).hom.app V).hom ?_) (e₃.trans ?_)
  · exact ((pull_comp P _ _ x).trans (congrArg _ (pull_comp P _ _ x))).symm
  · refine (congrArg ((overAinfIso c F).hom.app V).hom ((pull_comp P _ _ x).trans
      (congrArg _ (pull_comp P _ _ x)))).trans ((n₁ _).trans ?_)
    exact congrArg ((𝔸).map i).hom (n₂ _)

/-- Restriction to a smaller open is restriction of the values. -/
theorem ainfEval_restrict {b V : (BasisOpens 𝓑)ᵒᵖ} (i : b ⟶ V) (y : Fin n.len → Γ)
    (x : (cechAinf c F n).obj b) : ainfEval c F n V y (((cechAinf c F n).map i).hom x) =
      ((𝔸).map i).hom (ainfEval c F n b y x) := by
  have h := ainfEval_select c F (𝟙 n) i y 1 y (fun _ => (one_mul _).symm) x
  rw [ainfAction_one_apply] at h
  refine Eq.trans (congrArg (ainfEval c F n V y) ?_) h
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app ((cechAinfCosimplicial c F).map_id n) V)
    _).symm

private theorem ainfEval_operator (σ : n ⟶ m) (b : (BasisOpens 𝓑)ᵒᵖ) (y : Fin m.len → Γ)
    (a : Γ) (z : Fin n.len → Γ)
    (h : ∀ t, Fin.partialProd y (σ.toOrderHom t) = a * Fin.partialProd z t)
    (x : (cechAinf c F n).obj b) : ainfEval c F m b y (((cechAinfMap c F σ).app b).hom x) =
      ((ainfAction c F.d F.torus a).app b).hom (ainfEval c F n b z x) := by
  have e := ainfEval_select c F σ (𝟙 b) y a z h x
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at e
  exact e

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS §5. The formula for every simplicial operator.
The value at `y` is the value at the edges of the selected simplex, moved by the Kummer action of its
first vertex. -/
theorem ainfEval_map (σ : n ⟶ m) (b : (BasisOpens 𝓑)ᵒᵖ) (y : Fin m.len → Γ)
    (x : (cechAinf c F n).obj b) : ainfEval c F m b y (((cechAinfMap c F σ).app b).hom x) =
      ((ainfAction c F.d F.torus (Fin.partialProd y (σ.toOrderHom 0))).app b).hom
        (ainfEval c F n b (edgeTuple y σ.toOrderHom) x) :=
  ainfEval_operator c F σ b y _ _ (partialProd_edge y _) x

end Evaluation

section Faces

variable {k : ℕ}

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS §5. On the first face the first element of
the tuple acts on the value. -/
theorem ainfEval_first (b : (BasisOpens 𝓑)ᵒᵖ)
    (y : Fin (k+1) → Γ) (x : (cechAinf c F (SimplexCategory.mk k)).obj b) :
    ainfEval c F (SimplexCategory.mk (k+1)) b y
      (((cechAinfMap c F (SimplexCategory.δ 0)).app b).hom x) =
        ((ainfAction c F.d F.torus (y 0)).app b).hom
          (ainfEval c F (SimplexCategory.mk k) b (Fin.tail y) x) :=
  ainfEval_operator c F (SimplexCategory.δ 0) b y _ _ (partialProd_first y) x

/-- Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS §5. The other faces multiply two adjacent
elements of the tuple, or drop the last element. -/
theorem ainfEval_face (b : (BasisOpens 𝓑)ᵒᵖ)
    (y : Fin (k+1) → Γ) (j : Fin (k+1))
    (x : (cechAinf c F (SimplexCategory.mk k)).obj b) :
    ainfEval c F (SimplexCategory.mk (k+1)) b y
      (((cechAinfMap c F (SimplexCategory.δ j.succ)).app b).hom x) =
        ainfEval c F (SimplexCategory.mk k) b (j.contractNth (· * ·) y) x :=
  (ainfEval_operator c F (SimplexCategory.δ j.succ) b y 1 _ (partialProd_face y j) x).trans
    (ainfAction_one_apply c F.d F.torus b _)

/-- The degeneracies insert the unit in the tuple. -/
theorem ainfEval_degenerate (b : (BasisOpens 𝓑)ᵒᵖ)
    (y : Fin k → Γ) (j : Fin (k+1))
    (x : (cechAinf c F (SimplexCategory.mk (k+1))).obj b) :
    ainfEval c F (SimplexCategory.mk k) b y
      (((cechAinfMap c F (SimplexCategory.σ j)).app b).hom x) =
        ainfEval c F (SimplexCategory.mk (k+1)) b (j.insertNth (α := fun _ => Γ) 1 y) x :=
  (ainfEval_operator c F (SimplexCategory.σ j) b y 1 _ (partialProd_degenerate y j) x).trans
    (ainfAction_one_apply c F.d F.torus b _)

/-- On the empty open all sections on the Čech powers are zero. -/
theorem cechAinf_empty (n : SimplexCategory) {b : BasisOpens 𝓑} (h : b.open = ⊥) :
    Subsingleton ((cechAinf c F n).obj (op b)) := by
  have := (tilt_empty c F.d F.torus h).2.2
  exact ⟨fun x y => (ainfEval_table c F n (op b)).separates x y fun _ => Subsingleton.elim _ _⟩

end Faces

end Masullo.Foundations.PrismaticSite.AOmega.PrincipalCech
