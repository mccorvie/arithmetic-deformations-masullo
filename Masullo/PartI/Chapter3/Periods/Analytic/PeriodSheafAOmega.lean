module

public import Masullo.PartI.Chapter3.Periods.Analytic.PeriodSheafAOmega_Derived
public import Masullo.PartI.Chapter3.Periods.Analytic.PeriodSheafAOmega_Kummer
public import Masullo.PartI.Chapter3.Periods.Analytic.PeriodSheafAOmega_Cech
public import Masullo.PartI.Chapter3.Periods.Analytic.PeriodSheafAOmega_Continuous
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.GlobalPeriodComparison
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.Gluing
public import Masullo.PartI.Chapter3.Periods.Analytic.GenericAffineAdic

/-!
# Comparison maps for analytic AΩ

Paper: Complete Theorem I.3.5.3.1, p. 102, BS Theorem 17.2, pp. 118–119.
The local arrow uses the normalized Kummer action. The descent construction
separates the calculation of the two section complexes from the map
between them. The geometric calculations are explicit inputs.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory CategoryTheory.Limits Opposite ProEtale TauCeti
open Ideal KummerTorus EtaleKummerTower EnlargedKummer PeriodChart
open scoped NormedField Valued Simplicial

attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]

section Local

variable {R : smoothZ.FullSubcategory} {t : QPresentation (.period c) R}
  (D : SmallEnvelope (.period c) R t ⦋0⦌) {E : ((qPoints (.period c)).obj (op R)).Elements}
  (y : QLifts (.period c) R t ⦋0⦌ E) (σ : Fin t.n → (E ⟶ E))
  {A : Type} [CommRing A] [IsAdicComplete (span {(p.val : A)}) A]
  (b : 𝒪[c.C] →+* A) (U : Fin t.n → Aˣ)
  [Fact ¬IsUnit (p.val : Completed c b U)]

local notation "q" => (p : ℕ)
local notation "W" => WittVector q (PreTilt (Completed c b U) q)

local instance towerAlgebra : Algebra (QBase.period c).ring W := (towerScalars c b U).toAlgebra

variable (w : PeriodChart.algebra E ≃ₐ[(QBase.period c).ring] WittVector p.val (PreTilt (Completed c b U) p.val))

private theorem scaling
    (hl : ∀ i j, w (y.x i j) = towerTeich c b U j)
    (ha : ∀ s x, w (onRings (σ s) x) = wittAction c b U (direction c t.n s) (w x))
    (s : Fin t.n) (i j) :
    (σ s).hom.map.right.hom.toRingHom (y.x i j) = (scale y s).x i j := by
  apply w.injective
  let v : PeriodChart.algebra E := y.x i j
  have hv : w v = towerTeich c b U j := hl i j
  change w (onRings (σ s) v) = w (if j = s then
    algebraMap (QBase.period c).ring (PeriodChart.algebra E) (QBase.period c).q * v else v)
  rw [ha, hv, towerTeich_action]
  split
  · rw [map_mul, hv]
    exact congrArg (fun x : W => x * towerTeich c b U j)
      (w.commutes (QBase.period c).q).symm
  · rw [hv]

/-- Paper: BS Theorem 17.2, p. 119. For a pointed q-test with its Witt
identification and Teichmüller lifts, extend the lifts to the envelope
and apply the extension in every exterior degree. Equivariance follows
from the computed coordinate action. -/
def towerComparison
    (hl : ∀ i j, w (y.x i j) = towerTeich c b U j)
    (ha : ∀ s x, w (onRings (σ s) x) = wittAction c b U (direction c t.n s) (w x)) :
    (decalage (.period c)).obj (koszul _ (difference_comm (PeriodChart.gamma D)
      (gamma_comm D))) ⟶ towerDecalage c b U := by
  letI := (towerScalars c b U).toAlgebra
  refine (decalage (.period c)).map (koszulMap (A := (QBase.period c).ring)
    (difference_comm (PeriodChart.gamma D) (gamma_comm D)) (towerDiff_commute c b U)
    (w.toLinearMap.comp (onRings (muZero D y)).toLinearMap) ?_)
  intro s x
  let f := onRings (muZero D y)
  change w (f (difference (PeriodChart.gamma D s) x)) = towerDiff c b U s (w (f x))
  refine (congrArg w (muZero_difference D y σ (scaling c y σ b U w hl ha) s x)).trans ?_
  change w (onRings (σ s) (f x) - f x) = towerDiff c b U s (w (f x))
  rw [map_sub, ha, towerDiff_apply]

/-- Identification of a pointed q-test with the Witt ring, matching its
chosen lifts and automorphisms with the prescribed Kummer data. -/
structure WittData where
  equiv : PeriodChart.algebra E ≃ₐ[(QBase.period c).ring] W
  teich : ∀ i j, equiv (y.x i j) = towerTeich c b U j
  action : ∀ j x, equiv (onRings (σ j) x) = wittAction c b U (direction c t.n j) (equiv x)

end Local

section Sections

open AnalyticSite AnalyticSite.AnalyticEtale

variable {X Y : AdicSpace.{0}}
    [(adicFiniteEtale (toAdic X)).IsMultiplicative]
    [(adicFiniteEtale (toAdic X)).IsStableUnderBaseChange]
    [(adicFiniteEtale (toAdic Y)).IsMultiplicative]
    [(adicFiniteEtale (toAdic Y)).IsStableUnderBaseChange]

/-- Derived sections of AΩ on the analytic étale site of an adic space. -/
def adicSections (hx : X.IsLocallyNoetherianAnalytic)
    (b : 𝒪[c.C] →+* adicPlus.obj (op X)) : DerivedCategory (ModuleCat.{1} (Ainf c)) :=
  (RΓ (EtaleSite (analyticData hx)) (ULift.{1} (Ainf c)) ⋙
    (ModuleCat.restrictScalars.{1}
      (ULift.ringEquiv (R := Ainf c)).symm.toRingHom).mapDerivedCategory).obj
        (adicAOmega hx c b)

/-- The map on sections associated with a pullback morphism of analytic complexes.
The morphism of coefficients is a separate input. -/
def adicSectionsMap (f : Y ⟶ X) (hx : X.IsLocallyNoetherianAnalytic)
    (hy : Y.IsLocallyNoetherianAnalytic)
    {b : 𝒪[c.C] →+* adicPlus.obj (op X)} {a : 𝒪[c.C] →+* adicPlus.obj (op Y)}
    (τ : (analyticPull (ULift.{1} (Ainf c)) f hx hy).obj (adicAOmega hx c b) ⟶
      adicAOmega hy c a) : adicSections c hx b ⟶ adicSections c hy a :=
  (ModuleCat.restrictScalars.{1}
    (ULift.ringEquiv (R := Ainf c)).symm.toRingHom).mapDerivedCategory.map
      ((analyticPullSections _ f hx hy).app (adicAOmega hx c b) ≫
        (RΓ (EtaleSite (analyticData hy)) _).map τ)

end Sections

section Charts

/-- Geometric and q-crystalline input of the envelope calculation at one
chart. The target coefficients are fixed to the normalized Kummer tower. -/
structure PointedChart (R : smoothZ.FullSubcategory) where
  t : QPresentation (.period c) R
  D : SmallEnvelope (.period c) R t ⦋0⦌
  E : ((qPoints (.period c)).obj (op R)).Elements
  y : QLifts (.period c) R t ⦋0⦌ E
  σ : Fin t.n → (E ⟶ E)
  F : VerySmallFrame R.obj
  s : Set.Ici (F.completedUnits (.period c))
  labels : Fin t.n ≃ Fin s.val.card
  nonunit : ¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s ∘ labels))
  ident :
    letI : Fact (¬IsUnit (p.val : Completed c (coeff c F) (periodUnits c F s ∘ labels))) :=
      ⟨nonunit⟩
    WittData c y σ (coeff c F) (periodUnits c F s ∘ labels)

namespace PointedChart

variable {c} {R : smoothZ.FullSubcategory} (Z : PointedChart c R)

/-- The source before descent. -/
def source : CochainComplex (ModuleCat.{0} (Ainf c)) ℤ :=
  (decalage (.period c)).obj
    (koszul _ (difference_comm (PeriodChart.gamma Z.D) (gamma_comm Z.D)))

/-- The normalized Kummer complex before descent. -/
def target : CochainComplex (ModuleCat.{0} (Ainf c)) ℤ :=
  letI : Fact (¬IsUnit (p.val : Completed c (coeff c Z.F)
    (periodUnits c Z.F Z.s ∘ Z.labels))) := ⟨Z.nonunit⟩
  towerDecalage c (coeff c Z.F) (periodUnits c Z.F Z.s ∘ Z.labels)

/-- The coordinate arrow on an enlarged chart. -/
def comparison : Z.source ⟶ Z.target :=
  letI : Fact (¬IsUnit (p.val : Completed c (coeff c Z.F)
    (periodUnits c Z.F Z.s ∘ Z.labels))) := ⟨Z.nonunit⟩
  towerComparison c Z.D Z.y Z.σ (coeff c Z.F) (periodUnits c Z.F Z.s ∘ Z.labels)
    Z.ident.equiv Z.ident.teich Z.ident.action

/-- Identify the coordinate arrow without unfolding the two complex types. -/
theorem comparison_heq :
    letI : Fact (¬IsUnit (p.val : Completed c (coeff c Z.F)
      (periodUnits c Z.F Z.s ∘ Z.labels))) := ⟨Z.nonunit⟩
    HEq Z.comparison (towerComparison c Z.D Z.y Z.σ (coeff c Z.F)
      (periodUnits c Z.F Z.s ∘ Z.labels) Z.ident.equiv Z.ident.teich Z.ident.action) := by rfl

end PointedChart

end Charts

section Descent

open AnalyticSite AnalyticSite.AnalyticEtale

local notation "SmoothZ" => smoothZ.FullSubcategory

variable {I J : Type 1} [SmallCategory I] [SmallCategory J]
  (π : I ⥤ J) (j : J ⥤ AsSmall.{1} smoothZ.FullSubcategory)
  (D V : I ⥤ CochainComplex (ModuleCat.{0} (Ainf c)) ℤ)
  (Z : ∀ i, PointedChart c (AsSmall.down.obj (j.obj (π.obj i))))
  (u : ∀ i, D.obj i ≅ (Z i).source) (v : ∀ i, V.obj i ≅ (Z i).target)

/-- Pointwise chart comparison in the chosen diagram models. -/
def component (i : I) : D.obj i ⟶ V.obj i :=
  (u i).hom ≫ (Z i).comparison ≫ (v i).inv

/-- Descent of the actual coordinate arrows to the chart computation. -/
def chartMap (h : ∀ i i' (g : i ⟶ i'), D.map g ≫ component c π j D V Z u v i' =
    component c π j D V Z u v i ≫ V.map g)
    (a : qSections (.period c) ≅ (chartSections π j (Ainf c)).obj D) :
    qSections (.period c) ⟶ (chartSections π j (Ainf c)).obj V :=
  a.hom ≫ (chartSections π j (Ainf c)).map
    { app := component c π j D V Z u v, naturality := h }

/-- Refinement compatibility and the algebraic chart computation. -/
structure DescentData where
  compat : ∀ i i' (g : i ⟶ i'), D.map g ≫ component c π j D V Z u v i' =
    component c π j D V Z u v i ≫ V.map g
  source : qSections (.period c) ≅ (chartSections π j (Ainf c)).obj D

variable (H : DescentData c π j D V Z u v)
variable {R S : smoothZ.FullSubcategory}
    [(adicFiniteEtale (toAdic (affineGeneric c R))).IsMultiplicative]
    [(adicFiniteEtale (toAdic (affineGeneric c R))).IsStableUnderBaseChange]
    [(adicFiniteEtale (toAdic (affineGeneric c S))).IsMultiplicative]
    [(adicFiniteEtale (toAdic (affineGeneric c S))).IsStableUnderBaseChange]

local notation "Q" => qSections (QBase.period c)
local notation "m" => chartMap c π j D V Z u v (DescentData.compat H) (DescentData.source H)

variable {b : 𝒪[c.C] →+* adicPlus.obj (op (affineGeneric c R))}
    {a : 𝒪[c.C] →+* adicPlus.obj (op (affineGeneric c S))}
    (d : ((chartSections π j (Ainf c)).obj V).obj R ≅
      adicSections c (affineGeneric_isLocallyNoetherianAnalytic c R) b)
    (d' : ((chartSections π j (Ainf c)).obj V).obj S ≅
      adicSections c (affineGeneric_isLocallyNoetherianAnalytic c S) a)

/-- Paper: Complete I.3.5.3.1, p. 102. Conditional on the two independent
descent computations, the arrow from q-cohomology into analytic sections. -/
def fromQ : (Q).obj R ⟶ adicSections c (affineGeneric_isLocallyNoetherianAnalytic c R) b :=
  (m).app R ≫ d.hom

/-- Compose the integral analytic arrow with the algebraic Taylor comparison. -/
def fromTaylor : (taylorOverPeriod c).obj R ⟶
    adicSections c (affineGeneric_isLocallyNoetherianAnalytic c R) b :=
  (taylorQ c).hom.app R ≫ fromQ c π j D V Z u v H d

/-- Compatibility with a geometric pullback reduces to naturality of the
target chart computation. This uses the actual derived pullback on the
étale sites of the two generic fibres. -/
theorem fromQ_pullback (f : R ⟶ S)
    (τ : (analyticPull (ULift.{1} (Ainf c)) (affineGenericMap c f)
      (affineGeneric_isLocallyNoetherianAnalytic c R)
      (affineGeneric_isLocallyNoetherianAnalytic c S)).obj
        (adicAOmega (affineGeneric_isLocallyNoetherianAnalytic c R) c b) ⟶
          adicAOmega (affineGeneric_isLocallyNoetherianAnalytic c S) c a)
    (hd : ((chartSections π j (Ainf c)).obj V).map f ≫ d'.hom =
      d.hom ≫ adicSectionsMap c (affineGenericMap c f) _ _ τ) :
    (Q).map f ≫ fromQ c π j D V Z u v H d' =
      fromQ c π j D V Z u v H d ≫ adicSectionsMap c (affineGenericMap c f) _ _ τ := by
  unfold fromQ
  erw [(m).naturality_assoc f, hd]
  exact (Category.assoc _ _ _).symm

/-- Pullback compatibility after the algebraic Taylor comparison. -/
theorem fromTaylor_pullback (f : R ⟶ S)
    (τ : (analyticPull (ULift.{1} (Ainf c)) (affineGenericMap c f)
      (affineGeneric_isLocallyNoetherianAnalytic c R)
      (affineGeneric_isLocallyNoetherianAnalytic c S)).obj
        (adicAOmega (affineGeneric_isLocallyNoetherianAnalytic c R) c b) ⟶
          adicAOmega (affineGeneric_isLocallyNoetherianAnalytic c S) c a)
    (hd : ((chartSections π j (Ainf c)).obj V).map f ≫ d'.hom =
      d.hom ≫ adicSectionsMap c (affineGenericMap c f) _ _ τ) :
    (taylorOverPeriod c).map f ≫ fromTaylor c π j D V Z u v H d' =
      fromTaylor c π j D V Z u v H d ≫ adicSectionsMap c (affineGenericMap c f) _ _ τ := by
  unfold fromTaylor
  erw [(taylorQ c).hom.naturality_assoc f,
    fromQ_pullback c π j D V Z u v H d d' f τ hd]
  exact (Category.assoc _ _ _).symm

end Descent

end Masullo.Foundations.PrismaticSite.AOmega
