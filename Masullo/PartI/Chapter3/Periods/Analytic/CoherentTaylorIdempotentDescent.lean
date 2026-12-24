module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentTaylorToPeriodLabels
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodChangeLimit_Unit
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentPeriodLabelsIdempotent
import Masullo.PartI.Chapter3.Periods.PeriodRing.PeriodEnvelope

/-!
# Unconditional coherent Taylor–q-crystalline comparison by idempotent descent

Complete, Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104, with BS Remark 16.16.

We discharge the `CompletionUnit` hypothesis of `CoherentTaylorToPeriodLabels`
unconditionally using `completeDiagramUnit` and `isIso_completeDiagramUnit` from
`CoherentPeriodChangeLimit_Unit`, prove strict `SystemHom`-naturality of the
resulting coherent Taylor-to-period and Taylor-to-q-site comparison isomorphisms
on simultaneous labelled presentations, and apply idempotent-retract descent
(`exists_retract_with_idempotent` + `Retract.isoOfIdempotentComm`) to obtain an
unconditional coherent isomorphism
`taylorDiagram c D ≅ Q.obj (collectQ.obj (D ⋙ qLowerComplex (.period c)))`
for every finite-poset diagram `D : I ⥤ smoothZ.FullSubcategory` and, in
particular, `taylorToQDiagramIso : taylorDiagram c (rings Y U) ≅ qDiagram (.period c) Y U`
for every finite affine cover `U` of a smooth scheme `Y`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Limits DerivedCategory
open Masullo.ADII Masullo.ADII.Scholze ToricNerve
open CochainComplex.DerivedExtensionScalars DerivedCompletion CoherentChange
open Masullo.Complete.BettiLattices FiniteAffines

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

/-! ### Unconditional completion unit and natural collect-whisker interchange -/

namespace CoherentChange

/-- Paper: Complete I.3.5.3.1–I.3.5.3.2, pp. 102–103 (diagramwise coefficient change).
The canonical unconditional `CompletionUnit` furnished by `completeDiagramUnit` and
`isIso_completeDiagramUnit`. -/
@[expose] def canonicalCompletionUnit (I : Type) [SmallCategory I] (A : Type) [CommRing A]
    {r : ℕ} (f : Fin r → A) : CompletionUnit I A f where
  unit := completeDiagramUnit I A f
  isIso_unit := isIso_completeDiagramUnit I A f

section CollectNat

variable {J : Type*} [Category* J] {V : Type*} [Category* V] [Abelian V]
  [HasDerivedCategory V] [HasDerivedCategory (J ⥤ V)]
  {V' : Type*} [Category* V'] [Abelian V'] (G : V ⥤ V') [G.Additive]

/-- Collecting commutes naturally with valuewise application of an additive functor. -/
@[expose] def collectWhiskerNatIso :
    collectQ (J := J) (V := V) ⋙
        ((Functor.whiskeringRight J V V').obj G).mapHomologicalComplex (ComplexShape.up ℤ) ≅
      (Functor.whiskeringRight J _ _).obj (G.mapHomologicalComplex (ComplexShape.up ℤ)) ⋙
        collectQ (J := J) (V := V') :=
  NatIso.ofComponents
    (fun _ => HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _) (fun _ _ _ => by
      simp only [Iso.refl_hom]
      erw [Category.id_comp, Category.comp_id]
      rfl))
    (fun {X Y} f => by
      ext n j : 3
      exact (Category.comp_id (G.map ((f.app j).f n))).trans
        (Category.id_comp (G.map ((f.app j).f n))).symm)

end CollectNat

end CoherentChange

/-! ### Strict `SystemHom`-functoriality on finite Taylor diagrams -/

namespace PeriodLabels

section StrictFunctoriality

local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S

section Finite

variable {I : Type} [PartialOrder I]

/-- Naturality of the componentwise finite Taylor algebra substitutions along a `SystemHom`. -/
theorem SystemHom.finiteAlgMap_naturality {P R : System I} (φ : SystemHom P R)
    {i j : I} (f : i ⟶ j) :
    P.finiteAlg.map f ≫
        Affine.substitution (P.B j).V (R.B j).V _ (φ.label j) (φ.compatible j) =
      Affine.substitution (P.B i).V (R.B i).V _ (φ.label i) (φ.compatible i) ≫
        R.finiteAlg.map f := by
  by_cases hij : i = j
  · subst hij
    rw [Subsingleton.elim f (𝟙 i)]
    exact (congrArg (· ≫ _) (P.finiteAlg.map_id i)).trans
      ((Category.id_comp _).trans
        ((Category.comp_id _).symm.trans
          (congrArg (_ ≫ ·) (R.finiteAlg.map_id i).symm)))
  · have hP : P.finiteAlg.map f = P.finiteSub f := ofStrict_map_of_ne _ _ _ f hij
    have hR : R.finiteAlg.map f = R.finiteSub f := ofStrict_map_of_ne _ _ _ f hij
    let pMap :
        ((P.B i).R ⧸ Ideal.span {algebraMap S (P.B i).R h}) →+*
          ((R.B j).R ⧸ Ideal.span {algebraMap S (R.B j).R h}) :=
      (R.B j).φ.symm.toRingHom.comp (((P.map f ≫ φ.map j).hom.hom).comp (P.B i).φ.toRingHom)
    let uLab : Fin (P.B i).l → Fin (R.B j).l := fun a => φ.label j (P.label f a)
    have hu : ∀ a : Fin (P.B i).l,
        pMap (Ideal.Quotient.mk _ ((P.B i).V.ε (MvPolynomial.X a))) =
          Ideal.Quotient.mk _ ((R.B j).V.ε (MvPolynomial.X (uLab a))) := by
      intro a
      change (R.B j).φ.symm ((φ.map j).hom.hom ((P.map f).hom.hom
        ((P.B i).φ (Ideal.Quotient.mk _ ((P.B i).V.ε (MvPolynomial.X a)))))) = _
      rw [P.value f a, φ.value j (P.label f a)]
      exact (R.B j).φ.symm_apply_apply _
    have hlhs : P.finiteSub f ≫
        Affine.substitution (P.B j).V (R.B j).V _ (φ.label j) (φ.compatible j) =
        Affine.substitution (P.B i).V (R.B j).V pMap uLab hu :=
      Affine.substitution_comp_of_labels (P.B i).V (P.B j).V (R.B j).V _ _ pMap
        (P.label f) (φ.label j) uLab (P.compatible f) (φ.compatible j) hu (fun _ => rfl)
    have hrhs : Affine.substitution (P.B i).V (R.B i).V _ (φ.label i) (φ.compatible i) ≫
        R.finiteSub f =
        Affine.substitution (P.B i).V (R.B j).V pMap uLab hu :=
      Affine.substitution_comp_of_labels (P.B i).V (R.B i).V (R.B j).V _ _ pMap
        (φ.label i) (R.label f) uLab (φ.compatible i) (R.compatible f) hu
        (fun a => (φ.label_naturality f a).symm)
    exact (congrArg (· ≫ _) hP).trans
      ((hlhs.trans hrhs.symm).trans (congrArg (_ ≫ ·) hR.symm))

/-- Paper: Complete Lemma I.1.6.4.2, p. 45, and Theorem I.3.5.3.1, p. 102.
Strict morphism of finite Taylor cosimplicial algebra diagrams induced by a `SystemHom`. -/
@[expose] def SystemHom.finiteAlgMap {P R : System I} (φ : SystemHom P R) :
    P.finiteAlg ⟶ R.finiteAlg where
  app i := Affine.substitution (P.B i).V (R.B i).V _ (φ.label i) (φ.compatible i)
  naturality _ _ f := φ.finiteAlgMap_naturality f

theorem SystemHom.finiteAlgMap_app {P R : System I} (φ : SystemHom P R) (i : I) :
    φ.finiteAlgMap.app i =
      Affine.substitution (P.B i).V (R.B i).V _ (φ.label i) (φ.compatible i) := rfl

/-- Strict morphism of normalized finite Taylor cochain diagrams induced by a `SystemHom`. -/
@[expose] def SystemHom.finiteCochainsMap {P R : System I} (φ : SystemHom P R) :
    P.finiteCochains ⟶ R.finiteCochains :=
  Functor.whiskerRight φ.finiteAlgMap Affine.normalization

theorem SystemHom.finiteCochainsMap_app {P R : System I} (φ : SystemHom P R) (i : I) :
    φ.finiteCochainsMap.app i =
      Affine.normalizeMap
        (Affine.substitution (P.B i).V (R.B i).V _ (φ.label i) (φ.compatible i)) := rfl

/-- Paper: Complete Lemma I.1.6.4.2, p. 45. The comparison `liftNat` from finite Taylor
cochains to common Taylor cochains is strictly natural in every `SystemHom`. -/
theorem SystemHom.liftNat_natural {P R : System I} (φ : SystemHom P R) :
    φ.finiteCochainsMap ≫ R.liftNat =
      P.liftNat ≫ Functor.whiskerRight φ.rings Affine.cochains := by
  apply NatTrans.ext
  funext i
  change Affine.normalization.map (φ.finiteAlgMap.app i) ≫
      Affine.normalization.map (Affine.liftMap (R.B i).V (R.B i).A (R.B i).φ) =
    Affine.normalization.map (Affine.liftMap (P.B i).V (P.B i).A (P.B i).φ) ≫
      Affine.normalization.map (Affine.commonMap (φ.map i))
  exact (Affine.normalization.map_comp _ _).symm.trans
    ((congrArg Affine.normalization.map
      (Hab.TaylorNatural.liftMap_naturality (φ.map i) (P.B i).V (R.B i).V
        (P.B i).φ (R.B i).φ (φ.label i) (φ.compatible i)).symm).trans
      (Affine.normalization.map_comp _ _))

end Finite

section Prime

variable (p : Nat.Primes) [Fact p.val.Prime] {I : Type} [PartialOrder I]

local notation "Eb" => Functor.mapHomologicalComplex
  (ModuleCat.extendScalars (toPadicTaylor p.val)) (ComplexShape.up ℕ)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. The transpose `toPrimeNat` to completed prime
factors is strictly natural in every `SystemHom`. -/
theorem SystemHom.toPrimeNat_natural {P R : System I} (φ : SystemHom P R) :
    Functor.whiskerRight φ.finiteCochainsMap Eb ≫ R.toPrimeNat p =
      P.toPrimeNat p ≫ Functor.whiskerRight φ.chartsMap (primeCochains p) := by
  apply NatTrans.ext
  funext i
  exact toPrime_natural p (P.B i).q (R.B i).q _ (φ.label i) (φ.compatible i)

end Prime

end StrictFunctoriality

/-! ### Exposed Taylor-to-period steps and strict `SystemHom`-naturality -/

section SquareHelpers

private theorem square_inv {C : Type*} [Category* C] {A B A' B' : C}
    {e : A ≅ B} {e' : A' ≅ B'} {f : A ⟶ A'} {g : B ⟶ B'}
    (h : f ≫ e'.hom = e.hom ≫ g) : g ≫ e'.inv = e.inv ≫ f := by
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

private theorem paste_iso2 {C : Type*} [Category* C]
    {A₁ A₂ A₃ B₁ B₂ B₃ : C}
    {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂} {f₃ : A₃ ⟶ B₃}
    {a₁ : A₁ ≅ A₂} {a₂ : A₂ ≅ A₃} {b₁ : B₁ ≅ B₂} {b₂ : B₂ ≅ B₃}
    (h₁ : f₁ ≫ b₁.hom = a₁.hom ≫ f₂) (h₂ : f₂ ≫ b₂.hom = a₂.hom ≫ f₃) :
    f₁ ≫ (b₁ ≪≫ b₂).hom = (a₁ ≪≫ a₂).hom ≫ f₃ := by
  simp only [Iso.trans_hom, Category.assoc]
  rw [← Category.assoc f₁, h₁, Category.assoc, h₂]

private theorem paste_iso3 {C : Type*} [Category* C]
    {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : C}
    {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂} {f₃ : A₃ ⟶ B₃} {f₄ : A₄ ⟶ B₄}
    {a₁ : A₁ ≅ A₂} {a₂ : A₂ ≅ A₃} {a₃ : A₃ ≅ A₄}
    {b₁ : B₁ ≅ B₂} {b₂ : B₂ ≅ B₃} {b₃ : B₃ ≅ B₄}
    (h₁ : f₁ ≫ b₁.hom = a₁.hom ≫ f₂)
    (h₂ : f₂ ≫ b₂.hom = a₂.hom ≫ f₃)
    (h₃ : f₃ ≫ b₃.hom = a₃.hom ≫ f₄) :
    f₁ ≫ (b₁ ≪≫ b₂ ≪≫ b₃).hom = (a₁ ≪≫ a₂ ≪≫ a₃).hom ≫ f₄ :=
  paste_iso2 h₁ (paste_iso2 h₂ h₃)

private theorem paste_iso4 {C : Type*} [Category* C]
    {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : C}
    {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂} {f₃ : A₃ ⟶ B₃} {f₄ : A₄ ⟶ B₄} {f₅ : A₅ ⟶ B₅}
    {a₁ : A₁ ≅ A₂} {a₂ : A₂ ≅ A₃} {a₃ : A₃ ≅ A₄} {a₄ : A₄ ≅ A₅}
    {b₁ : B₁ ≅ B₂} {b₂ : B₂ ≅ B₃} {b₃ : B₃ ≅ B₄} {b₄ : B₄ ≅ B₅}
    (h₁ : f₁ ≫ b₁.hom = a₁.hom ≫ f₂)
    (h₂ : f₂ ≫ b₂.hom = a₂.hom ≫ f₃)
    (h₃ : f₃ ≫ b₃.hom = a₃.hom ≫ f₄)
    (h₄ : f₄ ≫ b₄.hom = a₄.hom ≫ f₅) :
    f₁ ≫ (b₁ ≪≫ b₂ ≪≫ b₃ ≪≫ b₄).hom = (a₁ ≪≫ a₂ ≪≫ a₃ ≪≫ a₄).hom ≫ f₅ :=
  paste_iso2 h₁ (paste_iso3 h₂ h₃ h₄)

private theorem map_sq {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {A₁ A₂ B₁ B₂ : C} {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂}
    {a : A₁ ⟶ A₂} {b : B₁ ⟶ B₂}
    (h : f₁ ≫ b = a ≫ f₂) :
    F.map f₁ ≫ F.map b = F.map a ≫ F.map f₂ := by
  rw [← F.map_comp, ← F.map_comp, h]

private theorem mapIso_sq {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {A₁ A₂ B₁ B₂ : C} {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂}
    {a : A₁ ≅ A₂} {b : B₁ ≅ B₂}
    (h : f₁ ≫ b.hom = a.hom ≫ f₂) :
    F.map f₁ ≫ (F.mapIso b).hom = (F.mapIso a).hom ≫ F.map f₂ := by
  simp only [Functor.mapIso_hom, ← F.map_comp, h]

private theorem functor_eq_natural {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} (h : F = G) {X Y : C} (f : X ⟶ Y) :
    F.map f ≫ (eqToIso (congrArg (fun K => K.obj Y) h)).hom =
      (eqToIso (congrArg (fun K => K.obj X) h)).hom ≫ G.map f := by
  subst h
  simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id, Category.id_comp]

end SquareHelpers

section TaylorPeriodNaturality

local notation "SmoothZ" => smoothZ.FullSubcategory
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "emb" => ComplexShape.embeddingUpNat

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) {I : Type} [PartialOrder I]

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local instance taylorDescentNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance taylorDescentComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "Dp" => PowerSeries ℤ_[p.val]
local notation "PB" => periodBase p.val c.C c.ε c.roots
local notation "bT" => toPadicTaylor p.val
local notation "β" => periodPadicBase p.val c.C c.ε c.roots
local notation "PJ" => ![(p.val : W), xi p.val c.C c.ε c.roots]
local notation "Ic" => Ideal.span {(p.val : W), xi p.val c.C c.ε c.roots}
local notation "H" => derivedCompletionFunctor W PJ
local notation "Eb" => Functor.mapHomologicalComplex
  (ModuleCat.extendScalars (toPadicTaylor p.val)) (ComplexShape.up ℕ)
local notation "Eβ" => Functor.mapHomologicalComplex
  (ModuleCat.extendScalars (periodPadicBase p.val c.C c.ε c.roots)) (ComplexShape.up ℕ)
local notation "EB" => Functor.mapHomologicalComplex
  (ModuleCat.extendScalars (periodBase p.val c.C c.ε c.roots)) (ComplexShape.up ℕ)
local notation "Wc" => Functor.mapHomologicalComplex
  (ToricNerve.complete (Ideal.span {(p.val : W), xi p.val c.C c.ε c.roots})) (ComplexShape.up ℕ)
local notation "F'" => primeCochains p ⋙ Eβ
local notation "ηc" => NatTrans.mapHomologicalComplex (ToricNerve.unit Ic) (ComplexShape.up ℕ)

/-- Exposed termwise comparison `P.normalizedPrimeIso` on a simultaneous labelled system. -/
def System.normalizedPrimeIsoExposed (P : System I) :
    P.charts ⋙ primeCochains p ⋙
        (ModuleCat.extendScalars.{0,0,0} β ⋙ ToricNerve.complete Ic).mapHomologicalComplex
          (ComplexShape.up ℕ) ≅ P.normalized c :=
  Functor.isoWhiskerLeft P.charts (normalizedComparison p c.C c.ε c.roots)

/-- Strict `SystemHom`-naturality of `normalizedPrimeIsoExposed`. -/
theorem SystemHom.normalizedPrimeIsoExposed_natural {P R : System I} (φ : SystemHom P R) :
    Functor.whiskerRight φ.chartsMap (primeCochains p ⋙
          (ModuleCat.extendScalars.{0,0,0} β ⋙ ToricNerve.complete Ic).mapHomologicalComplex
            (ComplexShape.up ℕ)) ≫
        (R.normalizedPrimeIsoExposed c).hom =
      (P.normalizedPrimeIsoExposed c).hom ≫ φ.normalizedMap c := by
  apply NatTrans.ext
  funext i
  exact (normalizedComparison p c.C c.ε c.roots).hom.naturality (φ.chartsMap.app i)

/-! #### Named intermediate objects and maps for fast kernel checking -/

private def tObj0 (P : System I) : DerivedCategory (I ⥤ ModuleCat.{0} Sh) :=
  DerivedCategory.Q.obj
    (collectQ.obj (P.rings ⋙ Affine.cochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh)))

private def tObj1 (P : System I) : DerivedCategory (I ⥤ ModuleCat.{0} Sh) :=
  DerivedCategory.Q.obj
    (collectQ.obj (P.finiteCochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh)))

private def tObj3 (P : System I) : DerivedCategory (I ⥤ ModuleCat.{0} W) :=
  DerivedCategory.Q.obj
    (collectQ.obj (P.finiteCochains ⋙ EB ⋙ (emb).extendFunctor (ModuleCat.{0} W)))

private def tObj4 (P : System I) : DerivedCategory (I ⥤ ModuleCat.{0} W) :=
  DerivedCategory.Q.obj
    (collectQ.obj (P.finiteCochains ⋙ (Eb ⋙ Eβ) ⋙ (emb).extendFunctor (ModuleCat.{0} W)))

private def tObj5 (P : System I) : DerivedCategory (I ⥤ ModuleCat.{0} W) :=
  DerivedCategory.Q.obj
    (collectQ.obj (P.charts ⋙ F' ⋙ (emb).extendFunctor (ModuleCat.{0} W)))

private def tObj7 (P : System I) : DerivedCategory (I ⥤ ModuleCat.{0} W) :=
  DerivedCategory.Q.obj
    (collectQ.obj (P.charts ⋙ (F' ⋙ Wc) ⋙ (emb).extendFunctor (ModuleCat.{0} W)))

private def tObj8 (P : System I) : DerivedCategory (I ⥤ ModuleCat.{0} W) :=
  DerivedCategory.Q.obj
    (collectQ.obj (P.normalized c ⋙ (emb).extendFunctor (ModuleCat.{0} W)))

private def tMap0 {P R : System I} (φ : SystemHom P R) : tObj0 P ⟶ tObj0 R :=
  DerivedCategory.Q.map (collectQ.map
    (Functor.whiskerRight φ.rings (Affine.cochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh))))

private def tMap1 {P R : System I} (φ : SystemHom P R) : tObj1 P ⟶ tObj1 R :=
  DerivedCategory.Q.map (collectQ.map
    (Functor.whiskerRight φ.finiteCochainsMap ((emb).extendFunctor (ModuleCat.{0} Sh))))

private def tMap3 {P R : System I} (φ : SystemHom P R) : tObj3 c P ⟶ tObj3 c R :=
  DerivedCategory.Q.map (collectQ.map
    (Functor.whiskerRight φ.finiteCochainsMap (EB ⋙ (emb).extendFunctor (ModuleCat.{0} W))))

private def tMap4 {P R : System I} (φ : SystemHom P R) : tObj4 c P ⟶ tObj4 c R :=
  DerivedCategory.Q.map (collectQ.map
    (Functor.whiskerRight φ.finiteCochainsMap
      ((Eb ⋙ Eβ) ⋙ (emb).extendFunctor (ModuleCat.{0} W))))

private def tMap5 {P R : System I} (φ : SystemHom P R) : tObj5 c P ⟶ tObj5 c R :=
  DerivedCategory.Q.map (collectQ.map
    (Functor.whiskerRight φ.chartsMap (F' ⋙ (emb).extendFunctor (ModuleCat.{0} W))))

private def tMap7 {P R : System I} (φ : SystemHom P R) : tObj7 c P ⟶ tObj7 c R :=
  DerivedCategory.Q.map (collectQ.map
    (Functor.whiskerRight φ.chartsMap ((F' ⋙ Wc) ⋙ (emb).extendFunctor (ModuleCat.{0} W))))

private def tMap8 {P R : System I} (φ : SystemHom P R) : tObj8 c P ⟶ tObj8 c R :=
  DerivedCategory.Q.map (collectQ.map
    (Functor.whiskerRight (φ.normalizedMap c) ((emb).extendFunctor (ModuleCat.{0} W))))

/-! #### The seven exposed comparison steps -/

private def liftStepExposed (P : System I) : tObj1 P ≅ tObj0 P :=
  @asIso _ _ _ _
    (DerivedCategory.Q.map (collectQ.map (Functor.whiskerRight P.liftNat ((emb).extendFunctor _))))
    ((collectQ_isIso_iff _).2 fun i =>
      (HomologicalComplex.quasiIso_extendMap_iff _ _).2 (P.liftNat_quasiIso i))

private def flatStepExposed (P : System I) :
    (extendDiagram I PB).obj (tObj1 P) ≅ tObj3 c P :=
  (extendDiagramFlatIso I PB (System.periodBase_flat c)).app _ ≪≫
    DerivedCategory.Q.mapIso ((collectWhiskerNatIso (ModuleCat.extendScalars.{0,0,0} PB)).app _ ≪≫
      collectQ.mapIso (Functor.isoWhiskerLeft P.finiteCochains
        (extendCommIso (ModuleCat.extendScalars.{0,0,0} PB))))

private def splitStepExposed (P : System I) : tObj3 c P ≅ tObj4 c P :=
  DerivedCategory.Q.mapIso (collectQ.mapIso (Functor.isoWhiskerLeft P.finiteCochains
    (Functor.isoWhiskerRight (System.splitIso c) ((emb).extendFunctor (ModuleCat.{0} W)))))

private def primeMapExposed (P : System I) : tObj4 c P ⟶ tObj5 c P :=
  DerivedCategory.Q.map (collectQ.map (Functor.whiskerRight (Functor.whiskerRight (P.toPrimeNat p) Eβ)
    ((emb).extendFunctor (ModuleCat.{0} W))))

private theorem primeMapExposed_isIso (P : System I) :
    IsIso ((completeDiagram I W PJ).map (primeMapExposed c P)) := by
  apply isIso_map_of_evaluation (completeDiagramEval I W PJ)
  intro i
  refine (NatIso.isIso_map_iff (Functor.isoWhiskerRight (collectQEvalNat i) H) _).2 ?_
  exact (NatIso.isIso_map_iff (Functor.isoWhiskerRight
    (Hab.PeriodNormalization.nonnegativeExtensionIso β
      (PeriodEnvelope.padicBase_flat p c.C c.ε c.roots)) H) (toPrime p (P.B i).q)).1
    (toPrime_isIso p c.C c.ε (P.B i).q c.roots)

private def completionMapExposed (P : System I) : tObj5 c P ⟶ tObj7 c P :=
  DerivedCategory.Q.map (collectQ.map (Functor.whiskerRight (Functor.whiskerLeft (P.charts ⋙ F') ηc)
    ((emb).extendFunctor (ModuleCat.{0} W))))

private theorem completionMapExposed_isIso (P : System I) :
    IsIso ((completeDiagram I W PJ).map (completionMapExposed c P)) := by
  obtain ⟨e, he⟩ := System.exists_termwise c
  apply isIso_map_of_evaluation (completeDiagramEval I W PJ)
  intro i
  refine (NatIso.isIso_map_iff (Functor.isoWhiskerRight (collectQEvalNat i) H) _).2 ?_
  exact isIso_completion_map W PJ _ (e.app (P.charts.obj i)) (he _)

private def completionStepExposed (P : System I) (u : CompletionUnit I W PJ) :
    (completeDiagram I W PJ).obj (tObj5 c P) ≅ tObj7 c P :=
  haveI := completionMapExposed_isIso c P
  haveI := u.isIso_unit (tObj7 c P) (P.complete_values c)
  asIso ((completeDiagram I W PJ).map (completionMapExposed c P)) ≪≫ (asIso (u.unit.app _)).symm

private def periodStepExposed (P : System I) : tObj7 c P ≅ tObj8 c P :=
  DerivedCategory.Q.mapIso (collectQ.mapIso (Functor.isoWhiskerRight
    (Functor.isoWhiskerLeft P.charts
      (Functor.isoWhiskerLeft (primeCochains p)
        (Functor.mapHomologicalComplexCompIso (Iso.refl _) (ComplexShape.up ℕ)) ≪≫
        normalizedComparison p c.C c.ε c.roots))
    ((emb).extendFunctor (ModuleCat.{0} W))))

private def realizeStepExposed (P : System I) :
    (valuewise (ModuleCat.uliftFunctor.{1,0} W)).obj (tObj8 c P) ≅ P.periodRealization c :=
  eqToIso (by rw [valuewise_eq]; rfl) ≪≫
    (((Functor.whiskeringRight I _ _).obj
      (ModuleCat.uliftFunctor.{1,0} W)).mapDerivedCategoryFactors).app _ ≪≫
    DerivedCategory.Q.mapIso ((collectWhiskerNatIso (ModuleCat.uliftFunctor.{1,0} W)).app
      (P.normalized c ⋙ (emb).extendFunctor (ModuleCat.{0} W)))

/-- Exposed Taylor-to-period comparison for any `CompletionUnit`. -/
def System.taylorPeriodIsoExposed (P : System I) (u : CompletionUnit I W PJ) :
    taylorDiagram c P.rings ≅ P.periodRealization c :=
  haveI := primeMapExposed_isIso c P
  (valuewise (ModuleCat.uliftFunctor.{1,0} W)).mapIso
      ((completeDiagram I W PJ).mapIso
        ((extendDiagram I PB).mapIso (liftStepExposed P).symm ≪≫
          flatStepExposed c P ≪≫ splitStepExposed c P) ≪≫
        asIso ((completeDiagram I W PJ).map (primeMapExposed c P)) ≪≫
        completionStepExposed c P u ≪≫ periodStepExposed c P) ≪≫
    realizeStepExposed c P

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–103. Unconditional coherent
comparison between the common Taylor diagram and the coherent realization of normalized
period envelopes on a simultaneous labelled system, instantiated with `canonicalCompletionUnit`. -/
def System.unconditionalTaylorPeriodIso (P : System I) :
    taylorDiagram c P.rings ≅ P.periodRealization c :=
  P.taylorPeriodIsoExposed c (canonicalCompletionUnit I W PJ)

theorem System.unconditionalTaylorPeriodIso_def (P : System I) :
    P.unconditionalTaylorPeriodIso c =
      P.taylorPeriodIsoExposed c (canonicalCompletionUnit I W PJ) := by
  rfl

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104, with BS Remark 16.16.
Choice-free unconditional coherent comparison between the common Taylor diagram and
the localized q-crystalline complex on a simultaneous labelled system. -/
def System.canonicalTaylorSiteIso (P : System I) :
    taylorDiagram c P.rings ≅
      DerivedCategory.Q.obj (collectQ.obj (P.rings ⋙ qLowerComplex (.period c))) :=
  P.unconditionalTaylorPeriodIso c ≪≫ P.canonicalPeriodSiteIso c

theorem System.canonicalTaylorSiteIso_def (P : System I) :
    P.canonicalTaylorSiteIso c =
      P.unconditionalTaylorPeriodIso c ≪≫ P.canonicalPeriodSiteIso c := by
  rfl

/-! #### Step-by-step `SystemHom`-naturality proofs -/

section StepNaturality

private theorem liftStepExposed_natural {P R : System I} (φ : SystemHom P R) :
    tMap0 φ ≫ (liftStepExposed R).inv = (liftStepExposed P).inv ≫ tMap1 φ := by
  refine square_inv (e := liftStepExposed P) (e' := liftStepExposed R) ?_
  have hnat :
      Functor.whiskerRight φ.finiteCochainsMap ((emb).extendFunctor (ModuleCat.{0} Sh)) ≫
          Functor.whiskerRight R.liftNat ((emb).extendFunctor (ModuleCat.{0} Sh)) =
        Functor.whiskerRight P.liftNat ((emb).extendFunctor (ModuleCat.{0} Sh)) ≫
          Functor.whiskerRight φ.rings
            (Affine.cochains ⋙ (emb).extendFunctor (ModuleCat.{0} Sh)) := by
    apply NatTrans.ext
    funext i
    exact map_sq ((emb).extendFunctor (ModuleCat.{0} Sh))
      (congrArg (fun τ => τ.app i) φ.liftNat_natural)
  exact map_sq DerivedCategory.Q (map_sq collectQ hnat)

private theorem flatStepExposed_natural {P R : System I} (φ : SystemHom P R) :
    (extendDiagram I PB).map (tMap1 φ) ≫ (flatStepExposed c R).hom =
      (flatStepExposed c P).hom ≫ tMap3 c φ := by
  let α := Functor.whiskerRight φ.finiteCochainsMap ((emb).extendFunctor (ModuleCat.{0} Sh))
  have h1 := (extendDiagramFlatIso I PB (System.periodBase_flat c)).hom.naturality (collectQ.map α)
  have h2 := (collectWhiskerNatIso (ModuleCat.extendScalars.{0,0,0} PB)).hom.naturality α
  have h3_nat :
      Functor.whiskerRight α
          ((ModuleCat.extendScalars.{0,0,0} PB).mapHomologicalComplex (ComplexShape.up ℤ)) ≫
        Functor.whiskerLeft R.finiteCochains
          (extendCommIso (ModuleCat.extendScalars.{0,0,0} PB)).hom =
      Functor.whiskerLeft P.finiteCochains
          (extendCommIso (ModuleCat.extendScalars.{0,0,0} PB)).hom ≫
        Functor.whiskerRight φ.finiteCochainsMap
          (EB ⋙ (emb).extendFunctor (ModuleCat.{0} W)) := by
    apply NatTrans.ext
    funext i
    exact (extendCommIso (ModuleCat.extendScalars.{0,0,0} PB)).hom.naturality
      (φ.finiteCochainsMap.app i)
  have h3 := mapIso_sq collectQ (a := Functor.isoWhiskerLeft P.finiteCochains
      (extendCommIso (ModuleCat.extendScalars.{0,0,0} PB)))
    (b := Functor.isoWhiskerLeft R.finiteCochains
      (extendCommIso (ModuleCat.extendScalars.{0,0,0} PB))) h3_nat
  exact paste_iso2 h1 (mapIso_sq DerivedCategory.Q (paste_iso2 h2 h3))

private theorem splitStepExposed_natural {P R : System I} (φ : SystemHom P R) :
    tMap3 c φ ≫ (splitStepExposed c R).hom = (splitStepExposed c P).hom ≫ tMap4 c φ := by
  have hnat :
      Functor.whiskerRight φ.finiteCochainsMap (EB ⋙ (emb).extendFunctor (ModuleCat.{0} W)) ≫
          Functor.whiskerLeft R.finiteCochains
            (Functor.isoWhiskerRight (System.splitIso c)
              ((emb).extendFunctor (ModuleCat.{0} W))).hom =
        Functor.whiskerLeft P.finiteCochains
            (Functor.isoWhiskerRight (System.splitIso c)
              ((emb).extendFunctor (ModuleCat.{0} W))).hom ≫
          Functor.whiskerRight φ.finiteCochainsMap
            ((Eb ⋙ Eβ) ⋙ (emb).extendFunctor (ModuleCat.{0} W)) := by
    apply NatTrans.ext
    funext i
    exact map_sq ((emb).extendFunctor (ModuleCat.{0} W))
      ((System.splitIso c).hom.naturality (φ.finiteCochainsMap.app i))
  exact map_sq DerivedCategory.Q (map_sq collectQ hnat)

private theorem primeMapExposed_natural {P R : System I} (φ : SystemHom P R) :
    tMap4 c φ ≫ primeMapExposed c R = primeMapExposed c P ≫ tMap5 c φ := by
  have hnat :
      Functor.whiskerRight φ.finiteCochainsMap ((Eb ⋙ Eβ) ⋙ (emb).extendFunctor (ModuleCat.{0} W)) ≫
          Functor.whiskerRight (Functor.whiskerRight (R.toPrimeNat p) Eβ)
            ((emb).extendFunctor (ModuleCat.{0} W)) =
        Functor.whiskerRight (Functor.whiskerRight (P.toPrimeNat p) Eβ)
            ((emb).extendFunctor (ModuleCat.{0} W)) ≫
          Functor.whiskerRight φ.chartsMap (F' ⋙ (emb).extendFunctor (ModuleCat.{0} W)) := by
    apply NatTrans.ext
    funext i
    exact map_sq (Eβ ⋙ (emb).extendFunctor (ModuleCat.{0} W))
      (toPrime_natural p (P.B i).q (R.B i).q _ (φ.label i) (φ.compatible i))
  exact map_sq DerivedCategory.Q (map_sq collectQ hnat)

private theorem completionMapExposed_natural {P R : System I} (φ : SystemHom P R) :
    tMap5 c φ ≫ completionMapExposed c R = completionMapExposed c P ≫ tMap7 c φ := by
  have hnat :
      Functor.whiskerRight φ.chartsMap (F' ⋙ (emb).extendFunctor (ModuleCat.{0} W)) ≫
          Functor.whiskerRight (Functor.whiskerLeft (R.charts ⋙ F') ηc)
            ((emb).extendFunctor (ModuleCat.{0} W)) =
        Functor.whiskerRight (Functor.whiskerLeft (P.charts ⋙ F') ηc)
            ((emb).extendFunctor (ModuleCat.{0} W)) ≫
          Functor.whiskerRight φ.chartsMap ((F' ⋙ Wc) ⋙ (emb).extendFunctor (ModuleCat.{0} W)) := by
    apply NatTrans.ext
    funext i
    exact map_sq ((emb).extendFunctor (ModuleCat.{0} W))
      ((ηc).naturality ((F').map (φ.chartsMap.app i)))
  exact map_sq DerivedCategory.Q (map_sq collectQ hnat)

private theorem completionStepExposed_natural {P R : System I} (φ : SystemHom P R)
    (u : CompletionUnit I W PJ) :
    (completeDiagram I W PJ).map (tMap5 c φ) ≫ (completionStepExposed c R u).hom =
      (completionStepExposed c P u).hom ≫ tMap7 c φ := by
  have := completionMapExposed_isIso c P
  have := completionMapExposed_isIso c R
  have := u.isIso_unit (tObj7 c P) (P.complete_values c)
  have := u.isIso_unit (tObj7 c R) (R.complete_values c)
  have h1 := map_sq (completeDiagram I W PJ) (completionMapExposed_natural c φ)
  have h2 : (completeDiagram I W PJ).map (tMap7 c φ) ≫ (asIso (u.unit.app (tObj7 c R))).symm.hom =
      (asIso (u.unit.app (tObj7 c P))).symm.hom ≫ tMap7 c φ :=
    square_inv (e := asIso (u.unit.app (tObj7 c P))) (e' := asIso (u.unit.app (tObj7 c R)))
      (u.unit.naturality (tMap7 c φ))
  exact paste_iso2
    (a₁ := asIso ((completeDiagram I W PJ).map (completionMapExposed c P)))
    (b₁ := asIso ((completeDiagram I W PJ).map (completionMapExposed c R)))
    h1 h2

private theorem periodStepExposed_natural {P R : System I} (φ : SystemHom P R) :
    tMap7 c φ ≫ (periodStepExposed c R).hom = (periodStepExposed c P).hom ≫ tMap8 c φ := by
  let α : F' ⋙ Wc ≅ periodCochains p c.C c.ε c.roots :=
    Functor.isoWhiskerLeft (primeCochains p)
      (Functor.mapHomologicalComplexCompIso (Iso.refl _) (ComplexShape.up ℕ)) ≪≫
      normalizedComparison p c.C c.ε c.roots
  have hnat :
      Functor.whiskerRight φ.chartsMap ((F' ⋙ Wc) ⋙ (emb).extendFunctor (ModuleCat.{0} W)) ≫
          Functor.whiskerRight (Functor.whiskerLeft R.charts α.hom)
            ((emb).extendFunctor (ModuleCat.{0} W)) =
        Functor.whiskerRight (Functor.whiskerLeft P.charts α.hom)
            ((emb).extendFunctor (ModuleCat.{0} W)) ≫
          Functor.whiskerRight (φ.normalizedMap c) ((emb).extendFunctor (ModuleCat.{0} W)) := by
    apply NatTrans.ext
    funext i
    exact map_sq ((emb).extendFunctor (ModuleCat.{0} W)) (α.hom.naturality (φ.chartsMap.app i))
  exact map_sq DerivedCategory.Q (map_sq collectQ hnat)

private theorem realizeStepExposed_natural {P R : System I} (φ : SystemHom P R) :
    (valuewise (ModuleCat.uliftFunctor.{1,0} W)).map (tMap8 c φ) ≫ (realizeStepExposed c R).hom =
      (realizeStepExposed c P).hom ≫ φ.periodRealizationMap c := by
  let U := ModuleCat.uliftFunctor.{1,0} W
  let UW := (Functor.whiskeringRight I (ModuleCat.{0} W) (ModuleCat.{1} W)).obj U
  let γ := Functor.whiskerRight (φ.normalizedMap c) ((emb).extendFunctor (ModuleCat.{0} W))
  have h1 := functor_eq_natural (valuewise_eq (I := I) U) (DerivedCategory.Q.map (collectQ.map γ))
  have h2 := UW.mapDerivedCategoryFactors.hom.naturality (collectQ.map γ)
  have h3a := (collectWhiskerNatIso U).hom.naturality γ
  have h3_eq :
      ((Functor.whiskeringRight I (CochainComplex (ModuleCat.{0} W) ℤ)
          (CochainComplex (ModuleCat.{1} W) ℤ)).obj
        (U.mapHomologicalComplex (ComplexShape.up ℤ)) ⋙ collectQ).map γ =
      collectQ.map (Functor.whiskerRight (φ.normalizedMap c) (qLiftChains W)) :=
    congrArg collectQ.map (NatTrans.ext (funext fun _ => rfl))
  have h3b :
      (UW.mapHomologicalComplex (ComplexShape.up ℤ)).map (collectQ.map γ) ≫
          ((collectWhiskerNatIso U).app _).hom =
        ((collectWhiskerNatIso U).app _).hom ≫
          collectQ.map (Functor.whiskerRight (φ.normalizedMap c) (qLiftChains W)) :=
    h3a.trans (congrArg (((collectWhiskerNatIso U).app _).hom ≫ ·) h3_eq)
  have h3 := mapIso_sq DerivedCategory.Q h3b
  exact paste_iso3 h1 h2 h3

end StepNaturality

/-- Strict `SystemHom`-naturality of `taylorPeriodIsoExposed` for any `CompletionUnit`. -/
theorem SystemHom.taylorPeriodIsoExposed_natural {P R : System I} (φ : SystemHom P R)
    (u : CompletionUnit I W PJ) :
    (taylorDiagramFunctor c I).map φ.rings ≫ (R.taylorPeriodIsoExposed c u).hom =
      (P.taylorPeriodIsoExposed c u).hom ≫ φ.periodRealizationMap c := by
  have := primeMapExposed_isIso c P
  have := primeMapExposed_isIso c R
  have h1 : (extendDiagram I PB).map (tMap0 φ) ≫
        ((extendDiagram I PB).mapIso (liftStepExposed R).symm).hom =
      ((extendDiagram I PB).mapIso (liftStepExposed P).symm).hom ≫
        (extendDiagram I PB).map (tMap1 φ) :=
    mapIso_sq (extendDiagram I PB) (a := (liftStepExposed P).symm) (b := (liftStepExposed R).symm)
      (liftStepExposed_natural φ)
  have h123 := paste_iso3 h1 (flatStepExposed_natural c φ) (splitStepExposed_natural c φ)
  have h123' := mapIso_sq (completeDiagram I W PJ) h123
  have h4 := map_sq (completeDiagram I W PJ) (primeMapExposed_natural c φ)
  have h16 := paste_iso4
    (a₂ := asIso ((completeDiagram I W PJ).map (primeMapExposed c P)))
    (b₂ := asIso ((completeDiagram I W PJ).map (primeMapExposed c R)))
    h123' h4 (completionStepExposed_natural c φ u) (periodStepExposed_natural c φ)
  exact paste_iso2 (mapIso_sq (valuewise (ModuleCat.uliftFunctor.{1,0} W)) h16)
    (realizeStepExposed_natural c φ)

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–103. Full strict
`SystemHom`-naturality of `unconditionalTaylorPeriodIso`. -/
theorem SystemHom.unconditionalTaylorPeriodIso_natural {P R : System I} (φ : SystemHom P R) :
    (taylorDiagramFunctor c I).map φ.rings ≫ (R.unconditionalTaylorPeriodIso c).hom =
      (P.unconditionalTaylorPeriodIso c).hom ≫ φ.periodRealizationMap c :=
  φ.taylorPeriodIsoExposed_natural c (canonicalCompletionUnit I W PJ)

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104, with BS Remark 16.16.
Full strict `SystemHom`-naturality of `canonicalTaylorSiteIso`. -/
theorem SystemHom.canonicalTaylorSiteIso_natural {P R : System I} (φ : SystemHom P R) :
    (taylorDiagramFunctor c I).map φ.rings ≫ (R.canonicalTaylorSiteIso c).hom =
      (P.canonicalTaylorSiteIso c).hom ≫ φ.qDiagramMap c :=
  paste_iso2 (φ.unconditionalTaylorPeriodIso_natural c) (φ.canonicalPeriodSiteIso_natural c)

/-- Evaluation naturality of `canonicalTaylorSiteIso` along arrows of the index poset. -/
theorem System.canonicalTaylorSiteIso_eval_natural (P : System I) {i j : I} (f : i ⟶ j) :
    (NatTrans.mapDerivedCategory ((evaluation I (ModuleCat.{1} W)).map f)).app
          (taylorDiagram c P.rings) ≫
        ((evaluation I (ModuleCat.{1} W)).obj j).mapDerivedCategory.map
          (P.canonicalTaylorSiteIso c).hom =
      ((evaluation I (ModuleCat.{1} W)).obj i).mapDerivedCategory.map
          (P.canonicalTaylorSiteIso c).hom ≫
        (NatTrans.mapDerivedCategory ((evaluation I (ModuleCat.{1} W)).map f)).app
          (DerivedCategory.Q.obj (collectQ.obj (P.rings ⋙ qLowerComplex (.period c)))) :=
  ((NatTrans.mapDerivedCategory ((evaluation I (ModuleCat.{1} W)).map f)).naturality _).symm

/-- Defining formula of `taylorPeriodIsoExposed`, with every exposed step written out
(additive, task 2486). -/
theorem System.taylorPeriodIsoExposed_hom (P : System I) (u : CompletionUnit I W PJ) :
    haveI : IsIso (DerivedCategory.Q.map
        (collectQ.map (Functor.whiskerRight P.liftNat ((emb).extendFunctor (ModuleCat.{0} Sh))))) :=
      (collectQ_isIso_iff _).2 fun i =>
        (HomologicalComplex.quasiIso_extendMap_iff _ _).2 (P.liftNat_quasiIso i)
    haveI := u.isIso_unit (DerivedCategory.Q.obj
      (collectQ.obj (P.charts ⋙ (F' ⋙ Wc) ⋙ (emb).extendFunctor (ModuleCat.{0} W))))
      (P.complete_values c)
    (P.taylorPeriodIsoExposed c u).hom =
      (valuewise (ModuleCat.uliftFunctor.{1,0} W)).map
          ((completeDiagram I W PJ).map
              ((extendDiagram I PB).map (inv (DerivedCategory.Q.map (collectQ.map
                  (Functor.whiskerRight P.liftNat ((emb).extendFunctor (ModuleCat.{0} Sh)))))) ≫
                ((extendDiagramFlatIso I PB (System.periodBase_flat c)).hom.app _ ≫
                  DerivedCategory.Q.map
                    ((collectWhiskerNatIso (ModuleCat.extendScalars.{0,0,0} PB)).hom.app _ ≫
                      collectQ.map (Functor.isoWhiskerLeft P.finiteCochains
                        (extendCommIso (ModuleCat.extendScalars.{0,0,0} PB))).hom)) ≫
                DerivedCategory.Q.map (collectQ.map (Functor.isoWhiskerLeft P.finiteCochains
                  (Functor.isoWhiskerRight (System.splitIso c)
                    ((emb).extendFunctor (ModuleCat.{0} W)))).hom)) ≫
            (completeDiagram I W PJ).map (DerivedCategory.Q.map (collectQ.map
              (Functor.whiskerRight (Functor.whiskerRight (P.toPrimeNat p) Eβ)
                ((emb).extendFunctor (ModuleCat.{0} W))))) ≫
            ((completeDiagram I W PJ).map (DerivedCategory.Q.map (collectQ.map
                (Functor.whiskerRight (Functor.whiskerLeft (P.charts ⋙ F') ηc)
                  ((emb).extendFunctor (ModuleCat.{0} W))))) ≫
              inv (u.unit.app (DerivedCategory.Q.obj
                (collectQ.obj (P.charts ⋙ (F' ⋙ Wc) ⋙ (emb).extendFunctor (ModuleCat.{0} W)))))) ≫
            DerivedCategory.Q.map (collectQ.map (Functor.isoWhiskerRight
              (Functor.isoWhiskerLeft P.charts
                (Functor.isoWhiskerLeft (primeCochains p)
                  (Functor.mapHomologicalComplexCompIso (Iso.refl _) (ComplexShape.up ℕ)) ≪≫
                  normalizedComparison p c.C c.ε c.roots))
              ((emb).extendFunctor (ModuleCat.{0} W))).hom)) ≫
        eqToHom (by rw [valuewise_eq]; rfl) ≫
        (((Functor.whiskeringRight I _ _).obj
          (ModuleCat.uliftFunctor.{1,0} W)).mapDerivedCategoryFactors).hom.app _ ≫
        DerivedCategory.Q.map ((collectWhiskerNatIso (ModuleCat.uliftFunctor.{1,0} W)).hom.app
          (P.normalized c ⋙ (emb).extendFunctor (ModuleCat.{0} W))) := by
  rfl

end TaylorPeriodNaturality

end PeriodLabels

/-! ### Unconditional coherent idempotent descent to arbitrary finite-poset diagrams and covers -/

section CoherentDescent

local notation "SmoothZ" => smoothZ.FullSubcategory

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local instance taylorDescentOuterNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance taylorDescentOuterComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)

/-- Descend `canonicalTaylorSiteIso` along any retract `r : Retract D P.rings` whose
retract idempotent `r.r ≫ r.i` lifts to a strict `SystemHom P P`. -/
def coherentTaylorToQSiteIsoOfRetract {I : Type} [PartialOrder I]
    {D : I ⥤ SmoothZ} {P : PeriodLabels.System I}
    (r : Retract D P.rings) (e : PeriodLabels.SystemHom P P) (he : e.rings = r.r ≫ r.i) :
    taylorDiagram c D ≅ DerivedCategory.Q.obj (collectQ.obj (D ⋙ qLowerComplex (.period c))) :=
  Retract.isoOfIdempotentComm
    (r.map (taylorDiagramFunctor c I))
    (r.map ((Functor.whiskeringRight I SmoothZ _).obj (qLowerComplex (.period c)) ⋙
      collectQ ⋙ DerivedCategory.Q))
    (P.canonicalTaylorSiteIso c)
    (by
      have hT : (r.map (taylorDiagramFunctor c I)).r ≫ (r.map (taylorDiagramFunctor c I)).i =
          (taylorDiagramFunctor c I).map e.rings := by
        simp only [Retract.map_r, Retract.map_i, ← Functor.map_comp, he]
      have hQ : (r.map ((Functor.whiskeringRight I SmoothZ _).obj (qLowerComplex (.period c)) ⋙
            collectQ ⋙ DerivedCategory.Q)).r ≫
          (r.map ((Functor.whiskeringRight I SmoothZ _).obj (qLowerComplex (.period c)) ⋙
            collectQ ⋙ DerivedCategory.Q)).i = e.qDiagramMap c :=
        (e.qDiagramMap_idem c r he).symm
      exact (congrArg (· ≫ (P.canonicalTaylorSiteIso c).hom) hT).trans
        ((e.canonicalTaylorSiteIso_natural c).trans
          (congrArg ((P.canonicalTaylorSiteIso c).hom ≫ ·) hQ.symm)))

/-- Explicit formula for the forward map of `coherentTaylorToQSiteIsoOfRetract`. -/
theorem coherentTaylorToQSiteIsoOfRetract_hom {I : Type} [PartialOrder I]
    {D : I ⥤ SmoothZ} {P : PeriodLabels.System I}
    (r : Retract D P.rings) (e : PeriodLabels.SystemHom P P) (he : e.rings = r.r ≫ r.i) :
    (coherentTaylorToQSiteIsoOfRetract c r e he).hom =
      (taylorDiagramFunctor c I).map r.i ≫
        (P.canonicalTaylorSiteIso c).hom ≫
        DerivedCategory.Q.map (collectQ.map (Functor.whiskerRight r.r (qLowerComplex (.period c)))) := by
  rfl

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104, with BS Remark 16.16.
Unconditional coherent comparison between the common Taylor diagram and the localized
q-crystalline complex for every finite-poset diagram of smooth integral rings. -/
def coherentTaylorToQSiteIso {I : Type} [PartialOrder I] [Finite I] (D : I ⥤ SmoothZ) :
    taylorDiagram c D ≅ DerivedCategory.Q.obj (collectQ.obj (D ⋙ qLowerComplex (.period c))) :=
  let h := PeriodLabels.exists_retract_with_idempotent D
  coherentTaylorToQSiteIsoOfRetract c h.choose_spec.choose h.choose_spec.choose_spec.choose
    h.choose_spec.choose_spec.choose_spec.1

/-- Evaluation naturality of `coherentTaylorToQSiteIso` along arrows of the index poset. -/
theorem coherentTaylorToQSiteIso_eval_natural {I : Type} [PartialOrder I] [Finite I]
    (D : I ⥤ SmoothZ) {i j : I} (f : i ⟶ j) :
    (NatTrans.mapDerivedCategory ((evaluation I (ModuleCat.{1} W)).map f)).app
          (taylorDiagram c D) ≫
        ((evaluation I (ModuleCat.{1} W)).obj j).mapDerivedCategory.map
          (coherentTaylorToQSiteIso c D).hom =
      ((evaluation I (ModuleCat.{1} W)).obj i).mapDerivedCategory.map
          (coherentTaylorToQSiteIso c D).hom ≫
        (NatTrans.mapDerivedCategory ((evaluation I (ModuleCat.{1} W)).map f)).app
          (DerivedCategory.Q.obj (collectQ.obj (D ⋙ qLowerComplex (.period c)))) :=
  ((NatTrans.mapDerivedCategory ((evaluation I (ModuleCat.{1} W)).map f)).naturality _).symm

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104, with BS Remark 16.16.
Unconditional coherent isomorphism between the common Taylor diagram and the coherent
q-crystalline diagram for every finite affine cover of a smooth scheme. -/
@[expose] def taylorToQDiagramIso (Y : Descent.smoothSchemes.FullSubcategory)
    (U : FiniteAffines Y.obj) :
    taylorDiagram c (FiniteAffines.rings Y U) ≅ qDiagram (.period c) Y U :=
  coherentTaylorToQSiteIso c (FiniteAffines.rings Y U)

/-- Evaluation naturality of `taylorToQDiagramIso` along inclusions of intersections. -/
theorem taylorToQDiagramIso_eval_natural (Y : Descent.smoothSchemes.FullSubcategory)
    (U : FiniteAffines Y.obj) {i j : U.intersections} (f : i ⟶ j) :
    (NatTrans.mapDerivedCategory ((evaluation U.intersections (ModuleCat.{1} W)).map f)).app
          (taylorDiagram c (FiniteAffines.rings Y U)) ≫
        ((evaluation U.intersections (ModuleCat.{1} W)).obj j).mapDerivedCategory.map
          (taylorToQDiagramIso c Y U).hom =
      ((evaluation U.intersections (ModuleCat.{1} W)).obj i).mapDerivedCategory.map
          (taylorToQDiagramIso c Y U).hom ≫
        (NatTrans.mapDerivedCategory ((evaluation U.intersections (ModuleCat.{1} W)).map f)).app
          (qDiagram (.period c) Y U) :=
  coherentTaylorToQSiteIso_eval_natural c (FiniteAffines.rings Y U) f

/-- Paper: Complete Theorem I.3.5.3.2, p. 103, with BS Remark 16.16.
Evaluation of `taylorToQDiagramIso` at any intersection of a finite affine cover. -/
def taylorToQDiagramIsoAt (Y : Descent.smoothSchemes.FullSubcategory)
    (U : FiniteAffines Y.obj) (i : U.intersections) :
    (taylorOverPeriod c).obj ((FiniteAffines.rings Y U).obj i) ≅
      (qSections (.period c)).obj ((FiniteAffines.rings Y U).obj i) :=
  (taylorDiagramAt c (FiniteAffines.rings Y U) i).symm ≪≫
    ((evaluation U.intersections (ModuleCat.{1} W)).obj i).mapDerivedCategory.mapIso
      (taylorToQDiagramIso c Y U) ≪≫
    qDiagramAt (.period c) Y U i

/-- `coherentTaylorToQSiteIso` is the descent of `canonicalTaylorSiteIso` along a retract
whose idempotent lifts to a strict `SystemHom` (additive characterization, task 2479). -/
theorem coherentTaylorToQSiteIso_exists_retract {I : Type} [PartialOrder I] [Finite I]
    (D : I ⥤ SmoothZ) :
    ∃ (P : PeriodLabels.System I) (r : Retract D P.rings) (e : PeriodLabels.SystemHom P P)
      (he : e.rings = r.r ≫ r.i),
      coherentTaylorToQSiteIso c D = coherentTaylorToQSiteIsoOfRetract c r e he :=
  let h := PeriodLabels.exists_retract_with_idempotent D
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.1, rfl⟩

/-- Defining formula of `taylorToQDiagramIsoAt` (additive, task 2479). -/
theorem taylorToQDiagramIsoAt_hom (Y : Descent.smoothSchemes.FullSubcategory)
    (U : FiniteAffines Y.obj) (i : U.intersections) :
    (taylorToQDiagramIsoAt c Y U i).hom =
      (taylorDiagramAt c (FiniteAffines.rings Y U) i).inv ≫
        ((evaluation U.intersections (ModuleCat.{1} W)).obj i).mapDerivedCategory.map
          (taylorToQDiagramIso c Y U).hom ≫
        (qDiagramAt (.period c) Y U i).hom := by
  rfl

end CoherentDescent

/-! ### Strictly additive characterizing lemmas for downstream reindexing -/

section Characterizing

local notation "SmoothZ" => smoothZ.FullSubcategory
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "emb" => ComplexShape.embeddingUpNat

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

local instance taylorDescentCharNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance taylorDescentCharComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)
local notation "PB" => periodBase p.val c.C c.ε c.roots
local notation "β" => periodPadicBase p.val c.C c.ε c.roots
local notation "PJ" => ![(p.val : W), xi p.val c.C c.ε c.roots]
local notation "Ic" => Ideal.span {(p.val : W), xi p.val c.C c.ε c.roots}
local notation "Eb" => Functor.mapHomologicalComplex
  (ModuleCat.extendScalars (toPadicTaylor p.val)) (ComplexShape.up ℕ)
local notation "Eβ" => Functor.mapHomologicalComplex
  (ModuleCat.extendScalars (periodPadicBase p.val c.C c.ε c.roots)) (ComplexShape.up ℕ)
local notation "Wc" => Functor.mapHomologicalComplex
  (ToricNerve.complete (Ideal.span {(p.val : W), xi p.val c.C c.ε c.roots})) (ComplexShape.up ℕ)
local notation "F'" => primeCochains p ⋙ Eβ
local notation "ηc" => NatTrans.mapHomologicalComplex (ToricNerve.unit Ic) (ComplexShape.up ℕ)

/-- Invertibility of the valuewise derived completion of the exposed prime map. -/
theorem PeriodLabels.System.primeMap_exposed_isIso {I : Type} [PartialOrder I]
    (P : PeriodLabels.System I) :
    IsIso ((completeDiagram I W PJ).map
      (DerivedCategory.Q.map (collectQ.map
        (Functor.whiskerRight (Functor.whiskerRight (P.toPrimeNat p) Eβ)
          ((emb).extendFunctor (ModuleCat.{0} W)))))) :=
  PeriodLabels.primeMapExposed_isIso c P

/-- Invertibility of the valuewise derived completion of the exposed termwise completion map. -/
theorem PeriodLabels.System.completionMap_exposed_isIso {I : Type} [PartialOrder I]
    (P : PeriodLabels.System I) :
    IsIso ((completeDiagram I W PJ).map
      (DerivedCategory.Q.map (collectQ.map
        (Functor.whiskerRight (Functor.whiskerLeft (P.charts ⋙ F') ηc)
          ((emb).extendFunctor (ModuleCat.{0} W)))))) :=
  PeriodLabels.completionMapExposed_isIso c P

end Characterizing

end Masullo.Foundations.PrismaticSite
