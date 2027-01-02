module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorGlobalPeriod

/-!
# Recognition of other presentations of the period map

Paper: Complete I.3.5.3.1, pp. 102–103. The descent square on the atlas
identifies the named small-site construction whenever its charts and
compatible markings are provided.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple

open CategoryTheory Masullo.Complete.EInfinity Masullo.ADII.Higher
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic HasDerivedCategory.standard

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

local notation "P" => Atlas.underlying
local notation "Q₀" => qSections (QBase.period c)
local notation "F₀" => IntegralLift.formalFunctor c
local notation "mark" h:max => AtlasOpens.targetMarking c h

section

private theorem paste {E : Type*} [Category* E] {A B T U V : E}
    {x : A ⟶ B} {y : B ⟶ T} {f : A ⟶ U} {g : U ⟶ V} {k : V ⟶ T} (e : V ≅ B)
    (hx : x = f ≫ g ≫ e.hom) (hy : y = e.inv ≫ k) : x ≫ y = f ≫ g ≫ k := by
  rw [hx, hy, Category.assoc, Category.assoc, e.hom_inv_id_assoc]

end

/-- Another presentation of the target, identified on the atlas. Agreement
of its transition maps and the marked square determines the global arrow. -/
theorem recognize (h : ∀ X, Marked.CoverCriterion c X)
    {B : smoothZ.FullSubcategory ⥤ DerivedCategory (ModuleCat.{1} (Ainf c))}
    (a : Q₀ ⟶ B) (b : targetTotal c ≅ P ⋙ B)
    (hb : Functor.whiskerLeft P a = (qMarking c).hom ≫ strictComparison c ≫ b.hom) :
    ∃ w : F₀ ≅ B, Functor.whiskerLeft P w.hom = (mark h).inv ≫ b.hom ∧
      (globalIso c h).hom ≫ w.hom = a := by
  obtain ⟨w, hw⟩ := descend_iso c ((mark h).symm ≪≫ b)
  refine ⟨w, hw, total_unique c ?_⟩
  exact (Functor.whiskerLeft_comp _ _ _).trans
    ((paste (mark h) (globalIso_marked c h) hw).trans hb.symm)

variable {I J : Type 1} [SmallCategory I] [SmallCategory J]
  (π : I ⥤ J) (j : J ⥤ AsSmall.{1} smoothZ.FullSubcategory)
  (D V : I ⥤ CochainComplex (ModuleCat.{0} (Ainf c)) ℤ)
  (X : (i : I) → WittChart c (AsSmall.down.obj (j.obj (π.obj i))))

local notation "C" => chartSections π j (Ainf c)
local notation "on" => onChart c π j D V X
local notation "via" u:max v:max k:max a:max =>
  Iso.hom (a) ≫ CategoryTheory.Functor.map C (comparisonDiagram c π j D V X u v k)

/-- Compatibility with the legacy chart computation can be checked before
transport to BMS sections. For compatible charts the named derived map has
the same value under the resulting target isomorphism. -/
theorem chart_presentation (h : ∀ X, Marked.CoverCriterion c X)
    (u : ∀ i, D.obj i = (X i).source) (v : ∀ i, V.obj i = (X i).target)
    (k : ∀ i m (f : i ⟶ m), D.map f ≫ on u v m = on u v i ≫ V.map f)
    (a : Q₀ ≅ (C).obj D)
    (e : ∀ R, ((C).obj V).obj R ≅ bmsSectionsObj c R)
    (b : targetTotal c ≅ P ⋙ (C).obj V)
    (hb : Functor.whiskerLeft P (via u v k a) =
      (qMarking c).hom ≫ strictComparison c ≫ b.hom) :
    ∃ w : F₀ ≅ bmsSectionsDerived c π j V e,
      (globalIso c h).hom ≫ w.hom = periodMapDerived c π j D V X u v k a e ∧
      IsIso (periodMapDerived c π j D V X u v k a e) := by
  obtain ⟨w, _, hw⟩ := recognize c h (via u v k a) b hb
  let d := w ≪≫ bmsChartIso c π j V e
  have hd : (globalIso c h).hom ≫ d.hom = periodMapDerived c π j D V X u v k a e := by
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (bmsChartIso c π j V e).hom)
      hw).trans (Category.assoc _ _ _))
  exact ⟨d, hd, hd ▸ ((globalIso c h) ≪≫ d).isIso_hom⟩

variable (t : (R : smoothZ.FullSubcategory) → QPresentation (.period c) R)
  [∀ R, SmallEnvelopes (.period c) R (t R)]
  (n : (R : smoothZ.FullSubcategory) →
    (taylorOverPeriod c).obj R ≅ nerveTotal (smallNerve (.period c) R (t R)))
  [∀ R, IsIso (smallRes (.period c) R (t R))]

/-- Once the two chart computations have been identified, the second named
comparison is invertible. The choice of computation by small envelopes is
retained in the formula for the arrow. -/
theorem secondComparison_chart (h : ∀ X, Marked.CoverCriterion c X)
    (hn : smallCompatible (.period c) t (taylorOverPeriod c) n)
    (u : ∀ i, D.obj i = (X i).source) (v : ∀ i, V.obj i = (X i).target)
    (k : ∀ i m (f : i ⟶ m), D.map f ≫ on u v m = on u v i ≫ V.map f)
    (a : Q₀ ≅ (C).obj D)
    (e : ∀ R, ((C).obj V).obj R ≅ bmsSectionsObj c R)
    (b : targetTotal c ≅ P ⋙ (C).obj V)
    (hb : Functor.whiskerLeft P (via u v k a) =
      (qMarking c).hom ≫ strictComparison c ≫ b.hom) :
    ∃ w : F₀ ≅ bmsSectionsDerived c π j V e,
      secondComparison c t n π j D V X hn u v k a e =
        (taylorToSite c t n hn).hom ≫ (globalIso c h).hom ≫ w.hom ∧
      IsIso (secondComparison c t n π j D V X hn u v k a e) := by
  obtain ⟨w, hw, hi⟩ := chart_presentation c π j D V X h u v k a e b hb
  exact ⟨w, congrArg ((taylorToSite c t n hn).hom ≫ ·) hw.symm,
    secondComparison_isIso c t n π j D V X hn u v k a e hi⟩

/-- Apply the original algebra comparison theorem to the named maps with the
analytic input replaced by the covering criterion and the atlas square. -/
theorem algebraComparisons_chart (h : ∀ X, Marked.CoverCriterion c X)
    (hn : smallCompatible (.period c) t (taylorOverPeriod c) n)
    (u : ∀ i, D.obj i = (X i).source) (v : ∀ i, V.obj i = (X i).target)
    (k : ∀ i m (f : i ⟶ m), D.map f ≫ on u v m = on u v i ≫ V.map f)
    (a : Q₀ ≅ (C).obj D)
    (e : ∀ R, ((C).obj V).obj R ≅ bmsSectionsObj c R)
    (b : targetTotal c ≅ P ⋙ (C).obj V)
    (hb : Functor.whiskerLeft P (via u v k a) =
      (qMarking c).hom ≫ strictComparison c ≫ b.hom)
    {H T B Z₁ Z₂ : smoothZ.FullSubcategory ⥤ ChainAlgebra (Ainf c)}
    (iH : H ⋙ chainValue (Ainf c) ≅ habiroOverPeriod c)
    (iT : T ⋙ chainValue (Ainf c) ≅ taylorOverPeriod c)
    (iB : B ⋙ chainValue (Ainf c) ≅ bmsSectionsDerived c π j V e)
    (l₁ : Z₁ ⟶ H) (r₁ : Z₁ ⟶ T) (l₂ : Z₂ ⟶ T) (r₂ : Z₂ ⟶ B)
    (h₁ : IAlgebra.diagramEquivalences (chainWeak (Ainf c)) _ l₁)
    (h₂ : IAlgebra.diagramEquivalences (chainWeak (Ainf c)) _ l₂)
    (s₁ : ∀ R, (chainValue (Ainf c)).map (r₁.app R) ≫ iT.hom.app R =
      (chainValue (Ainf c)).map (l₁.app R) ≫ iH.hom.app R ≫ (firstComparison c).hom.app R)
    (s₂ : ∀ R, (chainValue (Ainf c)).map (r₂.app R) ≫ iB.hom.app R =
      (chainValue (Ainf c)).map (l₂.app R) ≫ iT.hom.app R ≫
        (secondComparison c t n π j D V X hn u v k a e).app R) :
    IsIso (algebraRoof (Ainf c) l₁ r₁ h₁) ∧ IsIso (algebraRoof (Ainf c) l₂ r₂ h₂) := by
  obtain ⟨_, _, hi⟩ := chart_presentation c π j D V X h u v k a e b hb
  exact algebraComparisons c t n π j D V X hn u v k a e hi iH iT iB
    l₁ r₁ l₂ r₂ h₁ h₂ s₁ s₂

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal.Tuple
