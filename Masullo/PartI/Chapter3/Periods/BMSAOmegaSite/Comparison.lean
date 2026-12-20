module

public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.Witt
public import Masullo.PartI.Chapter3.Periods.BMSAOmegaSite.Gluing

/-!
# Assembling the local period comparison

The input includes the charts, transition maps, compatibility under
refinement and the two independent computations of sections by descent.
No comparison between the two cohomology theories is taken as an input.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite

open CategoryTheory TauCeti

attribute [local instance] HasDerivedCategory.standard

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)
  {I J : Type 1} [SmallCategory I] [SmallCategory J]
  (π : I ⥤ J) (j : J ⥤ AsSmall.{1} smoothZ.FullSubcategory)

variable (D V : I ⥤ CochainComplex (ModuleCat.{0} (Ainf c)) ℤ)
  (X : (i : I) → WittChart c (AsSmall.down.obj (j.obj (π.obj i))))

/-- Compare chart cochains, transporting only by equalities of complexes. -/
@[expose] def onChart
    (u : ∀ i, D.obj i = (X i).source) (v : ∀ i, V.obj i = (X i).target) (i : I) : D.obj i ⟶ V.obj i :=
  eqToHom (u i) ≫ (X i).comparison ≫ eqToHom (v i).symm

variable (e : (R : smoothZ.FullSubcategory) → ((chartSections π j (Ainf c)).obj V).obj R ≅ bmsSectionsObj c R)

/-- Paper: BMS1 Definition 9.1, p. 69. Derived sections with their
transition maps induced by a chart computation of the small site.
The computation at each R is an explicit parameter. -/
@[expose] def bmsSectionsDerived (e : ∀ R, ((chartSections π j (Ainf c)).obj V).obj R ≅ bmsSectionsObj c R) :
    smoothZ.FullSubcategory ⥤ DerivedCategory (ModuleCat.{1} (Ainf c)) :=
  ((chartSections π j (Ainf c)).obj V).copyObj (bmsSectionsObj c) e

theorem bmsSectionsDerived_obj (R : smoothZ.FullSubcategory) :
    (bmsSectionsDerived c π j V e).obj R = bmsSectionsObj c R := by rfl

/-- Identify the reconstructed diagram with the functor on actual sections. -/
@[expose] def bmsChartIso (e : ∀ R, ((chartSections π j (Ainf c)).obj V).obj R ≅ bmsSectionsObj c R) :
    (chartSections π j (Ainf c)).obj V ≅ bmsSectionsDerived c π j V e :=
  ((chartSections π j (Ainf c)).obj V).isoCopyObj _ e

/-- The strict map on the diagrams before enlargement and descent. -/
@[expose] def comparisonDiagram
    (u : ∀ i, D.obj i = (X i).source) (v : ∀ i, V.obj i = (X i).target)
    (compat : ∀ i i' (f : i ⟶ i'), D.map f ≫ onChart c π j D V X u v i' =
      onChart c π j D V X u v i ≫ V.map f) : D ⟶ V :=
  { app := onChart c π j D V X u v, naturality := compat }

/-- Paper: BS Theorem 17.2, pp. 117–119. Assemble μ₀ on the charts,
then pass to the two computations of sections. This construction is
conditional on compatible refinements and descent for each complex. -/
@[expose] def periodMapDerived
    (u : ∀ i, D.obj i = (X i).source) (v : ∀ i, V.obj i = (X i).target)
    (compat : ∀ i i' (f : i ⟶ i'), D.map f ≫ onChart c π j D V X u v i' =
      onChart c π j D V X u v i ≫ V.map f)
    (a : qSections (.period c) ≅ (chartSections π j (Ainf c)).obj D)
    (e : ∀ R, ((chartSections π j (Ainf c)).obj V).obj R ≅ bmsSectionsObj c R) :
    qSections (.period c) ⟶ bmsSectionsDerived c π j V e :=
  a.hom ≫ (chartSections π j (Ainf c)).map (comparisonDiagram c π j D V X u v compat) ≫ (bmsChartIso c π j V e).hom

/-- Witt restriction of scalars on the large module category. -/
@[expose] def restrictPhi := (ModuleCat.restrictScalars.{1}
  (DeltaRing.frobenius p.val (QBase.period c).P.obj.carrier)).mapDerivedCategory

/-- Restriction along the same Frobenius before descent. -/
@[expose] def chartPhi (I : Type 1) [SmallCategory I] : (I ⥤ CochainComplex (ModuleCat.{0} (Ainf c)) ℤ) ⥤ I ⥤ CochainComplex (ModuleCat.{0} (Ainf c)) ℤ :=
  (Functor.whiskeringRight _ _ _).obj ((ModuleCat.restrictScalars.{0}
    (DeltaRing.frobenius p.val (QBase.period c).P.obj.carrier)).mapHomologicalComplex (.up ℤ))

/-- Apply the scalar twist to a functor of the smooth algebra. -/
@[expose] def twistPeriod := (Functor.whiskeringRight smoothZ.FullSubcategory _ _).obj (restrictPhi c)

/-- Pass a semilinear chart action through descent using a natural
scalar comparison at the level of diagrams. -/
@[expose] def descendPhi (L : I ⥤ CochainComplex (ModuleCat.{0} (Ainf c)) ℤ) (φ : L ⟶ (chartPhi c I).obj L)
    (w : chartPhi c I ⋙ chartSections π j (Ainf c) ≅
      chartSections π j (Ainf c) ⋙ twistPeriod c) :
    (chartSections π j (Ainf c)).obj L ⟶ (twistPeriod c).obj ((chartSections π j (Ainf c)).obj L) :=
  (chartSections π j (Ainf c)).map φ ≫ w.hom.app L

/-- Transfer the descended Witt action to the small-site computations. -/
@[expose] def bmsFrobDerived (e : ∀ R, ((chartSections π j (Ainf c)).obj V).obj R ≅ bmsSectionsObj c R)
    (φ : V ⟶ (chartPhi c I).obj V) (w : chartPhi c I ⋙ chartSections π j (Ainf c) ≅
      chartSections π j (Ainf c) ⋙ twistPeriod c) :
    bmsSectionsDerived c π j V e ⟶ (twistPeriod c).obj (bmsSectionsDerived c π j V e) :=
  (bmsChartIso c π j V e).inv ≫ descendPhi c π j V φ w ≫ (twistPeriod c).map (bmsChartIso c π j V e).hom

private theorem transport_phi {C H : Type*} [Category* C] [Category* H]
    (F : C ⥤ C) (T : H ⥤ H) (G : C ⥤ H) (w : F ⋙ G ≅ G ⋙ T)
    {L M : C} {A B : H} (a : A ≅ G.obj L) (d : G.obj M ≅ B) (g : L ⟶ M)
    (l : L ⟶ F.obj L) (r : M ⟶ F.obj M) (h : g ≫ r = l ≫ F.map g) :
    (a.hom ≫ G.map g ≫ d.hom) ≫ d.inv ≫ (G.map r ≫ w.hom.app M) ≫ T.map d.hom =
      (a.hom ≫ (G.map l ≫ w.hom.app L) ≫ T.map a.inv) ≫ T.map (a.hom ≫ G.map g ≫ d.hom) := by
  have hn : G.map (F.map g) ≫ w.hom.app M = w.hom.app L ≫ T.map (G.map g) :=
    w.hom.naturality g
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← T.map_comp, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (G.map g), ← G.map_comp, h, G.map_comp, T.map_comp,
    Category.assoc, ← Category.assoc (G.map (F.map g)), hn, Category.assoc]

/-- Paper: BS Theorem 17.2, p. 117. Frobenius compatibility descends
from the chart squares. The first computation has to identify the
descended action with the actual q-crystalline Frobenius. -/
theorem periodMapDerived_frobenius
    (u : ∀ i, D.obj i = (X i).source) (v : ∀ i, V.obj i = (X i).target)
    (compat : ∀ i i' (f : i ⟶ i'), D.map f ≫ onChart c π j D V X u v i' =
      onChart c π j D V X u v i ≫ V.map f)
    (a : qSections (.period c) ≅ (chartSections π j (Ainf c)).obj D)
    (e : ∀ R, ((chartSections π j (Ainf c)).obj V).obj R ≅ bmsSectionsObj c R)
    (l : D ⟶ (chartPhi c I).obj D) (r : V ⟶ (chartPhi c I).obj V)
    (w : chartPhi c I ⋙ chartSections π j (Ainf c) ≅
      chartSections π j (Ainf c) ⋙ twistPeriod c)
    (h : ∀ i, onChart c π j D V X u v i ≫ r.app i = l.app i ≫
      ((chartPhi c I).map (comparisonDiagram c π j D V X u v compat)).app i)
    (R : smoothZ.FullSubcategory)
    (hq : (a.hom ≫ descendPhi c π j D l w ≫ (twistPeriod c).map a.inv).app R =
      qFrob (.period c) R) :
    let μ := periodMapDerived c π j D V X u v compat a e
    μ.app R ≫ (bmsFrobDerived c π j V e r w).app R =
      qFrob (.period c) R ≫ (restrictPhi c).map (μ.app R) := by
  rw [← hq]
  exact NatTrans.congr_app
    (transport_phi _ _ _ w a (bmsChartIso c π j V e)
      (comparisonDiagram c π j D V X u v compat) l r (NatTrans.ext (funext h))) R


/-- A joint instance of the strict diagram hypotheses on the integer
chart. The coefficients on the two sides come from the small envelope
and from the completed integral ring of the perfectoid point. -/
theorem pointComparison_nonempty (I : Type 1) [SmallCategory I] (p : Nat.Primes) [Fact p.val.Prime] :
    ∃ c : Cyclo p, Nontrivial ((qTarget (.period c)).obj integerPoint) ∧
      ∃ X : WittChart c integerPoint,
        ∃ f : (Functor.const I).obj X.source ⟶ (Functor.const I).obj X.target,
          ∀ i, f.app i = X.comparison := by
  obtain ⟨c⟩ := cyclo_nonempty p
  let Y := integerWittChart c
  exact ⟨c, (period_empty_nerve c).1, Y, (Functor.const I).map Y.comparison, fun _ => rfl⟩

end Masullo.Foundations.PrismaticSite
