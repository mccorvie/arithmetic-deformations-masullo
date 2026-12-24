module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentTaylorIdempotentDescent_SiteReindex

/-!
# Functoriality and refinement naturality of `coherentTaylorToQSiteIso` and `taylorToQDiagramIso`

Complete, Theorem I.3.5.3.2 (c3)–(c4), pp. 103–104, with BS Remark 16.16.

For a map between two diagrams of rings, enlarge the second presentation by
the images of the first one's labels. Naturality for strict maps then gives
naturality on rings. The retract formula and reindexing of the canonical site
comparison give the required refinement square.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Limits DerivedCategory
open Masullo.ADII Masullo.ADII.Scholze ToricNerve
open CochainComplex.DerivedExtensionScalars DerivedCompletion CoherentChange
open Masullo.Complete.BettiLattices FiniteAffines

attribute [local instance] HasDerivedCategory.standard

local notation "SmoothZ" => smoothZ.FullSubcategory
local notation "S" => Polynomial ℤ
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}

/-! ### Common label enlargement -/

namespace PeriodLabels

section EnlargeAlong

variable {I : Type} [PartialOrder I]

private theorem enlargeAlong_exists (P₁ P₂ : System I) (α : P₁.rings ⟶ P₂.rings) (i : I) :
    ∃ (V : ToricPresentation ((P₁.B i).l + (P₂.B i).l) (P₂.B i).R),
      Nonempty (Equations V) ∧
      (∀ b : Fin (P₂.B i).l,
        V.ε (MvPolynomial.X (Fin.natAdd (P₁.B i).l b)) = (P₂.B i).V.ε (MvPolynomial.X b)) ∧
      (∀ a : Fin (P₁.B i).l,
        (P₂.B i).φ (Ideal.Quotient.mk _ (V.ε (MvPolynomial.X (Fin.castAdd (P₂.B i).l a)))) =
          (α.app i).hom.hom
            ((P₁.B i).φ (Ideal.Quotient.mk _ ((P₁.B i).V.ε (MvPolynomial.X a))))) := by
  let x : Fin (P₁.B i).l → red((P₂.B i).R) := fun a =>
    (P₂.B i).φ.symm ((α.app i).hom.hom
      ((P₁.B i).φ (Ideal.Quotient.mk _ ((P₁.B i).V.ε (MvPolynomial.X a)))))
  obtain ⟨V, q, hold, hnew⟩ := period_graph_enlargement (P₂.B i).q x
  refine ⟨V, q, hold, fun a => ?_⟩
  erw [hnew a]
  exact (P₂.B i).φ.apply_symm_apply _

private def enlargeAlongBasis (P₁ P₂ : System I) (α : P₁.rings ⟶ P₂.rings) (i : I) :
    PeriodBasis :=
  let h := enlargeAlong_exists P₁ P₂ α i
  ⟨(P₂.B i).A, (P₂.B i).R, (P₁.B i).l + (P₂.B i).l, h.choose, h.choose_spec.1.some, (P₂.B i).φ⟩

private def enlargeAlongLabel (P₁ P₂ : System I) {i j : I} (f : i ⟶ j) :
    Fin ((P₁.B i).l + (P₂.B i).l) → Fin ((P₁.B j).l + (P₂.B j).l) :=
  Fin.addCases
    (fun a => Fin.castAdd (P₂.B j).l (P₁.label f a))
    (fun b => Fin.natAdd (P₁.B j).l (P₂.label f b))

/-- Enlarge `P₂` by appending the `α`-images of `P₁`'s labels at every index `i : I`.
The underlying ring diagram is definitionally equal to `P₂.rings`. -/
private def System.enlargeAlong (P₁ P₂ : System I) (α : P₁.rings ⟶ P₂.rings) : System I where
  B := enlargeAlongBasis P₁ P₂ α
  map f := P₂.map f
  map_id := P₂.map_id
  map_comp f g := P₂.map_comp f g
  label f := enlargeAlongLabel P₁ P₂ f
  label_id i := by
    funext x
    change enlargeAlongLabel P₁ P₂ (𝟙 i) x = x
    refine Fin.addCases (m := (P₁.B i).l) (n := (P₂.B i).l) (fun a => ?_) (fun b => ?_) x
    · simp only [enlargeAlongLabel, Fin.addCases_left, P₁.label_id, id_eq]
    · simp only [enlargeAlongLabel, Fin.addCases_right, P₂.label_id, id_eq]
  label_comp {i j k} f g := by
    funext x
    change enlargeAlongLabel P₁ P₂ (f ≫ g) x =
      enlargeAlongLabel P₁ P₂ g (enlargeAlongLabel P₁ P₂ f x)
    refine Fin.addCases (m := (P₁.B i).l) (n := (P₂.B i).l) (fun a => ?_) (fun b => ?_) x
    · simp only [enlargeAlongLabel, Function.comp_apply, Fin.addCases_left, P₁.label_comp]
    · simp only [enlargeAlongLabel, Function.comp_apply, Fin.addCases_right, P₂.label_comp]
  value {i j} f x := by
    refine Fin.addCases (m := (P₁.B i).l) (n := (P₂.B i).l) (fun a => ?_) (fun b => ?_) x
    · simp only [enlargeAlongLabel, Fin.addCases_left]
      have hi := (enlargeAlong_exists P₁ P₂ α i).choose_spec.2.2 a
      have hj := (enlargeAlong_exists P₁ P₂ α j).choose_spec.2.2 (P₁.label f a)
      change (P₂.map f).hom.hom
          ((P₂.B i).φ (Ideal.Quotient.mk _
            ((enlargeAlong_exists P₁ P₂ α i).choose.ε
              (MvPolynomial.X (Fin.castAdd (P₂.B i).l a))))) =
        (P₂.B j).φ (Ideal.Quotient.mk _
          ((enlargeAlong_exists P₁ P₂ α j).choose.ε
            (MvPolynomial.X (Fin.castAdd (P₂.B j).l (P₁.label f a)))))
      erw [hi, hj]
      have hnat : (α.app i ≫ P₂.map f).hom.hom
            ((P₁.B i).φ (Ideal.Quotient.mk _ ((P₁.B i).V.ε (MvPolynomial.X a)))) =
          (P₁.map f ≫ α.app j).hom.hom
            ((P₁.B i).φ (Ideal.Quotient.mk _ ((P₁.B i).V.ε (MvPolynomial.X a)))) :=
        congrArg (fun g : (P₁.B i).A ⟶ (P₂.B j).A => g.hom.hom
          ((P₁.B i).φ (Ideal.Quotient.mk _ ((P₁.B i).V.ε (MvPolynomial.X a)))))
          (α.naturality f).symm
      exact hnat.trans (congrArg (α.app j).hom.hom (P₁.value f a))
    · simp only [enlargeAlongLabel, Fin.addCases_right]
      have hi := (enlargeAlong_exists P₁ P₂ α i).choose_spec.2.1 b
      have hj := (enlargeAlong_exists P₁ P₂ α j).choose_spec.2.1 (P₂.label f b)
      change (P₂.map f).hom.hom
          ((P₂.B i).φ (Ideal.Quotient.mk _
            ((enlargeAlong_exists P₁ P₂ α i).choose.ε
              (MvPolynomial.X (Fin.natAdd (P₁.B i).l b))))) =
        (P₂.B j).φ (Ideal.Quotient.mk _
          ((enlargeAlong_exists P₁ P₂ α j).choose.ε
            (MvPolynomial.X (Fin.natAdd (P₁.B j).l (P₂.label f b)))))
      erw [hi, hj]
      exact P₂.value f b

/-- Strict `SystemHom` from `P₁` into `enlargeAlong P₁ P₂ α` lifting `α`. -/
private def System.enlargeAlongHomLeft (P₁ P₂ : System I) (α : P₁.rings ⟶ P₂.rings) :
    SystemHom P₁ (System.enlargeAlong P₁ P₂ α) where
  map := α.app
  naturality f := α.naturality f
  label i a := Fin.castAdd (P₂.B i).l a
  label_naturality f a := by
    simp only [System.enlargeAlong, enlargeAlongLabel, Fin.addCases_left]
    rfl
  value i a := ((enlargeAlong_exists P₁ P₂ α i).choose_spec.2.2 a).symm

/-- Strict `SystemHom` from `P₂` into `enlargeAlong P₁ P₂ α` lifting `𝟙 P₂.rings`. -/
private def System.enlargeAlongHomRight (P₁ P₂ : System I) (α : P₁.rings ⟶ P₂.rings) :
    SystemHom P₂ (System.enlargeAlong P₁ P₂ α) where
  map i := 𝟙 (P₂.B i).A
  naturality f := (Category.comp_id _).trans (Category.id_comp _).symm
  label i b := Fin.natAdd (P₁.B i).l b
  label_naturality f b := by
    simp only [System.enlargeAlong, enlargeAlongLabel, Fin.addCases_right]
    rfl
  value i b := by
    change (P₂.B i).φ (Ideal.Quotient.mk _ ((P₂.B i).V.ε (MvPolynomial.X b))) =
      (P₂.B i).φ (Ideal.Quotient.mk _
        ((enlargeAlong_exists P₁ P₂ α i).choose.ε
          (MvPolynomial.X (Fin.natAdd (P₁.B i).l b))))
    rw [(enlargeAlong_exists P₁ P₂ α i).choose_spec.2.1 b]

end EnlargeAlong

end PeriodLabels

/-! ### Independence of the retract and naturality over a fixed poset -/

section SamePosetNaturality

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

attribute [local instance] PeriodLabels.uncondReindexNonunit PeriodLabels.uncondReindexComplete

private theorem through_retracts {C D : Type*} [Category* C] [Category* D] (F G : C ⥤ D)
    {X Y A B : C} (r : Retract X A) (s : Retract Y B) (f : X ⟶ Y)
    (a : F.obj A ⟶ G.obj A) (b : F.obj B ⟶ G.obj B)
    (h : F.map (r.r ≫ f ≫ s.i) ≫ b = a ≫ G.map (r.r ≫ f ≫ s.i)) :
    F.map f ≫ F.map s.i ≫ b ≫ G.map s.r = (F.map r.i ≫ a ≫ G.map r.r) ≫ G.map f := by
  have e := congrArg (fun k => F.map r.i ≫ k ≫ G.map s.r) h
  have hs : (r.r ≫ f ≫ s.i) ≫ s.r = r.r ≫ f := by
    rw [Category.assoc, Category.assoc, s.retract, Category.comp_id]
  rw [← Category.assoc, ← Category.assoc, ← F.map_comp, r.retract_assoc,
    Category.assoc a, ← G.map_comp, hs] at e
  simpa only [F.map_comp, G.map_comp, Category.assoc] using e

private theorem paste_three {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {A B E H : C} {A' B' E' H' : D} (a : A ⟶ B) (b : B ⟶ E) (e : E ⟶ H)
    (a' : A' ⟶ B') (b' : B' ⟶ E') (e' : E' ⟶ H')
    {i : F.obj A ⟶ A'} {j : F.obj B ⟶ B'} {k : F.obj E ⟶ E'} {l : F.obj H ⟶ H'}
    (h₁ : F.map a ≫ j = i ≫ a') (h₂ : F.map b ≫ k = j ≫ b')
    (h₃ : F.map e ≫ l = k ≫ e') :
    F.map (a ≫ b ≫ e) ≫ l = i ≫ a' ≫ b' ≫ e' := by
  rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc, h₃, ← Category.assoc (F.map b),
    h₂, Category.assoc, ← Category.assoc (F.map a), h₁, Category.assoc]

local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; BS Remark 16.16.
Any natural transformation `α : P₁.rings ⟶ P₂.rings` between the underlying ring diagrams
of two simultaneous presentations over the same poset `I` automatically intertwines
`canonicalTaylorSiteIso` (even without a `SystemHom` between `P₁` and `P₂`), by enlarging
`P₂` along `α`. -/
theorem PeriodLabels.System.canonicalTaylorSiteIso_natural_of_rings
    {I : Type} [PartialOrder I] (P₁ P₂ : PeriodLabels.System I) (α : P₁.rings ⟶ P₂.rings) :
    (taylorDiagramFunctor c I).map α ≫ (P₂.canonicalTaylorSiteIso c).hom =
      (P₁.canonicalTaylorSiteIso c).hom ≫
        DerivedCategory.Q.map (collectQ.map (Functor.whiskerRight α (qLowerComplex (.period c)))) := by
  let ψ₁ := PeriodLabels.System.enlargeAlongHomLeft P₁ P₂ α
  let ψ₂ := PeriodLabels.System.enlargeAlongHomRight P₁ P₂ α
  have h₂ := ψ₂.canonicalTaylorSiteIso_natural c
  have h₂_T : (taylorDiagramFunctor c I).map ψ₂.rings = 𝟙 _ :=
    (taylorDiagramFunctor c I).map_id P₂.rings
  have h₂_Q : ψ₂.qDiagramMap c = 𝟙 _ := PeriodLabels.SystemHom.qDiagramMap_id c P₂
  erw [h₂_T, h₂_Q, Category.id_comp, Category.comp_id] at h₂
  have h₁ := ψ₁.canonicalTaylorSiteIso_natural c
  erw [h₂] at h₁
  exact h₁

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; BS Remark 16.16.
Unconditional same-poset naturality of `coherentTaylorToQSiteIsoOfRetract` across any two
idempotent retracts of diagrams `D, E : I ⥤ SmoothZ` and any morphism `φ : D ⟶ E`. -/
theorem coherentTaylorToQSiteIsoOfRetract_natural_samePoset
    {I : Type} [PartialOrder I] {D E : I ⥤ SmoothZ} (φ : D ⟶ E)
    {P₁ : PeriodLabels.System I} (r₁ : Retract D P₁.rings)
    (e₁ : PeriodLabels.SystemHom P₁ P₁) (he₁ : e₁.rings = r₁.r ≫ r₁.i)
    {P₂ : PeriodLabels.System I} (r₂ : Retract E P₂.rings)
    (e₂ : PeriodLabels.SystemHom P₂ P₂) (he₂ : e₂.rings = r₂.r ≫ r₂.i) :
    (taylorDiagramFunctor c I).map φ ≫ (coherentTaylorToQSiteIsoOfRetract c r₂ e₂ he₂).hom =
      (coherentTaylorToQSiteIsoOfRetract c r₁ e₁ he₁).hom ≫
        DerivedCategory.Q.map
          (collectQ.map (Functor.whiskerRight φ (qLowerComplex (.period c)))) := by
  let FT := taylorDiagramFunctor c I
  let FQ : (I ⥤ SmoothZ) ⥤ DerivedCategory (I ⥤ ModuleCat.{1} W) :=
    (Functor.whiskeringRight I SmoothZ _).obj (qLowerComplex (.period c)) ⋙
      collectQ ⋙ DerivedCategory.Q
  erw [coherentTaylorToQSiteIsoOfRetract_hom, coherentTaylorToQSiteIsoOfRetract_hom]
  exact through_retracts FT FQ r₁ r₂ φ _ _
    (PeriodLabels.System.canonicalTaylorSiteIso_natural_of_rings c P₁ P₂ (r₁.r ≫ φ ≫ r₂.i))

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; BS Remark 16.16.
Unconditional independence of `coherentTaylorToQSiteIsoOfRetract` from the choice of
simultaneous labelled presentation and idempotent retract. -/
theorem coherentTaylorToQSiteIsoOfRetract_eq
    {I : Type} [PartialOrder I] {D : I ⥤ SmoothZ}
    {P₁ : PeriodLabels.System I} (r₁ : Retract D P₁.rings)
    (e₁ : PeriodLabels.SystemHom P₁ P₁) (he₁ : e₁.rings = r₁.r ≫ r₁.i)
    {P₂ : PeriodLabels.System I} (r₂ : Retract D P₂.rings)
    (e₂ : PeriodLabels.SystemHom P₂ P₂) (he₂ : e₂.rings = r₂.r ≫ r₂.i) :
    coherentTaylorToQSiteIsoOfRetract c r₁ e₁ he₁ =
      coherentTaylorToQSiteIsoOfRetract c r₂ e₂ he₂ := by
  apply Iso.ext
  have h := coherentTaylorToQSiteIsoOfRetract_natural_samePoset c (𝟙 D) r₁ e₁ he₁ r₂ e₂ he₂
  have hT : (taylorDiagramFunctor c I).map (𝟙 D) = 𝟙 _ := (taylorDiagramFunctor c I).map_id D
  have hQ : DerivedCategory.Q.map
      (collectQ.map (Functor.whiskerRight (𝟙 D) (qLowerComplex (.period c)))) = 𝟙 _ := by
    have hw : Functor.whiskerRight (𝟙 D) (qLowerComplex (.period c)) = 𝟙 _ := by
      apply NatTrans.ext
      funext i
      exact (qLowerComplex (.period c)).map_id _
    erw [hw, collectQ.map_id, DerivedCategory.Q.map_id]
  erw [hT, hQ, Category.id_comp, Category.comp_id] at h
  exact h.symm

/-- `coherentTaylorToQSiteIso c D` agrees with `coherentTaylorToQSiteIsoOfRetract` for ANY
idempotent retract `(P, r, e, he)` of `D`. -/
theorem coherentTaylorToQSiteIso_eq_ofRetract
    {I : Type} [PartialOrder I] [Finite I] {D : I ⥤ SmoothZ}
    {P : PeriodLabels.System I} (r : Retract D P.rings)
    (e : PeriodLabels.SystemHom P P) (he : e.rings = r.r ≫ r.i) :
    coherentTaylorToQSiteIso c D = coherentTaylorToQSiteIsoOfRetract c r e he := by
  obtain ⟨P₀, r₀, e₀, he₀, h0⟩ := coherentTaylorToQSiteIso_exists_retract c D
  exact h0.trans (coherentTaylorToQSiteIsoOfRetract_eq c r₀ e₀ he₀ r e he)

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; BS Remark 16.16.
Unconditional same-poset naturality of `coherentTaylorToQSiteIso` in any morphism
`φ : D ⟶ E` of finite-poset diagrams of smooth integral rings. -/
theorem coherentTaylorToQSiteIso_natural_samePoset
    {I : Type} [PartialOrder I] [Finite I] {D E : I ⥤ SmoothZ} (φ : D ⟶ E) :
    (taylorDiagramFunctor c I).map φ ≫ (coherentTaylorToQSiteIso c E).hom =
      (coherentTaylorToQSiteIso c D).hom ≫
        DerivedCategory.Q.map
          (collectQ.map (Functor.whiskerRight φ (qLowerComplex (.period c)))) := by
  obtain ⟨P₁, r₁, e₁, he₁, h1⟩ := coherentTaylorToQSiteIso_exists_retract c D
  obtain ⟨P₂, r₂, e₂, he₂, h2⟩ := coherentTaylorToQSiteIso_exists_retract c E
  rw [h1, h2]
  exact coherentTaylorToQSiteIsoOfRetract_natural_samePoset c φ r₁ e₁ he₁ r₂ e₂ he₂

end SamePosetNaturality
/-! ### Refinement naturality -/

section RefinementNaturality

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p)

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

attribute [local instance] PeriodLabels.uncondReindexNonunit PeriodLabels.uncondReindexComplete

local notation "W" => WittVector p.val (PreTilt (valuationRing c.C) p.val)

/-- Reindexing commutation of `System.canonicalTaylorSiteIso` from `CanonicalPeriodSiteReindex`
(pasting the unconditional `unconditionalTaylorPeriodIso_reindex` with the q-site square). -/
theorem PeriodLabels.System.canonicalTaylorSiteIso_reindex
    {J I : Type} [PartialOrder J] [PartialOrder I] (u : J ⥤ I) (P : PeriodLabels.System I) :
    ((Functor.whiskeringLeft J I (ModuleCat.{1} W)).obj u).mapDerivedCategory.map
        (P.canonicalTaylorSiteIso c).hom ≫
      ((Functor.whiskeringLeft J I (ModuleCat.{1} W)).obj u).mapDerivedCategoryFactors.hom.app
        (collectQ.obj (P.rings ⋙ qLowerComplex (.period c))) =
    (taylorDiagramReindexIso c u P.rings).hom ≫
      ((P.reindex u).canonicalTaylorSiteIso c).hom := by
  let PW := (Functor.whiskeringLeft J I (ModuleCat.{1} W)).obj u
  erw [P.canonicalTaylorSiteIso_def c, (P.reindex u).canonicalTaylorSiteIso_def c,
    Iso.trans_hom, Iso.trans_hom, PW.mapDerivedCategory.map_comp, Category.assoc]
  have h1 := P.unconditionalTaylorPeriodIso_reindex c u
  have hP := P.canonicalPeriodSiteIso_reindex c u
  unfold PeriodLabels.CanonicalPeriodSiteReindex at hP
  erw [hP, ← Category.assoc, h1, Category.assoc]
  rfl

/-- Reindexing naturality of `coherentTaylorToQSiteIso c D` along any monotone functor
`u : J ⥤ I` between finite posets. -/
theorem coherentTaylorToQSiteIso_reindex
    {J I : Type} [PartialOrder J] [PartialOrder I] [Finite J] [Finite I]
    (u : J ⥤ I) (D : I ⥤ SmoothZ) :
    ((Functor.whiskeringLeft J I (ModuleCat.{1} W)).obj u).mapDerivedCategory.map
        (coherentTaylorToQSiteIso c D).hom ≫
      ((Functor.whiskeringLeft J I (ModuleCat.{1} W)).obj u).mapDerivedCategoryFactors.hom.app
        (collectQ.obj (D ⋙ qLowerComplex (.period c))) =
    (taylorDiagramReindexIso c u D).hom ≫ (coherentTaylorToQSiteIso c (u ⋙ D)).hom := by
  let PW := (Functor.whiskeringLeft J I (ModuleCat.{1} W)).obj u
  obtain ⟨P, r, e, he, hD⟩ := coherentTaylorToQSiteIso_exists_retract c D
  let r' : Retract (u ⋙ D) (P.reindex u).rings :=
    { i := Functor.whiskerLeft u r.i
      r := Functor.whiskerLeft u r.r
      retract := by
        apply NatTrans.ext
        funext j
        exact NatTrans.congr_app r.retract (u.obj j) }
  let e' : PeriodLabels.SystemHom (P.reindex u) (P.reindex u) := e.reindex u
  have he' : e'.rings = r'.r ≫ r'.i := by
    apply NatTrans.ext
    funext j
    exact NatTrans.congr_app he (u.obj j)
  have huD : coherentTaylorToQSiteIso c (u ⋙ D) =
      coherentTaylorToQSiteIsoOfRetract c r' e' he' :=
    coherentTaylorToQSiteIso_eq_ofRetract c r' e' he'
  erw [hD, huD, coherentTaylorToQSiteIsoOfRetract_hom, coherentTaylorToQSiteIsoOfRetract_hom]
  have hT := taylorDiagramReindexIso_natural c u r.i
  have hP := P.canonicalTaylorSiteIso_reindex c u
  have hQ : PW.mapDerivedCategory.map
        (DerivedCategory.Q.map (collectQ.map (Functor.whiskerRight r.r (qLowerComplex (.period c))))) ≫
      PW.mapDerivedCategoryFactors.hom.app (collectQ.obj (D ⋙ qLowerComplex (.period c))) =
    PW.mapDerivedCategoryFactors.hom.app (collectQ.obj (P.rings ⋙ qLowerComplex (.period c))) ≫
      DerivedCategory.Q.map
        (collectQ.map (Functor.whiskerRight r'.r (qLowerComplex (.period c)))) :=
    PW.mapDerivedCategoryFactors.hom.naturality
      (collectQ.map (Functor.whiskerRight r.r (qLowerComplex (.period c))))
  exact paste_three PW.mapDerivedCategory _ _ _ _ _ _ hT hP hQ

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; BS Remark 16.16.
Full functoriality of `coherentTaylorToQSiteIso` for any monotone functor `u : J ⥤ I`
between finite posets and any natural transformation `φ : u ⋙ D ⟶ E` of smooth ring diagrams. -/
theorem coherentTaylorToQSiteIso_natural
    {J I : Type} [PartialOrder J] [PartialOrder I] [Finite J] [Finite I]
    (u : J ⥤ I) {D : I ⥤ SmoothZ} {E : J ⥤ SmoothZ} (φ : u ⋙ D ⟶ E) :
    ((Functor.whiskeringLeft J I (ModuleCat.{1} W)).obj u).mapDerivedCategory.map
        (coherentTaylorToQSiteIso c D).hom ≫
      ((Functor.whiskeringLeft J I (ModuleCat.{1} W)).obj u).mapDerivedCategoryFactors.hom.app
        (collectQ.obj (D ⋙ qLowerComplex (.period c))) ≫
      DerivedCategory.Q.map
        (collectQ.map (Functor.whiskerRight φ (qLowerComplex (.period c)))) =
    taylorDiagramPull c u φ ≫ (coherentTaylorToQSiteIso c E).hom := by
  have h1 := coherentTaylorToQSiteIso_reindex c u D
  have h2 := coherentTaylorToQSiteIso_natural_samePoset c φ
  erw [taylorDiagramPull_def c u φ, ← Category.assoc, h1, Category.assoc, ← h2, Category.assoc]
  rfl

/-- Paper: Complete Theorem I.3.5.3.2 (c3)–(c4), pp. 103–104; BS Remark 16.16.
Refinement naturality of `taylorToQDiagramIso` (Leg 3 of `CoverTaylorQData.natural`),
matching `qDiagramPullMap (.period c) f r` on the right and `taylorDiagramPull` on the left.
Unconditional. -/
theorem taylorToQDiagramIso_natural
    {X Y : Descent.smoothSchemes.FullSubcategory} (f : X ⟶ Y)
    {V : FiniteAffines X.obj} {U : FiniteAffines Y.obj} (r : Refinement V U f.hom) :
    ((Functor.whiskeringLeft V.intersections U.intersections (ModuleCat.{1} W)).obj
        r.reindex).mapDerivedCategory.map (taylorToQDiagramIso c Y U).hom ≫
      qDiagramPullMap (.period c) f r =
    taylorDiagramPull c r.reindex (r.ringMap f) ≫ (taylorToQDiagramIso c X V).hom :=
  coherentTaylorToQSiteIso_natural c r.reindex (r.ringMap f)

end RefinementNaturality

end Masullo.Foundations.PrismaticSite
