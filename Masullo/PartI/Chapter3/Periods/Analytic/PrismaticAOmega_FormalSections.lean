module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_FormalSections_Removal

/-!
# The second leg of the fixed-frame comparison

Paper: BMS Theorem 9.4(iii) and Proposition 9.14, pp. 70, 77–80; Complete I.3.5.3.1, p. 102.

* `legTwoDefect_eq_id`: after inverting μ the arrow `proEtaleToFormalSections` from décalage
  of pro-étale sections to formal sections of `AΩ` is the removal of the décalage. This does
  not use that the arrow is an isomorphism.

The arrows are defined upstream without exposing their bodies. Their defining equations
are collected in `LegTwoUnfolded` and enter as an explicit hypothesis.
No theorem of the literature is used.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.FormalLeg

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory TopologicalSpace
open Stacks.DerivedFunctor Masullo.ADI.Scholze InvertMu ProperPullback DirectComparison
open PullbackClosure ConstantsAssembly Analytification ProEtale GlobalComparison
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued TensorProduct
attribute [local instance] HasDerivedCategory.standard Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic
attribute [local instance 10000] directSheafify

section Presentation

private theorem presentComparison {C D V W : Type*}
    [Category* C] [Category* D] [Category* V] [Category* W]
    (P : C ⥤ D) {F F' : D ⥤ D} {G G' : D ⥤ V} {B B' : C ⥤ V}
    {X X' : C} (hF : F = F') (hG : G = G') (hB : B = B') (hX : X = X')
    {K L : V ⥤ W} (t : K ≅ L) (Q : D → Prop) (h : Q (P.obj X)) (h' : Q (P.obj X'))
    (e : ∀ Y : D, Q Y → (L.obj (G'.obj (F'.obj Y)) ≅ L.obj (G'.obj Y)))
    (s : P ⋙ G' ≅ B') (w : B ≅ P ⋙ G)
    (hw : (eqToIso hG).hom.app (P.obj X) ≫ s.hom.app X ≫ (eqToIso hB).inv.app X =
      w.inv.app X) :
    K.map (G.map ((eqToIso hF).inv.app (P.obj X))) ≫
      (t.app (G.obj (F.obj (P.obj X))) ≪≫
        (show L.obj (G.obj (F.obj (P.obj X))) ≅ L.obj (B.obj X) by
          rw [hF, hG, hB, hX]
          exact e _ h' ≪≫ L.mapIso (s.app X'))).hom ≫ L.map (w.hom.app X) =
    t.hom.app (G.obj (F'.obj (P.obj X))) ≫
      L.map ((eqToIso hG).hom.app (F'.obj (P.obj X))) ≫ (e _ h).hom ≫
        L.map ((eqToIso hG).inv.app (P.obj X)) := by
  cases hF
  cases hG
  cases hB
  cases hX
  change 𝟙 (G.obj (P.obj X)) ≫ s.hom.app X ≫ 𝟙 (B.obj X) = w.inv.app X at hw
  erw [Category.id_comp, Category.comp_id] at hw
  change K.map (G.map (𝟙 (F.obj (P.obj X)))) ≫
    (t.hom.app (G.obj (F.obj (P.obj X))) ≫ (e _ h).hom ≫ L.map (s.hom.app X)) ≫
      L.map (w.hom.app X) =
    t.hom.app (G.obj (F.obj (P.obj X))) ≫ L.map (𝟙 (G.obj (F.obj (P.obj X)))) ≫
      (e _ h).hom ≫ L.map (𝟙 (G.obj (P.obj X)))
  erw [G.map_id, K.map_id, Category.id_comp, Category.assoc, Category.assoc,
    hw, ← L.map_comp, Iso.inv_hom_id_app, L.map_id, Category.comp_id, L.map_id,
    Category.id_comp]

private theorem pasteLeg {N P Q : Type*} [Category* N] [Category* P] [Category* Q]
    (U : N ⥤ P) (I : P ⥤ Q) (L : N ⥤ Q) (t : U ⋙ I ≅ L) (H : N ⥤ N) (ρ : H ⋙ L ⟶ L)
    {G₂ G G' E E' : N} (k : G₂ ≅ G) (f : G ≅ G') (co : H.obj G' ⟶ E) (q : E ⟶ E')
    (g : I.obj (U.obj E') ⟶ L.obj G) (r : L.obj E ⟶ L.obj G')
    (h₁ : I.map (U.map q) ≫ g ≫ L.map f.hom = t.hom.app E ≫ r)
    (h₂ : L.map co ≫ r = ρ.app G') :
    I.map (U.map (H.map k.hom) ≫ U.map (H.map f.hom ≫ co ≫ q)) ≫ g ≫ L.map k.inv =
      t.hom.app (H.obj G₂) ≫ ρ.app G₂ := by
  have n := t.hom.naturality (H.map k.hom ≫ H.map f.hom ≫ co)
  have m := ρ.naturality (k.hom ≫ f.hom)
  dsimp only [Functor.comp_map] at n m
  have hg : g = g ≫ L.map f.hom ≫ L.map f.inv := by
    rw [← L.map_comp, Iso.hom_inv_id, L.map_id, Category.comp_id]
  have hk : L.map (k.hom ≫ f.hom) ≫ L.map f.inv ≫ L.map k.inv = 𝟙 _ := by
    rw [← L.map_comp, ← L.map_comp]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, L.map_id]
  have hU : I.map (U.map (H.map k.hom) ≫ U.map (H.map f.hom ≫ co ≫ q)) =
      I.map (U.map (H.map k.hom ≫ H.map f.hom ≫ co)) ≫ I.map (U.map q) := by
    simp only [Functor.map_comp, Category.assoc]
  rw [hU, hg]
  simp only [Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% n]
  have hz : L.map (H.map k.hom ≫ H.map f.hom ≫ co) ≫ r =
      ρ.app G₂ ≫ L.map (k.hom ≫ f.hom) := by
    rw [← m, ← h₂, H.map_comp]
    simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hz, hk, Category.comp_id]

end Presentation

section Rings

variable (R : Type) [CommRing R]

local notation "up" => Functor.mapDerivedCategory
  (ModuleCat.restrictScalars (largeUp R) : (ModuleCat (LargeRing R) : Type 2) ⥤ (ModuleCat R :
      Type 2))
local notation "dn" => Functor.mapDerivedCategory
  (ModuleCat.restrictScalars (largeDown R) : (ModuleCat R : Type 2) ⥤ (ModuleCat (LargeRing R) :
      Type 2))

/-- The two restrictions along the change of universe of the ring cancel. -/
@[expose] def cancelModel : up ⋙ dn ≅ 𝟭 _ :=
  Functor.mapDerivedCategoryCompIso (ModuleCat.restrictScalars.{1} (largeUp R))
    (ModuleCat.restrictScalars.{1} (largeDown R)) ≪≫
    Functor.mapDerivedCategoryIdIso (ModuleCat.{1} (LargeRing R))

variable {R} (x : LargeRing R)

/-- The same formula as `DirectComparison.removeEta`. -/
@[expose] def removeEtaLarge :
    largeModuleLEta R (largeDown R x) ⋙ invertMu x ≅ invertMu x :=
  Functor.isoWhiskerLeft (dn ⋙ moduleLEta x) (Functor.isoWhiskerRight (cancelModel R)
      (localizeModules x (Localization.Away x))) ≪≫
    Functor.isoWhiskerLeft dn (moduleRemoveEta x (Localization.Away x))

private def undoLift : up ⋙ invertMu x ≅ localizeModules x (Localization.Away x) := by
  let e : ModuleCat.{1} R ≌ ModuleCat.{1} (LargeRing R) :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv ULift.ringEquiv
  let I := ModuleCat.restrictScalars.{1} (ULift.ringEquiv (R := R)).symm.toRingHom
  let V := ModuleCat.restrictScalars.{1} (ULift.ringEquiv (R := R)).toRingHom
  exact Functor.isoWhiskerRight
    (Functor.mapDerivedCategoryCompIso I V ≪≫ InvertMu.derivedIso (I ⋙ V) (𝟭 _) e.counitIso ≪≫
      Functor.mapDerivedCategoryIdIso _) (localizeModules x (Localization.Away x))

private theorem undoLift_eq :
    undoLift x = Functor.isoWhiskerRight (cancelModel R)
      (localizeModules x (Localization.Away x)) := by
  let I := ModuleCat.restrictScalars.{1} (ULift.ringEquiv (R := R)).symm.toRingHom
  let V := ModuleCat.restrictScalars.{1} (ULift.ringEquiv (R := R)).toRingHom
  let e : ModuleCat.{1} R ≌ ModuleCat.{1} (LargeRing R) :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv ULift.ringEquiv
  have he : derivedIso (I ⋙ V) (𝟭 _) e.counitIso =
      Iso.refl (𝟭 (ModuleCat.{1} (LargeRing R))).mapDerivedCategory := by
    apply derivedIso_eq_refl
    intro M
    rfl
  dsimp only [undoLift]
  erw [he, Iso.refl_trans]
  rfl

end Rings

section Leg

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p)
    [AlgebraicGeometry.IsSeparated p]

local notation "A" => LargeRing (Ainf c)
local notation "S" => Localization.Away (periodMu c)
local notation "L" => localizeModules (periodMu c) S
local notation "JD" => ProEtale.analyticTopology D.rigid (rigid_analytic D)
local notation "ZD" => formalZariski p
local notation "up" => Functor.mapDerivedCategory
  (ModuleCat.restrictScalars (largeUp (Ainf c)) :
    (ModuleCat (LargeRing (Ainf c)) : Type 2) ⥤ (ModuleCat (Ainf c) : Type 2))

attribute [local instance] legSheafGrothendieck

/-- Derived sections along the formal projection. Same formula as
`GlobalComparison.formalSectionsIso`. -/
@[expose] def sectionsIsoModel : RνFormal A D ⋙ RΓ ZD A ≅ RΓ JD A :=
  Functor.isoWhiskerLeft (RνFormal A D) (eqToIso (sections_eq ZD A)) ≪≫
    formalPushSections A D ≪≫ (eqToIso (sections_eq JD A)).symm

/-- Paper: BMS Proposition 9.14, pp. 77–78. The formula defining `proEtaleToFormalSections`,
for a given computation `a` of derived sections on the largest formal open. -/
@[expose] def proEtaleToFormalModel
    (a : RΓ ZD A ≅ totalRightDerived (sheafToPresheaf ZD (ModuleCat.{1} A)) ⋙
      ((evaluation (FormalOpens (formalSpace p))ᵒᵖ (ModuleCat.{1} A)).obj
        (op ⟨⊤⟩)).mapDerivedCategory) :
    (largeModuleLEta (Ainf c) (periodMu c).down).obj (formalProEtaleSections c D) ⟶
      formalSections c D :=
  (Functor.isoWhiskerRight (cancelModel (Ainf c)) (moduleLEta (periodMu c) ⋙ up)).hom.app
      ((RΓ JD A).obj (formalPeriodComplex c D)) ≫
    (up).map ((moduleLEta (periodMu c)).map
        ((sectionsIsoModel c D).inv.app (formalPeriodComplex c D)) ≫
      (etaSectionsModel ZD A (periodMu c) ⟨⊤⟩ a ≫
        (Functor.isoWhiskerRight (LηIso A (periodMu c) ZD) (RΓ ZD A)).inv).app
          ((RνFormal A D).obj (formalPeriodComplex c D)))

/-- The defining equation of `proEtaleToFormalSections`, whose body is not exposed. It holds
by `rfl` upstream. Any computation of derived sections on the largest open is allowed. -/
@[expose] def ArrowUnfolded : Prop :=
  ∃ a : RΓ ZD A ≅ totalRightDerived (sheafToPresheaf ZD (ModuleCat.{1} A)) ⋙
      ((evaluation (FormalOpens (formalSpace p))ᵒᵖ (ModuleCat.{1} A)).obj
        (op ⟨⊤⟩)).mapDerivedCategory,
    proEtaleToFormalSections c D = proEtaleToFormalModel c D a

/-- The comparison `formalGeneric` with the change of universe on the pro-étale side removed. -/
@[expose] def localizedModel [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.QuasiCompact p] :
    (invertMu (periodMu c)).obj (formalSections c D) ⟶
      (invertMu (periodMu c)).obj (formalProEtaleSections c D) :=
  (formalGeneric c D).hom ≫
    (L).map ((cancelModel (Ainf c)).inv.app ((RΓ JD A).obj (formalPeriodComplex c D)))

variable [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]

private theorem formalBound :
    DerivedCategory.TStructure.t.plus ((RνFormal A D).obj (completedPeriod c D).obj) :=
  rightBound ((ν_formal D).sheafPushforwardContinuous (ModuleCat.{1} A) ZD JD)
    _ (completedPeriod c D).property

/-- The direct image of the period complex to the formal model is bounded below. -/
theorem formalBound_named :
    DerivedCategory.TStructure.t.plus ((RνFormal A D).obj (formalPeriodComplex c D)) := by
  rw [period_eq]
  exact formalBound c D

private theorem formalGeneric_presented :
    have := formalNoetherian c p
    (up ⋙ invertMu (periodMu c)).map ((RΓ ZD A).map ((LηIso A (periodMu c) ZD).inv.app
        ((RνFormal A D).obj (formalPeriodComplex c D)))) ≫ (formalGeneric c D).hom ≫
      (L).map ((sectionsIsoModel c D).inv.app (formalPeriodComplex c D)) =
    (undoLift (periodMu c)).hom.app ((RΓ ZD A).obj ((sheafDecalage ZD (periodMu c)).obj
        ((RνFormal A D).obj (formalPeriodComplex c D)))) ≫
      (L).map ((eqToIso (sections_eq ZD A)).hom.app ((sheafDecalage ZD (periodMu c)).obj
        ((RνFormal A D).obj (formalPeriodComplex c D)))) ≫
      (decalageSections (X := formalSpace p) (periodMu c) S).hom.app
        ⟨(RνFormal A D).obj (formalPeriodComplex c D), formalBound_named c D⟩ ≫
      (L).map ((eqToIso (sections_eq ZD A)).inv.app
        ((RνFormal A D).obj (formalPeriodComplex c D))) := by
  intro hn
  rw [formalGeneric_eq, formalSectionsComparison_decalage _ _ _ _ _ _ (formalBound c D)]
  exact presentComparison (RνFormal A D) (decalage_eq ZD A (periodMu c)) (sections_eq ZD A)
    (sections_eq JD A) (period_eq c D) (undoLift (periodMu c)) DerivedCategory.TStructure.t.plus
    (formalBound_named c D) (formalBound c D)
    (fun M hm => (decalageSections (X := formalSpace p) (periodMu c) S).app ⟨M, hm⟩)
    (formalPushSections A D) (sectionsIsoModel c D).symm rfl

/-- Paper: BMS Proposition 9.14, pp. 77–78; Complete I.3.5.3.2, p. 103. After inverting μ,
the arrow from décalage of pro-étale sections to formal sections of `AΩ`, followed by the
comparison of localized sections, is the removal of the décalage. This holds on every
separated quasi-compact model of finite type; no smallness and no acyclicity are used. -/
theorem proEtaleToFormalModel_localized
    (a : RΓ ZD A ≅ totalRightDerived (sheafToPresheaf ZD (ModuleCat.{1} A)) ⋙
      ((evaluation (FormalOpens (formalSpace p))ᵒᵖ (ModuleCat.{1} A)).obj
        (op ⟨⊤⟩)).mapDerivedCategory) :
    (invertMu (periodMu c)).map (proEtaleToFormalModel c D a) ≫ localizedModel c D =
      (removeEtaLarge (periodMu c)).hom.app (formalProEtaleSections c D) := by
  have hn := formalNoetherian c p
  have h₁ := formalGeneric_presented c D
  have h₂ := etaSectionsModel_away (X := formalSpace p) (periodMu c) a
    ⟨(RνFormal A D).obj (formalPeriodComplex c D), formalBound_named c D⟩
  have h := pasteLeg up (invertMu (periodMu c)) L (undoLift (periodMu c))
    (moduleLEta (periodMu c)) (moduleRemoveEta (periodMu c) S).hom
    ((cancelModel (Ainf c)).app ((RΓ JD A).obj (formalPeriodComplex c D)))
    ((sectionsIsoModel c D).symm.app (formalPeriodComplex c D)) _ _ _ _ h₁ h₂
  exact h.trans (congrArg (· ≫ _)
    (NatTrans.congr_app (congrArg Iso.hom (undoLift_eq (periodMu c))) _))

end Leg

section Defect

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  (E : smoothZ.FullSubcategory)

local notation "μ" => periodMu c
local notation "D" => smoothModel c E
local notation "m" => Analytification.sp (algebraMap 𝒪[Cyclo.C c]
  (𝒪[Cyclo.C c] ⊗[ℤ] CommRingCat.carrier
    (ObjectProperty.FullSubcategory.obj (E : smoothZ.FullSubcategory))))

/-- The defining equations of the three maps entering `legTwoDefect`, whose bodies are not
exposed. Each equation holds by `rfl` where the map is defined. -/
structure LegTwoUnfolded : Prop where
  /-- The arrow from décalage of pro-étale sections to formal sections. -/
  arrow : ArrowUnfolded c D
  /-- The removal of the décalage on modules over the original ring. -/
  removal : removeEta μ = removeEtaLarge μ
  /-- The comparison of localized sections. -/
  localized : ∀ [AlgebraicGeometry.LocallyOfFiniteType m] [AlgebraicGeometry.QuasiCompact m],
    (formalToProEtaleLocalized c E).hom = localizedModel c D

/-- Paper: BMS Proposition 9.14, pp. 77–78; Complete I.3.5.3.2, p. 103. The second leg of the
fixed-frame comparison is the removal of the décalage after inverting μ. This is the field
`leg_two_localized` of `FixedFrameObligations`. It does not use that the leg is invertible. -/
theorem legTwoDefect_eq_id (h : LegTwoUnfolded c E) : legTwoDefect c E = 𝟙 _ := by
  obtain ⟨a, ha⟩ := h.arrow
  have : AlgebraicGeometry.LocallyOfFiniteType m := frameModelMap_locallyOfFiniteType c E
  have : AlgebraicGeometry.QuasiCompact m := by
    change AlgebraicGeometry.QuasiCompact (frameModelMap E c)
    rw [frameModelMap]
    infer_instance
  apply (cancel_epi ((removeEta μ).hom.app (formalProEtaleSections c D))).mp
  rw [legTwoDefect_fac, ha, h.localized, Category.comp_id, h.removal]
  exact proEtaleToFormalModel_localized c D a

end Defect

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg
