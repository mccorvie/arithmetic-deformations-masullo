module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_FormalSections
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_FormalSections_Principal
import StacksFrontier.Homology.DerivedCategory.MapHomologyIso

/-!
# The arrow to formal sections and Mayer–Vietoris on principal opens

Paper: BMS Theorem 9.4(iii) and Proposition 9.14, pp. 70, 77–80; Complete I.3.5.3.1, p. 102.
On an affine model the arrow from décalage of pro-étale sections to formal sections of `AΩ`
is an isomorphism as soon as the presheaf `U ↦ Lη_μ RΓ(U, 𝔸_inf)` on principal formal opens
satisfies descent for two-element coverings.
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
attribute [local instance] legSheafGrothendieck

section Bound

variable {R : Type 1} [CommRing R] (c : R)

private theorem freeZero (N : ModuleCat.{1} R) (h : IsZero N) :
    Subsingleton (ReducedFree R N) := by
  have h₁ : (LinearMap.id : N →ₗ[R] N) = 0 := congrArg ModuleCat.Hom.hom (h.eq_of_src (𝟙 N) 0)
  have h₂ : (LinearMap.id : ReducedFree R N →ₗ[R] ReducedFree R N) = 0 :=
    reducedFreeMap_id.symm.trans ((congrArg reducedFreeMap h₁).trans reducedFreeMap_zero)
  exact ⟨fun x y => (LinearMap.congr_fun h₂ x).trans (LinearMap.congr_fun h₂ y).symm⟩

private theorem termZero (K : CochainComplex (ModuleCat.{1} R) ℤ) (i : ℤ)
    (h : IsZero (K.X i)) (h₁ : IsZero (K.X (i + 1))) :
    Subsingleton (freeTerm K i) := by
  have := freeZero _ h
  have := freeZero _ h₁
  exact ⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩

private theorem pairZero (K : CochainComplex (ModuleCat.{1} R) ℤ) (i : ℤ)
    (h : IsZero (K.X i)) (h₁ : IsZero (K.X (i + 1))) (h₂ : IsZero (K.X (i + 1 + 1))) :
    IsZero (((leta c).obj K).X i) := by
  have := termZero K i h h₁
  have := termZero K (i + 1) h₁ h₂
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact ⟨fun x y => Subtype.ext (Prod.ext
    (Subsingleton.elim (α := freeTerm K i) _ _)
    (Subsingleton.elim (α := freeTerm K (i + 1)) _ _))⟩

open scoped ZeroObject in
private theorem etaZero (M : DerivedCategory (ModuleCat.{1} R)) (h : IsZero M) :
    IsZero ((moduleLEta c).obj M) := by
  let Z : CochainComplex (ModuleCat.{1} R) ℤ := 0
  have hZ : IsZero (Q.obj Z) := Q.map_isZero (isZero_zero _)
  have hX (i : ℤ) : IsZero (Z.X i) :=
    (HomologicalComplex.eval (ModuleCat.{1} R) (.up ℤ) i).map_isZero (isZero_zero _)
  have hE : IsZero ((leta c).obj Z) := by
    rw [IsZero.iff_id_eq_zero]
    ext i : 1
    exact (pairZero c Z i (hX _) (hX _) (hX _)).eq_of_src _ _
  exact (Q.map_isZero hE).of_iso
    ((moduleLEta c).mapIso (h.iso hZ) ≪≫ ((moduleLEtaResolve c).app Z).symm)

variable (D : Type 1) [SmallCategory D]

private theorem strictBound (K : CochainComplex (D ⥤ ModuleCat.{1} R) ℤ)
    (n : ℤ) [K.IsStrictlyGE n] : ((etaDiagram D c).obj K).IsStrictlyGE (n - 2) := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  apply (Functor.isZero_iff _).mpr
  intro d
  have h (j : ℤ) (hj : j < n) : IsZero ((K.X j).obj d) :=
    (Functor.isZero_iff _).mp (K.isZero_of_isStrictlyGE n j hj) d
  exact pairZero c ((HomologicalComplex.complexOfFunctorsToFunctorToComplex.obj K).obj d)
    i (h _ (by lia)) (h _ (by lia)) (h _ (by lia))

private theorem diagramBound (K : DerivedCategory (D ⥤ ModuleCat.{1} R))
    (hK : TStructure.t.plus K) : TStructure.t.plus ((derivedEtaDiagram D c).obj K) := by
  obtain ⟨n, hn⟩ := hK
  obtain ⟨L, hL, ⟨e⟩⟩ := K.exists_iso_Q_obj_of_isGE n
  let f : Q ⋙ derivedEtaDiagram D c ≅ etaDiagram D c ⋙ Q :=
    Localization.fac _ (etaDiagram_inverts D c) Q
  have := strictBound c D L n
  exact TStructure.t.plus.prop_of_iso (((derivedEtaDiagram D c).mapIso e ≪≫ f.app L).symm)
    ⟨n - 2, inferInstanceAs ((Q.obj ((etaDiagram D c).obj L)).IsGE (n - 2))⟩

variable {C : Type 1} [Category.{0} C]

/-- Décalage of presheaves of complexes preserves boundedness below. -/
theorem presheafEta_plus (P : DerivedCategory (Cᵒᵖ ⥤ ModuleCat.{1} R))
    (hP : TStructure.t.plus P) : TStructure.t.plus ((presheafEta C R c).obj P) := by
  let i := (Functor.whiskeringLeft (AsSmall.{1} Cᵒᵖ) Cᵒᵖ (ModuleCat.{1} R)).obj AsSmall.down
  let r := (Functor.whiskeringLeft Cᵒᵖ (AsSmall.{1} Cᵒᵖ) (ModuleCat.{1} R)).obj AsSmall.up
  exact (r.mapDerivedCategoryPlus.obj ⟨_, diagramBound c _ _
    (i.mapDerivedCategoryPlus.obj ⟨P, hP⟩).property⟩).property

/-- Décalage of presheaves of complexes preserves the vanishing of values. -/
theorem presheafEta_isZero (P : DerivedCategory (Cᵒᵖ ⥤ ModuleCat.{1} R)) (t : Cᵒᵖ)
    (h : IsZero (((evaluation Cᵒᵖ (ModuleCat.{1} R)).obj t).mapDerivedCategory.obj P)) :
    IsZero (((evaluation Cᵒᵖ (ModuleCat.{1} R)).obj t).mapDerivedCategory.obj
      ((presheafEta C R c).obj P)) :=
  (etaZero c _ h).of_iso ((presheafEtaEvaluation c t).app P)

end Bound

section Criterion

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {R : Type} [CommRing R] {φ : 𝒪[c.C] →+* R} (D : ModelCover (Analytification.sp φ))
    [AlgebraicGeometry.IsSeparated (Analytification.sp φ)]

local notation "A" => LargeRing (Ainf c)
local notation "JD" => ProEtale.analyticTopology D.rigid (rigid_analytic D)
local notation "ZD" => formalZariski (Analytification.sp φ)
local notation "𝓑" => principalOpens φ

/-- Paper: BMS Proposition 9.14, pp. 77–80. The complex of presheaves `U ↦ Lη_μ RΓ(U, 𝔸_inf)` on
the principal opens of the affine formal model. Sections are taken over the pro-étale site of
the generic fibre of `U`. -/
@[expose] def principalDecalage : DerivedCategory ((BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A) :=
  (presheafEta (BasisOpens 𝓑) A (periodMu c)).obj
    (((Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).obj
      (basisInclusion 𝓑 ⋙ ν_formal D).op).mapDerivedCategory.obj
      ((totalRightDerived (sheafToPresheaf JD (ModuleCat.{1} A))).obj (formalPeriodComplex c D)))

/-- Paper: BMS Proposition 9.14, pp. 77–80. Mayer–Vietoris for `U ↦ Lη_μ RΓ(U, 𝔸_inf)`. For
principal formal opens `V`, `W` covering a principal formal open `b`, all maps from the shifts of
`sieveQuotient A (pairSieve b V W)` vanish. Equivalently the values on `b`, `V`, `W` and `V ⊓ W`
form a homotopy cartesian square. -/
@[expose] def PrincipalMayerVietoris : Prop :=
  ∀ b V W : BasisOpens 𝓑, V.open ≤ b.open → W.open ≤ b.open → b.open ≤ V.open ⊔ W.open →
    ∀ (n : ℤ) (f : (singleFunctor ((BasisOpens 𝓑)ᵒᵖ ⥤ ModuleCat.{1} A) 0).obj
      (sieveQuotient A (pairSieve b V W)) ⟶ (principalDecalage c D)⟦n⟧), f = 0

/-- The complex of presheaves on all formal opens whose sheafification is `AΩ`. -/
@[expose] def formalDecalage :
    DerivedCategory ((FormalOpens (formalSpace (Analytification.sp φ)))ᵒᵖ ⥤ ModuleCat.{1} A) :=
  (presheafEta _ A (periodMu c)).obj
    ((totalRightDerived (sheafToPresheaf ZD (ModuleCat.{1} A))).obj
      ((RνFormal A D).obj (formalPeriodComplex c D)))

/-- The restriction to principal opens of the complex of presheaves underlying `AΩ`. -/
def principalDecalageIso :
    ((Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).obj
      (basisInclusion 𝓑).op).mapDerivedCategory.obj (formalDecalage c D) ≅
      principalDecalage c D :=
  ((presheafEtaReindex A (periodMu c) (basisInclusion 𝓑)).symm.app _) ≪≫
    (presheafEta _ A (periodMu c)).mapIso
      (((Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).obj
        (basisInclusion 𝓑).op).mapDerivedCategory.mapIso
          ((sectionsReindex ZD JD A (ν_formal D)).app (formalPeriodComplex c D)) ≪≫
        (Functor.mapDerivedCategoryCompIso
          ((Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).obj (ν_formal D).op)
          ((Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).obj (basisInclusion 𝓑).op)).app _)

/-- The value of `U ↦ Lη_μ RΓ(U, 𝔸_inf)` on the empty formal open is zero. -/
theorem formalDecalage_empty (U : FormalOpens (formalSpace (Analytification.sp φ)))
    (hU : U.down = ⊥)
    (hb : TStructure.t.plus ((RνFormal A D).obj (formalPeriodComplex c D))) :
    IsZero (((evaluation _ (ModuleCat.{1} A)).obj (op U)).mapDerivedCategory.obj
      (formalDecalage c D)) := by
  apply presheafEta_isZero
  apply isZero_of_descent_bot
  · exact rightBound (sheafToPresheaf ZD (ModuleCat.{1} A)) _ hb
  · intro n f
    refine derivedSections_descent ZD (S := (⊥ : Sieve U)) ?_ _ n f
    intro x hx
    rw [hU] at hx
    exact hx.elim

/-- Paper: BMS Proposition 9.14, pp. 77–80. Under Mayer–Vietoris on principal opens the value
of `U ↦ Lη_μ RΓ(U, 𝔸_inf)` on a principal open is the value of `AΩ`. -/
theorem formalDecalage_unit_isIso (h : PrincipalMayerVietoris c D)
    (hb : TStructure.t.plus ((RνFormal A D).obj (formalPeriodComplex c D)))
    (b : BasisOpens 𝓑) :
    IsIso (((evaluation _ (ModuleCat.{1} A)).obj
      (op ((basisInclusion 𝓑).obj b))).mapDerivedCategory.map
        ((derivedSheafificationAdj ZD A).unit.app (formalDecalage c D))) := by
  have := basisInclusion_flat (principalOpens_inter φ)
  have : (basisInclusion 𝓑).IsContinuous (basisTopology 𝓑 (principalOpens_basis φ)) ZD :=
    basisInclusion_continuous (principalOpens_basis φ) (principalOpens_inter φ)
  have : (basisInclusion 𝓑).IsCocontinuous (basisTopology 𝓑 (principalOpens_basis φ)) ZD :=
    basisInclusion_cocontinuous (principalOpens_basis φ)
  refine isIso_unit_of_descent (basisTopology 𝓑 (principalOpens_basis φ)) ZD
    (basisInclusion 𝓑) (principal_generates A) _ ?_ ?_ b
  · exact presheafEta_plus _ _ (rightBound (sheafToPresheaf ZD (ModuleCat.{1} A)) _ hb)
  · rintro b S (⟨V, W, hV, hW, hle, rfl⟩ | ⟨hb', rfl⟩) n f
    · have h₀ := h b V W hV hW hle n (f ≫ (principalDecalageIso c D).hom⟦n⟧')
      rw [← cancel_mono ((principalDecalageIso c D).hom⟦n⟧'), h₀, zero_comp]
    · refine descent_bot b _ ?_ n f
      exact (formalDecalage_empty c D b.obj hb' hb).of_iso
        ((Functor.mapDerivedCategoryCompIso
          ((Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).obj (basisInclusion 𝓑).op)
          ((evaluation _ (ModuleCat.{1} A)).obj (op b))).app (formalDecalage c D))

/-- Paper: BMS Proposition 9.14, pp. 77–80. Mayer–Vietoris on principal opens is also necessary:
it holds if the values of `U ↦ Lη_μ RΓ(U, 𝔸_inf)` on all principal opens are the values of
`AΩ`. -/
theorem principalMayerVietoris_of_isIso
    (h : ∀ b : BasisOpens 𝓑, IsIso (((evaluation _ (ModuleCat.{1} A)).obj
      (op ((basisInclusion 𝓑).obj b))).mapDerivedCategory.map
        ((derivedSheafificationAdj ZD A).unit.app (formalDecalage c D)))) :
    PrincipalMayerVietoris c D := by
  have := basisInclusion_flat (principalOpens_inter φ)
  have : (basisInclusion 𝓑).IsContinuous (basisTopology 𝓑 (principalOpens_basis φ)) ZD :=
    basisInclusion_continuous (principalOpens_basis φ) (principalOpens_inter φ)
  have : (basisInclusion 𝓑).IsCocontinuous (basisTopology 𝓑 (principalOpens_basis φ)) ZD :=
    basisInclusion_cocontinuous (principalOpens_basis φ)
  have hd := hasSieveDescent_of_isIso_unit (basisTopology 𝓑 (principalOpens_basis φ)) ZD
    (basisInclusion 𝓑) (pairCovers_covering (principalOpens_basis φ)) (formalDecalage c D) h
  intro b V W hV hW hle n f
  have h₀ := hd b _ (Or.inl ⟨V, W, hV, hW, hle, rfl⟩) n
    (f ≫ (principalDecalageIso c D).inv⟦n⟧')
  rw [← cancel_mono ((principalDecalageIso c D).inv⟦n⟧'), h₀, zero_comp]

end Criterion

section Sections

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) {R : Type 1} [CommRing R]
    (x : R) (t : C)

private theorem isIso_pad {𝒟 : Type*} [Category* 𝒟] {X Y Z W : 𝒟} (f : X ≅ Y) (g : Y ⟶ Z)
    (h : Z ≅ W) : IsIso (f.hom ≫ g ≫ h.hom) ↔ IsIso g := by
  rw [isIso_comp_left_iff, isIso_comp_right_iff]

/-- The arrow from décalage of derived sections to derived sections of décalage is an
isomorphism exactly when the unit of derived sheafification is one on the chosen object. -/
theorem etaSectionsModel_isIso_iff
    (a : RΓ J R ≅ totalRightDerived (sheafToPresheaf J (ModuleCat.{1} R)) ⋙
      ((evaluation Cᵒᵖ (ModuleCat.{1} R)).obj (op t)).mapDerivedCategory)
    (N : DerivedCategory (Sheaf J (ModuleCat.{1} R))) :
    IsIso ((etaSectionsModel J R x t a).app N) ↔
      IsIso (((evaluation Cᵒᵖ (ModuleCat.{1} R)).obj (op t)).mapDerivedCategory.map
        ((derivedSheafificationAdj J R).unit.app ((presheafEta C R x).obj
          ((totalRightDerived (sheafToPresheaf J (ModuleCat.{1} R))).obj N)))) := by
  let T := totalRightDerived (sheafToPresheaf J (ModuleCat.{1} R))
  let e := Functor.isoWhiskerRight a (moduleLEta x) ≪≫
    (Functor.isoWhiskerLeft T (presheafEtaEvaluationModel x (op t))).symm
  let k := (Functor.isoWhiskerLeft (sheafifiedEta J R x) a).symm
  have h : (etaSectionsModel J R x t a).app N = (e.app N).hom ≫
      ((evaluation Cᵒᵖ (ModuleCat.{1} R)).obj (op t)).mapDerivedCategory.map
        ((derivedSheafificationAdj J R).unit.app ((presheafEta C R x).obj (T.obj N))) ≫
      (k.app N).hom := (Category.assoc _ _ _).symm
  rw [h]
  exact isIso_pad _ _ _

end Sections

section Arrow

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])} (D : ModelCover p)
    [AlgebraicGeometry.IsSeparated p]

local notation "A" => LargeRing (Ainf c)

/-- The presheaf complex underlying `AΩ` on an arbitrary model. -/
@[expose] def modelDecalage :
    DerivedCategory ((FormalOpens (formalSpace p))ᵒᵖ ⥤ ModuleCat.{1} A) :=
  (presheafEta _ A (periodMu c)).obj
    ((totalRightDerived (sheafToPresheaf (formalZariski p) (ModuleCat.{1} A))).obj
      ((RνFormal A D).obj (formalPeriodComplex c D)))

/-- Paper: BMS Proposition 9.14, pp. 77–78. The arrow from décalage of pro-étale sections to
formal sections of `AΩ` is an isomorphism exactly when the unit of derived sheafification is an
isomorphism on the largest formal open. -/
theorem proEtaleToFormalModel_isIso_iff
    (a : RΓ (formalZariski p) A ≅
      totalRightDerived (sheafToPresheaf (formalZariski p) (ModuleCat.{1} A)) ⋙
        ((evaluation (FormalOpens (formalSpace p))ᵒᵖ (ModuleCat.{1} A)).obj
          (op ⟨⊤⟩)).mapDerivedCategory) :
    IsIso (proEtaleToFormalModel c D a) ↔
      IsIso (((evaluation (FormalOpens (formalSpace p))ᵒᵖ (ModuleCat.{1} A)).obj
        (op ⟨⊤⟩)).mapDerivedCategory.map
          ((derivedSheafificationAdj (formalZariski p) A).unit.app (modelDecalage c D))) := by
  let u := (ModuleCat.restrictScalars.{1} (largeUp (Ainf c))).mapDerivedCategory
  have hu {X Z : DerivedCategory (ModuleCat.{1} A)} (f : X ⟶ Z) : IsIso (u.map f) ↔ IsIso f :=
    ⟨fun h => (NatIso.isIso_map_iff (cancelModel (Ainf c)) f).mp (by
      rw [Functor.comp_map]
      infer_instance), fun h => inferInstance⟩
  let N := (RνFormal A D).obj (formalPeriodComplex c D)
  let e₁ := (Functor.isoWhiskerRight (cancelModel (Ainf c)) (moduleLEta (periodMu c) ⋙ u)).app
    ((RΓ _ A).obj (formalPeriodComplex c D))
  let e₂ := (moduleLEta (periodMu c)).mapIso
    ((sectionsIsoModel c D).symm.app (formalPeriodComplex c D))
  let e₃ := (Functor.isoWhiskerRight (LηIso A (periodMu c) (formalZariski p))
    (RΓ (formalZariski p) A)).symm.app N
  have h : proEtaleToFormalModel c D a = e₁.hom ≫ u.map (e₂.hom ≫
      (etaSectionsModel (formalZariski p) A (periodMu c) ⟨⊤⟩ a).app N ≫ e₃.hom) := rfl
  rw [h]
  have h₁ : IsIso e₁.hom := e₁.isIso_hom
  refine Iff.trans (isIso_comp_left_iff e₁.hom _) ((hu _).trans ?_)
  exact (isIso_pad e₂ _ e₃).trans
    (etaSectionsModel_isIso_iff (formalZariski p) (periodMu c) ⟨⊤⟩ a N)

end Arrow

section Affine

variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l) [PeriodPair c]
    {R : Type} [CommRing R] {φ : 𝒪[c.C] →+* R} (D : ModelCover (Analytification.sp φ))
    [AlgebraicGeometry.IsSeparated (Analytification.sp φ)]

/-- Paper: BMS Theorem 9.4(iii) and Proposition 9.14, pp. 70, 77–80. On an affine model the arrow
from décalage of pro-étale sections to formal sections of `AΩ` is an isomorphism if
`U ↦ Lη_μ RΓ(U, 𝔸_inf)` satisfies Mayer–Vietoris on principal formal opens. -/
theorem proEtaleToFormalSections_isIso (hD : ArrowUnfolded c D) (h : PrincipalMayerVietoris c D)
    (hb : TStructure.t.plus ((RνFormal (LargeRing (Ainf c)) D).obj (formalPeriodComplex c D))) :
    IsIso (proEtaleToFormalSections c D) := by
  obtain ⟨a, ha⟩ := hD
  rw [ha, proEtaleToFormalModel_isIso_iff]
  have hi := formalDecalage_unit_isIso c D h hb (⟨⟨⊤⟩, (principalOpens_inter φ).top⟩)
  exact hi

end Affine

section Smooth

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  (E : smoothZ.FullSubcategory)

/-- The direct image of the period complex on the smooth affine model is bounded below. -/
theorem smoothModel_bound : TStructure.t.plus
    ((RνFormal (LargeRing (Ainf c)) (smoothModel c E)).obj
      (formalPeriodComplex c (smoothModel c E))) := by
  have : AlgebraicGeometry.LocallyOfFiniteType (Analytification.sp
      (algebraMap 𝒪[c.C] (𝒪[c.C] ⊗[ℤ] E.obj))) := frameModelMap_locallyOfFiniteType c E
  have : AlgebraicGeometry.QuasiCompact (Analytification.sp
      (algebraMap 𝒪[c.C] (𝒪[c.C] ⊗[ℤ] E.obj))) := by
    change AlgebraicGeometry.QuasiCompact (frameModelMap E c)
    rw [frameModelMap]
    infer_instance
  exact formalBound_named c (smoothModel c E)

/-- Paper: BMS Theorem 9.4(iii) and Proposition 9.14, pp. 70, 77–80; Complete I.3.5.3.1, p. 102.
The second leg of the comparison on the smooth affine model `E` is an isomorphism if
`U ↦ Lη_μ RΓ(U, 𝔸_inf)` satisfies Mayer–Vietoris on the principal formal opens of `E`. -/
theorem legTwo_isIso (hD : ArrowUnfolded c (smoothModel c E))
    (h : PrincipalMayerVietoris c (smoothModel c E)) :
    IsIso (proEtaleToFormalSections c (smoothModel c E)) :=
  proEtaleToFormalSections_isIso c (smoothModel c E) hD h (smoothModel_bound c E)

end Smooth

end Masullo.Foundations.PrismaticSite.AOmega.FormalLeg
