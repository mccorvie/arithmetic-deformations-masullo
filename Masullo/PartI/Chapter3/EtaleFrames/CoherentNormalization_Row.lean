module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsRealize
public import Masullo.PartI.Chapter3.EtaleFrames.CoherentNormalization_Test
public import Masullo.PartI.Chapter3.EtaleFrames.AlgebraScalar_Elements

/-!
# Ordinary scalar extension on alternating cochains
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity.CoherentNormalization

/-! ## Scalar extension in each component of alternating cochains -/

section Terms

open CategoryTheory CategoryTheory.Limits AlgebraicTopology HomologicalComplex
open Masullo.ADIV.StringCobar
open scoped Simplicial

local notation "emb" => ComplexShape.embeddingUpNat
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable (V : D ⥤ C)
local notation "Alt" C:max => alternatingCofaceMapComplex C

theorem iso_f [V.Additive] (S : CosimplicialObject D) {i : ℤ} {n : ℕ} (h : (emb).f n = i) :
    (cochainsIso V S).hom.f i =
      (((Alt C).obj (S ⋙ V)).extendXIso emb h).hom ≫
        V.map (((Alt D).obj S).extendXIso emb h).inv := by
  have h₁ : (extendMap (cofaceIso V S).hom emb).f i =
      (((Alt C).obj (S ⋙ V)).extendXIso emb h).hom ≫
        𝟙 (V.obj (S.obj ⦋n⦌)) ≫ (extendXIso (((V.mapHomologicalComplex _).obj
          ((Alt D).obj S))) emb h).inv :=
    extendMap_f (cofaceIso V S).hom emb h
  refine (congrArg₂ (· ≫ ·) h₁ (mapHomologicalComplexExtendIso_hom_f V _ emb h)).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (congrArg (· ≫ _) (Category.id_comp _)).trans ?_
  exact Iso.inv_hom_id_assoc _ _

@[expose] def terms [V.Additive] {S : CosimplicialObject D} {T : CosimplicialObject C} (a : S ⋙ V ⟶ T) :
    (V.mapHomologicalComplex _).obj ((cochains D).obj S) ⟶ (cochains C).obj T :=
  (cochainsIso V S).inv ≫ (cochains C).map a

theorem terms_f [V.Additive] {S : CosimplicialObject D} {T : CosimplicialObject C}
    (a : S ⋙ V ⟶ T) {i : ℤ} {n : ℕ} (h : (emb).f n = i) :
    V.map (((Alt D).obj S).extendXIso emb h).inv ≫ (terms V a).f i =
      a.app ⦋n⦌ ≫ (((Alt C).obj T).extendXIso emb h).inv := by
  let z := ((Alt C).obj (S ⋙ V)).extendXIso emb h
  have e : V.map (((Alt D).obj S).extendXIso emb h).inv = z.inv ≫ (cochainsIso V S).hom.f i := by
    rw [iso_f V S h]
    exact (Iso.inv_hom_id_assoc z _).symm
  have k : (cochainsIso V S).hom ≫ terms V a = (cochains C).map a := Iso.hom_inv_id_assoc _ _
  erw [e, Category.assoc, ← comp_f, k]
  erw [show ((cochains C).map a).f i =
    z.hom ≫ a.app ⦋n⦌ ≫ (((Alt C).obj T).extendXIso emb h).inv from
      extendMap_f ((Alt C).map a) emb h, Iso.inv_hom_id_assoc]
  rfl

end Terms

/-! ## Inserting a discrete algebra into alternating cochains commutes with extension -/

section Insertion

open CategoryTheory SSet SSet.HomotopyCategory Opposite TauCeti
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open CAlgEndpoint SectionLimit AlgebraTotalization DiscreteResolution Holim.OrdinalResolution
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard CategoryTheory.uliftCategory

open AlgebraScalar Masullo.ADIV.StringCobar Masullo.ADIV.PrimeComparison
open HomologicalComplex AlgebraicTopology
attribute [local instance] modAdditive
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
local notation "Δ" => SimplexCategory
local notation "J" => (ULift SimplexCategory : Type 1)
local notation "μ₀" T:max => DiscreteResolution.underlying (CommRingCat.of T)
local notation "D" T:max => degreeZero (CommRingCat.of T)
local notation "Ex" => (ModuleCat.extendScalars φ : (ModuleCat R : Type 1) ⥤ (ModuleCat S : Type 1))
local notation "E" => Functor.mapHomologicalComplex (ModuleCat.extendScalars φ) (ComplexShape.up ℤ)
local notation "AC" T:max => affineCochains T ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat T : Type 1)
local notation "κ" T:max => (Functor.const Δ : (CommAlgCat T : Type 1) ⥤ Δ ⥤ (CommAlgCat T : Type 1))
local notation "V" T:max A:max => Functor.obj (μ₀ T) A

variable {A : CommAlgCat.{0} R} {B : CommAlgCat.{0} S}
    (l : (ModuleCat.extendScalars.{0,0,0} φ).obj ((DiscreteResolution.underlying (CommRingCat.of R)).obj A) ⟶
      (DiscreteResolution.underlying (CommRingCat.of S)).obj B)

@[expose] def constantLinear :
    ((κ R).obj A ⋙ μ₀ R) ⋙ Ex ⟶ (κ S).obj B ⋙ μ₀ S where
  app _ := l
  naturality _ _ _ := by
    change (Ex).map ((μ₀ R).map (𝟙 A)) ≫ l = l ≫ (μ₀ S).map (𝟙 B)
    simp only [CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id]

theorem insertion_term :
    (Ex).map (insertTerm A).hom ≫ (terms (Ex) (constantLinear φ l)).f 0 =
      l ≫ (insertTerm B).hom :=
  terms_f (Ex) (constantLinear φ l) (ComplexShape.embeddingUpNat_f 0)

theorem from_extended_single {T : ModuleCat.{0} R}
    {M : CochainComplex (ModuleCat.{0} S) ℤ}
    {f g : (E).obj ((D R).obj T) ⟶ M} (h : f.f 0 = g.f 0) : f = g := by
  apply (cancel_epi (pureZero (R := CommRingCat.of R) (S := CommRingCat.of S) φ T).inv).mp
  apply from_single_hom_ext (j := (0 : ℤ)) (A := (Ex).obj T)
  rw [comp_f, comp_f, h]

theorem insertion :
    (E).map (insertAlgebra A) ≫ terms (Ex) (constantLinear φ l) =
      ((pureZero (R := CommRingCat.of R) (S := CommRingCat.of S) φ (V R A)).hom ≫ (D S).map l) ≫ insertAlgebra B := by
  apply from_extended_single φ (T := V R A)
  change (Ex).map ((insertAlgebra A).f 0) ≫ (terms (Ex) (constantLinear φ l)).f 0 =
    ((pureZero (R := CommRingCat.of R) (S := CommRingCat.of S) φ (V R A)).hom.f 0 ≫
      ((D S).map l).f 0) ≫ (insertAlgebra B).f 0
  have e := Functor.mapHomologicalComplexSingleIso_hom_f_self
    (c := ComplexShape.up ℤ) (Ex) 0 (V R A)
  change (pureZero (R := CommRingCat.of R) (S := CommRingCat.of S) φ (V R A)).hom.f 0 = (Ex).map (𝟙 _) ≫ 𝟙 _ at e
  erw [CategoryTheory.Functor.map_id, Category.comp_id] at e
  erw [e, Category.id_comp, insert_zero B, single_map_f_self]
  rw [insert_zero]
  change (Ex).map (𝟙 (V R A) ≫ (insertTerm A).hom) ≫ (terms (Ex) (constantLinear φ l)).f 0 =
    (𝟙 _ ≫ l ≫ 𝟙 _) ≫ 𝟙 (V S B) ≫ (insertTerm B).hom
  simp only [Category.id_comp, Category.comp_id]
  exact insertion_term φ l

end Insertion

/-! ## The ordinary tensor map on constant reindexings -/

section Row

open CategoryTheory SSet SSet.HomotopyCategory Opposite TauCeti
open MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open CAlgEndpoint SectionLimit AlgebraTotalization DiscreteResolution Holim.OrdinalResolution
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard CategoryTheory.uliftCategory

open AlgebraScalar Masullo.ADIV.StringCobar Masullo.ADIV.PrimeComparison
open HomologicalComplex AlgebraicTopology
attribute [local instance] modAdditive
variable {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
local notation "Δ" => SimplexCategory
local notation "J" => (ULift SimplexCategory : Type 1)
local notation "μ₀" T:max => DiscreteResolution.underlying (CommRingCat.of T)
local notation "D" T:max => degreeZero (CommRingCat.of T)
local notation "Ex" => (ModuleCat.extendScalars φ : (ModuleCat R : Type 1) ⥤ (ModuleCat S : Type 1))
local notation "E" => Functor.mapHomologicalComplex (ModuleCat.extendScalars φ) (ComplexShape.up ℤ)
local notation "AC" T:max => affineCochains T ⋙ ComplexShape.embeddingUpNat.extendFunctor (ModuleCat T : Type 1)
local notation "κ" T:max => (Functor.const Δ : (CommAlgCat T : Type 1) ⥤ Δ ⥤ (CommAlgCat T : Type 1))
local notation "V" T:max A:max => Functor.obj (μ₀ T) A

variable (Z : SimplexCategory ⥤ CommAlgCat.{0} R) (W : SimplexCategory ⥤ CommAlgCat.{0} S)
local notation "Z₀" => deltaIndex ⋙ Z
local notation "W₀" => deltaIndex ⋙ W
local notation "src" => (Z₀) ⋙ κ R ⋙ AC R
local notation "tgt" => (W₀) ⋙ κ S ⋙ AC S
local notation "lin" => Z ⋙ μ₀ R ⋙ Ex
local notation "rs" => AlgebraScalar.reindex Z

theorem row_ac : constants ⋙ (rs) ⋙ AC R = src :=
  congrArg (fun F => F ⋙ (AC R)) (const_reindex Z)

theorem component_transport {F : J ⥤ Δ ⥤ CommAlgCat.{0} R}
    {G : J ⥤ Δ ⥤ CommAlgCat.{0} S} (i : F = (Z₀) ⋙ κ R) (j : G = (W₀) ⋙ κ S)
    (e : lin ≅ W ⋙ μ₀ S) (u : F ⋙ AC R ⋙ E ⟶ G ⋙ AC S)
    (a : ∀ x : J, (F.obj x ⋙ μ₀ R) ⋙ Ex ⟶ G.obj x ⋙ μ₀ S)
    (k : ∀ x, u.app x = terms (Ex) (a x))
    (h : ∀ x n, eqToHom (congrArg (fun T => (Ex).obj (V R (Functor.obj (Functor.obj T x) n))) i.symm) ≫
      (a x).app n ≫ eqToHom (congrArg (fun T => V S (Functor.obj (Functor.obj T x) n)) j) = e.hom.app x.down) :
    ∃ f : (src) ⋙ E ⟶ tgt, Arrow.mk f = Arrow.mk u ∧
      ∀ x, f.app x = terms (Ex) (constantLinear φ (A := Z.obj x.down)
        (B := W.obj x.down) (e.hom.app x.down)) := by
  subst F G
  refine ⟨u, rfl, fun x => ?_⟩
  have he : a x = constantLinear φ (A := Z.obj x.down)
      (B := W.obj x.down) (e.hom.app x.down) :=
    NatTrans.ext (funext fun n => by
      have hn := h x n
      erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at hn
      exact hn)
  exact (k x).trans (congrArg (terms (Ex)) he)

theorem row_exists (e : lin ≅ W ⋙ μ₀ S) :
    ∃ f : (src) ⋙ E ⟶ tgt,
      Arrow.mk f = Arrow.mk (Functor.whiskerLeft constants (reindexIso φ Z W e).hom) ∧
      ∀ x, f.app x = terms (Ex) (constantLinear φ (A := Z.obj x.down)
        (B := W.obj x.down) (e.hom.app x.down)) := by
  refine component_transport φ Z W (const_reindex Z) (const_reindex W) e
    (Functor.whiskerLeft constants (reindexIso φ Z W e).hom)
    (fun x => Functor.whiskerLeft (constants.obj x).down e.hom) (fun x => by rfl) ?_
  intro x n
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- The ordinary tensor map on the constant rows, with the endpoints
identified with the constant cosimplicial algebras. -/
@[expose] def rowMap (e : lin ≅ W ⋙ μ₀ S) : (src) ⋙ E ⟶ tgt :=
  (row_exists φ Z W e).choose

theorem rowMap_app (e : lin ≅ W ⋙ μ₀ S) (x : J) :
    (rowMap φ Z W e).app x = terms (Ex) (constantLinear φ (A := Z.obj x.down)
      (B := W.obj x.down) (e.hom.app x.down)) :=
  (row_exists φ Z W e).choose_spec.2 x

local notation "pz" => pureZero (R := CommRingCat.of R) (S := CommRingCat.of S) φ
theorem pz_zero (M : ModuleCat.{0} R) : ((pz) M).hom.f 0 = 𝟙 ((Ex).obj M) := by
  have h := Functor.mapHomologicalComplexSingleIso_hom_f_self
    (c := ComplexShape.up ℤ) (Ex) 0 M
  change ((pz) M).hom.f 0 = (Ex).map (𝟙 M) ≫ 𝟙 ((Ex).obj M) at h
  erw [CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact h

@[expose] def zeroLinear (e : lin ≅ W ⋙ μ₀ S) :
    ((Z₀) ⋙ μ₀ R ⋙ D R) ⋙ E ⟶ (W₀) ⋙ μ₀ S ⋙ D S where
  app i := ((pz) (V R (Z.obj i.down))).hom ≫ (D S).map (e.hom.app i.down)
  naturality i j f := by
    apply from_extended_single φ (T := V R (Z.obj i.down))
    erw [comp_f, comp_f, comp_f, comp_f, pz_zero, pz_zero, Category.id_comp, Category.id_comp]
    exact e.hom.naturality (show i.down ⟶ j.down from f)

theorem row_insertion (e : lin ≅ W ⋙ μ₀ S) :
    Functor.whiskerRight (Functor.whiskerLeft (Z₀) (insertConstants R)) (E) ≫ rowMap φ Z W e =
      zeroLinear φ Z W e ≫ Functor.whiskerLeft (W₀) (insertConstants S) := by
  refine NatTrans.ext (funext fun x => ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, rowMap_app]
  exact insertion φ (A := Z.obj x.down) (B := W.obj x.down) (e.hom.app x.down)

end Row

end Masullo.Complete.EInfinity.CoherentNormalization
