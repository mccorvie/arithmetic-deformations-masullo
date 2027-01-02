module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorSchemeAnalytic

/-!
# Specialization of the ambient analytic rows

Paper: Complete I.3.5.3.2, pp. 103–104. On the rigid fibre of the chosen
model the analytic diagram is the image of the formal opens under ν.
The inverse of the sections comparison and the unit of sheafification
are compatible with both changes of model and changes of index.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Ambient

open CategoryTheory DerivedCategory Opposite
open Masullo.Complete.EInfinity Stacks.DerivedFunctor
open FixedCech ConstantsArrow CoverRows PullbackClosure ProperPullback FormalLeg
open TauCeti.AdicSpace ProEtale TauCeti GlobalComparison AnalyticSite Analytification AnalyticEtale
open DirectComparison.Refinement PullbackFinal PrincipalOpens ConstantsAssembly
open FormalLeg.PushComposition PointwiseEta
open scoped NormedField Valued
attribute [local instance 10000] directSheafify
attribute [local instance] HasDerivedCategory.standard pushModuleGrothendieck towerLimitAdditive
attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

open AlgebraicGeometry (Scheme Spec)
variable {l : Nat.Primes} [Fact l.val.Prime] (c : Cyclo l)
  {Y Z : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[c.C])}
  {q : Z ⟶ Spec (CommRingCat.of 𝒪[c.C])}
  (D : ModelCover p) (E : ModelCover q)
  [AlgebraicGeometry.IsSeparated p] [AlgebraicGeometry.IsSeparated q]
  (f : Y ⟶ Z)
  {I I₂ : Type} [SmallCategory I] [SmallCategory I₂]

local notation "A" => (ULift (Ainf c) : Type 1)
local notation "μ" => periodMu c
local notation "J₀" => formalZariski q
local notation "K" => formalZariski p
local notation "L" => ProEtale.analyticTopology (ModelCover.rigid E) (rigid_analytic E)
local notation "P" => formalPeriodComplex c E
local notation "Q₁" => Functor.obj (RνFormal A E) P
local notation "Q₂" => Functor.obj (RνFormal A D) (formalPeriodComplex c D)
local notation "η" => sheafifiedEta J₀ A μ
local notation "ρ" k:max => Functor.obj (Functor.whiskeringLeft _ _ (ModuleCat A : Type 2)) k
local notation "ind" k:max => Functor.mapDerivedCategory (ρ k)

/-- The analytic space with the actual structural constants. -/
@[expose] def rigid : Space c := ⟨E.rigid, rigid_analytic E, Specialization.scalars E⟩

/-- The geometric change between the rigid fibres. -/
@[expose] def rigidMap (hf : f ≫ q = p) : Map c (rigid c E) (rigid c D) :=
  ⟨formalMap D E f hf, formalMap_scalars c D E f hf⟩

/-- Sections on the formal side before the identification with formal AΩ. -/
@[expose] def etaRows (t : I ⥤ (FormalOpens (formalSpace q))ᵒᵖ) :=
  (sectionsOn A J₀ t).obj ((η).obj Q₁)

/-- Passage from sections on the analytic images to sheafified décalage. -/
@[expose] def transfer (t : I ⥤ (FormalOpens (formalSpace q))ᵒᵖ) :
    (derived μ I).obj ((sectionsOn A L (t ⋙ (ν_formal E).op)).obj P) ⟶ etaRows c E t :=
  (derived μ I).map (pushRows J₀ L A (ν_formal E) t P).inv ≫ siteUnit μ J₀ t Q₁

theorem transfer_iso (t : I ⥤ (FormalOpens (formalSpace q))ᵒᵖ)
    (h : IsIso (siteUnit μ J₀ t Q₁)) : IsIso (transfer c E t) :=
  IsIso.comp_isIso' ((derived μ I).mapIso (pushRows J₀ L A (ν_formal E) t P).symm).isIso_hom h

private theorem invert_square {C : Type*} [Category* C] {a b d e : C}
    (i : a ≅ b) (j : d ≅ e) {u : b ⟶ e} {v : a ⟶ d}
    (h : i.hom ≫ u = v ≫ j.hom) : u ≫ j.inv = i.inv ≫ v := by
  rw [Iso.eq_inv_comp, ← Category.assoc, h, Category.assoc, j.hom_inv_id, Category.comp_id]

theorem transfer_refine (k : I₂ ⥤ I)
    (t : I ⥤ (FormalOpens (formalSpace q))ᵒᵖ) (u : I₂ ⥤ (FormalOpens (formalSpace q))ᵒᵖ)
    (s : k ⋙ t ⟶ u) :
    (PointwiseEta.reindex μ k).hom.app ((sectionsOn A L (t ⋙ (ν_formal E).op)).obj P) ≫
        (derived μ I₂).map (refineRows A L k _ _ (refineImage (ν_formal E) k t u s) P) ≫
          transfer c E u =
      (ind k).map (transfer c E t) ≫ refineRows A J₀ k t u s ((η).obj Q₁) := by
  have h := pushRows_refine (J := formalZariski q) (ν_formal E) k t u s P
  have e := invert_square ((ind k).mapIso (pushRows J₀ L A (ν_formal E) t P)) _ h
  have hidx := (PointwiseEta.reindex μ k).hom.naturality (pushRows J₀ L A (ν_formal E) t P).inv
  dsimp only [Functor.comp_obj, Functor.comp_map] at hidx
  have hs := siteUnit_refinement μ J₀ t k u s Q₁
  unfold transfer
  erw [← Category.assoc ((derived μ I₂).map _), ← (derived μ I₂).map_comp, e,
    (derived μ I₂).map_comp, Category.assoc ((derived μ I₂).map _), ← Category.assoc, ← hidx,
    Category.assoc, hs, (ind k).map_comp ((derived μ I).map _) (siteUnit μ J₀ t Q₁)]
  exact (Category.assoc _ _ _).symm

local notation "s₁" => Specialization.scalars E
local notation "s₂" => Specialization.scalars D

/-- The map of analytic opens induced by the specialization square. -/
@[expose] def images (hf : f ≫ q = p) (t : I ⥤ (FormalOpens (formalSpace q))ᵒᵖ)
    (u : I ⥤ (FormalOpens (formalSpace p))ᵒᵖ)
    (s : t ⋙ (formalOpenMap f hf).op ⟶ u) :=
  imageArrow (ν_formal E) (proChange (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D))
    (formalOpenMap f hf) (ν_formal D) (formalMap_νChange D E f hf).symm t u s

/-- Transfer across the square with the named coefficient morphism. -/
@[expose] def etaAlong (hf : f ≫ q = p) (t : I ⥤ (FormalOpens (formalSpace q))ᵒᵖ)
    (u : I ⥤ (FormalOpens (formalSpace p))ᵒᵖ)
    (s : t ⋙ (formalOpenMap f hf).op ⟶ u) : etaRows c E t ⟶ etaRows c D u :=
  PointwiseEta.sectionsAcross J₀ K (formalOpenMap f hf) t u s
    ((η).map (beforeEtaPush c D E f hf) ≫
      (sheafifiedEtaPush J₀ K A μ (formalOpenMap f hf)).app Q₂)

theorem transfer_change (hf : f ≫ q = p) (t : I ⥤ (FormalOpens (formalSpace q))ᵒᵖ)
    (u : I ⥤ (FormalOpens (formalSpace p))ᵒᵖ) (s : t ⋙ (formalOpenMap f hf).op ⟶ u) :
    (derived μ I).map (periodAcross c (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D)
        s₁ s₂ (formalMap_scalars c D E f hf) _ _ (images c D E f hf t u s)) ≫ transfer c D u =
      transfer c E t ≫ etaAlong c D E f hf t u s := by
  have h := formalPushRows c D E f hf t u s
  have ha : formalPeriodComplex_pullback c D E f hf =
      completionAcross (proChange (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D))
        (wittModuleChange c (formalMap D E f hf) (rigid_analytic E) (rigid_analytic D)
          s₁ s₂ (formalMap_scalars c D E f hf)) l.val := by
    rw [formalPeriodComplex_pullback_eq, formal_witt_module]
    rfl
  rw [ha] at h
  have e := invert_square _ _ h
  have he := siteUnit_across μ J₀ K (formalOpenMap f hf) t u s (beforeEtaPush c D E f hf)
  unfold transfer etaAlong
  erw [← Category.assoc, ← Functor.map_comp, e, Functor.map_comp, Category.assoc, he]
  exact (Category.assoc _ _ _).symm

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Ambient
