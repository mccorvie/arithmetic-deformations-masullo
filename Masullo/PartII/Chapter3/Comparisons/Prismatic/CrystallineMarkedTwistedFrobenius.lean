module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineMarkedTransport
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineConeIdentification
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineTestEvaluation
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineProjectionFrobenius_Restriction
import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.SiteSquare

/-!
# Frobenius on the twisted test model
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.MarkedDescent.StringMaps

open CategoryTheory AlgebraicGeometry Opposite DerivedCategory HomologicalComplex TauCeti
open Masullo.Foundations.PrismaticSite SectionModels Masullo.Roos
open _root_.Masullo.ADIV.PrimeComparison.CechCochains
open Prismatic CrystallineFlatAlgebra CrystallineTower CrystallineTower.Marked
attribute [local instance] HasDerivedCategory.standard

universe u
local notation "emb" => ComplexShape.embeddingUpNat
local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℕ)

section
variable {I : Type u} [SmallCategory I] {l : ℕ} [Fact l.Prime]
  {P : BP.{u} l} {Y : PadicFormalTarget P}
  {D : I ⥤ CommAlgCat.{u} P.obj.carrier}
  (V : I ⥤ (Site P Y)ᵒᵖ) (e : V ⋙ deltaRings P Y ≅ D)

local notation "R" => P.obj.carrier
local notation "σ" => DeltaRing.frobenius l R
local notation "U" => ModuleCat.restrictScalars σ

private theorem read_phi
    (a : D ⋙ forgetMod R ⟶ (D ⋙ forgetMod R) ⋙ U)
    (h : ∀ (i : I) (x : (V ⋙ deltaRings P Y).obj i),
      (e.hom.app i).hom (testPhi (V.obj i) x) = (a.app i).hom ((e.hom.app i).hom x)) :
    read V e ≫ values σ a =
      sectionFrobC P Y ≫ (mc (ModuleCat.restrictScalars.{u+1} σ)).map (read V e) := by
  apply HomologicalComplex.hom_ext
  intro n
  refine ModuleCat.hom_ext (LinearMap.ext fun x => congrArg ULift.up ?_)
  funext s
  exact (h (s.obj (Fin.last n)) (x (s ⋙ V)).down).symm

theorem restrict_phi
    (a : D ⋙ forgetMod R ⟶ (D ⋙ forgetMod R) ⋙ U)
    (h : ∀ (i : I) (x : (V ⋙ deltaRings P Y).obj i),
      (e.hom.app i).hom (testPhi (V.obj i) x) = (a.app i).hom ((e.hom.app i).hom x)) :
    restrict V e ≫ transport σ a = deltaFrob P Y ≫
        (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map (restrict V e) := by
  have hf : (roosToDelta P Y).hom ≫ deltaFrob P Y =
      act (ModuleCat.restrictScalars.{u+1} σ) (sectionFrobC P Y) ≫
        (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory.map (roosToDelta P Y).hom := by
    rw [roosToDelta_hom]
    exact sectionFrobC_deltaFrob P Y
  apply (cancel_epi (roosToDelta P Y).hom).mp
  erw [← Category.assoc _ (deltaFrob P Y), hf, Category.assoc (act _ _),
    ← Functor.map_comp, restrict, Iso.hom_inv_id_assoc, Category.assoc,
    Iso.hom_inv_id_assoc, transport, SiteSquare.act_pre, SiteSquare.act_post, read_phi V e a h]

/-- The intrinsic Frobenius written over an identified endomorphism of the
coefficient ring. The transport is along equality of ring homomorphisms. -/
@[expose] def action (P : BP.{u} l) (Y : PadicFormalTarget P)
    (τ : P.obj.carrier →+* P.obj.carrier)
    (h : DeltaRing.frobenius l P.obj.carrier = τ) :
    RGammaDelta P Y ⟶ (ModuleCat.restrictScalars.{u+1} τ).mapDerivedCategory.obj (RGammaDelta P Y) :=
  h ▸ deltaFrob P Y

theorem restrict_action (τ : R →+* R) (he : σ = τ)
    (a : D ⋙ forgetMod R ⟶ (D ⋙ forgetMod R) ⋙ ModuleCat.restrictScalars τ)
    (h : ∀ (i : I) (x : (V ⋙ deltaRings P Y).obj i),
      (e.hom.app i).hom (testPhi (V.obj i) x) = (a.app i).hom ((e.hom.app i).hom x)) :
    restrict V e ≫ transport τ a = action P Y τ he ≫
        (ModuleCat.restrictScalars.{u+1} τ).mapDerivedCategory.map (restrict V e) := by
  subst τ
  exact restrict_phi V e a h

end

variable {A : Type u} [CommRing A] {G : GlobalPrism A}
  {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
  {p : Nat.Primes} [Fact p.val.Prime] {N : Normalization G}

local notation "𝐐" => crystallineBP p N
local notation "Y" => MarkedFamily.twistedTarget f p N
local notation "τ" => basePhi p N

theorem crystalline_phi (p : Nat.Primes) [Fact p.val.Prime] (N : Normalization G) :
    DeltaRing.frobenius p.val (crystallineBP p N).obj.carrier = basePhi p N := by
  apply RingHom.ext
  intro x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h := prism_frob_square (crystallineProjection p N)
  rw [completedBP_frobenius p N] at h
  exact (DFunLike.congr_fun h b).symm.trans (basePhi_mk p N b).symm

variable [Smooth f] (M : MarkedFamily p N f)
local notation "r" => restrict M.twistedTests M.twistedTestsIso

theorem twisted_phi :
    (r) ≫ transport τ M.fibreModulePhi =
      action 𝐐 Y τ (crystalline_phi p N) ≫ (ModuleCat.restrictScalars.{u+1} τ).mapDerivedCategory.map (r) := by
  refine restrict_action M.twistedTests M.twistedTestsIso τ (crystalline_phi p N)
    M.fibreModulePhi (fun i x => ?_)
  exact (M.twistedTestsIso_phi i x).trans (M.fibreModulePhi_apply i _).symm

/-- Paper: Complete II.3.8.2.1, p. 208. On the full twisted chart resolution,
the lifted test comparison intertwines the specified action on the fibres
with the intrinsic prismatic Frobenius. -/
theorem twisted_model_phi (K : InjectiveResolution M.fibreModules) :
    ((r) ≫ (model K).hom) ≫ largeProjection τ M.fibreModulePhi K K =
      action 𝐐 Y τ (crystalline_phi p N) ≫
        (ModuleCat.restrictScalars.{u+1} τ).mapDerivedCategory.map ((r) ≫ (model K).hom) := by
  erw [Category.assoc, model_projection, ← Category.assoc, twisted_phi, Category.assoc,
    ← Functor.map_comp]

end Masullo.ADIV.PrimeComparison.MarkedDescent.StringMaps
