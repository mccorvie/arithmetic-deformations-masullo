module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralIndex
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesGeneralResolved
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericNaturalSections

/-!
# Recovery of the punctured coefficient resolution on the perfected presentation
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.NearbyAssembly

open CategoryTheory Category Limits Opposite TauCeti
open Masullo.ADIV.PrimeComparison Masullo.ADIV.PrimeComparison.PrismaticPoints

universe u

variable {p : Nat.Primes} [Fact p.val.Prime] {P : BP.{u} p.val}

local notation "A" => P.obj.carrier
local notation "J" => P.obj.prism.ideal


namespace PerfectChart

open Simplicial AlgebraicTopology HomologicalComplex CochainComplex
open ComplexShape (embeddingUpNat)
open Masullo.ADIV.Interpolation Masullo.ADIV.Interpolation.NearbyCycles Descent
open NearbyLaurent NearbyCech NearbyRoof

attribute [local instance] HasDerivedCategory.standard

variable {X : PadicFormalTarget P} {R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}
    (x : target P R ⟶ X) (o : P.obj.prism.Orientation) (D : RelativeCech p R)

local notation "V" => affineModel x
local notation "𝒫" => ObjectProperty.FullSubcategory (Reflection.tests p R)
local notation "S" => Coherent.chart D ⋙ Reflection.reflect (p := p) R o.ideal_eq

open ArcTopology WithInitial
local notation "𝒲" => WithInitial (𝒫)ᵒᵖᵒᵖ
local notation "T" => FixedRecovery.simplices o.ideal_eq D

attribute [local instance] sheafify_large resolutions_large

variable (H : Sheaf (familyTopology.{u} p.val) AddCommGrpCat.{u+1})

local notation "B₀" => rings p R ⋙ H.obj
local notation "B₁" => WithInitial.incl ⋙ (B₀)
local notation "G" => toSingle.obj H
local notation "π₀" => GenericNatural.family P.obj.prism R

private theorem limit_star {C : Type*} [Category* C] {B : Type*} [Category* B]
    (F : WithInitial C ⥤ B) [HasLimit (WithInitial.incl ⋙ F)]
    (e : F.obj WithInitial.star ≅ limit (WithInitial.incl ⋙ F))
    (h : ∀ j : C, e.hom ≫ limit.π _ j = F.map (homTo j)) :
    Nonempty (IsLimit (Star.cone F)) := by
  refine ⟨IsLimit.ofIsoLimit (limit.isLimit _) (Cone.ext e ?_).symm⟩
  exact fun i => (h i).symm

theorem target_injective (hp : DeltaRing.IsPerfect p.val A) [Injective H] :
    Injective (B₀) := by
  have hi := single_injective H
  let M := (MarkedCover.pull P.obj.prism R hp.bijective).obj (G)
  have hj : Injective M := inferInstanceAs (Injective ((MarkedCover.pull P.obj.prism R hp.bijective).obj (G)))
  have hk := (sheafificationAdjunction (LiftConstants.testTopology p R)
    AddCommGrpCat.{u+1}).map_injective M hj
  have hf := GenericNatural.family_iso P.obj.prism R hp.bijective (G)
  obtain ⟨h⟩ := limit_star (B₀) (@asIso _ _ _ _ _ hf)
    (GenericNatural.family_pi P.obj.prism R hp.bijective (G))
  exact Star.injective h hk

private theorem quasi_projection {B : Type*} [Category* B] [Abelian B]
    {Z Y : B} (e : Z ≅ Y) {K : CochainComplex B ℕ}
    (g : (CochainComplex.single₀ B).obj Z ⟶ K)
    (h : QuasiIso ((CochainComplex.single₀ B).map e.inv ≫ g)) :
    QuasiIso ((singleExt B).inv.app Z ≫ extendMap g embeddingUpNat) := by
  have hg := quasiIso_of_comp_left ((CochainComplex.single₀ B).map e.inv) g
  have := (quasiIso_extendMap_iff g embeddingUpNat).mpr hg
  infer_instance

theorem target_row (hp : DeltaRing.IsPerfect p.val A) [Injective H] :
    QuasiIso ((Total.sectionMap (Star.augment (T)) AddCommGrpCat.{u+1}).app (B₀)) := by
  have hi := single_injective H
  let M := (MarkedCover.pull P.obj.prism R hp.bijective).obj (G)
  have hj : Injective M := inferInstanceAs (Injective ((MarkedCover.pull P.obj.prism R hp.bijective).obj (G)))
  have hk := FixedRecovery.injective M
  have hf := GenericNatural.family_iso P.obj.prism R hp.bijective (G)
  let e : (B₀).obj WithInitial.star ≅ limit M.obj := @asIso _ _ _ _ _ hf
  let K := (alternatingCofaceMapComplex AddCommGrpCat.{u+1}).obj ((T) ⋙ M.obj)
  let g := (fromSingle₀Equiv K ((B₀).obj WithInitial.star)).symm
    ⟨(B₀).map ((Star.augment (T)).app ⦋0⦌), Total.section_closed (Star.augment (T)) (B₀)⟩
  refine quasi_projection e g (FixedRecovery.row o.ideal_eq D M.obj _ ?_)
  have h : g.f 0 = e.hom ≫ limit.π M.obj ((T).obj ⦋0⦌) :=
    (fromSingle₀Equiv_symm_apply_f_zero _ _).trans
      (GenericNatural.family_pi P.obj.prism R hp.bijective (G) ((T).obj ⦋0⦌)).symm
  change e.inv ≫ g.f 0 = _
  rw [h]
  exact e.inv_hom_id_assoc _

end PerfectChart


end Masullo.Foundations.PrismaticSite.NearbyAssembly
