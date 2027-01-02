module

public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_LocalizedGeometry
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_PrincipalFormalOpens_Site

/-!
# Augmentations to the diagram of principal formal opens

Paper: Complete Theorem I.3.5.3.1, pp. 102–103; BMS Proposition 9.14. Maps from a pro-étale object to
an open `|f| = 1` are unique. A functor on the principal formal opens with values in the pro-étale
site of `affineGeneric c E` which maps to the open `|f| = 1` for every `D(f)` therefore has a natural
augmentation to the diagram of these opens. No condition on the maps has to be checked.

* `proOpen_unique`: uniqueness of maps to the open `|f| = 1`.
* `basisAugmentation`, `modelAugmentation`: the augmentation over the affine generic fibre and over
  the generic fibre of the smooth affine model.
* `towerAugment`, `towerAugment_mem`: the augmentation of a tower, and when it is a covering.
* `overProjection_surjective`: the localized levels map onto the open `|f| = 1`.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.PrincipalOpens

open CategoryTheory CategoryTheory.Limits Opposite TauCeti TauCeti.AdicSpace Huber TopologicalSpace
open Analytification AnalyticSite AnalyticEtale ProEtale EnlargedKummer
open AOmega.GlobalComparison AOmega.FormalLeg LocalizedTower affineGeneric
open scoped TensorProduct NormedField Valued

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete
  Cyclo.closed Cyclo.extension Cyclo.nonunit Cyclo.adic

section Unique

/-- Maps from a pro-étale object to an open subspace are unique. -/
theorem proImmersion_unique {X : AdicSpace.{0}} (hX : X.IsLocallyNoetherianAnalytic)
    {W : AnalyticEtale X} (hW : PreAdicSpace.IsOpenImmersion W.π.hom)
    {P : AnalyticProEtale X hX} (a b : P ⟶ (ν_X X hX).obj W) : a = b := by
  have := AnalyticEtale.finiteLimits hX
  let t := (AnalyticEtale.baseIsTerminal hX).from W
  have : Mono t := ⟨fun x y _ => immersionUnique hW x y⟩
  have hm : Mono ((ν_X X hX).map t) := inferInstance
  have ht : IsTerminal ((ν_X X hX).obj (AnalyticEtale.base hX)) :=
    (AnalyticEtale.baseIsTerminal hX).isTerminalObj (ν_X X hX)
  exact (cancel_mono ((ν_X X hX).map t)).mp (ht.hom_ext _ _)

end Unique

variable {p : Nat.Primes} [hp : Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
  {E : smoothZ.FullSubcategory}

local notation "O" => 𝒪[Cyclo.C c]
local notation "ψ" => algebraMap O (O ⊗[ℤ] E.obj)
local notation "hX" => affineGeneric_isLocallyNoetherianAnalytic c E
local notation "hD" => rigid_analytic (smoothModel c E)
local notation "m" => Iso.hom (smoothModelRigidIso c E)
local notation "𝓑" => principalOpens ψ
local notation "Dₓ" => ProEtale.analyticData (affineGeneric c E) hX

section Diagram

/-- Maps from a pro-étale object to the open `|f| = 1` are unique. -/
theorem proOpen_unique {f : O ⊗[ℤ] E.obj} {P : AnalyticProEtale (affineGeneric c E) hX}
    (a b : P ⟶ (ν_X _ hX).obj (openObject c f)) : a = b :=
  proImmersion_unique hX (openObject_immersion c f) a b

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Proposition 9.14. A functor on the principal formal
opens with maps to the opens `|e b| = 1` is augmented to the diagram of these opens. Naturality is
automatic. -/
@[expose] def basisAugmentation (e : BasisOpens 𝓑 → O ⊗[ℤ] E.obj)
    (he : ∀ b, principalOpen ψ (e b) = b.open)
    (T : BasisOpens 𝓑 ⥤ AnalyticProEtale (affineGeneric c E) hX)
    (a : ∀ b, T.obj b ⟶ (ν_X _ hX).obj (openObject c (e b))) :
    T ⟶ equationDiagram c e he ⋙ ν_X _ hX where
  app := a
  naturality _ _ _ := proOpen_unique c _ _

theorem basisAugmentation_app (e : BasisOpens 𝓑 → O ⊗[ℤ] E.obj)
    (he : ∀ b, principalOpen ψ (e b) = b.open)
    (T : BasisOpens 𝓑 ⥤ AnalyticProEtale (affineGeneric c E) hX)
    (a : ∀ b, T.obj b ⟶ (ν_X _ hX).obj (openObject c (e b))) (b : BasisOpens 𝓑) :
    (basisAugmentation c e he T a).app b = a b := rfl

/-- Augmentations to the diagram of the opens `|e b| = 1` are unique. -/
theorem basisAugmentation_unique (e : BasisOpens 𝓑 → O ⊗[ℤ] E.obj)
    (he : ∀ b, principalOpen ψ (e b) = b.open)
    (T : BasisOpens 𝓑 ⥤ AnalyticProEtale (affineGeneric c E) hX)
    (a a' : T ⟶ equationDiagram c e he ⋙ ν_X _ hX) : a = a' :=
  NatTrans.ext (funext fun _ => proOpen_unique c _ _)

/-- Paper: Complete Theorem I.3.5.3.1, p. 102; BMS Proposition 9.14. The augmentation over the generic
fibre of the smooth affine model. Its target is the diagram on which `principalSections` is computed.
-/
@[expose] def modelAugmentation (e : BasisOpens 𝓑 → O ⊗[ℤ] E.obj)
    (he : ∀ b, principalOpen ψ (e b) = b.open)
    (T : BasisOpens 𝓑 ⥤ AnalyticProEtale (affineGeneric c E) hX)
    (a : ∀ b, T.obj b ⟶ (ν_X _ hX).obj (openObject c (e b))) :
    T ⋙ proChange m hX hD ⟶ basisInclusion 𝓑 ⋙ ν_formal (smoothModel c E) :=
  Functor.whiskerRight (basisAugmentation c e he T a) (proChange m hX hD) ≫ (basisProIso c e he).hom

theorem modelAugmentation_app (e : BasisOpens 𝓑 → O ⊗[ℤ] E.obj)
    (he : ∀ b, principalOpen ψ (e b) = b.open)
    (T : BasisOpens 𝓑 ⥤ AnalyticProEtale (affineGeneric c E) hX)
    (a : ∀ b, T.obj b ⟶ (ν_X _ hX).obj (openObject c (e b))) (b : BasisOpens 𝓑)
    (i : principalFormal c (e b) ⟶ b.obj) : (modelAugmentation c e he T a).app b =
      (proChange m hX hD).map (a b) ≫ (modelProIso c (e b)).hom ≫
        (ν_formal (smoothModel c E)).map i :=
  congrArg (_ ≫ ·) (basisProIso_app c e he b i)

end Diagram

section Tower

/-- The augmentation of the pro-object of a tower whose level zero maps to the open `|f| = 1`. -/
@[expose] def towerAugment {f : O ⊗[ℤ] E.obj} (V : ℕᵒᵖ ⥤ AnalyticEtale (affineGeneric c E))
    (h : ∀ n, (Dₓ).transition (V.map (homOfLE (Nat.le_succ n)).op))
    (a : V.obj (op 0) ⟶ openObject c f) :
    ofTower Dₓ V (sequence_transitions Dₓ V h) ⟶ (ν_X _ hX).obj (openObject c f) :=
  sequenceProjection Dₓ V h ≫ (ν_X _ hX).map a

/-- The augmentation is a pro-étale covering if level zero maps onto the open `|f| = 1`. -/
theorem towerAugment_mem {f : O ⊗[ℤ] E.obj} (V : ℕᵒᵖ ⥤ AnalyticEtale (affineGeneric c E))
    (h : ∀ n, (Dₓ).transition (V.map (homOfLE (Nat.le_succ n)).op))
    (a : V.obj (op 0) ⟶ openObject c f)
    (ha : Function.Surjective ((toAdic _).map a).hom.base) :
    Sieve.generate (Presieve.singleton (towerAugment c V h a)) ∈
      ProEtale.analyticTopology (affineGeneric c E) hX ((ν_X _ hX).obj (openObject c f)) := by
  have := AnalyticEtale.finiteLimits hX
  exact sequence_cover_base Dₓ V h a (AnalyticEtale.etale_map hX _) ((Data.covering_iff _ _).mpr ha)

end Tower

section Levels

/-- Paper: Complete Theorem I.3.5.3.1, p. 102. Every localized level maps onto the open `|f| = 1`. This
includes the empty principal open. -/
theorem overProjection_surjective (F : VerySmallFrame E.obj) (f : O ⊗[ℤ] E.obj) (n : ℕ) :
    Function.Surjective ((toAdic _).map (overProjection c F f n)).hom.base := by
  intro x
  obtain ⟨y, hy⟩ := (frameModel c F n).π_surj (frameMap_faithfullyFlat c F n)
    ((openInclusion c f).hom.base x)
  obtain ⟨z, hz, -⟩ := exists_pullback_point (towerSquare c F f n) (openFibre_noetherian c f)
    ((frameTower c F).obj (op n)).etale x y hy.symm
  exact ⟨z, hz⟩

end Levels

end Masullo.Foundations.PrismaticSite.AOmega.PrincipalOpens
