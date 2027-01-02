module

public import Masullo.PartII.Chapter3.PrimewiseComparisonStructure_ChartStringsAdjoint

/-!
# The marked replacement as cochains on strings

Complete, Theorem II.3.7.1.2, p. 202 (setup). The complex of the cosimplicial replacement of a
diagram of algebras is the complex of cochains on strings with values in the underlying modules
(`algebraTotal`). For the diagram of marked charts this identifies `K_p`, over the completed base,
with cochains on strings of charts (`markedTotal`), compatibly with the projections to the marked
rings and with étale restriction.
-/

public section
noncomputable section

namespace Masullo.ADIV.StringCobar

open CategoryTheory CategoryTheory.Limits
open Masullo.ADIV.PrimewiseComparisonUncompleted CompletedSupplements
attribute [local instance] HasDerivedCategory.standard

universe u

section Algebras

variable {S B : Type u} [CommRing S] [CommRing B] (ψ : S →+* B)
  {L L' : Type (u + 1)} [Category.{u} L] [Category.{u} L'] (T : L ⥤ CommAlgCat.{u} B)
  (T' : L' ⥤ CommAlgCat.{u} B)

local notation "U" => (forget₂ (CommAlgCat B) (AlgCat B) ⋙ forget₂ (AlgCat B) (ModuleCat B))

/-- The modules underlying a diagram of algebras, in the next universe and over `S`. -/
@[expose] def algebraModules : L ⥤ ModuleCat.{u + 1} S :=
  T ⋙ (modules B ⋙ ModuleCat.uliftFunctor.{u + 1, u} B) ⋙ ModuleCat.restrictScalars.{u + 1} ψ

/-- Cochains on strings with values in the modules of a diagram of algebras are the cosimplicial
replacement of the diagram. -/
@[expose] def algebraStrings : chartStrings (algebraModules ψ T) ≅
    (replacement T ⋙ U) ⋙ ModuleCat.restrictScalars.{u + 1} ψ :=
  NatIso.ofComponents (fun a =>
    { hom := ModuleCat.ofHom (X := (chartStrings (algebraModules ψ T)).obj a)
        (Y := ((replacement T ⋙ U) ⋙ ModuleCat.restrictScalars.{u + 1} ψ).obj a)
        { toFun := fun x s => (x s).down
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      inv := ModuleCat.ofHom (X := ((replacement T ⋙ U) ⋙ ModuleCat.restrictScalars.{u + 1} ψ).obj a)
        (Y := (chartStrings (algebraModules ψ T)).obj a)
        { toFun := fun y s => ULift.up (y s)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }) fun _ => rfl

/-- The complex of the cosimplicial replacement, with scalars restricted to `S`. -/
@[expose] def algebraTotal : (stringTotal S).obj (chartStrings (algebraModules ψ T)) ≅
    (ModuleCat.restrictScalars.{u + 1} ψ).mapDerivedCategory.obj ((total B).obj (replacement T)) :=
  (stringTotal S).mapIso (algebraStrings ψ T) ≪≫
    realizeIso (ModuleCat.restrictScalars.{u + 1} ψ) (replacement T ⋙ U)

/-- The value of a cochain at a vertex. -/
@[expose] def algebraVertex (i : L) : (replacement T ⋙ U).obj (.mk 0) ⟶
    (modules B ⋙ ModuleCat.uliftFunctor.{u + 1, u} B).obj (T.obj i) :=
  ModuleCat.ofHom (X := (replacement T ⋙ U).obj (.mk 0))
    (Y := (modules B ⋙ ModuleCat.uliftFunctor.{u + 1, u} B).obj (T.obj i))
    { toFun := fun x => ULift.up (x ((Functor.const (Fin 1)).obj i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The comparison `algebraTotal` commutes with the projections to a vertex. -/
theorem algebraTotal_vertex (i : L) :
    (algebraTotal ψ T).hom ≫ (ModuleCat.restrictScalars.{u + 1} ψ).mapDerivedCategory.map
        (totalProjection (replacement T) (algebraVertex T i)) ≫
      ((ModuleCat.restrictScalars.{u + 1} ψ).mapDerivedCategorySingleFunctor 0).hom.app _ =
        stringVertex (algebraModules ψ T) i := by
  have h := realizeIso_projection ψ (replacement T ⋙ U) (algebraVertex T i)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
  exact (projection_pre ((AlgebraicTopology.alternatingCofaceMapComplex _).map
    (algebraStrings ψ T).hom) _).trans rfl

variable {T T'}

/-- The comparison `algebraTotal` commutes with restriction of strings. -/
theorem algebraTotal_pull (v : L' ⥤ L) (r : replacement T ⟶ replacement T')
    (a : v ⋙ algebraModules ψ T ⟶ algebraModules ψ T')
    (h : ∀ (n : SimplexCategory) (x : ∀ s : Fin (n.len + 1) ⥤ L, T.obj (s.obj (Fin.last n.len)))
      (s : Fin (n.len + 1) ⥤ L'), (r.app n).hom x s =
        ((a.app (s.obj (Fin.last n.len))).hom (ULift.up (x (s ⋙ v)) :
          (v ⋙ algebraModules ψ T).obj (s.obj (Fin.last n.len)))).down) :
    (algebraTotal ψ T).hom ≫
        (ModuleCat.restrictScalars.{u + 1} ψ).mapDerivedCategory.map ((total B).map r) =
      (stringTotal S).map (stringPull v a) ≫ (algebraTotal ψ T').hom := by
  let r' : replacement T ⋙ U ⟶ replacement T' ⋙ U := Functor.whiskerRight r U
  have h₁ := realizeIso_naturality (ModuleCat.restrictScalars.{u + 1} ψ) r'
  have h₂ : stringPull v a ≫ (algebraStrings ψ T').hom =
      (algebraStrings ψ T).hom ≫ Functor.whiskerRight r' (ModuleCat.restrictScalars.{u + 1} ψ) := by
    refine NatTrans.ext (funext fun n => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
    exact funext fun s => (h n (fun s => (x s).down) s).symm
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁.symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine congrArg (· ≫ _) (((stringTotal S).map_comp _ _).symm.trans ?_)
  exact (congrArg (stringTotal S).map h₂.symm).trans ((stringTotal S).map_comp _ _)

end Algebras

end Masullo.ADIV.StringCobar

namespace Masullo.ADIV.PrimewiseComparisonUncompleted

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.EtaleRestriction
open CompletedSupplements PrimeComparison UncompletedSiteCompletion UncompletedProper StringCobar
attribute [local instance] HasDerivedCategory.standard

universe u

section Target

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} {X Y : Scheme.{u}}
  (π : Y ⟶ X) [Etale π] (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))
  (N : AllOrders.Normalized G) (k : AllOrders.Choice) (p : Nat.Primes) (J : JointCompletion N)

local notation "Â" => AdicCompletion G.I A
local notation "M(" f ")" => markedCharts f N k p J

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). Cochains on strings of charts with values in
the marked rings, over the completed base, are the underlying complex of `K_p`. -/
@[expose] def markedTotal [Smooth f] :
    (stringTotal Â).obj (chartStrings (markedAdic f N k p J M(f))) ≅
      (restrictBase J.prism p).obj (KpB f N k p J) :=
  algebraTotal (toCompletedBase J.prism p)
    ((M(f)).test ⋙ PrismTest.rings (J.structureMap f) J.normalization p)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The comparison `markedTotal` commutes with
the projections to the marked rings. -/
theorem markedTotal_vertex [Smooth f] (i : Masullo.PartII.Chapter2.Chart f × SimplexCategory) :
    (markedTotal f N k p J).hom ≫ (restrictBase J.prism p).map (chartValue f N k p J i) ≫
      ((ModuleCat.restrictScalars.{u + 1}
        (toCompletedBase J.prism p)).mapDerivedCategorySingleFunctor 0).hom.app _ =
        stringVertex (markedAdic f N k p J M(f)) i :=
  algebraTotal_vertex (toCompletedBase J.prism p)
    ((M(f)).test ⋙ PrismTest.rings (J.structureMap f) J.normalization p) i

/-- Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The comparison `markedTotal` commutes with
étale restriction. -/
theorem markedTotal_restrict [Smooth f] :
    let ρ := (marked_restriction_iso π f N k p J M(f) M(π ≫ f)).choose
    let r := (marked_pullback π f N k p J M(f) M(π ≫ f) ρ).choose
    (markedTotal f N k p J).hom ≫ (restrictBase J.prism p).map
        ((total (CompletedBase J.prism p)).map r) =
      (stringTotal Â).map (stringPull ((restrictChart π f).prod (𝟭 SimplexCategory))
        (markedAdicRestriction π f N k p J M(f) M(π ≫ f))) ≫ (markedTotal (π ≫ f) N k p J).hom := by
  intro ρ r
  exact algebraTotal_pull (toCompletedBase J.prism p)
    (T := (M(f)).test ⋙ PrismTest.rings (J.structureMap f) J.normalization p)
    (T' := (M(π ≫ f)).test ⋙ PrismTest.rings (J.structureMap (π ≫ f)) J.normalization p)
    ((restrictChart π f).prod (𝟭 SimplexCategory)) r
    (markedAdicRestriction π f N k p J M(f) M(π ≫ f))
    (marked_pullback π f N k p J M(f) M(π ≫ f) ρ).choose_spec

end Target

end Masullo.ADIV.PrimewiseComparisonUncompleted
