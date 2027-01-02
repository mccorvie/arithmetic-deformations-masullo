module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.LinearAugmentation
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineFibre.Envelope
public import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.LevelRingDividedPowers
import StacksFrontier.AlgebraicGeometry.Crystalline.Cosimplicial.WholeSpaceCosimplicialModule
import StacksFrontier.AlgebraicGeometry.Crystalline.SmallSite.CrystalPairFunctor07JG

/-! The terms of the linear Čech complex of the structure sheaf are the completed
divided power envelopes, linearly over the base. -/

attribute [local instance high]
  CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
  Crystalline.GlobalCrystallineSituation.SmallSite.instHasSheafifyAddCommGrpCat
  Crystalline.GlobalCrystallineSituation.SmallSite.instWEqualsLocallyBijectiveAddCommGrpCat

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial AlgebraicTopology
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open AlgebraicGeometry

universe u

namespace Masullo.ADIV.PrimeComparison.LinearCech

variable {S : Crystalline.GlobalCrystallineSituation.{u}}
  [IsAffine S.X] [IsAffine S.S.scheme]

/-- The structure sheaf as a sheaf of modules over the base. -/
@[expose] def unitSheaf (S : Crystalline.GlobalCrystallineSituation.{u}) : BaseModuleSheaf S :=
  linearCrystalSheaf (SheafOfModules.unit (structureSheaf S))

/-- The base acts on the completed envelopes through their structure maps. -/
@[expose] def envelopeModule (hp : IsNilpotent (S.p : Γ(S.X, ⊤))) [WholeSpacePresentation S hp]
    (n : SimplexCategory) : ModuleCat.{u + 1} Γ(S.S.scheme, ⊤) :=
  letI : Module Γ(S.S.scheme, ⊤) ((wholeSpaceEnvelopeRing hp).obj n : Type u) :=
    Module.compHom _ (show (Γ(S.S.scheme, ⊤) : Type u) →+* ((wholeSpaceEnvelopeRing hp).obj n : Type u)
      from wholeSpaceEnvelopeFromBase hp n.len)
  ModuleCat.of Γ(S.S.scheme, ⊤) (ULift.{u + 1} ((wholeSpaceEnvelopeRing hp).obj n : Type u))

private theorem scalars_base (hp : IsNilpotent (S.p : Γ(S.X, ⊤))) [WholeSpacePresentation S hp]
    (n : SimplexCategory) (e : ℕ) (a : Γ(S.S.scheme, ⊤)) :
    levelSectionsScalars hp n e (wholeSpaceEnvelopeFromBase hp n.len a) =
      Crystalline.GlobalCrystallineSituation.crysBaseAppLE S
        (((wholeSpaceSystem S hp).obj (op n)).obj e).obj a :=
  (congrArg (wholeSpaceEnvelopeRingLevelEquiv hp n.len e).symm
    (wholeSpaceEnvelopeRingLevelEquiv_crysBaseAppLE hp n.len e a).symm).trans
      ((wholeSpaceEnvelopeRingLevelEquiv hp n.len e).symm_apply_apply _)

/-- Reduction of the envelope to the sections over one level. -/
def levelMap (hp : IsNilpotent (S.p : Γ(S.X, ⊤))) [WholeSpacePresentation S hp]
    (n : SimplexCategory) (e : ℕ) :
    envelopeModule hp n ⟶
      (unitSheaf S).obj.obj (op (((wholeSpaceSystem S hp).obj (op n)).obj e)) :=
  moduleCatHomMk S (M := envelopeModule hp n)
    (N := (unitSheaf S).obj.obj (op (((wholeSpaceSystem S hp).obj (op n)).obj e)))
    { toFun x := ULift.up (levelSectionsScalars hp n e x.down)
      map_add' x y := congrArg ULift.up (map_add (levelSectionsScalars hp n e) x.down y.down)
      map_smul' a x := by
        refine congrArg ULift.up (((levelSectionsScalars hp n e).map_mul _ x.down).trans ?_)
        exact congrArg (· * levelSectionsScalars hp n e x.down) ((scalars_base hp n e a).trans
          (crysBaseAppLE_eq_appTop _ a)) }

theorem levelMap_apply (hp : IsNilpotent (S.p : Γ(S.X, ⊤))) [WholeSpacePresentation S hp]
    (n : SimplexCategory) (e : ℕ) (x : envelopeModule hp n) :
    levelMap hp n e x = ULift.up (levelSectionsScalars hp n e x.down) := by
  rfl

/-- The levels form a cone over the sections of the structure sheaf. -/
def levelCone (hp : IsNilpotent (S.p : Γ(S.X, ⊤))) [WholeSpacePresentation S hp]
    (n : SimplexCategory) :
    Cone (((wholeSpaceSystem S hp).obj (op n)).op ⋙ (unitSheaf S).obj) where
  pt := envelopeModule hp n
  π :=
    { app e := levelMap hp n e.unop
      naturality e e' h := by
        refine (Category.id_comp _).trans (ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
        exact congrArg ULift.up (levelSectionsScalars_levelMap hp n.len h.unop x.down).symm }

/-- The completed envelope is the limit of the sections over its levels. -/
def levelConeIsLimit (hp : IsNilpotent (S.p : Γ(S.X, ⊤))) [WholeSpacePresentation S hp]
    (n : SimplexCategory) : IsLimit (levelCone hp n) := by
  refine isLimitOfReflects (forget (ModuleCat.{u + 1} Γ(S.S.scheme, ⊤))) (Nonempty.some ?_)
  rw [Types.isLimit_iff]
  intro s hs
  let a : levelRingLimit S ((wholeSpaceSystem S hp).obj (op n)) :=
    ⟨fun e ↦ (s (op e)).down, fun {e e'} h ↦ congrArg ULift.down (hs h.op)⟩
  let q := (wholeSpaceSystemEnvelopeRingEquiv hp n.len).symm.trans
    (envelopeLevelRingLimitEquiv hp n.len)
  have hq (x) (e : ℕ) : (q x).val e = levelSectionsScalars hp n e x :=
    (levelSectionsScalars_eq_envelopeLevelRingLimitEquiv hp n e x).symm
  refine ⟨ULift.up (q.symm a), fun e ↦ ?_, fun y hy ↦ ?_⟩
  · refine congrArg ULift.up ((hq _ e.unop).symm.trans ?_)
    exact congrArg (fun z ↦ z.val e.unop) (q.apply_symm_apply a)
  · refine congrArg ULift.up ((q.symm_apply_eq.mpr ?_).symm)
    refine Subtype.ext (funext fun e ↦ ?_)
    exact (congrArg ULift.down (hy (op e))).symm.trans (hq _ e).symm

/-- The cosimplicial algebra of completed envelopes over the sections of the base. -/
@[expose] def wholeDiagram (hp : IsNilpotent (S.p : Γ(S.X, ⊤))) [WholeSpacePresentation S hp] :
    CosimplicialObject (CommAlgCat.{u} Γ(S.S.scheme, ⊤)) :=
  Masullo.ADIV.PrimeComparison.completedPDChart (affineSituation S hp)
    (wholeSpacePresentation S hp) (wholeSpacePresentation_surjective S hp)

/-- The underlying cosimplicial module of a cosimplicial algebra, in the next universe. -/
@[expose] def liftedModules (Λ : Type u) [CommRing Λ] :
    CommAlgCat.{u} Λ ⥤ ModuleCat.{u + 1} Λ :=
  forget₂ (CommAlgCat.{u} Λ) (AlgCat.{u} Λ) ⋙ forget₂ (AlgCat.{u} Λ) (ModuleCat.{u} Λ) ⋙
    ModuleCat.uliftFunctor.{u + 1, u} Λ

private def scalarIso (hp : IsNilpotent (S.p : Γ(S.X, ⊤))) [WholeSpacePresentation S hp]
    (n : SimplexCategory) :
    (liftedModules Γ(S.S.scheme, ⊤)).obj ((wholeDiagram hp).obj n) ≅ envelopeModule hp n where
  hom := moduleCatHomMk S
    (M := (liftedModules Γ(S.S.scheme, ⊤)).obj ((wholeDiagram hp).obj n))
    (N := envelopeModule hp n)
    { toFun x := x
      map_add' _ _ := rfl
      map_smul' a x := congrArg ULift.up (Algebra.smul_def (R := Γ(S.S.scheme, ⊤))
        (A := (wholeDiagram hp).obj n) a x.down) }
  inv := moduleCatHomMk S
    (N := (liftedModules Γ(S.S.scheme, ⊤)).obj ((wholeDiagram hp).obj n))
    (M := envelopeModule hp n)
    { toFun x := x
      map_add' _ _ := rfl
      map_smul' a x := congrArg ULift.up (Algebra.smul_def (R := Γ(S.S.scheme, ⊤))
        (A := (wholeDiagram hp).obj n) a x.down).symm }
  hom_inv_id := rfl
  inv_hom_id := rfl

private def termIso (hp : IsNilpotent (S.p : Γ(S.X, ⊤))) [WholeSpacePresentation S hp]
    (n : SimplexCategory) :
    (liftedModules Γ(S.S.scheme, ⊤)).obj ((wholeDiagram hp).obj n) ≅
      ((terms (wholeSpaceSystem S hp) _).obj (unitSheaf S).obj).obj n :=
  scalarIso hp n ≪≫ (levelConeIsLimit hp n).conePointUniqueUpToIso (limit.isLimit _)

private theorem termIso_π (hp : IsNilpotent (S.p : Γ(S.X, ⊤))) [WholeSpacePresentation S hp]
    (n : SimplexCategory) (e : ℕᵒᵖ)
    (x : (liftedModules Γ(S.S.scheme, ⊤)).obj ((wholeDiagram hp).obj n)) :
    limit.π (((wholeSpaceSystem S hp).obj (op n)).op ⋙ (unitSheaf S).obj) e
      ((termIso hp n).hom x) = ULift.up (levelSectionsScalars hp n e.unop x.down) := by
  have h := (levelConeIsLimit hp n).conePointUniqueUpToIso_hom_comp (limit.isLimit _) e
  exact ConcreteCategory.congr_hom h ((scalarIso hp n).hom x)

private theorem termIso_natural (hp : IsNilpotent (S.p : Γ(S.X, ⊤))) [WholeSpacePresentation S hp]
    {m n : SimplexCategory} (φ : m ⟶ n) :
    (liftedModules Γ(S.S.scheme, ⊤)).map ((wholeDiagram hp).map φ) ≫ (termIso hp n).hom =
      (termIso hp m).hom ≫ ((terms (wholeSpaceSystem S hp) _).obj (unitSheaf S).obj).map φ := by
  refine limit.hom_ext fun e ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
  refine (termIso_π hp n e _).trans ?_
  have h := ConcreteCategory.congr_hom (limMap_π (Functor.whiskerRight
    (NatTrans.op ((wholeSpaceSystem S hp).map φ.op)) (unitSheaf S).obj) e) ((termIso hp m).hom x)
  refine Eq.trans ?_ h.symm
  refine Eq.trans ?_ (congrArg ((unitSheaf S).obj.map
    (((wholeSpaceSystem S hp).map φ.op).app e.unop).op) (termIso_π hp m e x)).symm
  exact congrArg ULift.up (levelSectionsScalars_restriction hp φ e.unop x.down).symm

/-- The Čech terms of the structure sheaf are the completed envelopes, naturally and linearly. -/
def termsIso (hp : IsNilpotent (S.p : Γ(S.X, ⊤))) [WholeSpacePresentation S hp] :
    wholeDiagram hp ⋙ liftedModules Γ(S.S.scheme, ⊤) ≅
    (terms (wholeSpaceSystem S hp) _).obj (unitSheaf S).obj :=
  NatIso.ofComponents (termIso hp) (termIso_natural hp)

end Masullo.ADIV.PrimeComparison.LinearCech
