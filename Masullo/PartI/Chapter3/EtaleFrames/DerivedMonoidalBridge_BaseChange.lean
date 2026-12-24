module

public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.CosimplicialCup
import Masullo.PartI.Chapter3.EtaleFrames.DerivedMonoidalBridge_BaseChange_Imports

/-!
# A functor on complexes computing derived change of rings

Resolve the tautological diagram. Pointwise free diagrams give enough
covers for the ladder construction even for this large index category.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity
open CategoryTheory Limits HomologicalComplex Masullo.ADII.Hab.PrimePower
open CochainComplex.DerivedExtensionScalars
open DerivedCategory (Q)

attribute [local instance] HasDerivedCategory.standard
variable {R S : Type} [CommRing R] [CommRing S]
local notation "M" => (ModuleCat R : Type 1)
local notation "Ch" => CochainComplex M ℤ

section Resolution
local notation "J" => (CochainComplex (ModuleCat R : Type 1) ℤ)
local notation "D" => (J ⥤ M)
private def tautological (R : Type) [CommRing R] :
    CochainComplex (CochainComplex (ModuleCat.{0} R) ℤ ⥤ ModuleCat.{0} R) ℤ where
  X n := eval _ _ n
  d i j := dNatTrans _ _ i j
  shape i j h := NatTrans.ext (funext fun U => U.shape i j h)
  d_comp_d' i j k _ _ := NatTrans.ext (funext fun U => U.d_comp_d i j k)

private def pointwise : ObjectProperty D := fun X ↦ ∀ j, Projective (X.obj j)

private theorem cover (X : D) : ∃ (Y : D) (_ : pointwise Y) (p : Y ⟶ X), Epi p := by
  let P := X ⋙ forget M ⋙ ModuleCat.free R
  let ε : P ⟶ X := Functor.whiskerLeft X (ModuleCat.adj R).counit
  have : ∀ U, Epi (ε.app U) := fun U ↦ (ModuleCat.adj R).counit_epi_of_R_faithful (X.obj U)
  refine ⟨P, fun j ↦ ?_, ε, NatTrans.epi_of_epi_app _⟩
  change Projective (ModuleCat.of R (X.obj j →₀ R))
  infer_instance

private theorem stable (X Y : D) (h : pointwise X) (k : pointwise Y) : pointwise (X ⊞ Y) := by
  intro j
  have := h j
  have := k j
  have := preservesBinaryBiproducts_of_preservesBinaryProducts ((evaluation J M).obj j)
  apply Projective.of_iso (((evaluation J M).obj j).mapBiprod X Y).symm
  exact inferInstanceAs (Projective (X.obj j ⊞ Y.obj j))

private theorem resolve (R : Type) [CommRing R] :
    ∃ (F : CochainComplex (ModuleCat.{0} R) ℤ ⥤ CochainComplex (ModuleCat.{0} R) ℤ)
      (a : F ⟶ 𝟭 _), (∀ K, QuasiIso (a.app K)) ∧ ∀ K, (F.obj K).KFlat := by
  let K := tautological R
  have : (pointwise (R := R)).ContainsZero :=
    ⟨_, isZero_zero _, fun j ↦ ((evaluation _ (ModuleCat.{0} R)).obj j |>.map_isZero (isZero_zero _)).projective⟩
  obtain ⟨B,f,g,hf,-,hb,hp,-,hg⟩ :=
    CochainComplex.exists_sequence_quasiIso_truncLE pointwise stable cover K
  let L := Functor.ofSequence g
  let s : Cocone L := Cocone.mk K
    (NatTrans.ofSequence (fun n => f n ≫ K.ιTruncLE n) (fun n => by
      rw [Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map]
      exact (hg n).trans (Category.comp_id _).symm))
  let a := colimit.desc L s
  have ha : QuasiIso a :=
    StacksDraft.UnboundedLeftDerivedFunctor.quasiIso_of_isColimit_of_quasiIso_truncLE
      f hf (colimit.isColimit L) a (fun n ↦ colimit.ι_desc s n)
  refine ⟨(complexOfFunctorsToFunctorToComplex.obj (colimit L)),
    complexOfFunctorsToFunctorToComplex.map a, (quasiIso_iff_evaluation a).mp ha, fun X ↦ ?_⟩
  let E := ((evaluation _ (ModuleCat.{0} R)).obj X).mapHomologicalComplex (ComplexShape.up ℤ)
  refine CochainComplex.KFlat.of_iso (preservesColimitIso E L).symm
    (CochainComplex.KFlat.kFlat_colimit (L ⋙ E) (fun n ↦ ?_))
  have : (B n).IsStrictlyLE (n : ℤ) := hb n
  have : CochainComplex.IsStrictlyLE (E.obj (B n)) (n : ℤ) := by dsimp only [E]; infer_instance
  have (i : ℤ) : Module.Flat R ((E.obj (B n)).X i) := by
    have : Projective (((B n).X i).obj X) := hp n i X
    exact (Module.Flat.of_projective : Module.Flat R (((B n).X i).obj X))
  exact CochainComplex.KFlat.kFlat_of_flat (E.obj (B n)) n

end Resolution

variable (f : R →+* S)
local notation "G" => TotalDerivedExtensionScalars.functor (CosimplicialCup.scalarExtension f)
local notation "E" => Functor.mapHomologicalComplex (ModuleCat.extendScalars f) (ComplexShape.up ℤ)
local notation "P" => Exists.choose (resolve R)

/-- A strict cochain functor representing derived scalar extension. -/
def changeComplex : Ch ⥤ CochainComplex (ModuleCat.{0} S) ℤ := P ⋙ E

/-- The specified comparison with the total derived functor. -/
def changeIso : changeComplex f ⋙ Q ≅ Q ⋙ G := by
  let a := (resolve R).choose_spec.choose
  have ha := (resolve R).choose_spec.choose_spec
  let b := Functor.whiskerRight a Q
  have (X : Ch) : IsIso (b.app X) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (ha.1 X)
  have := NatIso.isIso_of_isIso_app b
  let d := Functor.whiskerLeft P (CosimplicialCup.scalarExtension f).comparison
  have (X : Ch) : IsIso (d.app X) :=
    (CosimplicialCup.scalarExtension f).comparison_isIso_of_kFlat _ (ha.2 X)
  have := NatIso.isIso_of_isIso_app d
  exact (asIso d).symm ≪≫ Functor.isoWhiskerRight (asIso b) (G)

theorem changeComplex_quasiIso {X Y : Ch} (u : X ⟶ Y) (h : QuasiIso u) :
    QuasiIso ((changeComplex f).map u) := by
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  have := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr h
  apply (NatIso.isIso_map_iff (changeIso f) u).mpr
  exact (G).map_isIso (Q.map u)

end Masullo.Complete.EInfinity
