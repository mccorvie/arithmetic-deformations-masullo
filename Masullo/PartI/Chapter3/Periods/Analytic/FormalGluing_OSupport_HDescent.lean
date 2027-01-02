module
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcSupportGeneric
public import TauCeti.RingTheory.RingHom.VCover
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_HDescent_Imports

/-! Paper: Complete Theorem I.3.5.3.2, p. 103. Finite étale coefficients descend along finitely
presented ring maps which lift valuation rings. -/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.Support
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open Masullo.ADIV.Interpolation.NearbyCycles.Descent
open Generic ArcHigher Stacks.ComparingTopologies
open scoped Simplicial
universe u

private theorem edge_transfer {K L : CochainComplex AddCommGrpCat.{u+1} ℕ}
    {D E : SimplexCategory ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ}
    (a : (Functor.const SimplexCategory).obj K ⟶ D) (b : (Functor.const SimplexCategory).obj L ⟶ E)
    (f : K ⟶ L) (g : D ⟶ E) (h : ∀ n, a.app n ≫ g.app n = f ≫ b.app n)
    (hf : QuasiIso f) (hg : ∀ n, QuasiIso (g.app n)) (hb : QuasiIso (totalAugmentation b)) :
    QuasiIso (totalAugmentation a) := by
  have hn := totalAugmentation_naturality a b f g (NatTrans.ext (funext h))
  have : QuasiIso ((totalCochains AddCommGrpCat.{u+1}).map g) := TorsionTotal.total_map _ hg
  have hc : QuasiIso (f ≫ totalAugmentation b) := inferInstance
  rw [← hn] at hc
  exact (quasiIso_iff_comp_right _ _).mp hc

private abbrev values : Scheme.{u}ᵒᵖ ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ :=
  (((sheafToPresheaf Scheme.etaleTopology.{u} AddCommGrpCat.{u+1}).mapHomologicalComplex
      (.up ℕ)).obj integers.cocomplex).asFunctor

private abbrev ringValues : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ :=
  opOp _ ⋙ Scheme.Spec.op ⋙ values

private theorem etale_eq (m : ℕ) :
    ArcSupport.etale.{u} m = ringValues ⋙ TorsionTotal.part m _ := by
  unfold ArcSupport.etale
  rw [Big.evaluate_asFunctor]
  rfl

section Compare
variable (B : BigHSite.{u}) (X : B.Schemes)

private def restrictedIso (U : (Over X)ᵒᵖ) :
    values.obj (op U.unop.left.obj) ⟶ (sect (restricted B X)).obj U where
  f n := 𝟙 ((integers.cocomplex.X n).obj.obj (op U.unop.left.obj))
  comm' _ _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

private instance restrictedIso_quasi (U : (Over X)ᵒᵖ) : IsIso (restrictedIso B X U) := by
  have (n : ℕ) : IsIso ((restrictedIso B X U).f n) :=
    inferInstanceAs (IsIso (𝟙 ((integers.cocomplex.X n).obj.obj (op U.unop.left.obj))))
  exact HomologicalComplex.Hom.isIso_of_components _

private theorem restrictedIso_natural {U V : (Over X)ᵒᵖ} (g : U ⟶ V) :
    values.map (g.unop.left.hom).op ≫ restrictedIso B X V =
      restrictedIso B X U ≫ (sect (restricted B X)).map g :=
  HomologicalComplex.hom_ext _ _ fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm

private theorem part_quasi (m : ℕ) (U : (Over X)ᵒᵖ) :
    QuasiIso ((TorsionTotal.part m _).map (restrictedIso B X U)) := inferInstance

end Compare

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Étale cochains with finite coefficients satisfy
Čech descent along a finitely presented ring map with the lifting property for valuation rings. -/
public theorem descends_finitePresentation (m : ℕ) [NeZero m] (a : Arrow CommRingCat.{u})
    (hv : a.hom.hom.IsVCover) (hf : a.hom.hom.FinitePresentation) :
    Descends (ArcSupport.etale m) a := by
  obtain ⟨B, hB⟩ := BigHSite.exists_containing
    (Set.range fun i : Option (Option SimplexCategory) ↦ match i with
      | none => Spec a.left
      | some none => Spec a.right
      | some (some n) => Spec (a.cechConerve.obj n))
  have hX : B.Contains (Spec a.left) := hB _ ⟨none, rfl⟩
  have hY : B.Contains (Spec a.right) := hB _ ⟨some none, rfl⟩
  have hn (n) : B.Contains (Spec (a.cechConerve.obj n)) := hB _ ⟨some (some n), rfl⟩
  have hc : Sieve.generate (Presieve.singleton ((nerveAug B a hX hn).app ⦋0⦌).unop) ∈
      fineTop B (base B a hX) (Over.mk (𝟙 (base B a hX))) := by
    let g : (⟨Spec a.right, hY⟩ : B.Schemes) ⟶ base B a hX := ⟨Spec.map a.hom⟩
    have h := vcover_mem B a.hom hv hf (X := base B a hX) (Y := ⟨Spec a.right, hY⟩) rfl rfl g
      ((Category.comp_id _).symm.trans (Category.id_comp _).symm)
    refine (GrothendieckTopology.mem_over_iff _ _).mpr
      (GrothendieckTopology.superset_covering _ ?_ h)
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨⟩
    obtain ⟨r, hr⟩ := exists_retract a
    refine (Sieve.overEquiv_iff _ _).mpr ?_
    have e : Spec.map r ≫ Spec.map (augAt a ⦋0⦌) = Spec.map a.hom :=
      (Spec.map_comp _ _).symm.trans (congrArg Spec.map hr)
    let t : (⟨Spec a.right, hY⟩ : B.Schemes) ⟶ ⟨Spec (a.cechConerve.obj ⦋0⦌), hn ⦋0⦌⟩ :=
      ⟨Spec.map r⟩
    let q : Over.mk (g ≫ 𝟙 (base B a hX)) ⟶ nerveObj B a hX hn ⦋0⦌ := Over.homMk t
      (ObjectProperty.hom_ext _ (e.trans (Category.comp_id _).symm))
    exact ⟨_, q, _, ⟨⟩, Over.OverMorphism.ext (ObjectProperty.hom_ext _ e)⟩
  have key := cech_slice B (base B a hX) m (nerve_isCech B a hX hn) hc
  unfold Descends
  rw [etale_eq]
  let X := base B a hX
  let D := nerveDiagram B a hX hn
  let P := TorsionTotal.part m AddCommGrpCat.{u+1}
  refine edge_transfer (E := D ⋙ sect (restricted B X) ⋙ P) _
    (cechAug (nerveAug B a hX hn) (sect (restricted B X) ⋙ P))
    (P.map (restrictedIso B X (op (Over.mk (𝟙 X)))))
    { app := fun n ↦ P.map (restrictedIso B X (D.obj n))
      naturality := fun n k f ↦ ?_ } (fun n ↦ ?_) (part_quasi B X m _)
      (fun n ↦ part_quasi B X m (D.obj n)) key
  · exact (P.map_comp _ _).symm.trans ((congrArg P.map
      (restrictedIso_natural B X (D.map f))).trans
        (P.map_comp _ _))
  · exact (P.map_comp _ _).symm.trans ((congrArg P.map
      (restrictedIso_natural B X ((nerveAug B a hX hn).app n))).trans
        (P.map_comp _ _))

end Masullo.Complete.BettiLattices.FormalGluing.Support
