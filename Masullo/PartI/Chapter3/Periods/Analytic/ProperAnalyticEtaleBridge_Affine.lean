module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Site
public import Mathlib.RingTheory.Etale.StandardEtale
import Masullo.PartI.Chapter3.Periods.Analytic.ProperAnalyticEtaleBridge_Affine_Imports

/-!
# Reduction of the local étale description to one standard equation

Paper: Complete Theorem I.3.5.3.2, p. 103. Refine the source of an étale
arrow by standard étale affines above the given affine cover of the target.
On each piece the glued map agrees with the analytification of the ring map.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.ProperBeta

open CategoryTheory CategoryTheory.Limits TauCeti Huber
open Masullo.Foundations.PrismaticSite.Analytification
open AlgebraicGeometry (Scheme Spec Etale)

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {X Y : Scheme.{0}} {s : X ⟶ Spec (CommRingCat.of K)} {t : Y ⟶ Spec (CommRingCat.of K)}

section Algebraic

private theorem standard_near {R : Type} [CommRing R] {S : CommRingCat.{0}}
    (u : Spec S ⟶ Spec (CommRingCat.of R)) (h : Etale u) (q : Spec S) :
    ∃ (B : CommRingCat.{0}) (j : Spec B ⟶ Spec S) (_ : AlgebraicGeometry.IsOpenImmersion j)
      (_ : Algebra R B), q ∈ Set.range j ∧ j ≫ u = sp (algebraMap R B) ∧
        Algebra.IsStandardEtale R B := by
  obtain ⟨v, rfl⟩ := AlgebraicGeometry.Spec.map_surjective u
  let := v.hom.toAlgebra
  have : Algebra.Etale R S := RingHom.etale_algebraMap.mp
    ((AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @Etale.{0})).mp h)
  have : q.asIdeal.IsPrime := q.isPrime
  obtain ⟨b, hb, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) q.asIdeal
  let B := Localization.Away b
  refine ⟨CommRingCat.of B, sp (algebraMap S B), Scheme.isOpenImmersion_SpecMap_localizationAway b,
    inferInstance, ?_, ?_, hstd⟩
  · change q ∈ (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap S B))).opensRange
    rw [Scheme.Hom.opensRange_localizationAway b]
    exact hb
  · exact (sp_comp (algebraMap S B) v.hom).symm.trans
      (congrArg sp (IsScalarTower.algebraMap_eq R S B).symm)

private theorem standard_open (E : SchemeCover t)
    (f : X ⟶ Y) (hf : f ≫ t = s) (he : Etale f) (x : X) :
    ∃ (V : AlgebraicOpen s) (i : E.I) (u : (E.U i).A →ₐ[K] V.A),
      x ∈ Set.range V.j ∧ V.j ≫ f = sp u.toRingHom ≫ (E.U i).j ∧
        letI := u.toRingHom.toAlgebra
        Algebra.IsStandardEtale (E.U i).A V.A := by
  obtain ⟨i, y, hy⟩ := E.cover (f x)
  let U := E.U i
  obtain ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback _ _ hy.symm
  let c := (pullback f U.j).affineOpenCover
  obtain ⟨q, hq⟩ := c.covers z
  let a := c.f (c.idx z)
  obtain ⟨B, j, hj, alg, ⟨w, hw⟩, e, hstd⟩ :=
    standard_near (a ≫ pullback.snd f U.j) inferInstance q
  let b := j ≫ a ≫ pullback.fst f U.j
  have hbf : b ≫ f = sp (algebraMap U.A B) ≫ U.j := by
    unfold b
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc a,
      ← Category.assoc, e]
  let : Algebra K B := ((algebraMap U.A B).comp (algebraMap K U.A)).toAlgebra
  have hb : b ≫ s = sp (algebraMap K B) := by
    rw [← hf, ← Category.assoc, hbf, Category.assoc, U.base_eq, ← sp_comp]
    rfl
  have := locallyOfFiniteType E
  have : AlgebraicGeometry.LocallyOfFiniteType s := hf ▸ inferInstanceAs (AlgebraicGeometry.LocallyOfFiniteType (f ≫ t))
  have hft : AlgebraicGeometry.LocallyOfFiniteType (sp (algebraMap K B)) := hb ▸ inferInstanceAs
    (AlgebraicGeometry.LocallyOfFiniteType (b ≫ s))
  have : Algebra.FiniteType K B := RingHom.finiteType_algebraMap.mp
    ((AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.LocallyOfFiniteType.{0})).mp hft)
  let p := IsTateRing.exists_isPseudoUniformizer (A := K)
  let V : AlgebraicOpen s := {
    A := B
    j := b
    base_eq := hb
    P := (Presentation.exists_of_finiteType K B p.choose_spec).choose }
  let u : U.A →ₐ[K] B := { algebraMap U.A B with commutes' := fun _ => rfl }
  refine ⟨V, i, u, ⟨w, ?_⟩, hbf, ?_⟩
  · change pullback.fst f U.j (a (j w)) = x
    rw [hw, show a q = z from hq, hz]
  · change @Algebra.IsStandardEtale U.A B _ _ (algebraMap U.A B).toAlgebra
    rw [toAlgebra_algebraMap]
    exact hstd

end Algebraic

section Charts

private def incl (D : SchemeCover s) (i : D.I) : (D.U i).P.affine ⟶ D.space :=
  ObjectProperty.homMk (D.atlas.incl i)

private theorem incl_open (D : SchemeCover s) (i : D.I) :
    PreAdicSpace.IsOpenImmersion (incl D i).hom :=
  D.atlas.incl_open i

attribute [local instance] incl_open

private theorem incl_map (D : SchemeCover s) (E : SchemeCover t) (f : X ⟶ Y) (hf : f ≫ t = s)
    {i : D.I} {j : E.I} (u : (E.U j).A →ₐ[K] (D.U i).A)
    (e : (D.U i).j ≫ f = sp u.toRingHom ≫ (E.U j).j) :
    incl D i ≫ D.map E f hf = (E.U j).P.map (D.U i).P u ≫ incl E j := by
  let g := (E.U j).P.map (D.U i).P u
  have ha : (D.atlas.U i).Along (E.atlas.U j) f (𝟙 _) g.hom := by
    intro x
    obtain ⟨n, y, hy⟩ := (D.U i).P.cover x
    let v := (D.U i).P.incl n
    refine ⟨_, v.hom, (D.U i).P.incl_open n, ⟨y, hy⟩, ?_⟩
    erw [Category.comp_id]
    change (sp ((D.U i).P.functions v) ≫ (D.U i).j) ≫ f =
      sp ((E.U j).P.functions (v ≫ (E.U j).P.map (D.U i).P u)) ≫ (E.U j).j
    rw [Category.assoc, e, Presentation.functions_map, sp_comp, Category.assoc]
  have h := map_of_along D E f hf (D.atlas.U i).adic ha
  rw [Category.id_comp] at h
  exact ObjectProperty.hom_ext _ h

/-- The local analytic input, restricted to standard étale maps of affine
schemes over the given field. -/
@[expose] def StandardCharts (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] : Prop :=
  ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (P : Presentation K A) (Q : Presentation K B) (u : A →ₐ[K] B),
    letI := u.toRingHom.toAlgebra
    Algebra.IsStandardEtale A B → AdicSpace.IsEtaleLocalDescription (P.map Q u)

/-- A local étale description on standard affines suffices for arbitrary
étale maps, with no compatibility required of the original covers. -/
theorem map_etale_of_standard (h : StandardCharts K) (D : SchemeCover s) (E : SchemeCover t)
    (f : X ⟶ Y) (hf : f ≫ t = s) (he : Etale f) :
    AdicSpace.IsEtaleLocalDescription (D.map E f hf) := by
  choose V i u hx e hu using standard_open E f hf he
  let G : SchemeCover s := ⟨X, V, fun x => ⟨x, hx x⟩⟩
  have ha := (locallyNoetherian E).isAnalytic
  have hg : AdicSpace.IsEtaleLocalDescription (G.map E f hf) := by
    refine .of_jointly_surjective ha (incl G) G.atlas.cover fun x => ?_
    rw [incl_map G E f hf (i := x) (j := i x) (u x) (e x)]
    exact (h (E.U (i x)).P (V x).P (u x) (hu x)).comp_isOpenImmersion _ ha
  have := map_isIso D G (𝟙 X) (Category.id_comp s)
  have r := hg.isOpenImmersion_comp (D.map G (𝟙 X) (Category.id_comp s))
  have eq : D.map G (𝟙 X) (Category.id_comp s) ≫ G.map E f hf = D.map E f hf := by
    rw [SchemeCover.map_comp]
    congr 1
  exact eq ▸ r

/-- Passage from the single-equation local problem to the entire small site. -/
theorem geometry_of_standard (h : StandardCharts K) (D : SchemeCover s) : Geometry D where
  etale U := map_etale_of_standard h (etaleCover D U) D U.hom rfl U.prop

end Charts

end Masullo.Complete.BettiLattices.ProperBeta
