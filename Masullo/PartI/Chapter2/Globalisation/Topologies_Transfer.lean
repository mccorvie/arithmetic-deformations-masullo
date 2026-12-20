module

public import Masullo.PartI.Chapter2.Globalisation.Topologies_Normal
public import Masullo.PartI.Chapter2.Globalisation.Topologies_Fractions
import Masullo.PartI.Chapter2.Globalisation.Topologies_Transfer_Imports

/-! # Passing to the ordinary normal charts

At a prime-power point with the prime inverted, the fractional nerve is
computed by the filtered diagram of ordinary normal charts. We work
with the map *from* ordinary charts, so no naturality of an inverse
homotopy with respect to a change of generators is required.
-/

noncomputable section
namespace Masullo.Complete.Globalisation.Normal

open CategoryTheory Limits HomologicalComplex
open Masullo.ADII Masullo.ADII.Hab Masullo.ADII.Affine PowerDescent PowerDescent.NormalCone
open scoped TensorProduct Simplicial

local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothRings.FullSubcategory
variable (p n : ℕ) [Fact p.Prime] [NeZero n]
local notation "U" => (completeBase p n)
local notation "L" => (U ⧸ Ideal.span {algebraMap S U (cycl n)})
local notation "D[" A "," V "," j "]" => ToricPresentation.blocks (Affine.stage A V) j
local notation "N[" A "," V "]" => (nerve p n (some n) A V)
local notation "C[" A "," V "]" => (model p n (some n) A V)
local notation "E" => ComplexShape.embeddingUpNat
local notation "ModL" => (ModuleCat L : Type 1)
local notation "CxL" => CochainComplex ModL ℤ

section Stages

open TensorProduct.AlgebraTensorModule
variable (A : SmoothZ) (V : generatingSets A.obj) (j : ℕ)

private theorem term_equiv (hn : 1 < n) (hpn : ∃ a : ℕ, p ^ a = n) :
    ∃ e : Fractions.term p n D[A,V,j] ≅ C[A,V].X j,
      ∀ (z : L) (x : (D[A,V,j].Bf D[A,V,j].J)), ∃ y : N[A,V].ring j,
        y.val = realize _ (D[A,V,j].toCommon x) ∧
        e.hom (Fractions.pureTensor p n D[A,V,j] z x) = pureTensor p n (some n) A V j z y := by
  let _ : Algebra S (D[A,V,j].Bf D[A,V,j].J) := ((algebraMap _ (D[A,V,j].Bf D[A,V,j].J)).comp
    (algebraMap S (MvPolynomial (Fin ((j+1)*V.val.card)) S))).toAlgebra
  obtain ⟨e, he⟩ := Power.power_equiv A V hn hpn j
  let g := (cancelBaseChange S U L L (D[A,V,j].Bf D[A,V,j].J)).symm.trans (congr (LinearEquiv.refl L L) e)
  refine ⟨g.toModuleIso, fun z x => ⟨e (1 ⊗ₜ[S] x), ?_, rfl⟩⟩
  exact (he 1 x).trans (one_smul _ _)

private theorem ext_term {r : ℕ} {R : Type} [CommRing R] [Algebra S R] (D : ToricPresentation r R)
    {M : ModL} (f g : Fractions.term p n D ⟶ M)
    (h : ∀ z x, f (Fractions.pureTensor p n D z x) = g (Fractions.pureTensor p n D z x)) :
    f = g := by
  let _ : Algebra S (D.toAmbient.Bf D.J) := ((algebraMap _ (D.toAmbient.Bf D.J)).comp
    (algebraMap S (MvPolynomial (Fin r) S))).toAlgebra
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change L ⊗[S] (D.toAmbient.Bf D.J) at x
  induction x using TensorProduct.inductionOn with
  | tmul z x => exact h z x
  | add x y hx hy => erw [map_add, map_add, hx, hy]

end Stages

private structure ChartIso where
  iso : ∀ A V j, Fractions.term p n D[A,V,j] ≅ C[A,V].X j
  formula : ∀ (A : SmoothZ) (V : generatingSets A.obj) (j : ℕ)
      (z : L) (x : (D[A,V,j].Bf D[A,V,j].J)), ∃ y : N[A,V].ring j, y.val = realize _ (D[A,V,j].toCommon x) ∧
        (iso A V j).hom (Fractions.pureTensor p n D[A,V,j] z x) = pureTensor p n (some n) A V j z y

namespace ChartIso

variable {p n} (d : ChartIso p n)
variable {F : SmoothZ ⥤ CochainComplex (ModuleCat.{0} (completeBase p n ⧸
  Ideal.span {algebraMap S (completeBase p n) (cycl n)})) ℤ} (s : Fractions.Diagram p n F)
variable (A : SmoothZ) (V : generatingSets A.obj) (j : ℕ)

private theorem changeLabels_comm {A B : SmoothZ} (f : A ⟶ B)
    (V : generatingSets A.obj) (W : generatingSets B.obj) (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val)
    {u} (hu : Fractions.Relabel p n f V W j hw u) :
    (d.iso A V j).hom ≫ (changeLabels p n f V W (some n) hw).f j = u ≫ (d.iso B W j).hom := by
  obtain ⟨g, hg, hg'⟩ := hu
  apply ext_term
  intro z x
  obtain ⟨y, hy, he⟩ := d.formula A V j z x
  obtain ⟨w, hw', he'⟩ := d.formula B W j z (ToricPresentation.fractionalMap g x)
  have h : renameRing p n f V W (some n) hw j y = w := by
    apply Subtype.ext
    rw [renameRing_val, hy, hw']
    exact Power.realize_subst g _ hg x
  erw [ModuleCat.comp_apply, ModuleCat.comp_apply u, he, hg', he', changeLabels_pure, h]

private def includeTerm : C[A,V].X j ⟶ (F.obj A).X j :=
  (d.iso A V j).inv ≫ s.inc A V j

private theorem include_apply (z : L) (x : (D[A,V,j].Bf D[A,V,j].J)) (y : N[A,V].ring j)
    (hy : y.val = realize _ (D[A,V,j].toCommon x)) :
    d.includeTerm s A V j (pureTensor p n (some n) A V j z y) =
      s.inc A V j (Fractions.pureTensor p n D[A,V,j] z x) := by
  obtain ⟨w, hw, he⟩ := d.formula A V j z x
  have h : y = w := Subtype.ext (hy.trans hw.symm)
  rw [h, ← he, includeTerm, ← ModuleCat.comp_apply, Iso.hom_inv_id_assoc]

private theorem include_d :
    d.includeTerm s A V j ≫ (F.obj A).d j (↑(j+1 : ℕ)) =
      C[A,V].d j (j+1) ≫ d.includeTerm s A V (j+1) := by
  apply (cancel_epi (d.iso A V j).hom).mp
  rw [includeTerm, ← Category.assoc, Iso.hom_inv_id_assoc]
  apply ext_term
  intro z x
  obtain ⟨y, hy, he⟩ := d.formula A V j z x
  erw [ModuleCat.comp_apply, s.differential, ModuleCat.comp_apply, he, ModuleCat.comp_apply,
    differential]
  rw [map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_zsmul]
  apply congrArg
  symm
  apply include_apply
  rw [PolynomialNerve.subst_val, hy]
  exact Power.realize_subst _ _ (blockPresentationMap_toRingHom _ _) x

private def includeStage : C[A,V] ⟶ (F.obj A).restriction E where
  f j := d.includeTerm s A V j
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    exact d.include_d s A V i

private theorem includeStage_natural {A B : SmoothZ} (f : A ⟶ B)
    (V : generatingSets A.obj) (W : generatingSets B.obj) (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) :
    d.includeStage s A V ≫ restrictionMap (F.map f) E =
      changeLabels p n f V W (some n) hw ≫ d.includeStage s B W := by
  apply HomologicalComplex.Hom.ext
  funext j
  change d.includeTerm s A V j ≫ (F.map f).f j =
    (changeLabels p n f V W (some n) hw).f j ≫ d.includeTerm s B W j
  obtain ⟨u, hu, he⟩ := s.natural f V W hw j
  apply (cancel_epi (d.iso A V j).hom).mp
  rw [includeTerm, includeTerm, ← Category.assoc, Iso.hom_inv_id_assoc, he, ← Category.assoc,
    d.changeLabels_comm j f V W hw hu, Category.assoc, Iso.hom_inv_id_assoc]

private def cocone : Cocone (system p n (some n) A) where
  pt := (F.obj A).restriction E
  ι :=
    { app := fun V => d.includeStage s A V
      naturality := by
        intro V W i
        have h := d.includeStage_natural s (𝟙 A) V W (fun _ hx => leOfHom i hx)
        rw [F.map_id, restrictionMap_id] at h
        exact h.symm }

private theorem killed (x : C[A,V].X j) (hx : d.includeTerm s A V j x = 0) :
    ∃ (W : generatingSets A.obj) (i : V ⟶ W), ((system p n (some n) A).map i).f j x = 0 := by
  let y := (d.iso A V j).inv x
  obtain ⟨W, hw, u, hu, he⟩ := s.kernel A V j y hx
  have h := d.changeLabels_comm j (𝟙 A) V W hw hu
  refine ⟨W, homOfLE (fun ⦃_⦄ hx => hw _ hx), ?_⟩
  change (changeLabels p n (𝟙 A) V W (some n) hw).f j x = 0
  have h' : (d.iso A V j).hom y = x := by
    dsimp only [y]
    rw [← ModuleCat.comp_apply, Iso.inv_hom_id]
    rfl
  rw [← h', ← ModuleCat.comp_apply, h, ModuleCat.comp_apply, he, map_zero]

private def colimit : IsColimit (d.cocone s A) := by
  have := generatingSets_filtered A
  apply HomologicalComplex.isColimitOfEval
  intro j
  apply isColimitOfReflects (forget ModL)
  apply Types.FilteredColimit.isColimitOf'
  · intro x
    obtain ⟨V, y, hy⟩ := s.covers A j x
    refine ⟨V, (d.iso A V j).hom y, ?_⟩
    change _ = d.includeTerm s A V j ((d.iso A V j).hom y)
    erw [includeTerm, ← ModuleCat.comp_apply, Iso.hom_inv_id_assoc]
    exact hy.symm
  · intro V x y h
    change C[A,V].X j at x y
    change d.includeTerm s A V j x = d.includeTerm s A V j y at h
    obtain ⟨W, i, hi⟩ := d.killed s A V j (x - y) (by rw [map_sub, h, sub_self])
    erw [map_sub, sub_eq_zero] at hi
    exact ⟨W, i, hi⟩

end ChartIso

section Filtered

variable {R : Type} [CommRing R] {J : Type} [SmallCategory J] [IsFiltered J]
    {G H : J ⥤ CochainComplex (ModuleCat.{0} R) ℕ}

private def homology_colimit (α : G ⟶ H) (ha : ∀ j, QuasiIso (α.app j))
    (c : Cocone H) (hc : IsColimit c) (i : ℕ) :
    IsColimit ((homologyFunctor (ModuleCat R) (ComplexShape.up ℕ) i).mapCocone
      ((Cocone.precompose α).obj c)) := by
  let T := homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℕ) i
  have : PreservesColimitsOfShape J T := inferInstanceAs (PreservesColimitsOfShape J
    (shortComplexFunctor _ _ i ⋙ ShortComplex.homologyFunctor _))
  have : IsIso (Functor.whiskerRight α T) := (NatTrans.isIso_iff_isIso_app _).mpr
    fun j => (quasiIsoAt_iff_isIso_homologyMap _ i).mp ((quasiIso_iff _).mp (ha j) i)
  let e := asIso (Functor.whiskerRight α T)
  refine IsColimit.ofIsoColimit ((IsColimit.precomposeHomEquiv e _).symm
    (isColimitOfPreserves T hc)) (Cocone.ext (Iso.refl _) ?_)
  intro j
  change T.map (α.app j) ≫ T.map (c.ι.app j) ≫ 𝟙 _ = T.map (α.app j ≫ c.ι.app j)
  rw [Category.comp_id, T.map_comp]

end Filtered

/-- A model by ordinary normal charts over S'/(Φₙ). Each stage maps into
the given complex compatibly with relabellings, and on homology the maps
exhibit a filtered colimit. No power covers or fractional envelopes occur. -/
public structure Diagram (F : SmoothZ ⥤ CxL) where
  inc : ∀ A, system p n none A ⟶ (Functor.const _).obj ((F.obj A).restriction E)
  negative : ∀ A i, i < 0 → IsZero ((F.obj A).X i)
  natural : ∀ {A B : SmoothZ} (f : A ⟶ B) (V : generatingSets A.obj) (W : generatingSets B.obj)
      (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val),
    (inc A).app V ≫ restrictionMap (F.map f) E =
      changeLabels p n f V W none hw ≫ (inc B).app W
  computes : ∀ A i, Nonempty (IsColimit ((homologyFunctor ModL (ComplexShape.up ℕ) i).mapCocone
    (show Cocone (system p n none A) from ⟨_, inc A⟩)))

/-- Paper: Complete Theorem I.2.3.3.1, p. 65. At the retained root after
inverting its prime, replace the Habiro nerve by the alternating complexes
of the ordinary normal charts over the integral coefficient quotient. -/
public theorem normal_charts (hn : 1 < n) (hpn : ∃ a : ℕ, p ^ a = n) :
    Nonempty (Diagram p n (normalNerve p n)) := by
  obtain ⟨s⟩ := Fractions.normal_diagram p n hn
  let d : ChartIso p n := ⟨fun A V j => (term_equiv p n A V j hn hpn).choose,
    fun A V j => (term_equiv p n A V j hn hpn).choose_spec⟩
  refine ⟨{ inc := fun A => comparison p n A ≫ (d.cocone s A).ι
            negative := s.negative
            natural := ?_
            computes := ?_ }⟩
  · intro A B f V W hw
    change (liftPower p n A V ≫ d.includeStage s A V) ≫ _ = _ ≫ liftPower p n B W ≫ d.includeStage s B W
    rw [Category.assoc, d.includeStage_natural s f V W hw, ← Category.assoc, ← liftPower_natural,
      Category.assoc]
  · intro A i
    have := generatingSets_filtered A
    exact ⟨homology_colimit (comparison p n A) (comparison_quasiIso p n A)
      (d.cocone s A) (d.colimit s A) i⟩

end Masullo.Complete.Globalisation.Normal
