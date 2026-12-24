module

public import Masullo.PartIII.Chapter4.EtaleComparison.HodgeTateFibre_Regularity
import Masullo.PartIII.Chapter4.EtaleComparison.HodgeTateFibre_Stages_Imports

/-! # The reduced intrinsic chart from finite presentations

For Complete III.4.4.1.1, p. 337. Work on the cofinal family of generating
finite subsets containing the frame. Both the actions on the chart and
the divided boundaries are forced by the polynomial coordinates, so there
is no extra compatibility to impose on the single-presentation calculation.
-/

public section
noncomputable section
namespace Masullo.ADIII.HTPresentation

open CategoryTheory Limits SimplexCategory NumberField IsDedekindDomain
open scoped Simplicial Classical

variable {O T : Type} [CommRing O] [CommRing T] [Algebra O T]

section Compatibility

variable {S ι : Type} [CommRing S] {f : S →+* O}
    {X Y : SimplexCategory ⥤ CommAlgCat.{0} S}

private theorem chart_compat (u : X ⟶ Y)
    (P : Algebra.Generators O T ι) (a : Chart (reduce f X) T) (b : Chart (reduce f Y) T)
    (p : ι → X.obj ⦋0⦌) (q : ι → Y.obj ⦋0⦌)
    (ha : ∀ i, a.base (P.val i) = red f X ⦋0⦌ (p i))
    (hb : ∀ i, b.base (P.val i) = red f Y ⦋0⦌ (q i))
    (hu : ∀ i, (u.app ⦋0⦌).hom (p i) = q i) (x : T) :
    ((reduceMap f u).app ⦋0⦌).hom (a.base x) = b.base x := by
  have h : (((reduceMap f u).app ⦋0⦌).hom.comp a.base).comp (MvPolynomial.aeval P.val) =
      b.base.comp (MvPolynomial.aeval P.val) := by
    ext i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, ha, hb, reduceMap_red, hu]
  obtain ⟨w, rfl⟩ := P.aeval_val_surjective x
  exact DFunLike.congr_fun h w

private theorem edge_compat (f : S →+* O) (u : X ⟶ Y) (t : S)
    (hr : IsSMulRegular (Y.obj ⦋1⦌) t) (p : X.obj ⦋0⦌) (q : Y.obj ⦋0⦌)
    (z : X.obj ⦋1⦌) (w : Y.obj ⦋1⦌)
    (hz : (vertex X ⦋1⦌ 1).hom p - (vertex X ⦋1⦌ 0).hom p = t • z)
    (hw : (vertex Y ⦋1⦌ 1).hom q - (vertex Y ⦋1⦌ 0).hom q = t • w)
    (hu : (u.app ⦋0⦌).hom p = q) :
    ((reduceMap f u).app ⦋1⦌).hom (red f X ⦋1⦌ z) = red f Y ⦋1⦌ w := by
  rw [reduceMap_red]
  apply congrArg (red f Y ⦋1⦌)
  have hv (k : Fin 2) : (u.app ⦋1⦌).hom ((vertex X ⦋1⦌ k).hom p) =
      (vertex Y ⦋1⦌ k).hom q :=
    (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (u.naturality (const _ _ k))) p).trans
      (congrArg (vertex Y ⦋1⦌ k).hom hu)
  have h := congrArg (u.app ⦋1⦌).hom hz
  rw [map_sub, hv, hv, hw, map_smul] at h
  exact hr h.symm

end Compatibility

section Stages

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
    (R : CommAlgCat.{0} (𝓞 H)) (v : HeightOneSpectrum (𝓞 F))
    (f : PowerSeries (𝓞 H) →+* O) {l : ℕ}

local notation "D" => adamsCosimplicialDiagram M R
local notation "Intrinsic" => Functor.obj (adamsCosimplicialFunctor M) R

/-- Paper: Complete III.4.4.1.1, pp. 336–337. Pass the vertex and edge
descriptions for a single finite presentation to the intrinsic colimit. -/
theorem ofFiniteStages (hR : Algebra.Smooth (𝓞 H) R)
    (π : O) (d : ℕ → ℕ) (hd : d 0 = 0)
    (hc : ∀ m n, ∃ k, d (m+n) = d m + d n + k ∧ π ^ k ∣ ((m+n).choose m : O))
    (coord : R → T) (r : Fin l → R) (fr : MvPolynomial (Fin l) O →ₐ[O] T)
    (he : fr.toRingHom.Etale) (hfr : ∀ j, fr (MvPolynomial.X j) = coord (r j))
    (b : Chart (reduce f Intrinsic) T)
    (hb : ∀ x : R, b.base (coord x) = red f Intrinsic ⦋0⦌ (power M R v x))
    (z : R → (Intrinsic).obj ⦋1⦌)
    (hz : ∀ x : R, (vertex Intrinsic ⦋1⦌ 1).hom (power M R v x) -
        (vertex Intrinsic ⦋1⦌ 0).hom (power M R v x) = M.divisionFactor v 1 • z x)
    (hr : IsSMulRegular ((Intrinsic).obj ⦋1⦌) (M.divisionFactor v 1))
    (h : ∀ U : Finset R, Algebra.adjoin (𝓞 H) (U : Set R) = ⊤ →
      let X := (D).obj U
      ∃ (P : Algebra.Generators O T U) (a : Chart (reduce f X) T) (w : U → X.obj ⦋1⦌),
        (∀ i : U, P.val i = coord i.val) ∧
        (∀ i, a.base (P.val i) = red f X ⦋0⦌ (stagePower M R v U i)) ∧
        (∀ i : U, (vertex X ⦋1⦌ 1).hom (stagePower M R v U i) -
          (vertex X ⦋1⦌ 0).hom (stagePower M R v U i) = M.divisionFactor v 1 • w i) ∧
        Module.FaithfullyFlat T (a.diagram.obj ⦋0⦌) ∧
        ∀ n, EdgeEquations π d P a.diagram (fun i => red f X ⦋1⦌ (w i)) n) :
    Module.FaithfullyFlat T (b.diagram.obj ⦋0⦌) ∧
      Framed π d b.diagram (fun i => red f Intrinsic ⦋1⦌ (z (r i))) := by
  obtain ⟨U₀, h₀⟩ := Algebra.FiniteType.out (R := 𝓞 H) (A := R)
  let W := U₀ ∪ Finset.univ.image r
  let L : Finset R ⥤ Finset R := (show Monotone (fun U => W ∪ U) from
    fun _ _ h => Finset.union_subset_union (Finset.Subset.refl _) h).functor
  have : L.Final := L.final_iff_of_isFiltered.mpr
    ⟨fun i => ⟨i, ⟨homOfLE Finset.subset_union_right⟩⟩,
      fun {_ _} _ _ => ⟨_, 𝟙 _, Subsingleton.elim _ _⟩⟩
  let y (U : Finset R) (j : Fin l) : L.obj U :=
    ⟨r j, Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem r
      (Finset.mem_univ j)))⟩
  have hg (U : Finset R) : Algebra.adjoin (𝓞 H) (L.obj U : Set R) = ⊤ := by
    apply top_unique
    rw [← h₀]
    exact Algebra.adjoin_mono (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
  choose P a w hp ha hw hv hE using fun U => h (L.obj U) (hg U)
  let t := (colimit.cocone D).extend (eqToHom (adamsCosimplicialFunctor_obj M R).symm)
  have hT : IsColimit t := (colimit.isColimit D).extendIso _
  let s := Cocone.whisker L t
  have hs : IsColimit s := (Functor.Final.isColimitWhiskerEquiv L t).symm hT
  let x := fun (U : Finset R) (j : Fin l) =>
    red f ((D).obj (L.obj U)) ⦋1⦌ (w U (y U j))
  refine filteredChart s a b hs ?_ ?_ x (fun j => red f Intrinsic ⦋1⦌ (z (r j))) ?_ ?_ hv ?_
  · intro U V u
    let k (i : L.obj U) : L.obj V := ⟨i.val, leOfHom (L.map u) i.property⟩
    refine chart_compat ((D).map (L.map u)) (P U) (a U) (a V)
      (stagePower M R v (L.obj U)) (fun i => stagePower M R v (L.obj V) (k i))
      (ha U) (fun i => ?_) (stagePower_map M R v (L.map u))
    rw [hp, ← show (P V).val (k i) = coord i.val from hp V _]
    exact ha V _
  · intro U
    refine chart_compat (s.ι.app U) (P U) (a U) b (stagePower M R v (L.obj U))
      (fun i => power M R v i.val) (ha U) (fun i => ?_) (stagePower_inc M R v (L.obj U))
    rw [hp, hb]
    rfl
  · intro U V u j
    exact edge_compat f ((D).map (L.map u)) _ (stageRegular M v R (L.obj V)) _ _ _ _
      (hw U (y U j)) (hw V (y V j)) (stagePower_map M R v (L.map u) (y U j))
  · intro U j
    exact edge_compat f (s.ι.app U) _ hr _ _ _ _ (hw U (y U j)) (hz (r j))
      (stagePower_inc M R v _ (y U j))
  · intro U
    exact framedOfEquations (P U) (a U).diagram _ (y U) fr he
      (fun i => (hfr i).trans (hp U (y U i)).symm) hd hc (hE U)

end Stages

end Masullo.ADIII.HTPresentation
