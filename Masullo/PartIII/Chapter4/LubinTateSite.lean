module

public import Masullo.PartIII.Chapter4.AdamsEnvelopes
public import Masullo.PartI.Chapter3.HodgeTate.DecalageAndBockstein
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.ComplexShapeSigns
public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Limits.FormalCoproducts.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.Topology.Sheaves.Abelian
public import StacksFrontier.RingTheory.DeRham.Complex
import Masullo.PartIII.Chapter4.LubinTateSite_Imports

/-! Complete, Part III, Chapter 4, §III.4.2.2 (PDF pp. 312–315; TeX lines 28278–28486).

An intrinsic complex `C_Ad` on the formal base `S = B⟦h⟧`, rational Hodge–Tate comparison, and
étale descent (continuing §III.4.2.1 in `Masullo.PartIII.Chapter4.AdamsEnvelopes`):
* §III.4.2.2 (pp. 312–314): the cosimplicial complex `C_Ad(R; U) = Tot(Ê(P^•, K^•))`
  (`3lt:adcomplex`) and its functorial colimit `C_Ad(R)` (the `h`-adically completed
  `GΩ_X = LΛ_h C_Ad` appears later in §III.4.2.4), Theorem III.4.2.2.1 (`3lt:global`,
  `3lt:rht`–`3lt:ret`) with rational Hodge–Tate comparison, Bockstein, and décalage (reusing
  `Masullo.ADII.Hab.{decalage, bockstein, IsLEta}` from `PartI/Chapter3/HodgeTate`).
* §III.4.2.2.1 (pp. 314–315): the special-fibre divided algebra `D_0` (`3lt:small`) and
  Proposition III.4.2.2.2 (`3lt:etale`) on affine étale hyperdescent, affine evaluation, and
  Zariski hypercohomology comparison.

Standing hypotheses (`g : Ground F H`, `c : CoherentGenerators g`, `M : IntegralModel c`,
`Algebra.Smooth (𝓞 H) R`, `w.asIdeal.LiesOver v.asIdeal`, etc.) are passed explicitly rather than
via proposition-typed `variable` binders. Stops cleanly before §III.4.2.3 (`3lt:site`). -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory Limits Opposite AlgebraicGeometry
open scoped nonZeroDivisors TensorProduct Simplicial

/-! ### §III.4.2.2: The intrinsic complex `C_Ad`, décalage, and Theorem III.4.2.2.1 -/

section IntrinsicComplex

open scoped Classical

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

local notation "S" => PowerSeries (𝓞 H)
local notation "P[" ι "]" => MvPolynomial ι (PowerSeries (𝓞 H))
local notation "memH" => presentationMap_ker_mem_h (H := H)

private theorem presentationMap_rename_ker_le {R R' ι κ : Type} [CommRing R] [Algebra (𝓞 H) R]
    [CommRing R'] [Algebra (𝓞 H) R'] (f : R →ₐ[𝓞 H] R') (u : ι → R) (v : κ → R')
    (φ : ι → κ) (hφ : ∀ i, f (u i) = v (φ i)) :
    (RingHom.ker (presentationMap H u)).map (MvPolynomial.rename φ).toRingHom ≤
      RingHom.ker (presentationMap H v) := by
  have hcomp : (presentationMap H v).comp (MvPolynomial.rename φ).toRingHom =
      f.toRingHom.comp (presentationMap H u) := by
    apply MvPolynomial.ringHom_ext
    · intro s
      change presentationMap H v (MvPolynomial.rename φ (MvPolynomial.C s)) =
        f (presentationMap H u (MvPolynomial.C s))
      rw [MvPolynomial.rename_C]
      simp only [presentationMap, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, AlgHom.commutes]
    · intro i
      change presentationMap H v (MvPolynomial.rename φ (MvPolynomial.X i)) =
        f (presentationMap H u (MvPolynomial.X i))
      rw [MvPolynomial.rename_X]
      simp only [presentationMap, MvPolynomial.eval₂Hom_X']
      exact (hφ i).symm
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  change ((presentationMap H v).comp (MvPolynomial.rename φ).toRingHom) a = 0
  rw [hcomp]
  change f (presentationMap H u a) = 0
  rw [show presentationMap H u a = 0 from ha, map_zero]
local notation "kerLE" => presentationMap_rename_ker_le (H := H)

private structure PresentationAlgebraFamily (H Λ : Type) [Field H] [NumberField H]
    [CommRing Λ] where
  obj : ∀ (ι : Type) (K : Ideal (MvPolynomial ι (PowerSeries (𝓞 H)))),
    MvPolynomial.C PowerSeries.X ∈ K → CommAlgCat.{0} Λ
  map : ∀ {ι κ : Type} {K : Ideal (MvPolynomial ι (PowerSeries (𝓞 H)))}
    {L : Ideal (MvPolynomial κ (PowerSeries (𝓞 H)))} (φ : ι → κ)
    (hh : MvPolynomial.C PowerSeries.X ∈ K) (hh' : MvPolynomial.C PowerSeries.X ∈ L)
    (_hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L), obj ι K hh ⟶ obj κ L hh'
  map_id : ∀ {ι : Type} {K : Ideal (MvPolynomial ι (PowerSeries (𝓞 H)))}
    (hh : MvPolynomial.C PowerSeries.X ∈ K)
    (hKL : K.map (MvPolynomial.rename id).toRingHom ≤ K), map id hh hh hKL = 𝟙 (obj ι K hh)
  map_comp : ∀ {ι κ μ : Type} {K : Ideal (MvPolynomial ι (PowerSeries (𝓞 H)))}
    {L : Ideal (MvPolynomial κ (PowerSeries (𝓞 H)))}
    {N : Ideal (MvPolynomial μ (PowerSeries (𝓞 H)))} (φ : ι → κ) (ψ : κ → μ)
    (hhK : MvPolynomial.C PowerSeries.X ∈ K) (hhL : MvPolynomial.C PowerSeries.X ∈ L)
    (hhN : MvPolynomial.C PowerSeries.X ∈ N)
    (hKL : K.map (MvPolynomial.rename φ).toRingHom ≤ L)
    (hLN : L.map (MvPolynomial.rename ψ).toRingHom ≤ N)
    (hKN : K.map (MvPolynomial.rename (ψ ∘ φ)).toRingHom ≤ N),
    map (ψ ∘ φ) hhK hhN hKN = map φ hhK hhL hKL ≫ map ψ hhL hhN hLN

private theorem paf_cosimplicial_map_id {Λ : Type} [CommRing Λ]
    (A : PresentationAlgebraFamily H Λ) (R : Type) [CommRing R] [Algebra (𝓞 H) R]
    (U : Finset R) (a : SimplexCategory) :
    A.map (fun p : Fin (a.len + 1) × U ↦ ((𝟙 a : a ⟶ a).toOrderHom p.1, p.2))
        (memH _) (memH _) (kerLE (AlgHom.id (𝓞 H) R) _ _ _ fun _ ↦ rfl) =
      𝟙 (A.obj (Fin (a.len + 1) × U)
          (RingHom.ker (presentationMap H fun p : Fin (a.len + 1) × U ↦ p.2.val)) (memH _)) :=
  A.map_id _ _
private theorem paf_cosimplicial_map_comp {Λ : Type} [CommRing Λ]
    (A : PresentationAlgebraFamily H Λ) (R : Type) [CommRing R] [Algebra (𝓞 H) R]
    (U : Finset R) {a b d : SimplexCategory} (θ₁ : a ⟶ b) (θ₂ : b ⟶ d) :
    A.map (fun p : Fin (a.len + 1) × U ↦ ((θ₁ ≫ θ₂).toOrderHom p.1, p.2))
        (memH (fun p : Fin (a.len + 1) × U ↦ p.2.val))
        (memH (fun p : Fin (d.len + 1) × U ↦ p.2.val))
        (kerLE (AlgHom.id (𝓞 H) R) _ _ _ fun _ ↦ rfl) =
      A.map (fun p : Fin (a.len + 1) × U ↦ (θ₁.toOrderHom p.1, p.2))
          (memH (fun p : Fin (a.len + 1) × U ↦ p.2.val))
          (memH (fun p : Fin (b.len + 1) × U ↦ p.2.val))
          (kerLE (AlgHom.id (𝓞 H) R) _ _ _ fun _ ↦ rfl) ≫
        A.map (fun p : Fin (b.len + 1) × U ↦ (θ₂.toOrderHom p.1, p.2))
          (memH (fun p : Fin (b.len + 1) × U ↦ p.2.val))
          (memH (fun p : Fin (d.len + 1) × U ↦ p.2.val))
          (kerLE (AlgHom.id (𝓞 H) R) _ _ _ fun _ ↦ rfl) :=
  A.map_comp (fun p : Fin (a.len + 1) × U ↦ (θ₁.toOrderHom p.1, p.2))
    (fun p : Fin (b.len + 1) × U ↦ (θ₂.toOrderHom p.1, p.2)) _ _ _ _ _ _
private def pafCosimplicial {Λ : Type} [CommRing Λ] (A : PresentationAlgebraFamily H Λ)
    (R : Type) [CommRing R] [Algebra (𝓞 H) R] (U : Finset R) :
    CosimplicialObject (CommAlgCat.{0} Λ) where
  obj a := A.obj (Fin (a.len + 1) × U)
    (RingHom.ker (presentationMap H fun p : Fin (a.len + 1) × U ↦ p.2.val)) (memH _)
  map {a _} θ := A.map (fun p : Fin (a.len + 1) × U ↦ (θ.toOrderHom p.1, p.2))
    (memH _) (memH _) (kerLE (AlgHom.id (𝓞 H) R) _ _ _ fun _ ↦ rfl)
  map_id a := paf_cosimplicial_map_id A R U a
  map_comp θ₁ θ₂ := paf_cosimplicial_map_comp A R U θ₁ θ₂
private theorem pafCosimplicialMap_nat {Λ : Type} [CommRing Λ]
    (A : PresentationAlgebraFamily H Λ) {R R' : Type} [CommRing R] [Algebra (𝓞 H) R]
    [CommRing R'] [Algebra (𝓞 H) R'] (f : R →ₐ[𝓞 H] R') {U : Finset R} {V : Finset R'}
    (hUV : ∀ u ∈ U, f u ∈ V) {a b : SimplexCategory} (θ : a ⟶ b) :
    (pafCosimplicial A R U).map θ ≫
        A.map (fun p : Fin (b.len + 1) × U ↦ (p.1, (⟨f p.2.val, hUV p.2.val p.2.property⟩ : V)))
          (memH _) (memH _) (kerLE f _ _ _ fun _ ↦ rfl) =
      A.map (fun p : Fin (a.len + 1) × U ↦ (p.1, (⟨f p.2.val, hUV p.2.val p.2.property⟩ : V)))
          (memH _) (memH _) (kerLE f _ _ _ fun _ ↦ rfl) ≫
        (pafCosimplicial A R' V).map θ :=
  (A.map_comp (fun p : Fin (a.len + 1) × U ↦ (θ.toOrderHom p.1, p.2))
      (fun p : Fin (b.len + 1) × U ↦ (p.1, (⟨f p.2.val, hUV p.2.val p.2.property⟩ : V)))
      (memH _) (memH _) (memH _) (kerLE (AlgHom.id (𝓞 H) R) _ _ _ fun _ ↦ rfl)
      (kerLE f _ _ _ fun _ ↦ rfl) (kerLE f _ _ _ fun _ ↦ rfl)).symm.trans
    (A.map_comp (fun p : Fin (a.len + 1) × U ↦ (p.1, (⟨f p.2.val, hUV p.2.val p.2.property⟩ : V)))
      (fun p : Fin (a.len + 1) × V ↦ (θ.toOrderHom p.1, p.2))
      (memH _) (memH _) (memH _) (kerLE f _ _ _ fun _ ↦ rfl)
      (kerLE (AlgHom.id (𝓞 H) R') _ _ _ fun _ ↦ rfl) (kerLE f _ _ _ fun _ ↦ rfl))
private def pafCosimplicialMap {Λ : Type} [CommRing Λ] (A : PresentationAlgebraFamily H Λ)
    {R R' : Type} [CommRing R] [Algebra (𝓞 H) R] [CommRing R'] [Algebra (𝓞 H) R']
    (f : R →ₐ[𝓞 H] R') {U : Finset R} {V : Finset R'} (hUV : ∀ u ∈ U, f u ∈ V) :
    pafCosimplicial A R U ⟶ pafCosimplicial A R' V where
  app a := A.map (fun p : Fin (a.len + 1) × U ↦ (p.1, (⟨f p.2.val, hUV p.2.val p.2.property⟩ : V)))
    (memH _) (memH _) (kerLE f _ _ _ fun _ ↦ rfl)
  naturality _ _ θ := pafCosimplicialMap_nat A f hUV θ
private theorem pafDiagram_map_id {Λ : Type} [CommRing Λ] (A : PresentationAlgebraFamily H Λ)
    {R : Type} [CommRing R] [Algebra (𝓞 H) R] (U : Finset R)
    (hUU : ∀ u ∈ U, AlgHom.id (𝓞 H) R u ∈ U) :
    pafCosimplicialMap A (AlgHom.id (𝓞 H) R) hUU = 𝟙 (pafCosimplicial A R U) := by
  apply NatTrans.ext
  funext a
  exact A.map_id _ _
private theorem pafDiagram_map_comp {Λ : Type} [CommRing Λ] (A : PresentationAlgebraFamily H Λ)
    {R : Type} [CommRing R] [Algebra (𝓞 H) R] {U V W : Finset R} (h₁ : U ⟶ V) (h₂ : V ⟶ W) :
    pafCosimplicialMap A (AlgHom.id (𝓞 H) R) (fun _ hu ↦ leOfHom (h₁ ≫ h₂) hu) =
      pafCosimplicialMap A (AlgHom.id (𝓞 H) R) (fun _ hu ↦ leOfHom h₁ hu) ≫
        pafCosimplicialMap A (AlgHom.id (𝓞 H) R) (fun _ hu ↦ leOfHom h₂ hu) := by
  apply NatTrans.ext
  funext a
  exact A.map_comp (fun p : Fin (a.len + 1) × U ↦ (p.1, (⟨p.2.val, leOfHom h₁ p.2.property⟩ : V)))
    (fun p : Fin (a.len + 1) × V ↦ (p.1, (⟨p.2.val, leOfHom h₂ p.2.property⟩ : W)))
    _ _ _ _ _ _
private def pafDiagram {Λ : Type} [CommRing Λ] (A : PresentationAlgebraFamily H Λ)
    (R : Type) [CommRing R] [Algebra (𝓞 H) R] :
    Finset R ⥤ CosimplicialObject (CommAlgCat.{0} Λ) where
  obj U := pafCosimplicial A R U
  map h := pafCosimplicialMap A (AlgHom.id (𝓞 H) R) (fun _ hu ↦ leOfHom h hu)
  map_id U := pafDiagram_map_id A U (fun _ hu ↦ hu)
  map_comp h₁ h₂ := pafDiagram_map_comp A h₁ h₂
section PafMapComp

private theorem pafCosimplicialMap_comp' {Λ : Type} [CommRing Λ]
    (A : PresentationAlgebraFamily H Λ) {R R' R'' : Type} [CommRing R] [Algebra (𝓞 H) R]
    [CommRing R'] [Algebra (𝓞 H) R'] [CommRing R''] [Algebra (𝓞 H) R'']
    (k : R →ₐ[𝓞 H] R') (l : R' →ₐ[𝓞 H] R'') {U : Finset R} {V : Finset R'} {W : Finset R''}
    (h₁ : ∀ u ∈ U, k u ∈ V) (h₂ : ∀ u ∈ V, l u ∈ W) (h₃ : ∀ u ∈ U, (l.comp k) u ∈ W) :
    pafCosimplicialMap A (l.comp k) h₃ =
      pafCosimplicialMap A k h₁ ≫ pafCosimplicialMap A l h₂ := by
  apply NatTrans.ext
  funext a
  exact A.map_comp
    (fun p : Fin (a.len + 1) × U ↦ (p.1, (⟨k p.2.val, h₁ p.2.val p.2.property⟩ : V)))
    (fun p : Fin (a.len + 1) × V ↦ (p.1, (⟨l p.2.val, h₂ p.2.val p.2.property⟩ : W)))
    _ _ _ _ _ _

end PafMapComp

private theorem pafColimitMap_nat {Λ : Type} [CommRing Λ] (A : PresentationAlgebraFamily H Λ)
    {R R' : CommAlgCat.{0} (𝓞 H)} (f : R ⟶ R') {U V : Finset R} (h : U ⟶ V) :
    (pafDiagram A R).map h ≫ (pafCosimplicialMap A f.hom
        (fun _ hu ↦ Finset.mem_image_of_mem f.hom hu) ≫
          colimit.ι (pafDiagram A R') (V.image f.hom)) =
      (pafCosimplicialMap A f.hom (fun _ hu ↦ Finset.mem_image_of_mem f.hom hu) ≫
        colimit.ι (pafDiagram A R') (U.image f.hom)) ≫
      ((Functor.const (Finset R)).obj (colimit (pafDiagram A R'))).map h := by
  have hsub : U.image f.hom ≤ V.image f.hom := by
    intro x hx
    obtain ⟨u, hu, hux⟩ := Finset.mem_image.mp hx
    exact hux ▸ Finset.mem_image_of_mem f.hom (leOfHom h hu)
  have hsq : (pafDiagram A R).map h ≫
        pafCosimplicialMap A f.hom (fun _ hu ↦ Finset.mem_image_of_mem f.hom hu) =
      pafCosimplicialMap A f.hom (fun _ hu ↦ Finset.mem_image_of_mem f.hom hu) ≫
        (pafDiagram A R').map (homOfLE hsub) :=
    (pafCosimplicialMap_comp' A (AlgHom.id (𝓞 H) R) f.hom (fun _ hu ↦ leOfHom h hu)
        (fun _ hu ↦ Finset.mem_image_of_mem f.hom hu)
        (fun _ hu ↦ Finset.mem_image_of_mem f.hom (leOfHom h hu))).symm.trans
      (pafCosimplicialMap_comp' A f.hom (AlgHom.id (𝓞 H) R')
        (fun _ hu ↦ Finset.mem_image_of_mem f.hom hu) (fun _ hu ↦ hsub hu)
        (fun _ hu ↦ Finset.mem_image_of_mem f.hom (leOfHom h hu)))
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ colimit.ι (pafDiagram A R') (V.image f.hom)) hsq).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (pafCosimplicialMap A f.hom
    (fun _ hu ↦ Finset.mem_image_of_mem f.hom hu) ≫ ·)
      (colimit.w (pafDiagram A R') (homOfLE hsub))).trans ?_
  exact (Category.comp_id _).symm
private def pafColimitMap {Λ : Type} [CommRing Λ] (A : PresentationAlgebraFamily H Λ)
    {R R' : CommAlgCat.{0} (𝓞 H)} (f : R ⟶ R') :
    colimit (pafDiagram A R) ⟶ colimit (pafDiagram A R') :=
  colimit.desc (pafDiagram A R)
    { pt := colimit (pafDiagram A R')
      ι := { app := fun U ↦ pafCosimplicialMap A f.hom
               (fun _ hu ↦ Finset.mem_image_of_mem f.hom hu) ≫
                 colimit.ι (pafDiagram A R') (U.image f.hom)
             naturality := fun _ _ h ↦ pafColimitMap_nat A f h } }
private theorem pafColimitMap_id {Λ : Type} [CommRing Λ] (A : PresentationAlgebraFamily H Λ)
    (R : CommAlgCat.{0} (𝓞 H)) : pafColimitMap A (𝟙 R) = 𝟙 _ := by
  refine colimit.hom_ext fun U ↦ ?_
  have hle : U ≤ U.image (CommAlgCat.Hom.hom (𝟙 R)) := fun x hx ↦
    Finset.mem_image_of_mem (CommAlgCat.Hom.hom (𝟙 R)) hx
  have hmap : pafCosimplicialMap A (CommAlgCat.Hom.hom (𝟙 R))
        (fun _ hu ↦ Finset.mem_image_of_mem (CommAlgCat.Hom.hom (𝟙 R)) hu) =
      (pafDiagram A R).map (homOfLE hle) := by
    apply NatTrans.ext
    funext a
    rfl
  refine (colimit.ι_desc _ U).trans ?_
  refine (congrArg
    (· ≫ colimit.ι (pafDiagram A R) (U.image (CommAlgCat.Hom.hom (𝟙 R)))) hmap).trans ?_
  refine (colimit.w (pafDiagram A R) (homOfLE hle)).trans ?_
  exact (Category.comp_id _).symm
private theorem pafColimitMap_comp {Λ : Type} [CommRing Λ] (A : PresentationAlgebraFamily H Λ)
    {R R' R'' : CommAlgCat.{0} (𝓞 H)} (f : R ⟶ R') (g : R' ⟶ R'') :
    pafColimitMap A (f ≫ g) = pafColimitMap A f ≫ pafColimitMap A g := by
  refine colimit.hom_ext fun U ↦ ?_
  have hf : colimit.ι (pafDiagram A R) U ≫ pafColimitMap A f =
      pafCosimplicialMap A f.hom (fun _ hu ↦ Finset.mem_image_of_mem f.hom hu) ≫
        colimit.ι (pafDiagram A R') (U.image f.hom) := colimit.ι_desc _ U
  have hg : colimit.ι (pafDiagram A R') (U.image f.hom) ≫ pafColimitMap A g =
      pafCosimplicialMap A g.hom (fun _ hu ↦ Finset.mem_image_of_mem g.hom hu) ≫
        colimit.ι (pafDiagram A R'') ((U.image f.hom).image g.hom) :=
    colimit.ι_desc _ (U.image f.hom)
  have hfg : colimit.ι (pafDiagram A R) U ≫ pafColimitMap A (f ≫ g) =
      pafCosimplicialMap A (f ≫ g).hom (fun _ hu ↦ Finset.mem_image_of_mem (f ≫ g).hom hu) ≫
        colimit.ι (pafDiagram A R'') (U.image (f ≫ g).hom) := colimit.ι_desc _ U
  have hsub : (U.image f.hom).image g.hom ≤ U.image (f ≫ g).hom := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
    obtain ⟨u, hu, huy⟩ := Finset.mem_image.mp hy
    exact hyx ▸ huy ▸ Finset.mem_image_of_mem (f ≫ g).hom hu
  have hmid : ∀ y ∈ U.image f.hom, g.hom y ∈ U.image (f ≫ g).hom := by
    intro y hy
    obtain ⟨u, hu, huy⟩ := Finset.mem_image.mp hy
    exact huy ▸ Finset.mem_image_of_mem (f ≫ g).hom hu
  have hA : pafCosimplicialMap A (f ≫ g).hom
        (fun _ hu ↦ Finset.mem_image_of_mem (f ≫ g).hom hu) =
      pafCosimplicialMap A f.hom (fun _ hu ↦ Finset.mem_image_of_mem f.hom hu) ≫
        (pafCosimplicialMap A g.hom (fun _ hu ↦ Finset.mem_image_of_mem g.hom hu) ≫
          (pafDiagram A R'').map (homOfLE hsub)) :=
    (pafCosimplicialMap_comp' A f.hom g.hom
        (fun _ hu ↦ Finset.mem_image_of_mem f.hom hu) hmid
        (fun _ hu ↦ Finset.mem_image_of_mem (f ≫ g).hom hu)).trans
      (congrArg (fun k ↦ pafCosimplicialMap A f.hom
          (fun _ hu ↦ Finset.mem_image_of_mem f.hom hu) ≫ k)
        (pafCosimplicialMap_comp' A g.hom (AlgHom.id (𝓞 H) R'')
          (fun _ hu ↦ Finset.mem_image_of_mem g.hom hu) (fun _ hu ↦ hsub hu) hmid))
  have hR : colimit.ι (pafDiagram A R) U ≫ (pafColimitMap A f ≫ pafColimitMap A g) =
      pafCosimplicialMap A f.hom (fun _ hu ↦ Finset.mem_image_of_mem f.hom hu) ≫
        (pafCosimplicialMap A g.hom (fun _ hu ↦ Finset.mem_image_of_mem g.hom hu) ≫
          colimit.ι (pafDiagram A R'') ((U.image f.hom).image g.hom)) :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pafColimitMap A g) hf).trans
        ((Category.assoc _ _ _).trans
          (congrArg (pafCosimplicialMap A f.hom
            (fun _ hu ↦ Finset.mem_image_of_mem f.hom hu) ≫ ·) hg)))
  have hL : pafCosimplicialMap A (f ≫ g).hom
        (fun _ hu ↦ Finset.mem_image_of_mem (f ≫ g).hom hu) ≫
      colimit.ι (pafDiagram A R'') (U.image (f ≫ g).hom) =
      pafCosimplicialMap A f.hom (fun _ hu ↦ Finset.mem_image_of_mem f.hom hu) ≫
        (pafCosimplicialMap A g.hom (fun _ hu ↦ Finset.mem_image_of_mem g.hom hu) ≫
          colimit.ι (pafDiagram A R'') ((U.image f.hom).image g.hom)) :=
    (congrArg (· ≫ colimit.ι (pafDiagram A R'') (U.image (f ≫ g).hom)) hA).trans
      ((Category.assoc _ _ _).trans
        (congrArg (pafCosimplicialMap A f.hom
            (fun _ hu ↦ Finset.mem_image_of_mem f.hom hu) ≫ ·)
          ((Category.assoc _ _ _).trans
            (congrArg (pafCosimplicialMap A g.hom
                (fun _ hu ↦ Finset.mem_image_of_mem g.hom hu) ≫ ·)
              (colimit.w (pafDiagram A R'') (homOfLE hsub))))))
  exact hfg.trans (hL.trans hR.symm)
private def pafColimitFunctor {Λ : Type} [CommRing Λ] (A : PresentationAlgebraFamily H Λ) :
    CommAlgCat.{0} (𝓞 H) ⥤ CosimplicialObject (CommAlgCat.{0} Λ) where
  obj R := colimit (pafDiagram A R)
  map f := pafColimitMap A f
  map_id R := pafColimitMap_id A R
  map_comp f g := pafColimitMap_comp A f g
private def pafComplexOfSet {Λ : Type} [CommRing Λ] (A : PresentationAlgebraFamily H Λ)
    (R : Type) [CommRing R] [Algebra (𝓞 H) R] (U : Finset R) :
    CochainComplex (ModuleCat.{0} Λ) ℕ :=
  (AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{0} Λ)).obj
    (pafCosimplicial A R U ⋙
      forget₂ (CommAlgCat.{0} Λ) (AlgCat.{0} Λ) ⋙ forget₂ (AlgCat.{0} Λ) (ModuleCat.{0} Λ))
private def pafComplexFunctor {Λ : Type} [CommRing Λ] (A : PresentationAlgebraFamily H Λ) :
    CommAlgCat.{0} (𝓞 H) ⥤ CochainComplex (ModuleCat.{0} Λ) ℕ :=
  pafColimitFunctor A ⋙
    (Functor.whiskeringRight _ _ _).obj
      (forget₂ (CommAlgCat.{0} Λ) (AlgCat.{0} Λ) ⋙ forget₂ (AlgCat.{0} Λ) (ModuleCat.{0} Λ)) ⋙
    AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{0} Λ)
private def adamsFamily : PresentationAlgebraFamily H S where
  obj _ K hh := CommAlgCat.of S (factorialCompletion M K hh)
  map φ hh hh' hKL := CommAlgCat.ofHom (factorialCompletionRename M φ hh hh' hKL)
  map_id hh hKL := by ext x; exact AlgHom.congr_fun (factorialCompletionRename_id M hh hKL) x
  map_comp φ ψ hhK hhL hhN hKL hLN hKN := by
    ext x; exact AlgHom.congr_fun (factorialCompletionRename_comp M φ ψ hhK hhL hhN hKL hLN hKN) x

/-- Paper: Complete III.4.2.2, (III.4.2.2.1), p. 312. Cosimplicial `S`-algebra `Ê(P^•, K^•)`
for a finite subset `U : Finset R` (`P^a = S[X_{j,u} : 0 ≤ j ≤ a, u ∈ U]`, `X_{j,u} ↦ u`). -/
def adamsCosimplicial (R : Type) [CommRing R] [Algebra (𝓞 H) R] (U : Finset R) :
    CosimplicialObject (CommAlgCat.{0} S) := pafCosimplicial (adamsFamily M) R U

/-- Paper: Complete III.4.2.2, (III.4.2.2.1), p. 312. Degree-`a` object of `adamsCosimplicial`. -/
theorem adamsCosimplicial_obj (R : Type) [CommRing R] [Algebra (𝓞 H) R] (U : Finset R)
    (a : SimplexCategory) :
    (adamsCosimplicial M R U).obj a = CommAlgCat.of S (factorialCompletion M
      (RingHom.ker (presentationMap H fun p : Fin (a.len + 1) × U ↦ p.2.val)) (memH _)) := by rfl

/-- Paper: Complete III.4.2.2, (III.4.2.2.1), p. 312. Cofaces/codegeneracies of
`adamsCosimplicial` reindex vertices via `θ.toOrderHom`. -/
theorem adamsCosimplicial_map_toFactorialCompletion (R : Type) [CommRing R] [Algebra (𝓞 H) R]
    (U : Finset R) {a b : SimplexCategory} (θ : a ⟶ b) (p : P[Fin (a.len + 1) × U]) :
    (eqToHom (adamsCosimplicial_obj M R U a).symm ≫ (adamsCosimplicial M R U).map θ ≫
        eqToHom (adamsCosimplicial_obj M R U b)).hom
      (toFactorialCompletion M _ (memH (fun q : Fin (a.len + 1) × U ↦ q.2.val))
        (algebraMap P[Fin (a.len + 1) × U] _ p)) =
      toFactorialCompletion M _ (memH (fun q : Fin (b.len + 1) × U ↦ q.2.val))
        (algebraMap P[Fin (b.len + 1) × U] _
          (MvPolynomial.rename (fun q : Fin (a.len + 1) × U ↦ (θ.toOrderHom q.1, q.2)) p)) := by
  exact factorialCompletionRename_toFactorialCompletion M _ _ _ _ p

/-- Paper: Complete III.4.2.2, (III.4.2.2.1), p. 312. Filtered diagram `U ↦ Ê(P^•_U, K^•_U)`. -/
def adamsCosimplicialDiagram (R : Type) [CommRing R] [Algebra (𝓞 H) R] :
    Finset R ⥤ CosimplicialObject (CommAlgCat.{0} S) := pafDiagram (adamsFamily M) R

/-- Paper: Complete III.4.2.2, (III.4.2.2.1), p. 312. Object action of `adamsCosimplicialDiagram`. -/
theorem adamsCosimplicialDiagram_obj (R : Type) [CommRing R] [Algebra (𝓞 H) R] (U : Finset R) :
    (adamsCosimplicialDiagram M R).obj U = adamsCosimplicial M R U := by rfl

/-- Paper: Complete III.4.2.2, (III.4.2.2.1), p. 312. Transition maps `U ⊆ V` in
`adamsCosimplicialDiagram` act on polynomials by including `U ↪ V`. -/
theorem adamsCosimplicialDiagram_map_toFactorialCompletion (R : Type) [CommRing R]
    [Algebra (𝓞 H) R] {U V : Finset R} (h : U ⟶ V) (a : SimplexCategory)
    (p : P[Fin (a.len + 1) × U]) :
    let hU : ((adamsCosimplicialDiagram M R).obj U).obj a =
        CommAlgCat.of S (factorialCompletion M
          (RingHom.ker (presentationMap H fun q : Fin (a.len + 1) × U ↦ q.2.val)) (memH _)) :=
      (congrArg (fun X ↦ X.obj a) (adamsCosimplicialDiagram_obj M R U)).trans
        (adamsCosimplicial_obj M R U a)
    let hV : ((adamsCosimplicialDiagram M R).obj V).obj a =
        CommAlgCat.of S (factorialCompletion M
          (RingHom.ker (presentationMap H fun q : Fin (a.len + 1) × V ↦ q.2.val)) (memH _)) :=
      (congrArg (fun X ↦ X.obj a) (adamsCosimplicialDiagram_obj M R V)).trans
        (adamsCosimplicial_obj M R V a)
    (eqToHom hU.symm ≫ ((adamsCosimplicialDiagram M R).map h).app a ≫ eqToHom hV).hom
      (toFactorialCompletion M _ (memH (fun q : Fin (a.len + 1) × U ↦ q.2.val))
        (algebraMap P[Fin (a.len + 1) × U] _ p)) =
      toFactorialCompletion M _ (memH (fun q : Fin (a.len + 1) × V ↦ q.2.val))
        (algebraMap P[Fin (a.len + 1) × V] _
          (MvPolynomial.rename
            (fun q : Fin (a.len + 1) × U ↦ (q.1, (⟨q.2.val, leOfHom h q.2.property⟩ : V))) p)) := by
  exact factorialCompletionRename_toFactorialCompletion M _ _ _ _ p

/-- Paper: Complete III.4.2.2, (III.4.2.2.1), p. 312. Cochain complex `C_Ad(R; U) = Tot(Ê(P^•, K^•))`. -/
def adamsComplexOfSet (R : Type) [CommRing R] [Algebra (𝓞 H) R] (U : Finset R) :
    CochainComplex (ModuleCat.{0} S) ℕ := pafComplexOfSet (adamsFamily M) R U

/-- Paper: Complete III.4.2.2, (III.4.2.2.1), p. 312. `C_Ad(R; U)` is the alternating coface
complex of `adamsCosimplicial M R U` in `ModuleCat S`. -/
theorem adamsComplexOfSet_eq (R : Type) [CommRing R] [Algebra (𝓞 H) R] (U : Finset R) :
    adamsComplexOfSet M R U =
      (AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{0} S)).obj
        (adamsCosimplicial M R U ⋙
          forget₂ (CommAlgCat.{0} S) (AlgCat.{0} S) ⋙
            forget₂ (AlgCat.{0} S) (ModuleCat.{0} S)) := by rfl

/-- Paper: Complete III.4.2.2, (III.4.2.2.1), p. 312. Degree-`n` module of `C_Ad(R; U)`. -/
theorem adamsComplexOfSet_X (R : Type) [CommRing R] [Algebra (𝓞 H) R] (U : Finset R) (n : ℕ) :
    (adamsComplexOfSet M R U).X n = ModuleCat.of S (factorialCompletion M
      (RingHom.ker (presentationMap H fun p : Fin (n + 1) × U ↦ p.2.val)) (memH _)) := by rfl

/-- Paper: Complete III.4.2.2, (III.4.2.2.1), p. 312. Induced map `C_Ad(R; U) → C_Ad(R'; V)`. -/
def adamsComplexOfSetMap {R R' : Type} [CommRing R] [Algebra (𝓞 H) R]
    [CommRing R'] [Algebra (𝓞 H) R'] (f : R →ₐ[𝓞 H] R') {U : Finset R} {V : Finset R'}
    (hUV : ∀ u ∈ U, f u ∈ V) : adamsComplexOfSet M R U ⟶ adamsComplexOfSet M R' V :=
  (AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{0} S)).map
    (Functor.whiskerRight (pafCosimplicialMap (adamsFamily M) f hUV)
      (forget₂ (CommAlgCat.{0} S) (AlgCat.{0} S) ⋙ forget₂ (AlgCat.{0} S) (ModuleCat.{0} S)))

/-- Paper: Complete III.4.2.2, (III.4.2.2.1), p. 312. In degree `n`, `adamsComplexOfSetMap`
renames variables along `f : U → V`. -/
theorem adamsComplexOfSetMap_f_toFactorialCompletion {R R' : Type} [CommRing R] [Algebra (𝓞 H) R]
    [CommRing R'] [Algebra (𝓞 H) R'] (f : R →ₐ[𝓞 H] R') {U : Finset R} {V : Finset R'}
    (hUV : ∀ u ∈ U, f u ∈ V) (n : ℕ) (p : P[Fin (n + 1) × U]) :
    (eqToHom (adamsComplexOfSet_X M R U n).symm ≫ (adamsComplexOfSetMap M f hUV).f n ≫
        eqToHom (adamsComplexOfSet_X M R' V n))
      (toFactorialCompletion M _ (memH (fun q : Fin (n + 1) × U ↦ q.2.val))
        (algebraMap P[Fin (n + 1) × U] _ p)) =
      toFactorialCompletion M _ (memH (fun q : Fin (n + 1) × V ↦ q.2.val))
        (algebraMap P[Fin (n + 1) × V] _
          (MvPolynomial.rename
            (fun q : Fin (n + 1) × U ↦ (q.1, (⟨f q.2.val, hUV q.2.val q.2.property⟩ : V))) p)) := by
  exact factorialCompletionRename_toFactorialCompletion M _ _ _ _ p

/-- Paper: Complete Theorem III.4.2.2.1, pp. 312, 314. Intrinsic cosimplicial `S`-algebra functor. -/
def adamsCosimplicialFunctor : CommAlgCat.{0} (𝓞 H) ⥤ CosimplicialObject (CommAlgCat.{0} S) :=
  pafColimitFunctor (adamsFamily M)

/-- Paper: Complete Theorem III.4.2.2.1, pp. 312, 314. Object action of `adamsCosimplicialFunctor`. -/
theorem adamsCosimplicialFunctor_obj (R : CommAlgCat.{0} (𝓞 H)) :
    (adamsCosimplicialFunctor M).obj R = colimit (adamsCosimplicialDiagram M R) := by rfl

/-- Paper: Complete Theorem III.4.2.2.1, p. 312. Intrinsic cochain complex functor `C_Ad`. -/
def adamsComplexFunctor : CommAlgCat.{0} (𝓞 H) ⥤ CochainComplex (ModuleCat.{0} S) ℕ :=
  pafComplexFunctor (adamsFamily M)

/-- Paper: Complete Theorem III.4.2.2.1, p. 312. Object action of `adamsComplexFunctor`. -/
theorem adamsComplexFunctor_obj (R : CommAlgCat.{0} (𝓞 H)) :
    (adamsComplexFunctor M).obj R =
      (AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{0} S)).obj
        ((adamsCosimplicialFunctor M).obj R ⋙
          forget₂ (CommAlgCat.{0} S) (AlgCat.{0} S) ⋙
            forget₂ (AlgCat.{0} S) (ModuleCat.{0} S)) := by rfl

/-- Paper: Complete Theorem III.4.2.2.1, p. 312. `C_Ad` extended by zero to `ℤ`-indexed complexes. -/
@[expose] def adamsComplexExtFunctor : CommAlgCat.{0} (𝓞 H) ⥤ CochainComplex (ModuleCat.{0} S) ℤ :=
  adamsComplexFunctor M ⋙ ComplexShape.embeddingUpNat.extendFunctor _

/-- Paper: Complete Theorem III.4.2.2.1, p. 312. Canonical map `C_Ad(R; U) → C_Ad(R)`. -/
def adamsComplexFromSet (R : CommAlgCat.{0} (𝓞 H)) (U : Finset R) :
    adamsComplexOfSet M R U ⟶ (adamsComplexFunctor M).obj R :=
  (AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{0} S)).map
    (Functor.whiskerRight (colimit.ι (pafDiagram (adamsFamily M) R) U)
      (forget₂ (CommAlgCat.{0} S) (AlgCat.{0} S) ⋙ forget₂ (AlgCat.{0} S) (ModuleCat.{0} S)))

/-- Paper: Complete Theorem III.4.2.2.1, p. 312. `adamsComplexFromSet` is induced by `colimit.ι`. -/
theorem adamsComplexFromSet_eq (R : CommAlgCat.{0} (𝓞 H)) (U : Finset R) :
    let F := AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{0} S)
    adamsComplexFromSet M R U =
      eqToHom ((adamsComplexOfSet_eq M R U).trans
          (congrArg F.obj (congrArg (· ⋙ _) (adamsCosimplicialDiagram_obj M R U).symm))) ≫
        F.map (Functor.whiskerRight (colimit.ι (adamsCosimplicialDiagram M R) U)
          (forget₂ (CommAlgCat.{0} S) (AlgCat.{0} S) ⋙ forget₂ (AlgCat.{0} S) (ModuleCat.{0} S))) ≫
        eqToHom ((congrArg F.obj (congrArg (· ⋙ _) (adamsCosimplicialFunctor_obj M R).symm)).trans
          (adamsComplexFunctor_obj M R).symm) := by
  change adamsComplexFromSet M R U = 𝟙 _ ≫ adamsComplexFromSet M R U ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- Paper: Complete Theorem III.4.2.2.1, p. 312. Compatibility of `C_Ad(R; U) → C_Ad(R)` with
inclusions `U ⊆ V`. -/
theorem adamsComplexFromSet_comp (R : CommAlgCat.{0} (𝓞 H)) {U V : Finset R} (hUV : U ⊆ V) :
    adamsComplexOfSetMap M (AlgHom.id (𝓞 H) R) (fun _ hu ↦ hUV hu) ≫
        adamsComplexFromSet M R V =
      adamsComplexFromSet M R U := by
  let G := (Functor.whiskeringRight SimplexCategory (CommAlgCat.{0} S) (ModuleCat.{0} S)).obj
      (forget₂ (CommAlgCat.{0} S) (AlgCat.{0} S) ⋙ forget₂ (AlgCat.{0} S) (ModuleCat.{0} S)) ⋙
    AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{0} S)
  exact (G.map_comp ((pafDiagram (adamsFamily M) R).map (homOfLE hUV))
      (colimit.ι (pafDiagram (adamsFamily M) R) V)).symm.trans
    (congrArg G.map (colimit.w (pafDiagram (adamsFamily M) R) (homOfLE hUV)))

/-- Paper: Complete Theorem III.4.2.2.1, p. 312. Naturality of `C_Ad(R; U) → C_Ad(R)` in `f`. -/
theorem adamsComplexFromSet_naturality {R R' : CommAlgCat.{0} (𝓞 H)} (f : R ⟶ R')
    (U : Finset R) :
    adamsComplexOfSetMap M f.hom (fun _ hu ↦ Finset.mem_image_of_mem f.hom hu) ≫
        adamsComplexFromSet M R' (U.image f.hom) =
      adamsComplexFromSet M R U ≫ (adamsComplexFunctor M).map f := by
  let G := (Functor.whiskeringRight SimplexCategory (CommAlgCat.{0} S) (ModuleCat.{0} S)).obj
      (forget₂ (CommAlgCat.{0} S) (AlgCat.{0} S) ⋙ forget₂ (AlgCat.{0} S) (ModuleCat.{0} S)) ⋙
    AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{0} S)
  exact (G.map_comp (pafCosimplicialMap (adamsFamily M) f.hom
        (fun _ hu ↦ Finset.mem_image_of_mem f.hom hu))
      (colimit.ι (pafDiagram (adamsFamily M) R') (U.image f.hom))).symm.trans
    ((congrArg G.map (colimit.ι_desc _ U).symm).trans
      (G.map_comp (colimit.ι (pafDiagram (adamsFamily M) R) U)
        ((pafColimitFunctor (adamsFamily M)).map f)))

/-! #### The special-fibre Čech–Alexander complex `C_0` -/

private def specialCechFamily : PresentationAlgebraFamily H (𝓞 H) where
  obj _ K _ := CommAlgCat.of (𝓞 H) (specialFactorialCompletion M K)
  map φ _ _ hKL := CommAlgCat.ofHom (specialFactorialCompletionRename M φ hKL)
  map_id _ hKL := by ext x; exact AlgHom.congr_fun (specialFactorialCompletionRename_id M hKL) x
  map_comp φ ψ _ _ _ hKL hLN hKN := by
    ext x; exact AlgHom.congr_fun (specialFactorialCompletionRename_comp M φ ψ hKL hLN hKN) x

/-- Paper: Complete Theorem III.4.2.2.1, p. 312. Filtered diagram of cosimplicial special-fibre
completions `U ↦ lim_r E_0(P^•_U, K^•_U) / (c_r N_r)`. -/
def specialCechDiagram (R : Type) [CommRing R] [Algebra (𝓞 H) R] :
    Finset R ⥤ CosimplicialObject (CommAlgCat.{0} (𝓞 H)) := pafDiagram (specialCechFamily M) R

/-- Paper: Complete Theorem III.4.2.2.1, p. 312. Degree-`a` object of `specialCechDiagram`. -/
theorem specialCechDiagram_obj (R : Type) [CommRing R] [Algebra (𝓞 H) R] (U : Finset R)
    (a : SimplexCategory) :
    ((specialCechDiagram M R).obj U).obj a = CommAlgCat.of (𝓞 H) (specialFactorialCompletion M
      (RingHom.ker (presentationMap H fun p : Fin (a.len + 1) × U ↦ p.2.val))) := by rfl

/-- Paper: Complete Theorem III.4.2.2.1, p. 312. Cofaces/codegeneracies in `specialCechDiagram`. -/
theorem specialCechDiagram_cosimplicial_map_of (R : Type) [CommRing R] [Algebra (𝓞 H) R]
    (U : Finset R) {a b : SimplexCategory} (θ : a ⟶ b) (p : P[Fin (a.len + 1) × U]) :
    (eqToHom (specialCechDiagram_obj M R U a).symm ≫ ((specialCechDiagram M R).obj U).map θ ≫
        eqToHom (specialCechDiagram_obj M R U b)).hom
      (toSpecialFactorialCompletion M
        (RingHom.ker (presentationMap H fun q : Fin (a.len + 1) × U ↦ q.2.val))
        (toSpecialFibreEnvelope M _ (algebraMap P[Fin (a.len + 1) × U] _ p))) =
      toSpecialFactorialCompletion M
        (RingHom.ker (presentationMap H fun q : Fin (b.len + 1) × U ↦ q.2.val))
        (toSpecialFibreEnvelope M _ (algebraMap P[Fin (b.len + 1) × U] _
          (MvPolynomial.rename (fun q : Fin (a.len + 1) × U ↦ (θ.toOrderHom q.1, q.2)) p))) := by
  exact specialFactorialCompletionRename_toSpecialFactorialCompletion M _ _ p

/-- Paper: Complete Theorem III.4.2.2.1, p. 312. Transition maps `U ⊆ V` in `specialCechDiagram`. -/
theorem specialCechDiagram_map_of (R : Type) [CommRing R] [Algebra (𝓞 H) R]
    {U V : Finset R} (h : U ⟶ V) (a : SimplexCategory) (p : P[Fin (a.len + 1) × U]) :
    (eqToHom (specialCechDiagram_obj M R U a).symm ≫ ((specialCechDiagram M R).map h).app a ≫
        eqToHom (specialCechDiagram_obj M R V a)).hom
      (toSpecialFactorialCompletion M
        (RingHom.ker (presentationMap H fun q : Fin (a.len + 1) × U ↦ q.2.val))
        (toSpecialFibreEnvelope M _ (algebraMap P[Fin (a.len + 1) × U] _ p))) =
      toSpecialFactorialCompletion M
        (RingHom.ker (presentationMap H fun q : Fin (a.len + 1) × V ↦ q.2.val))
        (toSpecialFibreEnvelope M _ (algebraMap P[Fin (a.len + 1) × V] _ (MvPolynomial.rename
          (fun q : Fin (a.len + 1) × U ↦ (q.1, (⟨q.2.val, leOfHom h q.2.property⟩ : V))) p))) := by
  exact specialFactorialCompletionRename_toSpecialFactorialCompletion M _ _ p

/-- Paper: Complete Theorem III.4.2.2.1, p. 312. Special-fibre Čech–Alexander complex for `U`. -/
def specialCechComplexOfSet (R : Type) [CommRing R] [Algebra (𝓞 H) R] (U : Finset R) :
    CochainComplex (ModuleCat.{0} (𝓞 H)) ℕ := pafComplexOfSet (specialCechFamily M) R U

/-- Paper: Complete Theorem III.4.2.2.1, p. 312. `specialCechComplexOfSet` via alternating cofaces. -/
theorem specialCechComplexOfSet_eq (R : Type) [CommRing R] [Algebra (𝓞 H) R] (U : Finset R) :
    specialCechComplexOfSet M R U =
      (AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{0} (𝓞 H))).obj
        ((specialCechDiagram M R).obj U ⋙
          forget₂ (CommAlgCat.{0} (𝓞 H)) (AlgCat.{0} (𝓞 H)) ⋙
            forget₂ (AlgCat.{0} (𝓞 H)) (ModuleCat.{0} (𝓞 H))) := by rfl

/-- Paper: Complete Theorem III.4.2.2.1, p. 312. Degree-`n` module of `specialCechComplexOfSet`. -/
theorem specialCechComplexOfSet_X (R : Type) [CommRing R] [Algebra (𝓞 H) R] (U : Finset R)
    (n : ℕ) :
    (specialCechComplexOfSet M R U).X n = ModuleCat.of (𝓞 H) (specialFactorialCompletion M
      (RingHom.ker (presentationMap H fun p : Fin (n + 1) × U ↦ p.2.val))) := by rfl

/-- Paper: Complete Theorem III.4.2.2.1 and §III.4.2.2.1, pp. 312, 314. Functorial special-fibre
Čech–Alexander complex `C_0` as filtered colimit over `U : Finset R`. -/
def specialCechFunctor : CommAlgCat.{0} (𝓞 H) ⥤ CochainComplex (ModuleCat.{0} (𝓞 H)) ℕ :=
  pafComplexFunctor (specialCechFamily M)

/-- Paper: Complete Theorem III.4.2.2.1 and §III.4.2.2.1, pp. 312, 314. Object action of
`specialCechFunctor`. -/
theorem specialCechFunctor_obj (R : CommAlgCat.{0} (𝓞 H)) :
    (specialCechFunctor M).obj R =
      (AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{0} (𝓞 H))).obj
        (colimit (specialCechDiagram M R) ⋙
          forget₂ (CommAlgCat.{0} (𝓞 H)) (AlgCat.{0} (𝓞 H)) ⋙
            forget₂ (AlgCat.{0} (𝓞 H)) (ModuleCat.{0} (𝓞 H))) := by rfl

/-! #### The division fields `K_{w,j}`, twisted algebras `R_{w,j}`, décalage, and Bockstein -/

section SiteA2Domain

private theorem siteA2_isAdicComplete_integers (w : HeightOneSpectrum (𝓞 H)) :
    IsAdicComplete (IsLocalRing.maximalIdeal (w.adicCompletionIntegers H))
      (w.adicCompletionIntegers H) :=
  (HeightOneSpectrum.isAdic_maximalIdeal_adicCompletionIntegers (K := H) w).isAdicComplete_iff.mpr
    ⟨inferInstance, inferInstance⟩

private theorem siteA2_quotient_isDomain_of_eisenstein {A : Type} [CommRing A] [IsDomain A]
    [IsLocalRing A] [IsPrincipalIdealRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A] (P : Polynomial A) (hmonic : P.Monic)
    (hEis : P.IsEisensteinAt (IsLocalRing.maximalIdeal A)) (hdeg : 0 < P.natDegree) :
    IsDomain (PowerSeries A ⧸ Ideal.span {(P : PowerSeries A)}) := by
  have hirr : Irreducible P :=
    hEis.irreducible (IsLocalRing.maximalIdeal.isMaximal A).isPrime hmonic.isPrimitive hdeg
  have hprime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
  have hspan : (Ideal.span {P}).IsPrime :=
    (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime
  have hdom : IsDomain (Polynomial A ⧸ Ideal.span {P}) :=
    (Ideal.Quotient.isDomain_iff_prime (Ideal.span {P})).mpr hspan
  have hdist : P.IsDistinguishedAt (IsLocalRing.maximalIdeal A) :=
    ⟨hEis.isWeaklyEisensteinAt, hmonic⟩
  exact hdist.algEquivQuotient.symm.toMulEquiv.isDomain (Polynomial A ⧸ Ideal.span {P})

end SiteA2Domain

/-- Paper: Complete Theorem III.4.2.2.1, p. 312. For `w ∣ v` and `j ≥ 1`, `d_{v,j}` is associated
to a monic Eisenstein polynomial in `D_w = V_w⟦h⟧`, so `D_w / (d_{v,j})` is an integral domain. -/
theorem localDivisionFactor_quotient_isDomain {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ+) :
    IsDomain (PowerSeries (w.adicCompletionIntegers H) ⧸
      Ideal.span {M.localDivisionFactor v w j.val}) := by
  rw [show j.val = (j.val - 1) + 1 from (Nat.sub_add_cancel j.property).symm]
  obtain ⟨P, u, hmonic, hEis, hdeg, hd⟩ := M.localDivisionFactor_exists_eisenstein hw (j.val - 1)
  rw [hd, Ideal.span_singleton_mul_left_unit u.isUnit]
  have := siteA2_isAdicComplete_integers (H := H) w
  refine siteA2_quotient_isDomain_of_eisenstein P hmonic hEis ?_
  rw [hdeg]
  have hq := HeightOneSpectrum.one_lt_absNorm v
  exact mul_pos (pow_pos (by omega) _) (by omega)

/-- Paper: Complete Theorem III.4.2.2.1, p. 312. Division field `K_{w,j} = Frac(D_w / (d_{v,j}))`. -/
@[expose] def divisionField (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (j : ℕ+) : Type :=
  FractionRing (PowerSeries (w.adicCompletionIntegers H) ⧸
    Ideal.span {M.localDivisionFactor v w j.val})
instance instCommRingDivisionFieldLubinTate (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (j : ℕ+) : CommRing (divisionField M v w j) :=
  inferInstanceAs (CommRing (FractionRing (PowerSeries (w.adicCompletionIntegers H) ⧸
    Ideal.span {M.localDivisionFactor v w j.val})))
instance instAlgebraQuotDivisionFieldLubinTate (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (j : ℕ+) :
    Algebra (PowerSeries (w.adicCompletionIntegers H) ⧸
      Ideal.span {M.localDivisionFactor v w j.val}) (divisionField M v w j) :=
  inferInstanceAs (Algebra (PowerSeries (w.adicCompletionIntegers H) ⧸
      Ideal.span {M.localDivisionFactor v w j.val})
    (FractionRing (PowerSeries (w.adicCompletionIntegers H) ⧸
      Ideal.span {M.localDivisionFactor v w j.val})))

/-- Paper: Complete Theorem III.4.2.2.1, p. 312. Canonical map `S → D_w → D_w/(d_{v,j}) → K_{w,j}`. -/
@[expose] def toDivisionField (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (j : ℕ+) : S →+* divisionField M v w j :=
  (algebraMap (PowerSeries (w.adicCompletionIntegers H) ⧸
      Ideal.span {M.localDivisionFactor v w j.val}) (divisionField M v w j)).comp
    ((Ideal.Quotient.mk (Ideal.span {M.localDivisionFactor v w j.val})).comp (localDiscMap w))

/-- Paper: Complete Theorem III.4.2.2.1, p. 312. Distinct one-field wrapper carrying the
Frobenius-twisted `B`-algebra structure `B →^{σ_v^j} B → K_{w,j}` on `K_{w,j}` (non-reducible to
`divisionField` so no `Algebra (𝓞 H)` unfolding diamond can arise). -/
structure twistedDivisionField (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (j : ℕ+) : Type where
  val : divisionField M v w j

instance instCommRingTwistedDivisionFieldLubinTate (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (j : ℕ+) : CommRing (twistedDivisionField M v w j) :=
  Equiv.commRing
    { toFun := twistedDivisionField.val, invFun := twistedDivisionField.mk,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Paper: Complete Theorem III.4.2.2.1, p. 312. Underlying ring isomorphism identifying
`twistedDivisionField` with `divisionField`. -/
@[expose] def twistedDivisionFieldEquiv (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (j : ℕ+) :
    twistedDivisionField M v w j ≃+* divisionField M v w j where
  toFun x := x.val
  invFun y := ⟨y⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

instance instAlgebraBTwistedDivisionFieldLubinTate (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (j : ℕ+) : Algebra (𝓞 H) (twistedDivisionField M v w j) :=
  (((twistedDivisionFieldEquiv M v w j).symm.toRingHom.comp (toDivisionField M v w j)).comp
    (PowerSeries.C.comp
      (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v) ^ j.val)).toRingHom)).toAlgebra
instance instAlgebraKTwistedDivisionFieldLubinTate (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (j : ℕ+) :
    Algebra (divisionField M v w j) (twistedDivisionField M v w j) :=
  (twistedDivisionFieldEquiv M v w j).symm.toRingHom.toAlgebra

/-- Paper: Complete Theorem III.4.2.2.1, p. 312. Under `twistedDivisionFieldEquiv`, the
`B`-algebra map on `twistedDivisionField` is `B →^{σ_v^j} B → K_{w,j}`. -/
theorem twistedDivisionField_algebraMap_B (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (j : ℕ+) (b : 𝓞 H) :
    twistedDivisionFieldEquiv M v w j (algebraMap (𝓞 H) (twistedDivisionField M v w j) b) =
      toDivisionField M v w j
        (PowerSeries.C (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v) ^ j.val) b)) := by rfl

/-- Paper: Complete Theorem III.4.2.2.1, p. 312. Twisted base change `R_{w,j} = R ⊗_{B,σ_v^j} K_{w,j}`. -/
@[expose] def divisionFibreAlgebra (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (j : ℕ+) (R : Type) [CommRing R] [Algebra (𝓞 H) R] : Type :=
  TensorProduct (𝓞 H) (twistedDivisionField M v w j) R
instance instCommRingDivisionFibreAlgebraLubinTate (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (j : ℕ+) (R : Type) [CommRing R] [Algebra (𝓞 H) R] :
    CommRing (divisionFibreAlgebra M v w j R) :=
  inferInstanceAs (CommRing (TensorProduct (𝓞 H) (twistedDivisionField M v w j) R))
instance instAlgebraDivisionFibreAlgebraLubinTate (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (j : ℕ+) (R : Type) [CommRing R] [Algebra (𝓞 H) R] :
    Algebra (divisionField M v w j) (divisionFibreAlgebra M v w j R) :=
  ((Algebra.TensorProduct.includeLeft : twistedDivisionField M v w j →ₐ[𝓞 H]
      TensorProduct (𝓞 H) (twistedDivisionField M v w j) R).toRingHom.comp
    (twistedDivisionFieldEquiv M v w j).symm.toRingHom).toAlgebra

/-- The full subcategory of smooth finitely presented `B`-algebras (`B = 𝓞 H`). -/
@[expose] def smoothBAlgebras (H : Type) [Field H] [NumberField H] :
    ObjectProperty (CommAlgCat.{0} (𝓞 H)) := fun R ↦ Algebra.Smooth (𝓞 H) R

section DivisionHelpers

variable (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (j : ℕ+)

private theorem divisionFibreAlgebraMap_commutes {R R' : CommAlgCat.{0} (𝓞 H)} (f : R ⟶ R')
    (k : divisionField M v w j) :
    (Algebra.TensorProduct.map (AlgHom.id (𝓞 H) (twistedDivisionField M v w j)) f.hom)
        (algebraMap (divisionField M v w j) (divisionFibreAlgebra M v w j R) k) =
      algebraMap (divisionField M v w j) (divisionFibreAlgebra M v w j R') k := by
  change (Algebra.TensorProduct.map (AlgHom.id (𝓞 H) (twistedDivisionField M v w j)) f.hom)
    ((⟨k⟩ : twistedDivisionField M v w j) ⊗ₜ[𝓞 H] (1 : R)) =
      (⟨k⟩ : twistedDivisionField M v w j) ⊗ₜ[𝓞 H] (1 : R')
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
private def divisionFibreAlgebraMap {R R' : CommAlgCat.{0} (𝓞 H)} (f : R ⟶ R') :
    divisionFibreAlgebra M v w j R →ₐ[divisionField M v w j] divisionFibreAlgebra M v w j R' where
  __ := (Algebra.TensorProduct.map (AlgHom.id (𝓞 H) (twistedDivisionField M v w j)) f.hom).toRingHom
  commutes' k := divisionFibreAlgebraMap_commutes M v w j f k
private def deRhamDivisionMap {R R' : CommAlgCat.{0} (𝓞 H)} (f : R ⟶ R') :
    KaehlerDifferential.deRhamComplex (divisionField M v w j) (divisionFibreAlgebra M v w j R) ⟶
      KaehlerDifferential.deRhamComplex (divisionField M v w j) (divisionFibreAlgebra M v w j R') :=
  letI : Algebra (divisionFibreAlgebra M v w j R) (divisionFibreAlgebra M v w j R') :=
    (divisionFibreAlgebraMap M v w j f).toRingHom.toAlgebra
  haveI : IsScalarTower (divisionField M v w j)
      (divisionFibreAlgebra M v w j R) (divisionFibreAlgebra M v w j R') :=
    IsScalarTower.of_algebraMap_eq' (divisionFibreAlgebraMap M v w j f).comp_algebraMap.symm
  KaehlerDifferential.deRhamComplexMap (divisionField M v w j)
    (divisionFibreAlgebra M v w j R) (divisionFibreAlgebra M v w j R')

section

private theorem sw340_r41_deRhamMap_comp {k A B C : Type}
    [CommRing k] [CommRing A] [CommRing B] [CommRing C]
    [Algebra k A] [Algebra k B] [Algebra k C]
    (f : A →ₐ[k] B) (g : B →ₐ[k] C) (h : A →ₐ[k] C) (hh : h = g.comp f) :
    letI : Algebra A B := f.toRingHom.toAlgebra
    letI : Algebra B C := g.toRingHom.toAlgebra
    letI : Algebra A C := h.toRingHom.toAlgebra
    let : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
    let : IsScalarTower k B C := IsScalarTower.of_algebraMap_eq' g.comp_algebraMap.symm
    let : IsScalarTower k A C := IsScalarTower.of_algebraMap_eq' h.comp_algebraMap.symm
    KaehlerDifferential.deRhamComplexMap k A C =
      KaehlerDifferential.deRhamComplexMap k A B ≫ KaehlerDifferential.deRhamComplexMap k B C := by
  subst h
  letI : Algebra A B := f.toRingHom.toAlgebra
  letI : Algebra B C := g.toRingHom.toAlgebra
  letI : Algebra A C := (g.comp f).toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  have : IsScalarTower k B C := IsScalarTower.of_algebraMap_eq' g.comp_algebraMap.symm
  have : IsScalarTower k A C := IsScalarTower.of_algebraMap_eq' (g.comp f).comp_algebraMap.symm
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq' rfl
  exact (KaehlerDifferential.deRhamComplexMap_comp k A B C).symm

end

section

private theorem deRhamMap_id_helper {k A : Type} [CommRing k] [CommRing A] [ka : Algebra k A]
    (f : A →ₐ[k] A) (hf : f = AlgHom.id k A) :
    let a : Algebra A A := f.toRingHom.toAlgebra
    let h : @IsScalarTower k A A ka.toSMul a.toSMul ka.toSMul :=
      @IsScalarTower.of_algebraMap_eq' k A A _ _ _ ka a ka f.comp_algebraMap.symm
    @KaehlerDifferential.deRhamComplexMap k A A _ _ _ ka ka a h =
      𝟙 (KaehlerDifferential.deRhamComplex k A) := by
  subst f
  exact KaehlerDifferential.deRhamComplexMap_self k A

end

private theorem deRhamDivisionMap_id (R : CommAlgCat.{0} (𝓞 H)) :
    deRhamDivisionMap M v w j (𝟙 R) = 𝟙 _ := by
  refine deRhamMap_id_helper (divisionFibreAlgebraMap M v w j (𝟙 R)) ?_
  apply AlgHom.toRingHom_injective
  have h : Algebra.TensorProduct.map (AlgHom.id (𝓞 H) (twistedDivisionField M v w j))
      (AlgHom.id (𝓞 H) R) = AlgHom.id (𝓞 H) _ := Algebra.TensorProduct.map_id
  exact congrArg AlgHom.toRingHom h
private theorem deRhamDivisionMap_comp {R R' R'' : CommAlgCat.{0} (𝓞 H)} (f : R ⟶ R')
    (f' : R' ⟶ R'') :
    deRhamDivisionMap M v w j (f ≫ f') =
      deRhamDivisionMap M v w j f ≫ deRhamDivisionMap M v w j f' := by
  refine sw340_r41_deRhamMap_comp (divisionFibreAlgebraMap M v w j f)
    (divisionFibreAlgebraMap M v w j f') (divisionFibreAlgebraMap M v w j (f ≫ f')) ?_
  apply AlgHom.toRingHom_injective
  exact congrArg AlgHom.toRingHom (Algebra.TensorProduct.map_id_comp f'.hom f.hom)

end DivisionHelpers

/-- Paper: Complete Theorem III.4.2.2.1, (III.4.2.2.2)–(III.4.2.2.3), p. 312. De Rham complex
functor `R ↦ Ω^•_{R_{w,j} / K_{w,j}}` on smooth `B`-algebras (extended by zero to `ℤ`). -/
def deRhamDivisionFunctor (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H)) (j : ℕ+) :
    (smoothBAlgebras H).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} (divisionField M v w j)) ℤ :=
  let F : (smoothBAlgebras H).FullSubcategory ⥤
      CochainComplex (ModuleCat.{0} (divisionField M v w j)) ℕ :=
    { obj := fun R ↦ KaehlerDifferential.deRhamComplex _ (divisionFibreAlgebra M v w j R.obj)
      map := fun f ↦ deRhamDivisionMap M v w j f.hom
      map_id := fun R ↦ deRhamDivisionMap_id M v w j R.obj
      map_comp := fun f f' ↦ deRhamDivisionMap_comp M v w j f.hom f'.hom }
  F ⋙ ComplexShape.embeddingUpNat.extendFunctor _

/-- Paper: Complete Theorem III.4.2.2.1, (III.4.2.2.2)–(III.4.2.2.3), p. 312. Object action of
`deRhamDivisionFunctor`. -/
theorem deRhamDivisionFunctor_obj (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 H))
    (j : ℕ+) (R : (smoothBAlgebras H).FullSubcategory) :
    (deRhamDivisionFunctor M v w j).obj R =
      (KaehlerDifferential.deRhamComplex (divisionField M v w j)
        (divisionFibreAlgebra M v w j R.obj)).extend ComplexShape.embeddingUpNat := by rfl

/-! #### Functoriality helpers for reused `ADII.Hab.{decalage, bockstein, IsLEta}` -/

section DecalageBocksteinMaps

variable {Λ : Type} [CommRing Λ]
local notation "Cpx" => CochainComplex (ModuleCat Λ) ℤ

private theorem decalageMap_mem (t : Λ) {K L : Cpx} (f : K ⟶ L) (i : ℤ) (x : K.X i)
    (hx : x ∈ Masullo.ADII.Hab.decalageCycles t K i) :
    (f.f i).hom x ∈ Masullo.ADII.Hab.decalageCycles t L i := by
  rcases (Masullo.ADII.Hab.mem_decalageCycles_iff t K i x).mp hx with ⟨y, hy⟩
  refine (Masullo.ADII.Hab.mem_decalageCycles_iff t L i _).mpr ⟨(f.f (i + 1)).hom y, ?_⟩
  rw [← map_smul, hy]
  exact (ModuleCat.comp_apply _ _ x).symm.trans
    ((congrArg (fun φ : K.X i ⟶ L.X (i + 1) ↦ φ.hom x) (f.comm i (i + 1)).symm).trans
      (ModuleCat.comp_apply _ _ x))
private theorem decalageMap_comm (t : Λ) {K L : Cpx} (hK : ∀ i, IsSMulRegular (K.X i) t)
    (hL : ∀ i, IsSMulRegular (L.X i) t) (f : K ⟶ L) (i : ℤ) :
    Masullo.ADII.Hab.decalageD t L hL i ∘ₗ (f.f i).hom.restrict (decalageMap_mem t f i) =
      (f.f (i + 1)).hom.restrict (decalageMap_mem t f (i + 1)) ∘ₗ
        Masullo.ADII.Hab.decalageD t K hK i := by
  ext x; apply hL (i + 1)
  change t • Masullo.ADII.Hab.decalageDiv t L hL i _ =
    t • (f.f (i + 1)).hom (Masullo.ADII.Hab.decalageDiv t K hK i x)
  rw [Masullo.ADII.Hab.smul_decalageDiv, ← map_smul, Masullo.ADII.Hab.smul_decalageDiv]
  exact (ModuleCat.comp_apply _ _ x.val).symm.trans
    ((congrArg (fun φ : K.X i ⟶ L.X (i + 1) ↦ φ.hom x.val) (f.comm i (i + 1))).trans
      (ModuleCat.comp_apply _ _ x.val))
private def decalageMap (t : Λ) {K L : Cpx} (hK : ∀ i, IsSMulRegular (K.X i) t)
    (hL : ∀ i, IsSMulRegular (L.X i) t) (f : K ⟶ L) :
    Masullo.ADII.Hab.decalage t K hK ⟶ Masullo.ADII.Hab.decalage t L hL :=
  CochainComplex.ofHom (fun i ↦ ModuleCat.ofHom ((f.f i).hom.restrict (decalageMap_mem t f i)))
    (fun i ↦ by
      rw [Masullo.ADII.Hab.decalage_d, Masullo.ADII.Hab.decalage_d]
      exact (ModuleCat.hom_ext (decalageMap_comm t hK hL f i)).symm)
private theorem bocksteinMap_le (t : Λ) {K L : Cpx} (f : K ⟶ L) (i : ℤ) :
    Masullo.ADII.Hab.bocksteinRel t K i ≤
      (Masullo.ADII.Hab.bocksteinRel t L i).comap
        ((f.f i).hom.restrict (decalageMap_mem t f i)) := by
  intro x hx
  have hmap : Submodule.map (f.f i).hom
      (LinearMap.range (LinearMap.lsmul Λ (K.X i) t) ⊔ ⨆ j : ℤ, LinearMap.range (K.d j i).hom) ≤
      LinearMap.range (LinearMap.lsmul Λ (L.X i) t) ⊔ ⨆ j : ℤ, LinearMap.range (L.d j i).hom := by
    rw [Submodule.map_sup, sup_le_iff]; refine ⟨?_, ?_⟩
    · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
      exact Submodule.mem_sup_left ⟨(f.f i).hom y, (map_smul (f.f i).hom t y).symm⟩
    · rw [Submodule.map_iSup]; refine iSup_le fun j ↦ ?_
      rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
      refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem j ⟨(f.f j).hom y, ?_⟩)
      exact (ModuleCat.comp_apply _ _ y).symm.trans
        ((congrArg (fun φ : K.X j ⟶ L.X i ↦ φ.hom y) (f.comm j i)).trans
          (ModuleCat.comp_apply _ _ y))
  exact hmap (Submodule.mem_map_of_mem hx)
private theorem bocksteinMap_comm (t : Λ) {K L : Cpx} (hK : ∀ i, IsSMulRegular (K.X i) t)
    (hL : ∀ i, IsSMulRegular (L.X i) t) (f : K ⟶ L) (i : ℤ) :
    (Masullo.ADII.Hab.bockstein t K hK).d i (i + 1) ≫
        ModuleCat.ofHom ((Masullo.ADII.Hab.bocksteinRel t K (i + 1)).mapQ _
          ((f.f (i + 1)).hom.restrict (decalageMap_mem t f (i + 1))) (bocksteinMap_le t f (i + 1))) =
      ModuleCat.ofHom ((Masullo.ADII.Hab.bocksteinRel t K i).mapQ _
        ((f.f i).hom.restrict (decalageMap_mem t f i)) (bocksteinMap_le t f i)) ≫
      (Masullo.ADII.Hab.bockstein t L hL).d i (i + 1) := by
  rw [Masullo.ADII.Hab.bockstein_d, Masullo.ADII.Hab.bockstein_d]
  ext q; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (Masullo.ADII.Hab.bocksteinRel t K i) q
  exact congrArg (Submodule.Quotient.mk (p := Masullo.ADII.Hab.bocksteinRel t L (i + 1)))
    (LinearMap.congr_fun (decalageMap_comm t hK hL f i).symm x)
private def bocksteinMap (t : Λ) {K L : Cpx} (hK : ∀ i, IsSMulRegular (K.X i) t)
    (hL : ∀ i, IsSMulRegular (L.X i) t) (f : K ⟶ L) :
    Masullo.ADII.Hab.bockstein t K hK ⟶ Masullo.ADII.Hab.bockstein t L hL :=
  CochainComplex.ofHom (fun i ↦ ModuleCat.ofHom ((Masullo.ADII.Hab.bocksteinRel t K i).mapQ _
    ((f.f i).hom.restrict (decalageMap_mem t f i)) (bocksteinMap_le t f i)))
    (fun i ↦ bocksteinMap_comm t hK hL f i)
private theorem decalageMap_id (t : Λ) {K : Cpx} (hK : ∀ i, IsSMulRegular (K.X i) t) :
    decalageMap t hK hK (𝟙 K) = 𝟙 _ := by ext i x; rfl
private theorem decalageMap_comp (t : Λ) {K L N : Cpx} (hK : ∀ i, IsSMulRegular (K.X i) t)
    (hL : ∀ i, IsSMulRegular (L.X i) t) (hN : ∀ i, IsSMulRegular (N.X i) t)
    (f : K ⟶ L) (g : L ⟶ N) :
    decalageMap t hK hN (f ≫ g) = decalageMap t hK hL f ≫ decalageMap t hL hN g := by ext i x; rfl
private theorem bocksteinMap_id (t : Λ) {K : Cpx} (hK : ∀ i, IsSMulRegular (K.X i) t) :
    bocksteinMap t hK hK (𝟙 K) = 𝟙 _ := by
  ext i q; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (Masullo.ADII.Hab.bocksteinRel t K i) q
  rfl
private theorem bocksteinMap_comp (t : Λ) {K L N : Cpx} (hK : ∀ i, IsSMulRegular (K.X i) t)
    (hL : ∀ i, IsSMulRegular (L.X i) t) (hN : ∀ i, IsSMulRegular (N.X i) t)
    (f : K ⟶ L) (g : L ⟶ N) :
    bocksteinMap t hK hN (f ≫ g) = bocksteinMap t hK hL f ≫ bocksteinMap t hL hN g := by
  ext i q; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (Masullo.ADII.Hab.bocksteinRel t K i) q
  rfl

end DecalageBocksteinMaps

/-! #### Theorem III.4.2.2.1 (Independence of presentation & rational Hodge–Tate comparison) -/

section

private theorem divisionFactor_isRegular (v : HeightOneSpectrum (𝓞 F)) (j : ℕ+) :
    IsRegular (M.divisionFactor v j.val) := by
  apply isRegular_iff_ne_zero.mpr
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero j.ne_zero
  intro hz
  have hπ : c.pi v ≠ 0 := by
    intro hz
    have hs := c.generates v
    rw [hz, Ideal.span_singleton_zero] at hs
    exact Ideal.map_ne_bot_of_ne_bot v.ne_bot hs.symm
  have h := congrArg PowerSeries.constantCoeff hz
  rw [ha, M.divisionFactor_constantCoeff, map_zero] at h
  exact (map_ne_zero_iff _ (RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal v) ^ a)).injective).mpr
    hπ h

/-- The coefficient map to a division field factors through a flat extension
of the principal division quotient. -/
private theorem toDivisionField_flat_factor (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 H)) (j : ℕ+) :
    ∃ g : (S ⧸ Ideal.span {M.divisionFactor v j.val}) →+* divisionField M v w j,
      g.Flat ∧ g.comp (Ideal.Quotient.mk _) = toDivisionField M v w j := by
  let D := PowerSeries (w.adicCompletionIntegers H)
  let I : Ideal S := Ideal.span {M.divisionFactor v j.val}
  let J : Ideal D := Ideal.span {M.localDivisionFactor v w j.val}
  let f := localDiscMap w
  have hf : f.Flat :=
    LubinTateScalar.powerSeriesMap_flat (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have hJ : I.map f = J := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  let q := Ideal.quotientMap (I.map f) f Ideal.le_comap_map
  let e := Ideal.quotEquivOfEq hJ
  let m := algebraMap (D ⧸ J) (divisionField M v w j)
  refine ⟨m.comp (e.toRingHom.comp q), ?_, ?_⟩
  · have hm : m.Flat := LubinTateScalar.fractionRing_flat (D ⧸ J)
    exact ((RingHom.flat_quotientMap f hf I).comp
      (RingHom.Flat.of_bijective e.bijective)).comp hm
  · apply RingHom.ext
    intro x
    rfl

end


/-- Paper: Complete Theorem III.4.2.2.1, p. 312. For `t = d_{v,j}` (`j ≥ 1`), `t` acts regularly
on every term of `C_Ad(R)`. The regularity statement applies to arbitrary `B`-algebras:
the filtration shift for `t` allows cancellation in the ambient localization. -/
theorem adamsComplexExt_divisionFactor_regular (R : CommAlgCat.{0} (𝓞 H))
    (v : HeightOneSpectrum (𝓞 F)) (j : ℕ+) (i : ℤ) :
    IsSMulRegular (((adamsComplexExtFunctor M).obj R).X i) (M.divisionFactor v j.val) := by
  let C := (adamsComplexFunctor M).obj R
  let e := ComplexShape.embeddingUpNat
  change IsSMulRegular ((C.extend e).X i) (M.divisionFactor v j.val)
  by_cases hi : ∃ n, e.f n = i
  · obtain ⟨n, hn⟩ := hi
    let iso := C.extendXIso e hn
    have hnat : IsSMulRegular (C.X n) (M.divisionFactor v j.val) := by
      let ev := (evaluation SimplexCategory (CommAlgCat.{0} S)).obj ⦋n⦌
      let D := adamsCosimplicialDiagram M R ⋙ ev
      let ic := preservesColimitIso ev (adamsCosimplicialDiagram M R)
      have hC : C.X n = ModuleCat.of S (ev.obj (colimit (adamsCosimplicialDiagram M R))) := by
        dsimp only [C]
        rw [adamsComplexFunctor_obj, adamsCosimplicialFunctor_obj]
        rfl
      apply (congrArg (fun X : ModuleCat S ↦ IsSMulRegular X (M.divisionFactor v j.val)) hC).mpr
      have hr : IsSMulRegular (↑(colimit D : CommAlgCat.{0} S)) (M.divisionFactor v j.val) := by
        apply LubinTateRegularity.filteredColimit_regular
        intro U
        have hU := congrArg (fun X ↦ X.obj ⦋n⦌) (adamsCosimplicialDiagram_obj M R U)
        exact (congrArg (fun X : CommAlgCat S ↦ IsSMulRegular X (M.divisionFactor v j.val))
          (hU.trans (adamsCosimplicial_obj M R U ⦋n⦌))).mpr
            (LubinTateRegularity.factorialCompletion_divisionFactor_regular M _ _ v j)
      intro x y exy
      apply (ConcreteCategory.bijective_of_isIso ic.hom).1
      exact hr ((ic.hom.hom.toLinearMap.map_smul _ x).symm.trans
        ((congrArg ic.hom.hom exy).trans (ic.hom.hom.toLinearMap.map_smul _ y)))
    intro x y h
    apply (ConcreteCategory.bijective_of_isIso iso.hom).1
    exact hnat ((iso.hom.hom.map_smul _ x).symm.trans
      ((congrArg iso.hom.hom h).trans (iso.hom.hom.map_smul _ y)))
  · have := ModuleCat.subsingleton_of_isZero (C.isZero_extend_X e i fun n hn ↦ hi ⟨n, hn⟩)
    exact Function.injective_of_subsingleton _

/-- Paper: Complete Theorem III.4.2.2.1, (III.4.2.2.3), p. 312. Functorial décalage
`R ↦ η_{d_{v,j}} C_Ad(R)` on smooth `B`-algebras. -/
def adamsDecalageFunctor (v : HeightOneSpectrum (𝓞 F)) (j : ℕ+) :
    (smoothBAlgebras H).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} S) ℤ where
  obj R := Masullo.ADII.Hab.decalage (M.divisionFactor v j.val)
    ((adamsComplexExtFunctor M).obj R.obj) (adamsComplexExt_divisionFactor_regular M R.obj v j)
  map f := decalageMap (M.divisionFactor v j.val)
    (adamsComplexExt_divisionFactor_regular M _ v j)
    (adamsComplexExt_divisionFactor_regular M _ v j) ((adamsComplexExtFunctor M).map f.hom)
  map_id R := by
    change decalageMap _ _ _ ((adamsComplexExtFunctor M).map (𝟙 R.obj)) = 𝟙 _
    rw [(adamsComplexExtFunctor M).map_id]; exact decalageMap_id _ _
  map_comp f f' := by
    change decalageMap _ _ _ ((adamsComplexExtFunctor M).map (f.hom ≫ f'.hom)) = _
    rw [(adamsComplexExtFunctor M).map_comp]; exact decalageMap_comp _ _ _ _ _ _

/-- Paper: Complete Theorem III.4.2.2.1, (III.4.2.2.3), p. 312. Object action of `adamsDecalageFunctor`. -/
theorem adamsDecalageFunctor_obj (v : HeightOneSpectrum (𝓞 F)) (j : ℕ+)
    (R : (smoothBAlgebras H).FullSubcategory) :
    (adamsDecalageFunctor M v j).obj R =
      Masullo.ADII.Hab.decalage (M.divisionFactor v j.val)
        ((adamsComplexExtFunctor M).obj R.obj)
        (adamsComplexExt_divisionFactor_regular M R.obj v j) := by rfl

/-- Paper: Complete Theorem III.4.2.2.1, (III.4.2.2.3), p. 312. Morphism action of `adamsDecalageFunctor`. -/
theorem adamsDecalageFunctor_map_apply (v : HeightOneSpectrum (𝓞 F)) (j : ℕ+)
    {R R' : (smoothBAlgebras H).FullSubcategory} (f : R ⟶ R') (i : ℤ)
    (x : Masullo.ADII.Hab.decalageCycles (M.divisionFactor v j.val)
      ((adamsComplexExtFunctor M).obj R.obj) i) :
    ((eqToHom (congrArg (fun C ↦ C.X i) (adamsDecalageFunctor_obj M v j R)).symm ≫
        ((adamsDecalageFunctor M v j).map f).f i ≫
        eqToHom (congrArg (fun C ↦ C.X i) (adamsDecalageFunctor_obj M v j R'))) x).val =
      (((adamsComplexExtFunctor M).map f.hom).f i) x.val := by rfl

/-- Paper: Complete Theorem III.4.2.2.1, (III.4.2.2.2), p. 312. Functorial Bockstein complex
`R ↦ (H^•(C_Ad(R) / d_{v,j}), β_{d_{v,j}})` on smooth `B`-algebras. -/
def adamsBocksteinFunctor (v : HeightOneSpectrum (𝓞 F)) (j : ℕ+) :
    (smoothBAlgebras H).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} S) ℤ where
  obj R := Masullo.ADII.Hab.bockstein (M.divisionFactor v j.val)
    ((adamsComplexExtFunctor M).obj R.obj) (adamsComplexExt_divisionFactor_regular M R.obj v j)
  map f := bocksteinMap (M.divisionFactor v j.val)
    (adamsComplexExt_divisionFactor_regular M _ v j)
    (adamsComplexExt_divisionFactor_regular M _ v j) ((adamsComplexExtFunctor M).map f.hom)
  map_id R := by
    change bocksteinMap _ _ _ ((adamsComplexExtFunctor M).map (𝟙 R.obj)) = 𝟙 _
    rw [(adamsComplexExtFunctor M).map_id]; exact bocksteinMap_id _ _
  map_comp f f' := by
    change bocksteinMap _ _ _ ((adamsComplexExtFunctor M).map (f.hom ≫ f'.hom)) = _
    rw [(adamsComplexExtFunctor M).map_comp]; exact bocksteinMap_comp _ _ _ _ _ _

/-- Paper: Complete Theorem III.4.2.2.1, (III.4.2.2.2), p. 312. Object action of `adamsBocksteinFunctor`. -/
theorem adamsBocksteinFunctor_obj (v : HeightOneSpectrum (𝓞 F)) (j : ℕ+)
    (R : (smoothBAlgebras H).FullSubcategory) :
    (adamsBocksteinFunctor M v j).obj R =
      Masullo.ADII.Hab.bockstein (M.divisionFactor v j.val)
        ((adamsComplexExtFunctor M).obj R.obj)
        (adamsComplexExt_divisionFactor_regular M R.obj v j) := by rfl

/-- Paper: Complete Theorem III.4.2.2.1, (III.4.2.2.2), p. 312. Morphism action of `adamsBocksteinFunctor`. -/
theorem adamsBocksteinFunctor_map_apply (v : HeightOneSpectrum (𝓞 F)) (j : ℕ+)
    {R R' : (smoothBAlgebras H).FullSubcategory} (f : R ⟶ R') (i : ℤ)
    (x : Masullo.ADII.Hab.decalageCycles (M.divisionFactor v j.val)
      ((adamsComplexExtFunctor M).obj R.obj) i) :
    (eqToHom (congrArg (fun C ↦ C.X i) (adamsBocksteinFunctor_obj M v j R)).symm ≫
        ((adamsBocksteinFunctor M v j).map f).f i ≫
        eqToHom (congrArg (fun C ↦ C.X i) (adamsBocksteinFunctor_obj M v j R')))
      (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk
        ((eqToHom (congrArg (fun C ↦ C.X i) (adamsDecalageFunctor_obj M v j R)).symm ≫
          ((adamsDecalageFunctor M v j).map f).f i ≫
          eqToHom (congrArg (fun C ↦ C.X i) (adamsDecalageFunctor_obj M v j R'))) x) := by rfl

section

/-- Paper: Complete Theorem III.4.2.2.1, pp. 312–314.
For a generating presentation, adjoining a single new generator induces a
quasi-isomorphism of the finite-presentation Adams complexes. -/
private theorem adamsComplex_insert_quasiIso (R : (smoothBAlgebras H).FullSubcategory)
    (U : Finset R.obj) (a : R.obj) (ha : a ∉ U)
    (hU : Algebra.adjoin (𝓞 H) (U : Set R.obj) = ⊤) :
    QuasiIso (adamsComplexOfSetMap M (AlgHom.id (𝓞 H) R.obj)
      (V := insert a U) (fun _ hu ↦ Finset.mem_insert_of_mem hu)) := by sorry

-- The colimit of the cochain complexes is computed degreewise on underlying modules.
private theorem pafComplex_colimit_quasiIso {Λ : Type} [CommRing Λ]
    (A : PresentationAlgebraFamily H Λ) (R : CommAlgCat.{0} (𝓞 H)) (U : Finset R) :
    let D := pafDiagram A R
    let G := (Functor.whiskeringRight SimplexCategory (CommAlgCat.{0} Λ) (ModuleCat.{0} Λ)).obj
      (forget₂ (CommAlgCat.{0} Λ) (AlgCat.{0} Λ) ⋙ forget₂ (AlgCat.{0} Λ) (ModuleCat.{0} Λ)) ⋙
      AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{0} Λ)
    (∀ (V : Finset R) (hUV : U ⊆ V), QuasiIso ((D ⋙ G).map (homOfLE hUV))) →
      QuasiIso (G.map (colimit.ι D U)) := by
  intro D G h
  have hcol : IsColimit (G.mapCocone (colimit.cocone D)) := by
    apply HomologicalComplex.isColimitOfEval
    intro n
    apply isColimitOfReflects (forget (ModuleCat.{0} Λ))
    let F := (commAlgCatEquivUnder (CommRingCat.of Λ)).functor ⋙ Under.forget _ ⋙ forget CommRingCat
    exact isColimitOfPreserves F
      (isColimitOfPreserves ((evaluation SimplexCategory (CommAlgCat.{0} Λ)).obj ⦋n⦌)
        (colimit.isColimit D))
  change QuasiIso (G.map (colimit.ι D U))
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let Hn := HomologicalComplex.homologyFunctor (ModuleCat.{0} Λ) (ComplexShape.up ℕ) n
  have : PreservesColimitsOfShape (Finset R) Hn := inferInstanceAs (PreservesColimitsOfShape (Finset R)
    (HomologicalComplex.shortComplexFunctor _ _ n ⋙ ShortComplex.homologyFunctor _))
  have hev : ((D ⋙ G) ⋙ Hn).IsEventuallyConstantFrom U := fun V a ↦
    (quasiIsoAt_iff_isIso_homologyMap _ n).mp
      ((quasiIso_iff _).mp (h V (leOfHom a)) n)
  exact hev.isIso_ι_of_isColimit (isColimitOfPreserves Hn hcol)

end

/-- Paper: Complete Theorem III.4.2.2.1 (Independence), p. 312. Inclusions `U ⊆ V` of finite
generating sets induce quasi-isomorphisms `C_Ad(R; U) → C_Ad(R; V)` and `C_Ad(R; U) → C_Ad(R)`. -/
theorem adamsComplex_inclusion_quasiIso (R : (smoothBAlgebras H).FullSubcategory)
    (U V : Finset R.obj) (hU : Algebra.adjoin (𝓞 H) (U : Set R.obj) = ⊤) (hUV : U ⊆ V) :
    QuasiIso (adamsComplexOfSetMap M (AlgHom.id (𝓞 H) R.obj) (fun _ hu ↦ hUV hu)) ∧
      QuasiIso (adamsComplexFromSet M R.obj U) := by
  let D := pafDiagram (adamsFamily M) R.obj
  let G := (Functor.whiskeringRight SimplexCategory (CommAlgCat.{0} S) (ModuleCat.{0} S)).obj
      (forget₂ (CommAlgCat.{0} S) (AlgCat.{0} S) ⋙ forget₂ (AlgCat.{0} S) (ModuleCat.{0} S)) ⋙
    AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{0} S)
  have ht (W : Finset R.obj) (hUW : U ⊆ W) : QuasiIso ((D ⋙ G).map (homOfLE hUW)) :=
    LubinTateRegularity.finiteSubset_inclusion_quasiIso (D ⋙ G) U W hU hUW (adamsComplex_insert_quasiIso M R)
  exact ⟨ht V hUV, pafComplex_colimit_quasiIso (adamsFamily M) R.obj U ht⟩

section TheoremGlobalDerived

attribute [local instance] HasDerivedCategory.standard

open CochainComplex.DerivedExtensionScalars
open scoped ChangeOfRings

/-- Paper: Complete Theorem III.4.2.2.1, p. 312. Intrinsic complex `C_Ad` valued in `D(S)`. -/
@[expose] def adamsDerivedFunctor : CommAlgCat.{0} (𝓞 H) ⥤ DerivedCategory (ModuleCat.{0} S) :=
  adamsComplexExtFunctor M ⋙ DerivedCategory.Q

section SiteAFactorialZero

private theorem siteA_factorialSeries_zero : factorialSeries M 0 = 1 := by
  have h1 : (fun v : HeightOneSpectrum (𝓞 F) ↦
      ∏ j ∈ Finset.Icc 1 0, M.divisionFactor v j ^ (0 / v.asIdeal.absNorm ^ j)) =
      fun _ : HeightOneSpectrum (𝓞 F) ↦ (1 : PowerSeries (𝓞 H)) := by
    funext v
    rw [Finset.Icc_eq_empty (by omega), Finset.prod_empty]
  rw [factorialSeries, h1, finprod_one]

private theorem siteA_scalarFactorial_zero : scalarFactorial M 0 = 1 := by
  rw [scalarFactorial, siteA_factorialSeries_zero, map_one]

private theorem siteA_specialLevel_zero {ι : Type} (K : Ideal P[ι]) :
    (specialFactorialSystem M K).level 0 = ⊤ := by
  rw [specialFactorialSystem_level, siteA_scalarFactorial_zero, map_one,
    Ideal.span_singleton_one, specialOrderIdeal, pow_zero, Ideal.one_eq_top, Ideal.map_top, Ideal.comap_top,
    Ideal.top_mul]

private theorem siteA_level_le_comap {R ι : Type} [CommRing R] [Algebra (𝓞 H) R] [Finite ι]
    (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R)
    (hu : Function.Surjective (presentationMap H u)) (n : ℕ) :
    (hFactorialSystem M (RingHom.ker (presentationMap H u)) (memH u)).level n ≤
      ((specialFactorialSystem M (RingHom.ker (presentationMap H u))).level n).comap
        (toSpecialFibreEnvelope M (RingHom.ker (presentationMap H u))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [siteA_specialLevel_zero, Ideal.comap_top]
    exact le_top
  · have hcof := hFactorialFiltration_cofinal M hR u hu n hn
    rw [hFactorialSystem_level]
    exact Ideal.map_le_iff_le_comap.mp hcof.2

end SiteAFactorialZero
/-- Paper: Complete Lemma III.4.2.1.2, (III.4.2.1.9), p. 311.
Reduction on compatible families is induced level by level by `ρ : E → E₀`. It is surjective,
has kernel generated by `h`, and multiplication by `h` on `Ê` is injective. -/
theorem factorialCompletion_reduce_h {R ι : Type} [CommRing R] [Algebra (𝓞 H) R] [Finite ι]
    (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R) (hu : Function.Surjective (presentationMap H u)) :
    let K := RingHom.ker (presentationMap H u)
    let hh := presentationMap_ker_mem_h (H := H) u
    let A := factorialCompletion M K hh
    let B₀ := specialFactorialCompletion M K
    let ρ := toSpecialFibreEnvelope M K
    let T := hFactorialSystem M K hh
    let T₀ := specialFactorialSystem M K
    ∃ q : A →+* B₀,
      (∃ h : ∀ n, T.level n ≤ (T₀.level n).comap ρ, q = T.map T₀ ρ id monotone_id h) ∧
      Function.Surjective q ∧
      RingHom.ker q = Ideal.span {algebraMap S A PowerSeries.X} ∧
      IsSMulRegular A (PowerSeries.X : S) := by sorry

/-- Paper: Complete Theorem III.4.2.2.1, pp. 312–313, and III.4.2.2.1, p. 314.
The derived-to-ordinary comparison at `h = 0` is invertible, and the natural cochain comparison
with `C₀` restricts to reduction by `ρ` in each degree of every generating presentation. -/
theorem adamsComplex_specialFibre_comparison :
    let f := PowerSeries.constantCoeff (R := 𝓞 H)
    let D := derivedExtensionScalarsGeneral.{0,0,0} f
    let G := (ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℕ)
    ∃ e : (smoothBAlgebras H).ι ⋙ adamsComplexFunctor M ⋙ G ≅
          (smoothBAlgebras H).ι ⋙ specialCechFunctor M,
      ∀ R : (smoothBAlgebras H).FullSubcategory,
        IsIso (D.comparison.app ((adamsComplexExtFunctor M).obj R.obj)) ∧
        ∀ (U : Finset R.obj), Algebra.adjoin (𝓞 H) (U : Set R.obj) = ⊤ → ∀ n : ℕ,
          let u := fun p : Fin (n + 1) × U ↦ p.2.val
          let K := RingHom.ker (presentationMap H u)
          let hh := presentationMap_ker_mem_h (H := H) u
          ∃ hu : Function.Surjective (presentationMap H u),
          ∀ x : factorialCompletion M K hh,
          let q := (factorialCompletion_reduce_h M R.property u hu).choose
          let a := (eqToHom (adamsComplexOfSet_X M R.obj U n).symm) x
          let b := (eqToHom (specialCechComplexOfSet_X M R.obj U n).symm) (q x)
          let Z := AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{0} (𝓞 H))
          let F₀ := forget₂ (CommAlgCat.{0} (𝓞 H)) (AlgCat.{0} (𝓞 H)) ⋙
            forget₂ (AlgCat.{0} (𝓞 H)) (ModuleCat.{0} (𝓞 H))
          let i₀ := eqToHom (specialCechComplexOfSet_eq M R.obj U) ≫
            Z.map (Functor.whiskerRight (colimit.ι (specialCechDiagram M R.obj) U) F₀) ≫
            eqToHom (specialCechFunctor_obj M R.obj).symm
          (e.hom.app R).f n ((1 : 𝓞 H) ⊗ₜ[S,f] ((adamsComplexFromSet M R.obj U).f n a)) =
            i₀.f n b := by sorry

section

/-- Paper: Complete Theorem III.4.2.2.1, p. 313.
Adjoining a single generator gives equivalent special-fibre Čech–Alexander
complexes, by the polynomial substitution and mixed-vertex homotopy. -/
private theorem specialCech_insert_quasiIso (R : (smoothBAlgebras H).FullSubcategory)
    (U : Finset R.obj) (a : R.obj) (ha : a ∉ U)
    (hU : Algebra.adjoin (𝓞 H) (U : Set R.obj) = ⊤) :
    let D := pafDiagram (specialCechFamily M) R.obj
    let G := (Functor.whiskeringRight SimplexCategory (CommAlgCat.{0} (𝓞 H)) (ModuleCat.{0} (𝓞 H))).obj
      (forget₂ (CommAlgCat.{0} (𝓞 H)) (AlgCat.{0} (𝓞 H)) ⋙
        forget₂ (AlgCat.{0} (𝓞 H)) (ModuleCat.{0} (𝓞 H))) ⋙
      AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{0} (𝓞 H))
    QuasiIso ((D ⋙ G).map (homOfLE (Finset.subset_insert a U))) := by sorry

end

/-- Paper: Complete Theorem III.4.2.2.1 (Derived special fibre), p. 312. On smooth `B`-algebras,
`C_Ad(R) ⊗ᴸ_S B` is naturally isomorphic to the Čech–Alexander complex `C_0` of (III.4.2.1.9)
(and to `specialCechComplexOfSet M R U` for every finite generating set `U`). -/
theorem adamsComplex_derivedSpecialFibre :
    Nonempty ((smoothBAlgebras H).ι ⋙ adamsDerivedFunctor M ⋙
        derivedBaseChangeFunctor (PowerSeries.constantCoeff (R := 𝓞 H)) ≅
      (smoothBAlgebras H).ι ⋙ specialCechFunctor M ⋙
        ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q) ∧
      ∀ (R : (smoothBAlgebras H).FullSubcategory) (U : Finset R.obj),
        Algebra.adjoin (𝓞 H) (U : Set R.obj) = ⊤ →
        Nonempty ((derivedBaseChangeFunctor (PowerSeries.constantCoeff (R := 𝓞 H))).obj
            ((adamsDerivedFunctor M).obj R.obj) ≅
          DerivedCategory.Q.obj
            ((specialCechComplexOfSet M R.obj U).extend ComplexShape.embeddingUpNat)) := by
  let f := PowerSeries.constantCoeff (R := 𝓞 H)
  let D := derivedExtensionScalarsGeneral.{0,0,0} f
  let G := ModuleCat.extendScalars f
  let K := (smoothBAlgebras H).ι ⋙ adamsComplexFunctor M
  let Z := ComplexShape.embeddingUpNat
  obtain ⟨e, he⟩ := adamsComplex_specialFibre_comparison M
  let c := Functor.whiskerLeft (K ⋙ Z.extendFunctor _) D.comparison
  have hc (R : (smoothBAlgebras H).FullSubcategory) : IsIso (c.app R) := (he R).1
  have : IsIso c := NatIso.isIso_of_isIso_app c
  let u : Z.extendFunctor _ ⋙ G.mapHomologicalComplex (.up ℤ) ≅
      G.mapHomologicalComplex (.up ℕ) ⋙ Z.extendFunctor _ :=
    NatIso.ofComponents (fun L ↦ (HomologicalComplex.mapHomologicalComplexExtendIso G L Z).symm)
      (fun a ↦ HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality G _ a Z)
  let i := asIso c ≪≫ Functor.isoWhiskerLeft K (Functor.isoWhiskerRight u DerivedCategory.Q) ≪≫
    Functor.isoWhiskerRight e (Z.extendFunctor _ ⋙ DerivedCategory.Q)
  refine ⟨⟨i⟩, fun R U hU ↦ ?_⟩
  let F₀ := forget₂ (CommAlgCat.{0} (𝓞 H)) (AlgCat.{0} (𝓞 H)) ⋙
    forget₂ (AlgCat.{0} (𝓞 H)) (ModuleCat.{0} (𝓞 H))
  let G₀ := (Functor.whiskeringRight _ _ _).obj F₀ ⋙
    AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{0} (𝓞 H))
  let D₀ := pafDiagram (specialCechFamily M) R.obj
  let a : specialCechComplexOfSet M R.obj U ⟶ (specialCechFunctor M).obj R.obj :=
    G₀.map (colimit.ι D₀ U)
  have hq : QuasiIso a := pafComplex_colimit_quasiIso (specialCechFamily M) R.obj U
    (fun W hUW ↦ LubinTateRegularity.finiteSubset_inclusion_quasiIso (D₀ ⋙ G₀) U W hU hUW
      (specialCech_insert_quasiIso M R))
  have ha : QuasiIso ((Z.extendFunctor _).map a) :=
    (HomologicalComplex.quasiIso_extendMap_iff a Z).mpr hq
  have : IsIso (DerivedCategory.Q.map ((Z.extendFunctor _).map a)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr ha
  exact ⟨i.app R ≪≫ (asIso (DerivedCategory.Q.map ((Z.extendFunctor _).map a))).symm⟩

section

/-- Paper: Complete Theorem III.4.2.2.1, pp. 312–313, (III.4.2.2.2).
The translation-nerve calculation over the division divisor and its square
identifies the rational Bockstein complex naturally with differential forms. -/
private theorem adamsBockstein_division_iso {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ+) :
    Nonempty (adamsBocksteinFunctor M v j ⋙
        (ModuleCat.extendScalars (toDivisionField M v w j)).mapHomologicalComplex
          (ComplexShape.up ℤ) ≅ deRhamDivisionFunctor M v w j) := by sorry

end

/-- Paper: Complete Theorem III.4.2.2.1, (III.4.2.2.2), p. 312.
The Bockstein isomorphism and the graded Hodge–Tate isomorphisms agree on cycles sent to
the ordinary division fibre by scalar extension, via the derived-to-ordinary comparison. -/
theorem adamsComplex_rationalHodgeTate_compatible {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ+) :
    let k := divisionField M v w j
    let f := toDivisionField M v w j
    let t := M.divisionFactor v j.val
    let G := (ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ)
    let D := derivedExtensionScalarsGeneral.{0,0,0} f
    let Ω := deRhamDivisionFunctor M v w j
    ∃ (θ : adamsBocksteinFunctor M v j ⋙ G ≅ Ω)
      (α : ∀ i : ℤ, (smoothBAlgebras H).ι ⋙ adamsDerivedFunctor M ⋙ D.functor ⋙
        DerivedCategory.homologyFunctor (ModuleCat.{0} k) i ≅
        Ω ⋙ HomologicalComplex.eval _ (ComplexShape.up ℤ) i),
      ∀ R : (smoothBAlgebras H).FullSubcategory,
        let C := (adamsComplexExtFunctor M).obj R.obj
        let X := G.obj C
        IsIso (D.comparison.app C) ∧
        ∀ (i : ℤ) (x : Masullo.ADII.Hab.decalageCycles t C i),
          let a := (eqToHom (adamsBocksteinFunctor_obj M v j R).symm).f i
             (Submodule.Quotient.mk (p := Masullo.ADII.Hab.bocksteinRel t C i) x)
          let compᵢ := (α i).inv.app R ≫
            (DerivedCategory.homologyFunctor (ModuleCat.{0} k) i).map (D.comparison.app C) ≫
            (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} k) i).hom.app X
          ∃ z : X.cycles i, X.iCycles i z = (1 : k) ⊗ₜ[S,f] x.val ∧
            compᵢ ((θ.hom.app R).f i ((1 : k) ⊗ₜ[S,f] a)) = X.homologyπ i z := by
  intro k f t G D Ω
  obtain ⟨θ⟩ := adamsBockstein_division_iso M hw j
  let C := (smoothBAlgebras H).ι ⋙ adamsComplexExtFunctor M
  let W := adamsBocksteinFunctor M v j ⋙ G
  let X := C ⋙ G
  have hf := toDivisionField_flat_factor M v w j
  have hreg (R : (smoothBAlgebras H).FullSubcategory) (i : ℤ) :=
    adamsComplexExt_divisionFactor_regular M R.obj v j i
  have hcomp (R : (smoothBAlgebras H).FullSubcategory) :
      IsIso (D.comparison.app (C.obj R)) :=
    LubinTateScalar.comparison_isIso t (divisionFactor_isRegular M v j) _ (hreg R) f hf
  have hρ (i : ℤ) (R : (smoothBAlgebras H).FullSubcategory) :
      ∃ ρ : (W.obj R).X i ≅ (X.obj R).homology i,
      ∀ x : Masullo.ADII.Hab.decalageCycles t (C.obj R) i,
        ∃ z : (X.obj R).cycles i, (X.obj R).iCycles i z = (1 : k) ⊗ₜ[S,f] x.val ∧
          ρ.hom ((1 : k) ⊗ₜ[S,f] (Submodule.Quotient.mk
            (p := Masullo.ADII.Hab.bocksteinRel t (C.obj R) i) x)) =
            (X.obj R).homologyπ i z :=
    Masullo.ADII.Hab.bockstein_flat_specialization t (C.obj R) (hreg R) f hf i
  choose ρ hρ using hρ
  let ρN (i : ℤ) : W ⋙ HomologicalComplex.eval _ (.up ℤ) i ≅
      X ⋙ HomologicalComplex.homologyFunctor _ (.up ℤ) i :=
    NatIso.ofComponents (ρ i) (by
      intro R R' a
      apply ModuleCat.ExtendScalars.hom_ext
      intro b
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective
        (Masullo.ADII.Hab.bocksteinRel t (C.obj R) i) b
      let x' : Masullo.ADII.Hab.decalageCycles t (C.obj R') i :=
        ⟨(C.map a).f i x.val, decalageMap_mem t (C.map a) i x.val x.property⟩
      obtain ⟨z, hz, hza⟩ := hρ i R x
      obtain ⟨z', hz', hza'⟩ := hρ i R' x'
      have hmap : ((adamsBocksteinFunctor M v j).map a).f i
          (Submodule.Quotient.mk (p := Masullo.ADII.Hab.bocksteinRel t (C.obj R) i) x) =
          Submodule.Quotient.mk (p := Masullo.ADII.Hab.bocksteinRel t (C.obj R') i) x' := rfl
      have hc : HomologicalComplex.cyclesMap (X.map a) i z = z' := by
        apply (ModuleCat.mono_iff_injective ((X.obj R').iCycles i)).mp inferInstance
        rw [← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i, ModuleCat.comp_apply, hz, hz']
        exact ModuleCat.ExtendScalars.map_tmul f ((C.map a).f i) 1 x.val
      change (ρ i R').hom ((ModuleCat.extendScalars f).map
          (((adamsBocksteinFunctor M v j).map a).f i)
          ((1 : k) ⊗ₜ[S,f] (Submodule.Quotient.mk x))) =
        HomologicalComplex.homologyMap (X.map a) i
          ((ρ i R).hom ((1 : k) ⊗ₜ[S,f] (Submodule.Quotient.mk x)))
      have hstep := (ModuleCat.ExtendScalars.map_tmul f
        (((adamsBocksteinFunctor M v j).map a).f i) 1 (Submodule.Quotient.mk x)).trans
          (congrArg (fun y : ((adamsBocksteinFunctor M v j).obj R').X i ↦
            (1 : k) ⊗ₜ[S,f] y) hmap)
      exact (congrArg (ρ i R').hom hstep).trans (hza'.trans
        (((ConcreteCategory.congr_hom
          (HomologicalComplex.homologyπ_naturality (X.map a) i) z).trans
            (congrArg ((X.obj R').homologyπ i) hc)).symm.trans
          (congrArg (HomologicalComplex.homologyMap (X.map a) i) hza).symm)))
  let eD : C ⋙ DerivedCategory.Q ⋙ D.functor ≅ X ⋙ DerivedCategory.Q :=
    NatIso.ofComponents (fun R ↦ @asIso _ _ _ _ _ (hcomp R))
      (fun a ↦ D.comparison.naturality (C.map a))
  let eH (i : ℤ) := Functor.isoWhiskerRight eD (DerivedCategory.homologyFunctor (ModuleCat.{0} k) i) ≪≫
    Functor.isoWhiskerLeft X (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} k) i)
  let α (i : ℤ) := eH i ≪≫ (ρN i).symm ≪≫
    Functor.isoWhiskerRight θ (HomologicalComplex.eval _ (.up ℤ) i)
  refine ⟨θ, α, fun R ↦ ⟨hcomp R, ?_⟩⟩
  intro i x
  obtain ⟨z, hz, hza⟩ := hρ i R x
  refine ⟨z, hz, ?_⟩
  change ((α i).inv.app R ≫ (eH i).hom.app R)
      ((θ.hom.app R).f i ((1 : k) ⊗ₜ[S,f]
        (Submodule.Quotient.mk (p := Masullo.ADII.Hab.bocksteinRel t (C.obj R) i) x))) =
      (X.obj R).homologyπ i z
  have he : (α i).inv.app R ≫ (eH i).hom.app R =
      (θ.inv.app R).f i ≫ (ρN i).hom.app R := by
    simp only [α, Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerRight_inv,
      Functor.whiskerRight_app, HomologicalComplex.eval_map, Iso.symm_inv,
      Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  let y : (W.obj R).X i := (1 : k) ⊗ₜ[S,f]
    (Submodule.Quotient.mk (p := Masullo.ADII.Hab.bocksteinRel t (C.obj R) i) x)
  have hid : (θ.hom.app R).f i ≫ (θ.inv.app R).f i = 𝟙 ((W.obj R).X i) :=
    congrArg (fun g ↦ g.f i) (θ.app R).hom_inv_id
  have hθ : (θ.inv.app R).f i ((θ.hom.app R).f i y) = y :=
    ConcreteCategory.congr_hom hid y
  exact (congrArg (fun g ↦ g ((θ.hom.app R).f i y)) he).trans
    ((congrArg (ρ i R).hom hθ).trans hza)

/-- Paper: Complete Theorem III.4.2.2.1 (Rational Hodge–Tate & Bockstein), (III.4.2.2.2), p. 312.
For `w ∣ v` and `t = d_{v,j}` (`j ≥ 1`), trivializing the conormal line by `t`:
1. `H^i(C_Ad(R) ⊗ᴸ_S K_{w,j}) ≃ Ω^i_{R_{w,j}/K_{w,j}}` naturally for every `i : ℤ` (in particular
   vanishing for `i < 0`), and
2. `(H^•(C_Ad(R) / t), β_t) ⊗_S K_{w,j} ≃ Ω^•_{R_{w,j}/K_{w,j}}` naturally (Bockstein ↦ `d`). -/
theorem adamsComplex_rationalHodgeTate {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ+) :
    (∀ i : ℤ, Nonempty ((smoothBAlgebras H).ι ⋙ adamsDerivedFunctor M ⋙
          derivedBaseChangeFunctor (toDivisionField M v w j) ⋙
          DerivedCategory.homologyFunctor (ModuleCat.{0} (divisionField M v w j)) i ≅
        deRhamDivisionFunctor M v w j ⋙
          HomologicalComplex.eval (ModuleCat.{0} (divisionField M v w j))
            (ComplexShape.up ℤ) i)) ∧
      Nonempty (adamsBocksteinFunctor M v j ⋙
          (ModuleCat.extendScalars (toDivisionField M v w j)).mapHomologicalComplex
            (ComplexShape.up ℤ) ≅ deRhamDivisionFunctor M v w j) := by
  obtain ⟨θ, α, _⟩ := adamsComplex_rationalHodgeTate_compatible M hw j
  exact ⟨fun i ↦ ⟨α i⟩, ⟨θ⟩⟩

/-- Paper: Complete Theorem III.4.2.2.1 (Rational décalage comparison), (III.4.2.2.3), p. 312.
For `w ∣ v` and `t = d_{v,j}` (`j ≥ 1`), `(Lη_t C_Ad(R)) ⊗ᴸ_S K_{w,j} ≃ Ω^•_{R_{w,j}/K_{w,j}}`
naturally on `η_t C_Ad` and pointwise for every `IsLEta` representative `L`.

Deviation: E-046 (Theorem III.4.2.2.1 proof, p. 313, TeX 28336–28342). Invert `p` and
generate the Frobenius fractions before extending scalars to `D_{(t)}`: `ψ_v` does not act on
`W = D_{(t)}` when `j = 1`, since `ψ_v(h) = h * d_{v,1} = h * t` is a nonunit there while `h`
is a unit. -/
theorem adamsComplex_rationalDecalage {v : HeightOneSpectrum (𝓞 F)}
    {w : HeightOneSpectrum (𝓞 H)} (hw : w.asIdeal.LiesOver v.asIdeal) (j : ℕ+) :
    Nonempty (adamsDecalageFunctor M v j ⋙ DerivedCategory.Q ⋙
        derivedBaseChangeFunctor (toDivisionField M v w j) ≅
      deRhamDivisionFunctor M v w j ⋙ DerivedCategory.Q) ∧
      ∀ (R : (smoothBAlgebras H).FullSubcategory) (L : DerivedCategory (ModuleCat.{0} S)),
        Masullo.ADII.Hab.IsLEta (M.divisionFactor v j.val)
            ((adamsDerivedFunctor M).obj R.obj) L →
        Nonempty ((derivedBaseChangeFunctor (toDivisionField M v w j)).obj L ≅
          DerivedCategory.Q.obj ((deRhamDivisionFunctor M v w j).obj R)) := by
  let t := M.divisionFactor v j.val
  let f := toDivisionField M v w j
  let G := (ModuleCat.extendScalars f).mapHomologicalComplex (.up ℤ)
  let D := derivedExtensionScalarsGeneral.{0,0,0} f
  let A := adamsDecalageFunctor M v j
  let B := adamsBocksteinFunctor M v j
  let C := (smoothBAlgebras H).ι ⋙ adamsComplexExtFunctor M
  have ht : IsRegular t := divisionFactor_isRegular M v j
  have hf := toDivisionField_flat_factor M v w j
  have hreg (R : (smoothBAlgebras H).FullSubcategory) (i : ℤ) :=
    adamsComplexExt_divisionFactor_regular M R.obj v j i
  let p : A ⟶ B :=
    { app := fun R ↦ LubinTateScalar.projection t (C.obj R) (hreg R)
      naturality := fun _ _ a ↦ by
        ext i x
        rfl }
  have hp (R : (smoothBAlgebras H).FullSubcategory) : QuasiIso (G.map (p.app R)) :=
    LubinTateScalar.projection_quasiIso t ht.left.isSMulRegular _ (hreg R) f hf
  have hc (R : (smoothBAlgebras H).FullSubcategory) : IsIso (D.comparison.app (A.obj R)) :=
    LubinTateScalar.comparison_isIso t ht _ (fun i ↦
      IsSMulRegular.submodule (Masullo.ADII.Hab.decalageCycles t (C.obj R) i) t (hreg R i)) f hf
  let eC : A ⋙ DerivedCategory.Q ⋙ D.functor ≅ (A ⋙ G) ⋙ DerivedCategory.Q :=
    NatIso.ofComponents (fun R ↦ @asIso _ _ _ _ _ (hc R))
      (fun a ↦ D.comparison.naturality (A.map a))
  let pQ := Functor.whiskerRight p (G ⋙ DerivedCategory.Q)
  have hpQ (R : (smoothBAlgebras H).FullSubcategory) : IsIso (pQ.app R) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (hp R)
  have : IsIso pQ := NatIso.isIso_of_isIso_app pQ
  obtain ⟨θ⟩ := adamsBockstein_division_iso M hw j
  let e := eC ≪≫ asIso pQ ≪≫ Functor.isoWhiskerRight θ DerivedCategory.Q
  refine ⟨⟨e⟩, fun R L hL ↦ ?_⟩
  have hA : Masullo.ADII.Hab.IsLEta t ((adamsDerivedFunctor M).obj R.obj)
      (DerivedCategory.Q.obj (A.obj R)) :=
    ⟨ht.left.isSMulRegular, C.obj R, hreg R, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩
  obtain ⟨u⟩ := Masullo.ADII.Hab.IsLEta.nonempty_iso ht.left.isSMulRegular hL hA
  exact ⟨D.functor.mapIso u ≪≫ e.app R⟩

end TheoremGlobalDerived

end IntrinsicComplex

/-! ### §III.4.2.2.1 & Proposition III.4.2.2.2: Locality, `D_0`, and étale hyperdescent -/

section EtaleDescent

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

/-- Paper: Complete III.4.2.2.1, p. 314. For a smooth affine presentation `P_0 → R` with kernel
`J`, the special-fibre divided algebra `D_0 ⊆ P_0 ⊗_B H` generated over `P_0` by `f^n / c_n` for
`f ∈ J`, `n ≥ 1`. -/
@[expose] def ramifiedPDEnvelope {P₀ : Type} [CommRing P₀] [Algebra (𝓞 H) P₀]
    (J : Ideal P₀) : Subalgebra P₀ (TensorProduct (𝓞 H) P₀ H) :=
  Algebra.adjoin P₀
    {z | ∃ f ∈ J, ∃ n : ℕ, 1 ≤ n ∧
      z = (f ^ n : P₀) ⊗ₜ[𝓞 H] (algebraMap (𝓞 H) H (scalarFactorial M n))⁻¹}

/-- Paper: Complete Lemma III.4.2.1.1, p. 310, and III.4.2.2.1, p. 314.
On a finite polynomial chart of a smooth algebra, the image of the special-fibre envelope in
the rational polynomial algebra is the ramified divided algebra for the reduced ideal. -/
theorem specialFibreToRat_range {R ι : Type} [CommRing R] [Algebra (𝓞 H) R] [Finite ι]
    (hR : Algebra.Smooth (𝓞 H) R) (u : ι → R) (hu : Function.Surjective (presentationMap H u)) :
    let K := RingHom.ker (presentationMap H u)
    Set.range (specialFibreToRat M K) =
      (ramifiedPDEnvelope M (specialFibreIdeal K) : Set _) := by
  exact LubinTateRegularity.specialFibreToRat_range_adjoin M hR u hu

/-- Paper: Complete Proposition III.4.2.2.2 (proof), (III.4.2.2.4), p. 314. For a smooth
presentation `P_0 ↠ R` with kernel `J`, every `r : ℕ`, and every nonzero `c₀ ∈ B`, there exists
`m : ℕ` such that `J^m / c₀ ⊆ c_r N_r` inside `P_0 ⊗_B H`, where
`N_r = D_0 ∩ J^r (P_0 ⊗_B H)`. -/
theorem ramifiedPDEnvelope_small_pow {P₀ R : Type} [CommRing P₀] [Algebra (𝓞 H) P₀]
    [CommRing R] [Algebra (𝓞 H) R] (hP₀ : Algebra.Smooth (𝓞 H) P₀)
    (hR : Algebra.Smooth (𝓞 H) R) (π : P₀ →ₐ[𝓞 H] R) (hπ : Function.Surjective π)
    (r : ℕ) (c₀ : 𝓞 H) (hc₀ : c₀ ≠ 0) :
    let J := RingHom.ker π.toRingHom
    let D₀ := ramifiedPDEnvelope M J
    let N_r : Ideal D₀ :=
      ((J ^ r).map
        (Algebra.TensorProduct.includeLeft : P₀ →ₐ[𝓞 H] TensorProduct (𝓞 H) P₀ H).toRingHom).comap
        D₀.val.toRingHom
    let crNr : Submodule (𝓞 H) (TensorProduct (𝓞 H) P₀ H) :=
      ((Ideal.span {algebraMap (𝓞 H) D₀ (scalarFactorial M r)} * N_r).restrictScalars (𝓞 H)).map
        (D₀.val.toLinearMap.restrictScalars (𝓞 H))
    ∃ m : ℕ, ∀ x ∈ J ^ m, x ⊗ₜ[𝓞 H] (algebraMap (𝓞 H) H c₀)⁻¹ ∈ crNr := by
  intro J D₀ N_r crNr
  have := hP₀
  have : IsNoetherianRing P₀ := Algebra.FiniteType.isNoetherianRing (𝓞 H) P₀
  exact LubinTateRegularity.small_pow_of_divided_generators M J (IsNoetherian.noetherian J) D₀
    (fun f hf n hn ↦ Algebra.subset_adjoin ⟨f, hf, n, hn, rfl⟩) r c₀ hc₀

/-- The base affine scheme `Spec B` (`B = 𝓞 H`). -/
@[expose] def specB (H : Type) [Field H] [NumberField H] : Scheme.{0} :=
  Scheme.Spec.obj (op (CommRingCat.of (𝓞 H)))

/-- Smooth `B`-schemes: schemes `X` over `Spec B` whose structure morphism is smooth. -/
@[expose] def smoothBSchemes (H : Type) [Field H] [NumberField H] :
    ObjectProperty (Over (specB H)) := fun Y ↦ AlgebraicGeometry.Smooth Y.hom

private def specBObj (H : Type) [Field H] [NumberField H]
    (R : (smoothBAlgebras H).FullSubcategoryᵒᵖ) : Over (specB H) :=
  Over.mk (Scheme.Spec.map (CommRingCat.ofHom (algebraMap (𝓞 H) R.unop.obj)).op)
private theorem specBFunctor_map_w (H : Type) [Field H] [NumberField H]
    {X Y : (smoothBAlgebras H).FullSubcategoryᵒᵖ} (f : X ⟶ Y) :
    Scheme.Spec.map (CommRingCat.ofHom f.unop.hom.hom.toRingHom).op ≫ (specBObj H Y).hom =
      (specBObj H X).hom := by
  change Scheme.Spec.map (CommRingCat.ofHom f.unop.hom.hom.toRingHom).op ≫
      Scheme.Spec.map (CommRingCat.ofHom (algebraMap (𝓞 H) Y.unop.obj)).op =
    Scheme.Spec.map (CommRingCat.ofHom (algebraMap (𝓞 H) X.unop.obj)).op
  rw [← Scheme.Spec.map_comp, ← op_comp]
  refine congrArg Scheme.Spec.map (congrArg Quiver.Hom.op ?_)
  ext b
  exact f.unop.hom.hom.commutes b
private def specBMap (H : Type) [Field H] [NumberField H]
    {X Y : (smoothBAlgebras H).FullSubcategoryᵒᵖ} (f : X ⟶ Y) : specBObj H X ⟶ specBObj H Y :=
  Over.homMk (Scheme.Spec.map (CommRingCat.ofHom f.unop.hom.hom.toRingHom).op)
    (specBFunctor_map_w H f)
private theorem specBFunctor_map_comp (H : Type) [Field H] [NumberField H]
    {X Y Z : (smoothBAlgebras H).FullSubcategoryᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    specBMap H (f ≫ g) = specBMap H f ≫ specBMap H g := by
  ext
  change Scheme.Spec.map (CommRingCat.ofHom (f ≫ g).unop.hom.hom.toRingHom).op =
    Scheme.Spec.map (CommRingCat.ofHom f.unop.hom.hom.toRingHom).op ≫
      Scheme.Spec.map (CommRingCat.ofHom g.unop.hom.hom.toRingHom).op
  rw [← Scheme.Spec.map_comp, ← op_comp]
  refine congrArg Scheme.Spec.map (congrArg Quiver.Hom.op ?_)
  ext b
  rfl

/-- Realize a smooth `B`-algebra `R` as the smooth affine `B`-scheme `Spec R ⟶ Spec B`. -/
def specBFunctor (H : Type) [Field H] [NumberField H] :
    (smoothBAlgebras H).FullSubcategoryᵒᵖ ⥤ Over (specB H) where
  obj R := specBObj H R
  map f := specBMap H f
  map_id _ := by ext; exact Scheme.Spec.map_id _
  map_comp f g := specBFunctor_map_comp H f g

/-- On objects, `specBFunctor` sends `R` to `Spec R ⟶ Spec B`. -/
theorem specBFunctor_obj (H : Type) [Field H] [NumberField H]
    (R : (smoothBAlgebras H).FullSubcategoryᵒᵖ) :
    (specBFunctor H).obj R =
      (Over.mk (Scheme.Spec.map (CommRingCat.ofHom (algebraMap (𝓞 H) R.unop.obj)).op) :
        Over (specB H)) := by rfl

/-- On morphisms, `specBFunctor` acts via `Scheme.Spec.map` on the underlying ring homomorphism. -/
theorem specBFunctor_map_left (H : Type) [Field H] [NumberField H]
    {X Y : (smoothBAlgebras H).FullSubcategoryᵒᵖ} (f : X ⟶ Y) :
    eqToHom (congrArg Comma.left (specBFunctor_obj H X)).symm ≫
        ((specBFunctor H).map f).left ≫ eqToHom (congrArg Comma.left (specBFunctor_obj H Y)) =
      Scheme.Spec.map (CommRingCat.ofHom f.unop.hom.hom.toRingHom).op := by
  change 𝟙 _ ≫ Scheme.Spec.map (CommRingCat.ofHom f.unop.hom.hom.toRingHom).op ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

/-- For every smooth `B`-algebra `R`, `Spec R ⟶ Spec B` is a smooth `B`-scheme. -/
theorem specBFunctor_smooth (H : Type) [Field H] [NumberField H]
    (R : (smoothBAlgebras H).FullSubcategory) :
    smoothBSchemes H ((specBFunctor H).obj (op R)) := by
  change AlgebraicGeometry.Smooth (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 H) R.obj)))
  rw [HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth)]
  exact RingHom.smooth_algebraMap.mpr R.property

/-- Realize a formal coproduct of smooth affine `B`-schemes as their disjoint union in `Scheme.{0}`. -/
@[expose] def realizeFamilyB (H : Type) [Field H] [NumberField H] :
    FormalCoproduct.{0} (smoothBAlgebras H).FullSubcategoryᵒᵖ ⥤ Scheme.{0} :=
  (FormalCoproduct.eval _ _).obj (specBFunctor H ⋙ Over.forget (specB H))

/-- Paper: Complete Proposition III.4.2.2.2, p. 314. A small affine étale hypercover of a
`B`-scheme `X` by disjoint unions of smooth affine `B`-schemes. -/
structure AffineEtaleHypercoverB (X : Over (specB H)) where
  U : SimplicialObject (FormalCoproduct.{0} (smoothBAlgebras H).FullSubcategoryᵒᵖ)
  augmentation : U ⋙ realizeFamilyB H ⟶ (SimplicialObject.const Scheme).obj X.left
  overBase : ∀ (n : SimplexCategory) (i : (U.obj (op n)).I),
    Sigma.ι (fun k ↦ (specBFunctor H ⋙ Over.forget _).obj ((U.obj (op n)).obj k)) i ≫
        augmentation.app (op n) ≫ X.hom = ((specBFunctor H).obj ((U.obj (op n)).obj i)).hom
  etale : ∀ n, Etale (augmentation.app (op ⦋n⦌))
  matching : ∀ (T : Scheme.{0}) (n : ℕ)
    (b : (SSet.boundary n : SSet) ⟶ (U ⋙ realizeFamilyB H ⋙ coyoneda.obj (op T)))
    (x : T ⟶ X.left),
    b ≫ Functor.whiskerRight augmentation (coyoneda.obj (op T)) = SSet.const x →
    ∀ t : T, ∃ (V : Scheme.{0}) (p : V ⟶ T), Etale p ∧ t ∈ Set.range p ∧
      ∃ s : Δ[n] ⟶ (U ⋙ realizeFamilyB H ⋙ coyoneda.obj (op V)),
        (SSet.boundary n).ι ≫ s = b ≫ Functor.whiskerLeft (U ⋙ realizeFamilyB H) (coyoneda.map p.op) ∧
        s ≫ Functor.whiskerRight augmentation (coyoneda.obj (op V)) = SSet.const (p ≫ x)

/-- Sign convention for the total complex of an `ℕ × ℕ` cochain bicomplex (`ε'(i) = (-1)^i`). -/
@[expose, instance_reducible] def tensorSignsUpNat : ComplexShape.TensorSigns (ComplexShape.up ℕ) where
  ε' := MonoidHom.mk' (fun i ↦ (-1 : ℤˣ) ^ i.toAdd) (fun a b ↦ pow_add (-1 : ℤˣ) a.toAdd b.toAdd)
  rel_add p q r (hpq : p + 1 = q) := by change (p + r) + 1 = q + r; omega
  add_rel p q r (hpq : p + 1 = q) := by change (r + p) + 1 = r + q; omega
  ε'_succ p q (hpq : p + 1 = q) := by
    change (-1 : ℤˣ) ^ q = -((-1 : ℤˣ) ^ p); rw [← hpq, pow_succ, mul_neg_one]

local instance instHasProductsCochainComplexLubinTate (Λ : Type) [CommRing Λ] :
    HasProducts.{0} (CochainComplex (ModuleCat.{0} Λ) ℕ) :=
  ⟨fun J ↦ (inferInstance : HasLimitsOfShape (Discrete J) (CochainComplex (ModuleCat.{0} Λ) ℕ))⟩
local instance instTensorSignsUpNatLubinTate : ComplexShape.TensorSigns (ComplexShape.up ℕ) :=
  tensorSignsUpNat

private def onFamiliesB {Λ : Type} [CommRing Λ]
    (F : (smoothBAlgebras H).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Λ) ℕ) :
    (FormalCoproduct.{0} (smoothBAlgebras H).FullSubcategoryᵒᵖ)ᵒᵖ ⥤
      CochainComplex (ModuleCat.{0} Λ) ℕ :=
  (FormalCoproduct.evalOp _ _).obj ((opOpEquivalence _).functor ⋙ F)

/-- Paper: Complete Proposition III.4.2.2.2, p. 314. Total complex `Tot(F(U_•))` on an affine
étale hypercover `U`. -/
def hypercoverTotal {Λ : Type} [CommRing Λ] {X : Over (specB H)}
    (F : (smoothBAlgebras H).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Λ) ℕ)
    (U : AffineEtaleHypercoverB X) : CochainComplex (ModuleCat.{0} Λ) ℕ :=
  HomologicalComplex₂.total
    ((AlgebraicTopology.alternatingCofaceMapComplex (CochainComplex (ModuleCat.{0} Λ) ℕ)).obj
      (U.U.rightOp ⋙ onFamiliesB F)) (ComplexShape.up ℕ)

/-- Paper: Complete Proposition III.4.2.2.2, p. 314. Characterization of `hypercoverTotal F U`. -/
theorem hypercoverTotal_eq {Λ : Type} [CommRing Λ] {X : Over (specB H)}
    (F : (smoothBAlgebras H).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Λ) ℕ)
    (U : AffineEtaleHypercoverB X) :
    letI : HasProducts.{0} (CochainComplex (ModuleCat.{0} Λ) ℕ) :=
      ⟨fun J ↦ (inferInstance : HasLimitsOfShape (Discrete J) (CochainComplex (ModuleCat.{0} Λ) ℕ))⟩
    letI : ComplexShape.TensorSigns (ComplexShape.up ℕ) := tensorSignsUpNat
    hypercoverTotal F U = HomologicalComplex₂.total
      ((AlgebraicTopology.alternatingCofaceMapComplex (CochainComplex (ModuleCat.{0} Λ) ℕ)).obj
        (U.U.rightOp ⋙ (FormalCoproduct.evalOp _ _).obj ((opOpEquivalence _).functor ⋙ F)))
      (ComplexShape.up ℕ) := by rfl

private theorem affineHypercoverComponentMap_comm (R : (smoothBAlgebras H).FullSubcategory)
    (U : AffineEtaleHypercoverB ((specBFunctor H).obj (op R)))
    (a : SimplexCategory) (i : (U.U.obj (op a)).I) :
    let s : Scheme.Spec.obj (op (CommRingCat.of ((U.U.obj (op a)).obj i).unop.obj)) ⟶
        Scheme.Spec.obj (op (CommRingCat.of R.obj)) :=
      Sigma.ι (fun k ↦ (specBFunctor H ⋙ Over.forget _).obj ((U.U.obj (op a)).obj k)) i ≫
        U.augmentation.app (op a)
    ∀ b : 𝓞 H, (Scheme.Spec.preimage s).unop (algebraMap (𝓞 H) R.obj b) =
      algebraMap (𝓞 H) ((U.U.obj (op a)).obj i).unop.obj b := by
  intro s b
  have hmap : Scheme.Spec.map (Scheme.Spec.preimage s ≫
      (CommRingCat.ofHom (algebraMap (𝓞 H) R.obj)).op) =
      Scheme.Spec.map
        (CommRingCat.ofHom (algebraMap (𝓞 H) ((U.U.obj (op a)).obj i).unop.obj)).op := by
    rw [Scheme.Spec.map_comp, Scheme.Spec.map_preimage]
    exact (Category.assoc _ _ _).trans (U.overBase a i)
  have key := congrArg Quiver.Hom.unop (Scheme.Spec.map_injective hmap)
  exact congrArg (fun k : CommRingCat.of (𝓞 H) ⟶
    CommRingCat.of ((U.U.obj (op a)).obj i).unop.obj ↦ k.hom b) key
private def affineHypercoverComponentMap (R : (smoothBAlgebras H).FullSubcategory)
    (U : AffineEtaleHypercoverB ((specBFunctor H).obj (op R)))
    (a : SimplexCategory) (i : (U.U.obj (op a)).I) : R ⟶ ((U.U.obj (op a)).obj i).unop :=
  let s : Scheme.Spec.obj (op (CommRingCat.of ((U.U.obj (op a)).obj i).unop.obj)) ⟶
      Scheme.Spec.obj (op (CommRingCat.of R.obj)) :=
    Sigma.ι (fun k ↦ (specBFunctor H ⋙ Over.forget _).obj ((U.U.obj (op a)).obj k)) i ≫
      U.augmentation.app (op a)
  ObjectProperty.homMk (CommAlgCat.ofHom
    { (Scheme.Spec.preimage s).unop.hom with commutes' := affineHypercoverComponentMap_comm R U a i })
section SiteCComponentMap

private theorem siteC_hom_ext {H : Type} [Field H] [NumberField H]
    {R T : (smoothBAlgebras H).FullSubcategory} (f g : R ⟶ T)
    (h : ((specBFunctor H).map f.op).left = ((specBFunctor H).map g.op).left) : f = g := by
  have h1 : (CommRingCat.ofHom f.hom.hom.toRingHom).op =
      (CommRingCat.ofHom g.hom.hom.toRingHom).op := Scheme.Spec.map_injective h
  have h2 := congrArg (fun k : CommRingCat.of R.obj ⟶ CommRingCat.of T.obj ↦ k.hom)
    (congrArg Quiver.Hom.unop h1)
  exact ObjectProperty.hom_ext _ (CommAlgCat.hom_ext
    (AlgHom.ext fun x ↦ congrArg (fun φ : R.obj →+* T.obj ↦ φ x) h2))

private theorem siteC_componentMap_map {H : Type} [Field H] [NumberField H]
    (R : (smoothBAlgebras H).FullSubcategory)
    (U : AffineEtaleHypercoverB ((specBFunctor H).obj (op R)))
    {a b : SimplexCategory} (θ : a ⟶ b) (j : (U.U.obj (op b)).I) :
    affineHypercoverComponentMap R U a ((U.U.map θ.op).f j) ≫
        ((U.U.map θ.op).φ j).unop = affineHypercoverComponentMap R U b j := by
  refine siteC_hom_ext _ _ ?_
  have hL : ((specBFunctor H).map
        (affineHypercoverComponentMap R U a ((U.U.map θ.op).f j)).op).left =
      Sigma.ι (fun k ↦ (specBFunctor H ⋙ Over.forget _).obj ((U.U.obj (op a)).obj k))
          ((U.U.map θ.op).f j) ≫ U.augmentation.app (op a) :=
    Scheme.Spec.map_preimage _
  have hR : ((specBFunctor H).map (affineHypercoverComponentMap R U b j).op).left =
      Sigma.ι (fun k ↦ (specBFunctor H ⋙ Over.forget _).obj ((U.U.obj (op b)).obj k)) j ≫
        U.augmentation.app (op b) :=
    Scheme.Spec.map_preimage _
  have hι : Sigma.ι (fun k ↦ (specBFunctor H ⋙ Over.forget _).obj ((U.U.obj (op b)).obj k)) j ≫
      (realizeFamilyB H).map (U.U.map θ.op) =
      (specBFunctor H ⋙ Over.forget (specB H)).map ((U.U.map θ.op).φ j) ≫
        Sigma.ι (fun k ↦ (specBFunctor H ⋙ Over.forget _).obj ((U.U.obj (op a)).obj k))
          ((U.U.map θ.op).f j) :=
    Sigma.ι_comp_desc _ _
  have hnat := U.augmentation.naturality θ.op
  have hconst : ((SimplicialObject.const Scheme).obj
      ((specBFunctor H).obj (op R)).left).map θ.op = 𝟙 _ := rfl
  rw [hconst, Category.comp_id] at hnat
  have hnat' : Sigma.ι (fun k ↦ (specBFunctor H ⋙ Over.forget _).obj
        ((U.U.obj (op b)).obj k)) j ≫ (realizeFamilyB H).map (U.U.map θ.op) ≫
        U.augmentation.app (op a) =
      Sigma.ι (fun k ↦ (specBFunctor H ⋙ Over.forget _).obj ((U.U.obj (op b)).obj k)) j ≫
        U.augmentation.app (op b) :=
    congrArg (fun k ↦ Sigma.ι (fun k ↦ (specBFunctor H ⋙ Over.forget _).obj
      ((U.U.obj (op b)).obj k)) j ≫ k) hnat
  rw [op_comp, (specBFunctor H).map_comp, hR]
  exact (congrArg (fun k ↦ (specBFunctor H ⋙ Over.forget (specB H)).map
      ((U.U.map θ.op).φ j) ≫ k) hL).trans
    (((Category.assoc _ _ _).symm.trans
        (congrArg (fun k ↦ k ≫ U.augmentation.app (op a)) hι.symm)).trans
      ((Category.assoc _ _ _).trans hnat'))

end SiteCComponentMap

section

private theorem augmentation_coface {Λ : Type} [CommRing Λ]
    (F : (smoothBAlgebras H).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Λ) ℕ)
    (R : (smoothBAlgebras H).FullSubcategory)
    (U : AffineEtaleHypercoverB ((specBFunctor H).obj (op R))) (a : Fin 2) :
    let X : CosimplicialObject (CochainComplex (ModuleCat.{0} Λ) ℕ) := U.U.rightOp ⋙ onFamiliesB F
    let f₀ : F.obj R ⟶ X.obj ⦋0⦌ := Pi.lift fun i ↦ F.map (affineHypercoverComponentMap R U ⦋0⦌ i)
    let f₁ : F.obj R ⟶ X.obj ⦋1⦌ := Pi.lift fun i ↦ F.map (affineHypercoverComponentMap R U ⦋1⦌ i)
    f₀ ≫ X.δ a = f₁ := by
  intro X f₀ f₁
  let θ : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ a
  let f := U.U.map θ.op
  let factors (n : SimplexCategory) (i : (U.U.obj (op n)).I) :=
    F.obj ((U.U.obj (op n)).obj i).unop
  change
    (Pi.lift (fun i ↦ F.map (affineHypercoverComponentMap R U ⦋0⦌ i)) :
      F.obj R ⟶ ∏ᶜ factors ⦋0⦌) ≫
      (Pi.lift (fun i ↦ Pi.π (factors ⦋0⦌) (f.f i) ≫ F.map (f.φ i).unop) :
        (∏ᶜ factors ⦋0⦌) ⟶ ∏ᶜ factors ⦋1⦌) =
    Pi.lift (fun i ↦ F.map (affineHypercoverComponentMap R U ⦋1⦌ i))
  refine Pi.hom_ext _ _ fun i ↦ ?_
  rw [Category.assoc, Pi.lift_comp_π, ← Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π,
    ← F.map_comp, siteC_componentMap_map R U θ i]

private theorem augmentation_first_differential {Λ : Type} [CommRing Λ]
    (F : (smoothBAlgebras H).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Λ) ℕ)
    (R : (smoothBAlgebras H).FullSubcategory)
    (U : AffineEtaleHypercoverB ((specBFunctor H).obj (op R))) :
    let X : CosimplicialObject (CochainComplex (ModuleCat.{0} Λ) ℕ) := U.U.rightOp ⋙ onFamiliesB F
    let B := (AlgebraicTopology.alternatingCofaceMapComplex (CochainComplex (ModuleCat.{0} Λ) ℕ)).obj X
    let f₀ : F.obj R ⟶ B.X 0 := Pi.lift fun i ↦ F.map (affineHypercoverComponentMap R U ⦋0⦌ i)
    f₀ ≫ B.d 0 1 = 0 := by
  intro X B f₀
  let f₁ : F.obj R ⟶ X.obj ⦋1⦌ := Pi.lift fun i ↦ F.map (affineHypercoverComponentMap R U ⦋1⦌ i)
  have hδ (a : Fin 2) : f₀ ≫ X.δ a = f₁ := augmentation_coface F R U a
  change (f₀ : F.obj R ⟶ X.obj ⦋0⦌) ≫
    AlgebraicTopology.AlternatingCofaceMapComplex.objD X 0 = 0
  rw [AlgebraicTopology.AlternatingCofaceMapComplex.objD, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul]
  calc
    _ = f₀ ≫ X.δ 0 + f₀ ≫ (-X.δ 1) :=
      Preadditive.comp_add _ _ _ (f₀ : F.obj R ⟶ X.obj ⦋0⦌) (X.δ 0) (-X.δ 1)
    _ = f₀ ≫ X.δ 0 + -(f₀ ≫ X.δ 1) :=
      congrArg (fun z ↦ f₀ ≫ X.δ 0 + z)
        (Preadditive.comp_neg (f₀ : F.obj R ⟶ X.obj ⦋0⦌) (X.δ 1))
    _ = 0 := (congrArg₂ (fun a b ↦ a + -b) (hδ 0) (hδ 1)).trans (add_neg_cancel f₁)

end

private theorem hypercoverAugmentation_comm {Λ : Type} [CommRing Λ]
    (F : (smoothBAlgebras H).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Λ) ℕ)
    (R : (smoothBAlgebras H).FullSubcategory)
    (U : AffineEtaleHypercoverB ((specBFunctor H).obj (op R))) (q : ℕ) :
    let B := (AlgebraicTopology.alternatingCofaceMapComplex (CochainComplex (ModuleCat.{0} Λ) ℕ)).obj
      (U.U.rightOp ⋙ onFamiliesB F)
    let f₀ : F.obj R ⟶ B.X 0 := Pi.lift fun i ↦ F.map (affineHypercoverComponentMap R U ⦋0⦌ i)
    (F.obj R).d q (q + 1) ≫ f₀.f (q + 1) ≫
        HomologicalComplex₂.ιTotal B (ComplexShape.up ℕ) 0 (q + 1) (q + 1) (zero_add (q + 1)) =
      f₀.f q ≫ HomologicalComplex₂.ιTotal B (ComplexShape.up ℕ) 0 q q (zero_add q) ≫
        (hypercoverTotal F U).d q (q + 1) := by
  intro B f₀
  have hzero : f₀.f q ≫ (B.d 0 1).f q = 0 := by
    have h : f₀ ≫ B.d 0 1 = 0 := augmentation_first_differential F R U
    rw [← HomologicalComplex.comp_f, h, HomologicalComplex.zero_f]
  have h₁ : (ComplexShape.up ℕ).Rel 0 1 := rfl
  have h₂ : (ComplexShape.up ℕ).Rel q (q + 1) := rfl
  have hπ : ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) (1, q) = q + 1 := Nat.add_comm 1 q
  have hsign₁ : ComplexShape.ε₁ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) (0, q) = 1 := rfl
  have hsign₂ : ComplexShape.ε₂ (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) (0, q) = 1 := rfl
  change _ = f₀.f q ≫ _ ≫ (HomologicalComplex₂.total B (ComplexShape.up ℕ)).d q (q + 1)
  rw [HomologicalComplex₂.total_d, Preadditive.comp_add,
    HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂,
    HomologicalComplex₂.d₁_eq B (ComplexShape.up ℕ) h₁ q (q + 1) hπ,
    HomologicalComplex₂.d₂_eq B (ComplexShape.up ℕ) 0 h₂ (q + 1) (zero_add (q + 1)), hsign₁, hsign₂]
  simp only [one_smul, Preadditive.comp_add, reassoc_of% hzero, zero_comp, zero_add, f₀.comm_assoc]

/-- Paper: Complete Proposition III.4.2.2.2, p. 314. Canonical augmentation `F(R) → Tot(F(U_•))`. -/
def hypercoverAugmentation {Λ : Type} [CommRing Λ]
    (F : (smoothBAlgebras H).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Λ) ℕ)
    (R : (smoothBAlgebras H).FullSubcategory)
    (U : AffineEtaleHypercoverB ((specBFunctor H).obj (op R))) : F.obj R ⟶ hypercoverTotal F U :=
  let B := (AlgebraicTopology.alternatingCofaceMapComplex (CochainComplex (ModuleCat.{0} Λ) ℕ)).obj
    (U.U.rightOp ⋙ onFamiliesB F)
  let f₀ : F.obj R ⟶ B.X 0 := Pi.lift fun i ↦ F.map (affineHypercoverComponentMap R U ⦋0⦌ i)
  CochainComplex.ofHom
    (fun q ↦ f₀.f q ≫ HomologicalComplex₂.ιTotal B (ComplexShape.up ℕ) 0 q q (zero_add q))
    (fun q ↦ hypercoverAugmentation_comm F R U q)

/-- Paper: Complete Proposition III.4.2.2.2, p. 314. Degree-`q` characterization of
`hypercoverAugmentation`. -/
theorem hypercoverAugmentation_f {Λ : Type} [CommRing Λ]
    (F : (smoothBAlgebras H).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Λ) ℕ)
    (R : (smoothBAlgebras H).FullSubcategory)
    (U : AffineEtaleHypercoverB ((specBFunctor H).obj (op R))) (q : ℕ) :
    letI : HasProducts.{0} (CochainComplex (ModuleCat.{0} Λ) ℕ) :=
      ⟨fun J ↦ (inferInstance : HasLimitsOfShape (Discrete J) (CochainComplex (ModuleCat.{0} Λ) ℕ))⟩
    letI : ComplexShape.TensorSigns (ComplexShape.up ℕ) := tensorSignsUpNat
    let B := (AlgebraicTopology.alternatingCofaceMapComplex (CochainComplex (ModuleCat.{0} Λ) ℕ)).obj
      (U.U.rightOp ⋙ (FormalCoproduct.evalOp _ _).obj ((opOpEquivalence _).functor ⋙ F))
    ∃ f₀ : F.obj R ⟶ B.X 0,
      (hypercoverAugmentation F R U).f q ≫ eqToHom (congrArg (fun C ↦ C.X q) (hypercoverTotal_eq F U)) =
        f₀.f q ≫ HomologicalComplex₂.ιTotal B (ComplexShape.up ℕ) 0 q q (zero_add q) ∧
      ∀ i : (U.U.obj (op ⦋0⦌)).I,
        ∃ g : R ⟶ ((U.U.obj (op ⦋0⦌)).obj i).unop,
          ((specBFunctor H).map g.op).left =
            Sigma.ι (fun k ↦ (specBFunctor H ⋙ Over.forget _).obj
              ((U.U.obj (op ⦋0⦌)).obj k)) i ≫ U.augmentation.app (op ⦋0⦌) ∧
          f₀ ≫ Pi.π (fun k ↦ F.obj ((U.U.obj (op ⦋0⦌)).obj k).unop) i = F.map g := by
  let B := (AlgebraicTopology.alternatingCofaceMapComplex (CochainComplex (ModuleCat.{0} Λ) ℕ)).obj
    (U.U.rightOp ⋙ onFamiliesB F)
  let f₀ : F.obj R ⟶ B.X 0 := Pi.lift fun i ↦ F.map (affineHypercoverComponentMap R U ⦋0⦌ i)
  refine ⟨f₀, ?_, fun i ↦ ⟨affineHypercoverComponentMap R U ⦋0⦌ i, ?_, Pi.lift_comp_π _ i⟩⟩
  · change (f₀.f q ≫ HomologicalComplex₂.ιTotal B (ComplexShape.up ℕ) 0 q q (zero_add q)) ≫ 𝟙 _ = _
    exact Category.comp_id _
  · exact Scheme.Spec.map_preimage _

section HypercohomologyDefs

attribute [local instance] HasDerivedCategory.standard

/-- Assemble a functor `F` on smooth `B`-algebras evaluated on affine charts `D` into a cochain
complex of presheaves `Dᵒᵖ ⥤ ModuleCat Λ`. -/
@[expose] def chartComplex.{u} {D : Type u} [Category.{0} D] {Λ : Type} [CommRing Λ]
    (C : Dᵒᵖ ⥤ (smoothBAlgebras H).FullSubcategory)
    (F : (smoothBAlgebras H).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Λ) ℕ) :
    CochainComplex (Dᵒᵖ ⥤ ModuleCat.{0} Λ) ℕ where
  X n := C ⋙ F ⋙ HomologicalComplex.eval _ _ n
  d i j := Functor.whiskerLeft C (Functor.whiskerLeft F (HomologicalComplex.dNatTrans _ _ i j))
  shape i j hij := by apply NatTrans.ext; funext U; exact (F.obj (C.obj U)).shape i j hij
  d_comp_d' i j k _ _ := by apply NatTrans.ext; funext U; exact (F.obj (C.obj U)).d_comp_d i j k

section ChartHelpers

variable (Y : (smoothBSchemes H).FullSubcategory)

private theorem smooth_etale_chart_algebra (U : Y.obj.left.AffineEtale) :
    letI : Algebra (𝓞 H) U.left.unop := (Scheme.Spec.preimage (U.hom ≫ Y.obj.hom)).unop.hom.toAlgebra
    Algebra.Smooth (𝓞 H) U.left.unop := by
  have hEt : Etale U.hom := U.prop
  have h1 : AlgebraicGeometry.Smooth U.hom := by
    haveI := hEt
    infer_instance
  have h2 : AlgebraicGeometry.Smooth Y.obj.hom := Y.property
  have hSmooth : AlgebraicGeometry.Smooth (U.hom ≫ Y.obj.hom) :=
    MorphismProperty.comp_mem _ _ _ h1 h2
  have h : AlgebraicGeometry.Smooth
      (Spec.map (Scheme.Spec.preimage (U.hom ≫ Y.obj.hom)).unop) := by
    show AlgebraicGeometry.Smooth (Scheme.Spec.map (Scheme.Spec.preimage (U.hom ≫ Y.obj.hom)))
    rw [Scheme.Spec.map_preimage]
    exact hSmooth
  exact RingHom.Smooth.toAlgebra (HasRingHomProperty.Spec_iff.mp h)
private theorem etaleChartRings_comm {U V : Y.obj.left.AffineEtaleᵒᵖ} (f : U ⟶ V) (b : 𝓞 H) :
    f.unop.left.unop ((Scheme.Spec.preimage (U.unop.hom ≫ Y.obj.hom)).unop b) =
      (Scheme.Spec.preimage (V.unop.hom ≫ Y.obj.hom)).unop b := by
  have hw : Scheme.Spec.map f.unop.left ≫ U.unop.hom = V.unop.hom := by
    simpa using f.unop.hom.w
  have h : f.unop.left ≫ Scheme.Spec.preimage (U.unop.hom ≫ Y.obj.hom) =
      Scheme.Spec.preimage (V.unop.hom ≫ Y.obj.hom) := by
    apply Scheme.Spec.map_injective
    rw [Scheme.Spec.map_comp, Scheme.Spec.map_preimage, Scheme.Spec.map_preimage]
    exact (Category.assoc _ _ _).symm.trans (congrArg (fun k ↦ k ≫ Y.obj.hom) hw)
  exact congrArg (fun k ↦ k.unop b) h
private def etaleChartRings : Y.obj.left.AffineEtaleᵒᵖ ⥤ (smoothBAlgebras H).FullSubcategory where
  obj U :=
    letI : Algebra (𝓞 H) U.unop.left.unop :=
      (Scheme.Spec.preimage (U.unop.hom ≫ Y.obj.hom)).unop.hom.toAlgebra
    ⟨CommAlgCat.of (𝓞 H) U.unop.left.unop, smooth_etale_chart_algebra Y U.unop⟩
  map {U V} f :=
    letI : Algebra (𝓞 H) U.unop.left.unop :=
      (Scheme.Spec.preimage (U.unop.hom ≫ Y.obj.hom)).unop.hom.toAlgebra
    letI : Algebra (𝓞 H) V.unop.left.unop :=
      (Scheme.Spec.preimage (V.unop.hom ≫ Y.obj.hom)).unop.hom.toAlgebra
    ObjectProperty.homMk (CommAlgCat.ofHom (R := 𝓞 H) (X := U.unop.left.unop)
      (Y := V.unop.left.unop) { f.unop.left.unop.hom with commutes' := etaleChartRings_comm Y f })
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl
private theorem smooth_zariski_chart_algebra (U : Y.obj.left.affineOpens) :
    letI : Algebra (𝓞 H) Γ(Y.obj.left, U) :=
      (Scheme.Spec.preimage (U.2.fromSpec ≫ Y.obj.hom)).unop.hom.toAlgebra
    Algebra.Smooth (𝓞 H) Γ(Y.obj.left, U) := by
  have h1 : AlgebraicGeometry.Smooth U.2.fromSpec := by
    haveI : IsOpenImmersion U.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec U.2
    infer_instance
  have h2 : AlgebraicGeometry.Smooth Y.obj.hom := Y.property
  have hSmooth : AlgebraicGeometry.Smooth (U.2.fromSpec ≫ Y.obj.hom) :=
    MorphismProperty.comp_mem _ _ _ h1 h2
  have h : AlgebraicGeometry.Smooth
      (Spec.map (Scheme.Spec.preimage (U.2.fromSpec ≫ Y.obj.hom)).unop) := by
    show AlgebraicGeometry.Smooth (Scheme.Spec.map (Scheme.Spec.preimage (U.2.fromSpec ≫ Y.obj.hom)))
    rw [Scheme.Spec.map_preimage]
    exact hSmooth
  exact RingHom.Smooth.toAlgebra (HasRingHomProperty.Spec_iff.mp h)
private theorem zariskiChartRings_comm {U V : Y.obj.left.affineOpensᵒᵖ} (f : U ⟶ V) (b : 𝓞 H) :
    Y.obj.left.presheaf.map f ((Scheme.Spec.preimage (U.unop.2.fromSpec ≫ Y.obj.hom)).unop b) =
      (Scheme.Spec.preimage (V.unop.2.fromSpec ≫ Y.obj.hom)).unop b := by
  have hw : Spec.map (Y.obj.left.presheaf.map f) ≫ U.unop.2.fromSpec = V.unop.2.fromSpec :=
    IsAffineOpen.map_fromSpec U.unop.2 V.unop.2 f
  have h : (Y.obj.left.presheaf.map f).op ≫
      Scheme.Spec.preimage (U.unop.2.fromSpec ≫ Y.obj.hom) =
      Scheme.Spec.preimage (V.unop.2.fromSpec ≫ Y.obj.hom) := by
    apply Scheme.Spec.map_injective
    rw [Scheme.Spec.map_comp, Scheme.Spec.map_preimage, Scheme.Spec.map_preimage]
    exact (Category.assoc _ _ _).symm.trans (congrArg (fun k ↦ k ≫ Y.obj.hom) hw)
  exact congrArg (fun k ↦ k.unop b) h
private def zariskiChartRingsObj (U : Y.obj.left.affineOpensᵒᵖ) : (smoothBAlgebras H).FullSubcategory :=
  letI : Algebra (𝓞 H) Γ(Y.obj.left, U.unop) :=
    (Scheme.Spec.preimage (U.unop.2.fromSpec ≫ Y.obj.hom)).unop.hom.toAlgebra
  ⟨CommAlgCat.of (𝓞 H) Γ(Y.obj.left, U.unop), smooth_zariski_chart_algebra Y U.unop⟩
private def zariskiChartRingsMap {U V : Y.obj.left.affineOpensᵒᵖ} (f : U ⟶ V) :
    zariskiChartRingsObj Y U ⟶ zariskiChartRingsObj Y V :=
  letI : Algebra (𝓞 H) Γ(Y.obj.left, U.unop) :=
    (Scheme.Spec.preimage (U.unop.2.fromSpec ≫ Y.obj.hom)).unop.hom.toAlgebra
  letI : Algebra (𝓞 H) Γ(Y.obj.left, V.unop) :=
    (Scheme.Spec.preimage (V.unop.2.fromSpec ≫ Y.obj.hom)).unop.hom.toAlgebra
  ObjectProperty.homMk (CommAlgCat.ofHom (R := 𝓞 H) (X := Γ(Y.obj.left, U.unop))
    (Y := Γ(Y.obj.left, V.unop))
    { (Y.obj.left.presheaf.map f).hom with commutes' := zariskiChartRings_comm Y f })
private theorem zariskiChartRings_map_id (U : Y.obj.left.affineOpensᵒᵖ) :
    zariskiChartRingsMap Y (𝟙 U) = 𝟙 _ := by
  have h : Y.obj.left.presheaf.map (𝟙 U) = 𝟙 _ :=
    (congrArg Y.obj.left.presheaf.map
      (Subsingleton.elim _ (𝟙 (op ((U.unop : Y.obj.left.affineOpens) : Y.obj.left.Opens))))).trans
      (CategoryTheory.Functor.map_id _ _)
  ext x
  simp only [zariskiChartRingsMap, h]
  rfl
private theorem zariskiChartRings_map_comp {U V W : Y.obj.left.affineOpensᵒᵖ} (f : U ⟶ V)
    (g : V ⟶ W) :
    zariskiChartRingsMap Y (f ≫ g) = zariskiChartRingsMap Y f ≫ zariskiChartRingsMap Y g := by
  let incl : (↑Y.obj.left.affineOpens) ⥤ Y.obj.left.Opens :=
    Monotone.functor (show Monotone (Subtype.val : Y.obj.left.affineOpens → Y.obj.left.Opens)
      from fun _ _ hle ↦ hle)
  have h : Y.obj.left.presheaf.map (incl.op.map (f ≫ g)) =
      Y.obj.left.presheaf.map (incl.op.map f) ≫ Y.obj.left.presheaf.map (incl.op.map g) :=
    (congrArg Y.obj.left.presheaf.map (CategoryTheory.Functor.map_comp incl.op f g)).trans
      (CategoryTheory.Functor.map_comp Y.obj.left.presheaf _ _)
  ext x
  exact congrArg (fun k ↦ CommRingCat.Hom.hom k x) h
private def zariskiChartRings : Y.obj.left.affineOpensᵒᵖ ⥤ (smoothBAlgebras H).FullSubcategory where
  obj U := zariskiChartRingsObj Y U
  map f := zariskiChartRingsMap Y f
  map_id U := zariskiChartRings_map_id Y U
  map_comp f g := zariskiChartRings_map_comp Y f g

section

private theorem sw340_r41_chart_resolution {A C : Type*} [Category* A] [Category* C]
    [Abelian A] [Abelian C] [EnoughInjectives A] {L : C ⥤ A} (G : A ⥤ C) [G.Additive]
    (adj : L ⊣ G) (V : CochainComplex C ℕ) :
    ∃ (K I : CochainComplex A ℕ) (u : V ⟶ (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj K)
      (ι : K ⟶ I),
      (∀ T, Function.Bijective fun f : K ⟶ T ↦ u ≫ (G.mapHomologicalComplex (ComplexShape.up ℕ)).map f) ∧
      QuasiIso ι ∧ ∀ n, Injective (I.X n) := by
  have := adj.left_adjoint_additive
  let adjC := adj.mapHomologicalComplex (ComplexShape.up ℕ)
  let K := (L.mapHomologicalComplex (ComplexShape.up ℕ)).obj V
  let e := ComplexShape.embeddingUpNat
  have : CochainComplex.IsStrictlyGE (K.extend e) 0 :=
    inferInstanceAs (CochainComplex.IsStrictlyGE (K.extend ComplexShape.embeddingUpNat) 0)
  obtain ⟨I, i, hi, hI, hGE⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (K.extend e) 0
  let φ : K.extend e ⟶ (I.restriction e).extend e := i ≫ inv (I.ιStupidTrunc e)
  let full := e.fullyFaithfulExtendFunctor A
  refine ⟨K, I.restriction e, adjC.unit.app V, full.preimage φ, ?_, ?_, fun n ↦ hI (e.f n)⟩
  · intro T
    have he : (fun f : K ⟶ T ↦ adjC.unit.app V ≫
        (G.mapHomologicalComplex (ComplexShape.up ℕ)).map f) = ⇑(adjC.homEquiv V T) :=
      funext fun f ↦ (adjC.homEquiv_unit V T f).symm
    rw [he]
    exact (adjC.homEquiv V T).bijective
  · apply (HomologicalComplex.quasiIso_extendMap_iff (full.preimage φ) e).mp
    change QuasiIso ((e.extendFunctor A).map (full.preimage φ))
    rw [full.map_preimage]
    dsimp only [φ]
    infer_instance

end

private theorem exists_etaleSheafResolution {Λ : Type} [CommRing Λ]
    (F : (smoothBAlgebras H).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Λ) ℕ) :
    let res := sheafToPresheaf Y.obj.left.smallEtaleTopology (ModuleCat.{0} Λ) ⋙
      (Functor.whiskeringLeft _ _ _).obj (Scheme.AffineEtale.Spec Y.obj.left).op
    ∃ (K I : CochainComplex (Sheaf Y.obj.left.smallEtaleTopology (ModuleCat.{0} Λ)) ℕ)
      (u : chartComplex (etaleChartRings Y) F ⟶
        (res.mapHomologicalComplex (ComplexShape.up ℕ)).obj K) (ι : K ⟶ I),
      (∀ L, Function.Bijective fun f : K ⟶ L ↦
        u ≫ (res.mapHomologicalComplex (ComplexShape.up ℕ)).map f) ∧
      QuasiIso ι ∧ ∀ n, Injective (I.X n) := by
  intro res
  let A := ModuleCat.{0} Λ
  let X := Y.obj.left
  let e := Scheme.AffineEtale.sheafEquiv X A
  let adj := (sheafificationAdjunction (Scheme.AffineEtale.topology X) A).comp e.toAdjunction
  have adj' : _ ⊣ res := adj
  exact sw340_r41_chart_resolution res adj' (chartComplex (etaleChartRings Y) F)

private theorem exists_zariskiSheafResolution {Λ : Type} [CommRing Λ]
    (F : (smoothBAlgebras H).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Λ) ℕ) :
    let incl : (↑Y.obj.left.affineOpens) ⥤ Y.obj.left.Opens :=
      Monotone.functor (show Monotone (Subtype.val : Y.obj.left.affineOpens → Y.obj.left.Opens)
        from fun _ _ h ↦ h)
    let res := sheafToPresheaf (Opens.grothendieckTopology Y.obj.left) (ModuleCat.{0} Λ) ⋙
      (Functor.whiskeringLeft _ _ _).obj incl.op
    ∃ (K I : CochainComplex (Sheaf (Opens.grothendieckTopology Y.obj.left) (ModuleCat.{0} Λ)) ℕ)
      (u : chartComplex (zariskiChartRings Y) F ⟶
        (res.mapHomologicalComplex (ComplexShape.up ℕ)).obj K) (ι : K ⟶ I),
      (∀ L, Function.Bijective fun f : K ⟶ L ↦
        u ≫ (res.mapHomologicalComplex (ComplexShape.up ℕ)).map f) ∧
      QuasiIso ι ∧ ∀ n, Injective (I.X n) := by
  intro incl res
  let A := ModuleCat.{0} Λ
  let J := Opens.grothendieckTopology Y.obj.left
  let adj := (incl.op.lanAdjunction A).comp (sheafificationAdjunction J A)
  have adj' : _ ⊣ res := adj
  exact sw340_r41_chart_resolution res adj' (chartComplex (zariskiChartRings Y) F)

end ChartHelpers

/-- Paper: Complete Proposition III.4.2.2.2, p. 314. Étale hypercohomology `RΓ_ét(Y, F_ét)` in
`D(Λ)`, computed via an injective resolution of the associated complex of étale sheaves. -/
def etaleHypercohomology {Λ : Type} [CommRing Λ] (Y : (smoothBSchemes H).FullSubcategory)
    (F : (smoothBAlgebras H).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Λ) ℕ) :
    DerivedCategory (ModuleCat.{0} Λ) :=
  let Yid : Y.obj.left.Etale := MorphismProperty.Over.mk ⊤ (𝟙 Y.obj.left) inferInstance
  let Γ := sheafToPresheaf Y.obj.left.smallEtaleTopology (ModuleCat.{0} Λ) ⋙
    (evaluation _ _).obj (op Yid)
  let I := (exists_etaleSheafResolution Y F).choose_spec.choose
  DerivedCategory.Q.obj
    (((Γ.mapHomologicalComplex (ComplexShape.up ℕ)).obj I).extend ComplexShape.embeddingUpNat)

/-- Paper: Complete Proposition III.4.2.2.2, pp. 314–315. Characterization of `etaleHypercohomology`
using the chart algebras and the ring maps underlying morphisms of affine étale charts. -/
theorem etaleHypercohomology_spec {Λ : Type} [CommRing Λ] (Y : (smoothBSchemes H).FullSubcategory)
    (F : (smoothBAlgebras H).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Λ) ℕ) :
    let Yid : Y.obj.left.Etale := MorphismProperty.Over.mk ⊤ (𝟙 Y.obj.left) inferInstance
    let Γ := sheafToPresheaf Y.obj.left.smallEtaleTopology (ModuleCat.{0} Λ) ⋙
      (evaluation _ _).obj (op Yid)
    let res := sheafToPresheaf Y.obj.left.smallEtaleTopology (ModuleCat.{0} Λ) ⋙
      (Functor.whiskeringLeft _ _ _).obj (Scheme.AffineEtale.Spec Y.obj.left).op
    ∃ (C : Y.obj.left.AffineEtaleᵒᵖ ⥤ (smoothBAlgebras H).FullSubcategory)
      (K I : CochainComplex (Sheaf Y.obj.left.smallEtaleTopology (ModuleCat.{0} Λ)) ℕ)
      (u : chartComplex C F ⟶ (res.mapHomologicalComplex (ComplexShape.up ℕ)).obj K) (ι : K ⟶ I),
      ∃ (obj_eq : ∀ U : Y.obj.left.AffineEtale,
        letI : Algebra (𝓞 H) U.left.unop :=
          (Scheme.Spec.preimage (U.hom ≫ Y.obj.hom)).unop.hom.toAlgebra
        (C.obj (op U)).obj = CommAlgCat.of (𝓞 H) U.left.unop),
      (∀ {U V : Y.obj.left.AffineEtaleᵒᵖ} (f : U ⟶ V),
        let G := forget₂ (CommAlgCat.{0} (𝓞 H)) CommRingCat
        G.map (C.map f).hom =
          eqToHom (congrArg G.obj (obj_eq U.unop)) ≫ f.unop.left.unop ≫
            eqToHom (congrArg G.obj (obj_eq V.unop)).symm) ∧
      (∀ L, Function.Bijective fun f : K ⟶ L ↦
        u ≫ (res.mapHomologicalComplex (ComplexShape.up ℕ)).map f) ∧
      QuasiIso ι ∧ (∀ n, Injective (I.X n)) ∧
      etaleHypercohomology Y F = DerivedCategory.Q.obj
        (((Γ.mapHomologicalComplex (ComplexShape.up ℕ)).obj I).extend
          ComplexShape.embeddingUpNat) := by
  rcases (exists_etaleSheafResolution Y F).choose_spec.choose_spec with ⟨u, ι, hu, hι, hI⟩
  refine ⟨etaleChartRings Y, _, _, u, ι, fun _ ↦ rfl, ?_, hu, hι, hI, rfl⟩
  intro U V f
  change f.unop.left.unop = 𝟙 _ ≫ f.unop.left.unop ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-- Paper: Complete Proposition III.4.2.2.2, p. 314. Zariski hypercohomology `RΓ_Zar(Y, F_Zar)` in
`D(Λ)`, computed via an injective resolution of the associated complex of Zariski sheaves. -/
def zariskiHypercohomology {Λ : Type} [CommRing Λ] (Y : (smoothBSchemes H).FullSubcategory)
    (F : (smoothBAlgebras H).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Λ) ℕ) :
    DerivedCategory (ModuleCat.{0} Λ) :=
  let Γ := sheafToPresheaf (Opens.grothendieckTopology Y.obj.left) (ModuleCat.{0} Λ) ⋙
    (evaluation _ _).obj (op (⊤ : Y.obj.left.Opens))
  let I := (exists_zariskiSheafResolution Y F).choose_spec.choose
  DerivedCategory.Q.obj
    (((Γ.mapHomologicalComplex (ComplexShape.up ℕ)).obj I).extend ComplexShape.embeddingUpNat)

/-- Paper: Complete Proposition III.4.2.2.2, pp. 314–315. Characterization of `zariskiHypercohomology`
using section rings on affine opens and their presheaf restriction maps. -/
theorem zariskiHypercohomology_spec {Λ : Type} [CommRing Λ]
    (Y : (smoothBSchemes H).FullSubcategory)
    (F : (smoothBAlgebras H).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Λ) ℕ) :
    let incl : (↑Y.obj.left.affineOpens) ⥤ Y.obj.left.Opens :=
      Monotone.functor (show Monotone (Subtype.val : Y.obj.left.affineOpens → Y.obj.left.Opens)
        from fun _ _ h ↦ h)
    let Γ := sheafToPresheaf (Opens.grothendieckTopology Y.obj.left) (ModuleCat.{0} Λ) ⋙
      (evaluation _ _).obj (op (⊤ : Y.obj.left.Opens))
    let res := sheafToPresheaf (Opens.grothendieckTopology Y.obj.left) (ModuleCat.{0} Λ) ⋙
      (Functor.whiskeringLeft _ _ _).obj incl.op
    ∃ (C : Y.obj.left.affineOpensᵒᵖ ⥤ (smoothBAlgebras H).FullSubcategory)
      (K I : CochainComplex (Sheaf (Opens.grothendieckTopology Y.obj.left) (ModuleCat.{0} Λ)) ℕ)
      (u : chartComplex C F ⟶ (res.mapHomologicalComplex (ComplexShape.up ℕ)).obj K) (ι : K ⟶ I),
      ∃ (obj_eq : ∀ U : Y.obj.left.affineOpens,
        letI : Algebra (𝓞 H) Γ(Y.obj.left, U) :=
          (Scheme.Spec.preimage (U.2.fromSpec ≫ Y.obj.hom)).unop.hom.toAlgebra
        (C.obj (op U)).obj = CommAlgCat.of (𝓞 H) Γ(Y.obj.left, U)),
      (∀ {U V : Y.obj.left.affineOpensᵒᵖ} (f : U ⟶ V),
        let G := forget₂ (CommAlgCat.{0} (𝓞 H)) CommRingCat
        G.map (C.map f).hom =
          eqToHom (congrArg G.obj (obj_eq U.unop)) ≫ Y.obj.left.presheaf.map (incl.op.map f) ≫
            eqToHom (congrArg G.obj (obj_eq V.unop)).symm) ∧
      (∀ L, Function.Bijective fun f : K ⟶ L ↦
        u ≫ (res.mapHomologicalComplex (ComplexShape.up ℕ)).map f) ∧
      QuasiIso ι ∧ (∀ n, Injective (I.X n)) ∧
      zariskiHypercohomology Y F = DerivedCategory.Q.obj
        (((Γ.mapHomologicalComplex (ComplexShape.up ℕ)).obj I).extend
          ComplexShape.embeddingUpNat) := by
  rcases (exists_zariskiSheafResolution Y F).choose_spec.choose_spec with ⟨u, ι, hu, hι, hI⟩
  refine ⟨zariskiChartRings Y, _, _, u, ι, fun _ ↦ rfl, ?_, hu, hι, hI, rfl⟩
  intro U V f
  let incl : (↑Y.obj.left.affineOpens) ⥤ Y.obj.left.Opens :=
    Monotone.functor (show Monotone (Subtype.val : Y.obj.left.affineOpens → Y.obj.left.Opens)
      from fun _ _ h ↦ h)
  let res := Y.obj.left.presheaf.map (incl.op.map f)
  change res = 𝟙 _ ≫ res ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

/-! #### Proposition III.4.2.2.2 (Étale descent) -/

/-- Paper: Complete Proposition III.4.2.2.2 (Étale descent, `C_0`), p. 314. On smooth affine
`B`-schemes, `C_0` satisfies étale hyperdescent (`C_0(R) → Tot(C_0(U_•))` is a quasi-iso). -/
theorem adamsSpecialFibre_etaleHyperdescent (R : (smoothBAlgebras H).FullSubcategory)
    (U : AffineEtaleHypercoverB ((specBFunctor H).obj (op R))) :
    QuasiIso (hypercoverAugmentation ((smoothBAlgebras H).ι ⋙ specialCechFunctor M) R U) := by sorry

/-- Paper: Complete Proposition III.4.2.2.2 (Étale descent, `C_Ad`), p. 314. On smooth affine
`B`-schemes, `C_Ad` satisfies étale hyperdescent (`C_Ad(R) → Tot(C_Ad(U_•))` is a quasi-iso). -/
theorem adamsComplex_etaleHyperdescent (R : (smoothBAlgebras H).FullSubcategory)
    (U : AffineEtaleHypercoverB ((specBFunctor H).obj (op R))) :
    QuasiIso (hypercoverAugmentation ((smoothBAlgebras H).ι ⋙ adamsComplexFunctor M) R U) := by sorry

section

open Masullo.ADII.Descent

private def etaleChartFamilies (Y : (smoothBSchemes H).FullSubcategory) :
    FormalCoproduct.{0} Y.obj.left.AffineEtale ⥤
      FormalCoproduct.{0} (smoothBAlgebras H).FullSubcategoryᵒᵖ where
  obj X := ⟨X.I, fun i ↦ (etaleChartRings Y).rightOp.obj (X.obj i)⟩
  map f := ⟨f.f, fun i ↦ (etaleChartRings Y).rightOp.map (f.φ i)⟩
  map_id X := FormalCoproduct.hom_ext rfl fun i ↦
    (Category.comp_id _).trans ((etaleChartRings Y).rightOp.map_id (X.obj i))
  map_comp f g := FormalCoproduct.hom_ext rfl fun i ↦
    (Category.comp_id _).trans ((etaleChartRings Y).rightOp.map_comp (f.φ i) (g.φ (f.f i)))

/-- Paper: Complete Proposition III.4.2.2.2, pp. 314–315.
Every covering sieve of an affine étale chart admits a refining affine
hypercover test which is also a test on the relative smooth affine site.
The component maps of the two families agree, and the test computes
sections of a termwise injective complex of étale sheaves. -/
private theorem etale_refining_hypercover_test {Λ : Type} [CommRing Λ]
    (Y : (smoothBSchemes H).FullSubcategory)
    (I : CochainComplex (Sheaf Y.obj.left.smallEtaleTopology (ModuleCat.{0} Λ)) ℕ)
    (hI : ∀ n, Injective (I.X n)) (V : Y.obj.left.AffineEtale) (S : Sieve V)
    (hS : S ∈ Scheme.AffineEtale.topology Y.obj.left V) :
    let res := sheafToPresheaf Y.obj.left.smallEtaleTopology (ModuleCat.{0} Λ) ⋙
      (Functor.whiskeringLeft _ _ _).obj (Scheme.AffineEtale.Spec Y.obj.left).op
    let R := (etaleChartRings Y).obj (op V)
    ∃ T : SiteTest V, T.Refines S ∧
      T.Satisfies ((res.mapHomologicalComplex (ComplexShape.up ℕ)).obj I) ∧
      ∃ (U : AffineEtaleHypercoverB ((specBFunctor H).obj (op R)))
        (e : U.U ≅ T.U ⋙ etaleChartFamilies Y),
        ∀ (p : SimplexCategory) (i : (T.U.obj (op p)).I),
          affineHypercoverComponentMap R U p ((e.inv.app (op p)).f i) ≫
              ((e.inv.app (op p)).φ i).unop =
            (etaleChartRings Y).map (T.π p i).op := by sorry

private theorem etale_common_hypercover_tests {Λ : Type} [CommRing Λ]
    (Y : (smoothBSchemes H).FullSubcategory)
    (F : (smoothBAlgebras H).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Λ) ℕ)
    (hF : ∀ (R : (smoothBAlgebras H).FullSubcategory)
      (U : AffineEtaleHypercoverB ((specBFunctor H).obj (op R))),
        QuasiIso (hypercoverAugmentation F R U))
    (I : CochainComplex (Sheaf Y.obj.left.smallEtaleTopology (ModuleCat.{0} Λ)) ℕ)
    (hI : ∀ n, Injective (I.X n)) :
    let res := sheafToPresheaf Y.obj.left.smallEtaleTopology (ModuleCat.{0} Λ) ⋙
      (Functor.whiskeringLeft _ _ _).obj (Scheme.AffineEtale.Spec Y.obj.left).op
    ∀ (V : Y.obj.left.AffineEtale) (S : Sieve V),
      S ∈ Scheme.AffineEtale.topology Y.obj.left V →
      ∃ T : SiteTest V, T.Refines S ∧
        T.Satisfies (chartComplex (etaleChartRings Y) F) ∧
          T.Satisfies ((res.mapHomologicalComplex (ComplexShape.up ℕ)).obj I) := by
  intro res V S hS
  obtain ⟨T, hT, hTI, U, e, he⟩ := etale_refining_hypercover_test Y I hI V S hS
  refine ⟨T, hT, ?_, hTI⟩
  let R := (etaleChartRings Y).obj (op V)
  let K := chartComplex (etaleChartRings Y) F
  let D := U.U.rightOp ⋙ onFamiliesB F
  let factors (p : SimplexCategory) (i : (U.U.obj (op p)).I) := F.obj ((U.U.obj (op p)).obj i).unop
  let a : (Functor.const SimplexCategory).obj (evalAt K V) ⟶ D :=
    { app := fun p ↦ Pi.lift fun i ↦ F.map (affineHypercoverComponentMap R U p i)
      naturality := fun p q θ ↦ by
        change (𝟙 (F.obj R)) ≫ (Pi.lift (fun i ↦ F.map (affineHypercoverComponentMap R U q i)) :
            F.obj R ⟶ ∏ᶜ factors q) =
          (Pi.lift (fun i ↦ F.map (affineHypercoverComponentMap R U p i)) : F.obj R ⟶ ∏ᶜ factors p) ≫
            (Pi.lift (fun i ↦ Pi.π (factors p) ((U.U.map θ.op).f i) ≫
              F.map ((U.U.map θ.op).φ i).unop) : (∏ᶜ factors p) ⟶ ∏ᶜ factors q)
        refine Pi.hom_ext _ _ fun i ↦ ?_
        rw [Category.id_comp, Pi.lift_comp_π, Category.assoc, Pi.lift_comp_π,
          ← Category.assoc, Pi.lift_comp_π, ← F.map_comp, siteC_componentMap_map R U θ i] }
  let α : D ≅ T.levels K :=
    NatIso.ofComponents (fun p ↦ (onFamiliesB F).mapIso ((e.app (op p)).symm.op))
      (fun {p q} θ ↦ by
        change (onFamiliesB F).map (U.U.map θ.op).op ≫
            (onFamiliesB F).map (e.inv.app (op q)).op =
          (onFamiliesB F).map (e.inv.app (op p)).op ≫
            (onFamiliesB F).map ((T.U ⋙ etaleChartFamilies Y).map θ.op).op
        rw [← (onFamiliesB F).map_comp, ← (onFamiliesB F).map_comp, ← op_comp, ← op_comp,
          e.inv.naturality])
  have haug : a ≫ α.hom = T.augmentation K := by
    refine T.eq_augmentation K (a ≫ α.hom) ?_
    intro p i
    let targets (j : (T.U.obj (op p)).I) := F.obj ((etaleChartRings Y).obj (op ((T.U.obj (op p)).obj j)))
    change ((Pi.lift (fun j ↦ F.map (affineHypercoverComponentMap R U p j)) :
      F.obj R ⟶ ∏ᶜ factors p) ≫
        (Pi.lift (fun j ↦ Pi.π (factors p) ((e.inv.app (op p)).f j) ≫
          F.map ((e.inv.app (op p)).φ j).unop) : (∏ᶜ factors p) ⟶ ∏ᶜ targets)) ≫
        Pi.π targets i = F.map ((etaleChartRings Y).map (T.π p i).op)
    rw [Category.assoc, Pi.lift_comp_π, ← Category.assoc, Pi.lift_comp_π]
    exact (F.map_comp _ _).symm.trans (congrArg F.map (he p i))
  have haq : QuasiIso (totalAugmentation a) := by
    have h : totalAugmentation a = hypercoverAugmentation F R U := by
      apply HomologicalComplex.hom_ext
      intro q
      rw [totalAugmentation_f]
      rfl
    exact h ▸ hF R U
  apply (T.satisfies_iff K).mpr
  have h := totalAugmentation_naturality a (T.augmentation K) (𝟙 _) α.hom (by
    exact haug.trans ((congrArg (· ≫ T.augmentation K)
      ((Functor.const SimplexCategory).map_id _)).trans (Category.id_comp _)).symm)
  rw [Category.id_comp] at h
  rw [← h]
  infer_instance

/-- Paper: Complete Proposition III.4.2.2.2, pp. 314–315.
A complex satisfying affine étale hyperdescent already computes sections of
its sheafified injective resolution on each affine étale chart. The comparison
is the evaluation of the canonical unit of sheafification followed by the
chosen resolution map. -/
private theorem etale_chart_resolution_quasiIso {Λ : Type} [CommRing Λ]
    (Y : (smoothBSchemes H).FullSubcategory)
    (F : (smoothBAlgebras H).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Λ) ℕ)
    (hF : ∀ (R : (smoothBAlgebras H).FullSubcategory)
      (U : AffineEtaleHypercoverB ((specBFunctor H).obj (op R))),
        QuasiIso (hypercoverAugmentation F R U)) :
    let res := sheafToPresheaf Y.obj.left.smallEtaleTopology (ModuleCat.{0} Λ) ⋙
      (Functor.whiskeringLeft _ _ _).obj (Scheme.AffineEtale.Spec Y.obj.left).op
    ∀ (K I : CochainComplex (Sheaf Y.obj.left.smallEtaleTopology (ModuleCat.{0} Λ)) ℕ)
      (u : chartComplex (etaleChartRings Y) F ⟶
        (res.mapHomologicalComplex (ComplexShape.up ℕ)).obj K) (ι : K ⟶ I),
      (∀ L, Function.Bijective fun f : K ⟶ L ↦
        u ≫ (res.mapHomologicalComplex (ComplexShape.up ℕ)).map f) →
      QuasiIso ι → (∀ n, Injective (I.X n)) →
      ∀ V : Y.obj.left.AffineEtale,
        QuasiIso ((((evaluation _ _).obj (op V)).mapHomologicalComplex (ComplexShape.up ℕ)).map
          (u ≫ (res.mapHomologicalComplex (ComplexShape.up ℕ)).map ι)) := by
  intro res K I u ι hu hι hI V
  let A := ModuleCat.{0} Λ
  let J := Scheme.AffineEtale.topology Y.obj.left
  let E := Scheme.AffineEtale.sheafEquiv Y.obj.left A
  let Sh := presheafToSheaf J A
  let adj := (sheafificationAdjunction J A).comp E.toAdjunction
  let adj' : Sh ⋙ E.functor ⊣ res := adj
  let r := u ≫ (res.mapHomologicalComplex (ComplexShape.up ℕ)).map ι
  have hc (L : Sheaf Y.obj.left.smallEtaleTopology A) : IsIso (adj'.counit.app L) := by
    exact LubinTateResolution.comp_equiv_counit_isIso (sheafificationAdjunction J A)
      (fun X ↦ isIso_sheafificationAdjunction_counit X) E L
  have : E.functor.Additive := LubinTateResolution.equiv_additive E
  have : (Sh ⋙ E.functor).Additive := adj'.left_adjoint_additive
  have : (Sh ⋙ E.functor).PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_additive _
  have hqi : QuasiIso (((Sh ⋙ E.functor).mapHomologicalComplex (.up ℕ)).map r) :=
    (LubinTateResolution.universal_comp_quasiIso_iff adj' hc u ι hu).mpr hι
  have hsh : QuasiIso ((Sh.mapHomologicalComplex (.up ℕ)).map r) :=
    (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ E.functor).mp hqi
  have h := LubinTateResolution.quasiIso_of_common_tests J r hsh
    (etale_common_hypercover_tests Y F hF I hI)
  exact (HomologicalComplex.quasiIso_iff_evaluation r).mp h (op V)

private theorem etaleHypercohomology_affine_of_hyperdescent {Λ : Type} [CommRing Λ]
    (F : (smoothBAlgebras H).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Λ) ℕ)
    (hF : ∀ (R : (smoothBAlgebras H).FullSubcategory)
      (U : AffineEtaleHypercoverB ((specBFunctor H).obj (op R))),
        QuasiIso (hypercoverAugmentation F R U))
    (R : (smoothBAlgebras H).FullSubcategory) :
    Nonempty (etaleHypercohomology ⟨(specBFunctor H).obj (op R), specBFunctor_smooth H R⟩ F ≅
      DerivedCategory.Q.obj ((F.obj R).extend ComplexShape.embeddingUpNat)) := by
  let Y : (smoothBSchemes H).FullSubcategory :=
    ⟨(specBFunctor H).obj (op R), specBFunctor_smooth H R⟩
  let Yid : Y.obj.left.Etale := MorphismProperty.Over.mk ⊤ (𝟙 Y.obj.left) inferInstance
  let V : Y.obj.left.AffineEtale :=
    MorphismProperty.CostructuredArrow.mk ⊤ (𝟙 (Spec (CommRingCat.of R.obj))) Yid.prop
  let res := sheafToPresheaf Y.obj.left.smallEtaleTopology (ModuleCat.{0} Λ) ⋙
    (Functor.whiskeringLeft _ _ _).obj (Scheme.AffineEtale.Spec Y.obj.left).op
  let ev := ((evaluation Y.obj.left.AffineEtaleᵒᵖ (ModuleCat.{0} Λ)).obj (op V)).mapHomologicalComplex
    (ComplexShape.up ℕ)
  rcases (exists_etaleSheafResolution Y F).choose_spec.choose_spec with ⟨u, ι, hu, hι, hI⟩
  let a := ev.map (u ≫ (res.mapHomologicalComplex (ComplexShape.up ℕ)).map ι)
  have ha : QuasiIso a := etale_chart_resolution_quasiIso Y F hF _ _ u ι hu hι hI V
  have hR : (etaleChartRings Y).obj (op V) = R := by
    let b := (CommRingCat.ofHom (algebraMap (𝓞 H) R.obj)).op
    have he : Scheme.Spec.preimage (V.hom ≫ Y.obj.hom) = b :=
      (congrArg Scheme.Spec.preimage (Category.id_comp (Scheme.Spec.map b))).trans
        (Scheme.Spec.preimage_map b)
    have h : (Scheme.Spec.preimage (V.hom ≫ Y.obj.hom)).unop.hom =
        algebraMap (𝓞 H) R.obj :=
      congrArg (fun k : op (CommRingCat.of R.obj) ⟶ op (CommRingCat.of (𝓞 H)) ↦
        k.unop.hom) he
    have hA : (Scheme.Spec.preimage (V.hom ≫ Y.obj.hom)).unop.hom.toAlgebra =
        (inferInstance : Algebra (𝓞 H) R.obj) :=
      (congrArg (fun q : (𝓞 H) →+* R.obj ↦ q.toAlgebra) h).trans toAlgebra_algebraMap
    apply ObjectProperty.FullSubcategory.ext
    exact congrArg (fun A : Algebra (𝓞 H) R.obj ↦ @CommAlgCat.of (𝓞 H) _ R.obj _ A) hA
  have he : ev.obj (chartComplex (etaleChartRings Y) F) = F.obj R :=
    congrArg F.obj hR
  let e := ComplexShape.embeddingUpNat
  have hQ : IsIso (DerivedCategory.Q.map ((e.extendFunctor _).map a)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((HomologicalComplex.quasiIso_extendMap_iff a e).mpr ha)
  change Nonempty (DerivedCategory.Q.obj ((e.extendFunctor _).obj
      (ev.obj ((res.mapHomologicalComplex (.up ℕ)).obj
        (exists_etaleSheafResolution Y F).choose_spec.choose))) ≅
    DerivedCategory.Q.obj ((F.obj R).extend e))
  exact ⟨(asIso (DerivedCategory.Q.map ((e.extendFunctor _).map a))).symm ≪≫
    DerivedCategory.Q.mapIso ((e.extendFunctor _).mapIso (eqToIso he))⟩

end

/-- Paper: Complete Proposition III.4.2.2.2 (Affine evaluation, `C_0`), p. 314. On a smooth affine
`B`-scheme `Spec R`, the étale hypercohomology extension recovers `C_0(R)` in `D(B)`. -/
theorem adamsSpecialFibre_etaleHypercohomology_affine (R : (smoothBAlgebras H).FullSubcategory) :
    Nonempty (etaleHypercohomology ⟨(specBFunctor H).obj (op R), specBFunctor_smooth H R⟩
        ((smoothBAlgebras H).ι ⋙ specialCechFunctor M) ≅
      DerivedCategory.Q.obj
        (((specialCechFunctor M).obj R.obj).extend ComplexShape.embeddingUpNat)) := by
  exact etaleHypercohomology_affine_of_hyperdescent _
    (adamsSpecialFibre_etaleHyperdescent M) R

/-- Paper: Complete Proposition III.4.2.2.2 (Affine evaluation, `C_Ad`), p. 314. On a smooth affine
`B`-scheme `Spec R`, the étale hypercohomology extension recovers `C_Ad(R)` in `D(S)`. -/
theorem adamsComplex_etaleHypercohomology_affine (R : (smoothBAlgebras H).FullSubcategory) :
    Nonempty (etaleHypercohomology ⟨(specBFunctor H).obj (op R), specBFunctor_smooth H R⟩
        ((smoothBAlgebras H).ι ⋙ adamsComplexFunctor M) ≅
      (adamsDerivedFunctor M).obj R.obj) := by
  exact etaleHypercohomology_affine_of_hyperdescent _
    (adamsComplex_etaleHyperdescent M) R

section

private def affineOpenEtaleComparison (X : Scheme.{0}) :
    Masullo.ADII.Scholze.Projectivity.GlobalRational.affineCharts X ⋙ Scheme.AffineEtale.Spec X ≅
      LubinTateResolution.affineOpenInclusion X ⋙ opensToEtale X :=
  NatIso.ofComponents (fun U ↦
    { hom := MorphismProperty.Over.homMk U.2.isoSpec.inv U.2.isoSpec_inv_ι trivial
      inv := MorphismProperty.Over.homMk U.2.isoSpec.hom U.2.isoSpec_hom_fromSpec trivial
      hom_inv_id := by
        apply MorphismProperty.Comma.Hom.ext'
        apply Over.OverMorphism.ext
        exact U.2.isoSpec.inv_hom_id
      inv_hom_id := by
        apply MorphismProperty.Comma.Hom.ext'
        apply Over.OverMorphism.ext
        exact U.2.isoSpec.hom_inv_id }) (fun {_ V} _ ↦
    @Subsingleton.elim _ (subsingleton_hom_opensToEtale _ V.1) _ _)

private theorem zariski_eq_etale_of_hyperdescent {Λ : Type} [CommRing Λ]
    (Y : (smoothBSchemes H).FullSubcategory)
    (F : (smoothBAlgebras H).FullSubcategory ⥤ CochainComplex (ModuleCat.{0} Λ) ℕ)
    (hF : ∀ (R : (smoothBAlgebras H).FullSubcategory)
      (U : AffineEtaleHypercoverB ((specBFunctor H).obj (op R))),
        QuasiIso (hypercoverAugmentation F R U)) :
    Nonempty (zariskiHypercohomology Y F ≅ etaleHypercohomology Y F) := by
  let X := Y.obj.left
  let A := ModuleCat.{0} Λ
  let JE := X.smallEtaleTopology
  let JZ := Opens.grothendieckTopology X
  let inc := LubinTateResolution.affineOpenInclusion X
  let chart := Masullo.ADII.Scholze.Projectivity.GlobalRational.affineCharts X
  let G := LubinTateResolution.pushforward X Λ
  have : G.Additive := LubinTateResolution.pushforward_additive X Λ
  have : G.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_additive _
  let resE := sheafToPresheaf JE A ⋙
    (Functor.whiskeringLeft _ _ _).obj (Scheme.AffineEtale.Spec X).op
  let resZ := sheafToPresheaf JZ A ⋙ (Functor.whiskeringLeft _ _ _).obj inc.op
  let pre := (Functor.whiskeringLeft _ _ A).obj chart.op
  let P := chartComplex (etaleChartRings Y) F
  let PZ := chartComplex (zariskiChartRings Y) F
  let cN := ComplexShape.up ℕ
  rcases (exists_etaleSheafResolution Y F).choose_spec.choose_spec with ⟨uE, ιE, huE, hιE, hIE⟩
  rcases (exists_zariskiSheafResolution Y F).choose_spec.choose_spec with ⟨uZ, ιZ, huZ, hιZ, hIZ⟩
  let IE := (exists_etaleSheafResolution Y F).choose_spec.choose
  let IZ := (exists_zariskiSheafResolution Y F).choose_spec.choose
  let r := uE ≫ (resE.mapHomologicalComplex cN).map ιE
  have hr : QuasiIso r := (HomologicalComplex.quasiIso_iff_evaluation r).mpr fun V ↦
    etale_chart_resolution_quasiIso Y F hF _ _ uE ιE huE hιE hIE V.unop
  let e : resE ⋙ pre ≅ G ⋙ resZ :=
    NatIso.ofComponents (fun L ↦ Functor.isoWhiskerRight
      (NatIso.op (affineOpenEtaleComparison X)).symm L.obj)
      (fun f ↦ NatTrans.ext (funext fun V ↦ by
        change _ ≫ _ = _ ≫ _
        exact (f.hom.naturality ((affineOpenEtaleComparison X).inv.app V.unop).op).symm))
  have hP : (pre.mapHomologicalComplex cN).obj P = PZ := rfl
  let q : PZ ⟶ (resZ.mapHomologicalComplex cN).obj ((G.mapHomologicalComplex cN).obj IE) :=
    eqToHom hP.symm ≫ (pre.mapHomologicalComplex cN).map r ≫
      ((NatIso.mapHomologicalComplex e cN).hom.app IE)
  have hq : QuasiIso q := by
    have : QuasiIso ((pre.mapHomologicalComplex cN).map r) :=
      HomologicalComplex.quasiIso_map_of_preservesHomology r pre
    dsimp only [q]
    infer_instance
  obtain ⟨p, hp⟩ := (huZ ((G.mapHomologicalComplex cN).obj IE)).2 q
  let := (LubinTateResolution.affineOpenInclusion_fullyFaithful X).full
  let := (LubinTateResolution.affineOpenInclusion_fullyFaithful X).faithful
  let := LubinTateResolution.affineOpenInclusion_coverDense X
  let J := inc.inducedTopology JZ
  let E := Functor.IsDenseSubsite.sheafEquiv J JZ inc A
  let Sh := presheafToSheaf J A
  let adj := (sheafificationAdjunction J A).comp E.toAdjunction
  let adj' : Sh ⋙ E.functor ⊣ resZ := adj
  have hc (L : Sheaf JZ A) : IsIso (adj'.counit.app L) := by
    exact LubinTateResolution.comp_equiv_counit_isIso (sheafificationAdjunction J A)
      (fun X ↦ isIso_sheafificationAdjunction_counit X) E L
  have : E.functor.Additive := LubinTateResolution.equiv_additive E
  have : (Sh ⋙ E.functor).Additive := adj'.left_adjoint_additive
  have : (Sh ⋙ E.functor).PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_additive _
  have hpq : QuasiIso p := by
    apply (LubinTateResolution.universal_comp_quasiIso_iff adj' hc uZ p huZ).mp
    have hp' : uZ ≫ (resZ.mapHomologicalComplex cN).map p = q := hp
    exact hp' ▸ HomologicalComplex.quasiIso_map_of_preservesHomology q _
  let ext := ComplexShape.embeddingUpNat
  have h₁ : IsIso (DerivedCategory.Q.map ((ext.extendFunctor _).map ιZ)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((HomologicalComplex.quasiIso_extendMap_iff ιZ ext).mpr hιZ)
  have h₂ : IsIso (DerivedCategory.Q.map ((ext.extendFunctor _).map p)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
      ((HomologicalComplex.quasiIso_extendMap_iff p ext).mpr hpq)
  have := LubinTateResolution.pushforward_preservesInjectives X Λ
  have : ∀ n, Injective (((G.mapHomologicalComplex cN).obj IE).X n) :=
    fun n ↦ G.injective_obj_of_injective (hIE n)
  let ΓZ := sheafToPresheaf JZ A ⋙ (evaluation _ _).obj (op (⊤ : X.Opens))
  let ΓE := sheafToPresheaf JE A ⋙
    (evaluation _ _).obj (op (MorphismProperty.Over.mk ⊤ (𝟙 X) (by infer_instance) : X.Etale))
  obtain ⟨v⟩ := Masullo.ADII.Descent.eval_injective_iso ΓZ
    ((asIso (DerivedCategory.Q.map ((ext.extendFunctor _).map ιZ))).symm ≪≫
      asIso (DerivedCategory.Q.map ((ext.extendFunctor _).map p)))
  let topIso := (isTerminal_opensToEtale_top X).uniqueUpToIso
    (Stacks.EtaleCohomology.etaleMkIdIsTerminal X)
  let γ : G ⋙ ΓZ ≅ ΓE :=
    Functor.isoWhiskerLeft (sheafToPresheaf JE A) ((evaluation _ A).mapIso topIso.symm.op)
  exact ⟨v ≪≫ DerivedCategory.Q.mapIso ((ext.extendFunctor _).mapIso
    ((NatIso.mapHomologicalComplex γ cN).app IE))⟩

end

/-- Paper: Complete Proposition III.4.2.2.2 (Zariski computation, `C_0`), p. 314. On every smooth
`B`-scheme `Y`, the étale extension of `C_0` is computed by Zariski hypercohomology. -/
theorem adamsSpecialFibre_zariski_eq_etale (Y : (smoothBSchemes H).FullSubcategory) :
    Nonempty (zariskiHypercohomology Y ((smoothBAlgebras H).ι ⋙ specialCechFunctor M) ≅
      etaleHypercohomology Y ((smoothBAlgebras H).ι ⋙ specialCechFunctor M)) := by
  exact zariski_eq_etale_of_hyperdescent Y _ (adamsSpecialFibre_etaleHyperdescent M)

/-- Paper: Complete Proposition III.4.2.2.2 (Zariski computation, `C_Ad`), p. 314. On every smooth
`B`-scheme `Y`, the étale extension of `C_Ad` is computed by Zariski hypercohomology. -/
theorem adamsComplex_zariski_eq_etale (Y : (smoothBSchemes H).FullSubcategory) :
    Nonempty (zariskiHypercohomology Y ((smoothBAlgebras H).ι ⋙ adamsComplexFunctor M) ≅
      etaleHypercohomology Y ((smoothBAlgebras H).ι ⋙ adamsComplexFunctor M)) := by
  exact zariski_eq_etale_of_hyperdescent Y _ (adamsComplex_etaleHyperdescent M)

end HypercohomologyDefs

end EtaleDescent

/-! ### Mandatory joint-hypothesis non-vacuity and non-triviality witness -/

section NonVacuityWitness

attribute [local instance] HasDerivedCategory.standard

private theorem affineIdentityHypercover {H : Type} [Field H] [NumberField H]
    (R : (smoothBAlgebras H).FullSubcategory) :
    ∃ U : AffineEtaleHypercoverB ((specBFunctor H).obj (op R)), Nonempty (U.U.obj (op ⦋0⦌)).I := by
  let T := (specBFunctor H).obj (op R)
  let A := (FormalCoproduct.incl ((smoothBAlgebras H).FullSubcategoryᵒᵖ)).obj (op R)
  let e : (realizeFamilyB H).obj A ≅ T.left :=
    (FormalCoproduct.evalCompInclIsoId _ _).app (specBFunctor H ⋙ Over.forget (specB H)) |>.app (op R)
  let U := (SimplicialObject.const (FormalCoproduct.{0}
    (smoothBAlgebras H).FullSubcategoryᵒᵖ)).obj A
  let a : U ⋙ realizeFamilyB H ⟶ (SimplicialObject.const Scheme).obj T.left :=
    { app := fun _ ↦ e.hom
      naturality := fun _ _ _ ↦ by simp [U] }
  have : IsIso a := by
    have (n : SimplexCategoryᵒᵖ) : IsIso (a.app n) := inferInstanceAs (IsIso e.hom)
    exact NatIso.isIso_of_isIso_app a
  refine ⟨⟨U, a, ?_, fun _ ↦ inferInstanceAs (Etale e.hom), ?_⟩, ⟨PUnit.unit⟩⟩
  · intro n i
    change Sigma.ι (fun _ : PUnit ↦ T.left) i ≫ e.hom ≫ T.hom = T.hom
    change Sigma.ι (fun _ : PUnit ↦ T.left) i ≫
      Sigma.desc (fun _ : PUnit ↦ 𝟙 T.left) ≫ T.hom = T.hom
    have hi := Sigma.ι_comp_desc (f := fun _ : PUnit ↦ T.left)
      (fun _ : PUnit ↦ 𝟙 T.left) (i : PUnit)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun k ↦ k ≫ T.hom) hi).trans (Category.id_comp _))
  · intro W n b x hb t
    let α := Functor.whiskerRight a (coyoneda.obj (op W))
    let Z : SSet := (SimplicialObject.const Scheme).obj T.left ⋙ coyoneda.obj (op W)
    let y : Z _⦋0⦌ := x
    let s : Δ[n] ⟶ Z := SSet.const y
    have hs : (s ≫ inv α) ≫ α = s := by
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    refine ⟨W, 𝟙 W, inferInstance, ⟨t, rfl⟩, s ≫ inv α, ?_, ?_⟩
    · rw [op_id, coyoneda.map_id, Functor.whiskerLeft_id']
      change _ = b ≫ 𝟙 _
      rw [Category.comp_id, ← cancel_mono α, Category.assoc, hs]
      exact (SSet.comp_const (SSet.boundary n).ι y).trans hb.symm
    · change (s ≫ inv α) ≫ α = SSet.const (𝟙 W ≫ x)
      rw [hs, Category.id_comp]

private theorem derived_nonzero_of_cycle {Λ : Type} [CommRing Λ]
    (C : CochainComplex (ModuleCat.{0} Λ) ℕ) (x : C.X 0) (hx : x ≠ 0)
    (hcycle : C.d 0 1 x = 0) :
    ¬ IsZero (DerivedCategory.Q.obj (C.extend ComplexShape.embeddingUpNat)) := by
  intro hz
  let E := C.extend ComplexShape.embeddingUpNat
  have hh : IsZero (E.homology 0) :=
    ((DerivedCategory.homologyFunctor (ModuleCat.{0} Λ) 0).map_isZero hz).of_iso
      ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} Λ) 0).app E).symm
  have hn : IsZero (C.cycles 0) :=
    (hh.of_iso (C.extendHomologyIso ComplexShape.embeddingUpNat (j := 0) (j' := 0) rfl).symm).of_iso
      (C.isoHomologyπ₀)
  let f : ModuleCat.of Λ Λ ⟶ C.X 0 := ModuleCat.ofHom (LinearMap.toSpanSingleton Λ (C.X 0) x)
  have hf : f ≫ C.d 0 1 = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change (C.d 0 1).hom (LinearMap.toSpanSingleton Λ (C.X 0) x a) = 0
    rw [LinearMap.toSpanSingleton_apply, map_smul, show (C.d 0 1).hom x = 0 from hcycle, smul_zero]
  have he : f = 0 := by
    have hnext := ComplexShape.next_eq' (ComplexShape.up ℕ) (i := 0) (j := 1) (by rfl)
    rw [← C.liftCycles_i f 1 hnext hf, hn.eq_of_tgt (C.liftCycles f 1 hnext hf) 0, zero_comp]
  apply hx
  have hx' := congrArg (fun k : ModuleCat.of Λ Λ ⟶ C.X 0 ↦ k.hom 1) he
  change LinearMap.toSpanSingleton Λ (C.X 0) x 1 = _ at hx'
  simpa only [LinearMap.toSpanSingleton_apply_one, ModuleCat.hom_zero, LinearMap.zero_apply] using hx'

private theorem deRham_has_constants (k A : Type) [CommRing k] [CommRing A] [Nontrivial A]
    [Algebra k A] :
    ¬ IsZero (DerivedCategory.Q.obj ((KaehlerDifferential.deRhamComplex k A).extend
      ComplexShape.embeddingUpNat)) := by
  let x := exteriorPower.ιMulti A 0 (fun _ ↦ KaehlerDifferential.D k A 1)
  refine derived_nonzero_of_cycle _ x ?_ ?_
  · intro hx
    have h := congrArg (exteriorPower.zeroEquiv A _) hx
    exact one_ne_zero (by
      change exteriorPower.zeroEquiv A _ x = exteriorPower.zeroEquiv A _ (0 : ⋀[A]^0 (KaehlerDifferential k A)) at h
      simpa only [x, exteriorPower.zeroEquiv_ιMulti, map_zero] using h)
  · have hd := KaehlerDifferential.deRhamComplex_d_smul_ιMulti_D (A := k) (B := A) 0 (fun _ ↦ 1)
    have hz : (exteriorPower.ιMulti A 1) (fun _ ↦ KaehlerDifferential.D k A 1) = 0 :=
      (exteriorPower.ιMulti A 1).map_coord_zero 0 (Derivation.map_one_eq_zero _)
    change ((KaehlerDifferential.deRhamComplex k A).d 0 (0 + 1)).hom x = 0
    simp only [one_smul, hz] at hd
    exact hd

private theorem rationalLine_deRham {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    (M : IntegralModel c) (v : HeightOneSpectrum (𝓞 ℚ))
    (hw : v.asIdeal.LiesOver v.asIdeal)
    (R : (smoothBAlgebras ℚ).FullSubcategory)
    (eR : R.obj ≃ₐ[𝓞 ℚ] Polynomial (𝓞 ℚ)) :
    ¬ IsZero (((deRhamDivisionFunctor M v v 1).obj R).X 1) ∧
    ¬ IsZero (DerivedCategory.Q.obj ((deRhamDivisionFunctor M v v 1).obj R)) := by
  let K := divisionField M v v 1
  let T := twistedDivisionField M v v 1
  let A := divisionFibreAlgebra M v v 1 R.obj
  let : IsDomain (PowerSeries (v.adicCompletionIntegers ℚ) ⧸
      Ideal.span {M.localDivisionFactor v v 1}) :=
    localDivisionFactor_quotient_isDomain M hw 1
  let : Nontrivial K := inferInstanceAs (Nontrivial (FractionRing
    (PowerSeries (v.adicCompletionIntegers ℚ) ⧸ Ideal.span {M.localDivisionFactor v v 1})))
  let kT : T →ₐ[K] K :=
    { __ := (twistedDivisionFieldEquiv M v v 1).toRingHom
      commutes' k := (twistedDivisionFieldEquiv M v v 1).apply_symm_apply k }
  let : Algebra (𝓞 ℚ) K := (kT.toRingHom.comp (algebraMap (𝓞 ℚ) T)).toAlgebra
  have : IsScalarTower (𝓞 ℚ) K T := IsScalarTower.of_algebraMap_eq' <|
    RingHom.ext fun b ↦ ((twistedDivisionFieldEquiv M v v 1).symm_apply_apply
      (algebraMap (𝓞 ℚ) T b)).symm
  let f : T →ₐ[K] Polynomial K := (Algebra.ofId K _).comp kT
  let e₀ := Algebra.TensorProduct.lift (f.restrictScalars (𝓞 ℚ))
    ((Polynomial.aeval Polynomial.X).comp eR.toAlgHom) fun _ _ ↦ Commute.all _ _
  let ev : A →ₐ[K] Polynomial K :=
    { __ := e₀.toRingHom
      commutes' k := by
        change e₀ ((algebraMap K T) k ⊗ₜ[𝓞 ℚ] (1 : R.obj)) = _
        rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
        exact f.commutes k }
  let x : A := (1 : T) ⊗ₜ[𝓞 ℚ] eR.symm Polynomial.X
  have hx : ev x = Polynomial.X := by
    change e₀ ((1 : T) ⊗ₜ[𝓞 ℚ] eR.symm Polynomial.X) = _
    simp only [e₀, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      AlgEquiv.apply_symm_apply, Polynomial.aeval_X, map_one, one_mul]
  let : Nontrivial A := ev.toRingHom.domain_nontrivial
  rw [deRhamDivisionFunctor_obj]
  refine ⟨?_, deRham_has_constants K A⟩
  intro hz
  let e := (KaehlerDifferential.deRhamComplex K A).extendXIso
    ComplexShape.embeddingUpNat (i := 1) (i' := 1) rfl
  have hzero := ModuleCat.isZero_iff_subsingleton.mp (hz.of_iso e.symm)
  let : Algebra A (Polynomial K) := ev.toRingHom.toAlgebra
  let : IsScalarTower K A (Polynomial K) := IsScalarTower.of_algebraMap_eq' ev.comp_algebraMap.symm
  let ω := KaehlerDifferential.D K A x
  have he : exteriorPower.ιMulti A 1 (fun _ ↦ ω) = 0 := hzero.elim _ _
  have hω : ω = 0 := by
    simpa only [exteriorPower.oneEquiv_ιMulti, map_zero] using
      congrArg (exteriorPower.oneEquiv A _) he
  have hd := congrArg (KaehlerDifferential.map K K A (Polynomial K)) hω
  rw [KaehlerDifferential.map_D, map_zero] at hd
  change KaehlerDifferential.D K (Polynomial K) (ev x) = 0 at hd
  rw [hx] at hd
  have hder := congrArg (KaehlerDifferential.polynomialEquiv K) hd
  exact one_ne_zero (by simpa only [KaehlerDifferential.polynomialEquiv_D,
    Polynomial.derivative_X, map_zero] using hder)

private theorem specialCompletion_nontrivial {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    (M : IntegralModel c) {R ι : Type} [CommRing R] [Algebra (𝓞 ℚ) R]
    (u : ι → R) (ε : R →ₐ[𝓞 ℚ] 𝓞 ℚ) :
    Nontrivial (specialFactorialCompletion M (RingHom.ker (presentationMap ℚ u))) := by
  let P := MvPolynomial ι (PowerSeries (𝓞 ℚ))
  let I : Ideal P := Ideal.span {MvPolynomial.C PowerSeries.X}
  let K := RingHom.ker (presentationMap ℚ u)
  let f : P →ₐ[𝓞 ℚ] 𝓞 ℚ :=
    { __ := ε.toRingHom.comp (presentationMap ℚ u)
      commutes' b := by
        change ε (presentationMap ℚ u (MvPolynomial.C (PowerSeries.C b))) = _
        simp only [presentationMap, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
          PowerSeries.constantCoeff_C, ε.commutes] }
  have hf : K ≤ RingHom.ker f.toRingHom := by
    intro a ha
    change ε (presentationMap ℚ u a) = 0
    rw [show presentationMap ℚ u a = 0 from ha, map_zero]
  let f₀ : specialFibrePoly ℚ ι →ₐ[𝓞 ℚ] 𝓞 ℚ :=
    Ideal.Quotient.liftₐ I f (Ideal.span_le.mpr
      (Set.singleton_subset_iff.mpr (hf (presentationMap_ker_mem_h u))))
  let G : TensorProduct (𝓞 ℚ) (specialFibrePoly ℚ ι) ℚ →ₐ[𝓞 ℚ] ℚ :=
    Algebra.TensorProduct.lift ((Algebra.ofId (𝓞 ℚ) ℚ).comp f₀) (AlgHom.id (𝓞 ℚ) ℚ)
      fun _ _ ↦ Commute.all _ _
  have hJ : specialFibreIdeal K ≤ RingHom.ker (G.toRingHom.comp
      (Algebra.TensorProduct.includeLeft : specialFibrePoly ℚ ι →ₐ[𝓞 ℚ] _).toRingHom) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change G ((toSpecialFibrePoly ℚ ι) a ⊗ₜ[𝓞 ℚ] 1) = 0
    have hfa : f a = 0 := hf ha
    simp only [G, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, AlgHom.id_apply,
      mul_one, show f₀ (toSpecialFibrePoly ℚ ι a) = f a from rfl, hfa, map_zero]
  let eval := G.toRingHom.comp (specialFibreToRat M K)
  have horder : specialOrderIdeal M K 1 ≤ RingHom.ker eval := by
    rw [specialOrderIdeal, pow_one]
    exact Ideal.comap_mono (f := specialFibreToRat M K)
      (Ideal.map_le_iff_le_comap.mpr hJ : _ ≤ RingHom.ker G.toRingHom)
  let T := specialFactorialSystem M K
  have hlevel : T.level 1 ≤ RingHom.ker eval := by
    change (specialFactorialSystem M K).level 1 ≤ RingHom.ker eval
    rw [specialFactorialSystem_level]
    exact le_trans Ideal.mul_le_right horder
  let q := Ideal.Quotient.lift (T.level 1) eval hlevel
  apply nontrivial_of_ne (0 : specialFactorialCompletion M K) 1
  intro he
  have h := congrArg (fun a : T.limit ↦ q (a.val 1)) he
  change q 0 = q 1 at h
  rw [map_zero, map_one] at h
  exact zero_ne_one h

private theorem rationalLine_specialCech_nonzero {g : Ground ℚ ℚ} {c : CoherentGenerators g}
    (M : IntegralModel c) (R : (smoothBAlgebras ℚ).FullSubcategory)
    (ε : R.obj →ₐ[𝓞 ℚ] 𝓞 ℚ) (U : Finset R.obj)
    (hU : Algebra.adjoin (𝓞 ℚ) (U : Set R.obj) = ⊤) :
    ¬ IsZero (DerivedCategory.Q.obj
      (((specialCechFunctor M).obj R.obj).extend ComplexShape.embeddingUpNat)) := by
  obtain ⟨⟨e⟩, hstage⟩ := adamsComplex_derivedSpecialFibre M
  obtain ⟨e'⟩ := hstage R U hU
  intro hz
  have hbad := (hz.of_iso (e.app R)).of_iso e'.symm
  apply absurd hbad
  rw [specialCechComplexOfSet_eq]
  let X := (specialCechDiagram M R.obj).obj U
  let G := forget₂ (CommAlgCat.{0} (𝓞 ℚ)) (AlgCat.{0} (𝓞 ℚ)) ⋙
    forget₂ (AlgCat.{0} (𝓞 ℚ)) (ModuleCat.{0} (𝓞 ℚ))
  let X₀ : CosimplicialObject (ModuleCat.{0} (𝓞 ℚ)) := X ⋙ G
  let C := (AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{0} (𝓞 ℚ))).obj X₀
  let z : C.X 0 := (1 : X.obj ⦋0⦌)
  have hnt : Nontrivial (X.obj ⦋0⦌) := by
    rw [specialCechDiagram_obj]
    exact specialCompletion_nontrivial M _ ε
  have hz' : z ≠ 0 := (one_ne_zero : (1 : X.obj ⦋0⦌) ≠ 0)
  refine derived_nonzero_of_cycle C z hz' ?_
  change (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • X₀.δ i).hom z = 0
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
    ModuleCat.hom_add, ModuleCat.hom_neg]
  change (X.δ 0).hom 1 + -(X.δ 1).hom 1 = 0
  rw [map_one, map_one, add_neg_cancel]

section AffineLineAlgebra
open scoped TensorProduct nonZeroDivisors
local notation "B" => 𝓞 ℚ
local notation "S" => PowerSeries (𝓞 ℚ)
local notation "P" => MvPolynomial Unit (PowerSeries (𝓞 ℚ))
variable {g : Ground ℚ ℚ} {c : CoherentGenerators g} (M : IntegralModel c)

private theorem rationalLine_qFactorial (p : ℕ) (hp : Nat.Prime p) : qFactorialVal p p = 1 := by
  rw [qFactorialVal, Finset.sum_eq_single 1]
  · rw [pow_one, Nat.div_self hp.pos]
  · intro j hj hne
    apply Nat.div_eq_of_lt
    have hj₂ : 2 ≤ j := by have := (Finset.mem_Icc.mp hj).1; omega
    calc
      p < p ^ 2 := by rw [pow_two]; nlinarith [hp.two_le]
      _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj₂
  · intro h
    exact (h (Finset.mem_Icc.mpr ⟨le_rfl, hp.one_lt.le⟩)).elim

private theorem rationalLine_factorials {v : HeightOneSpectrum B}
    (hw : v.asIdeal.LiesOver v.asIdeal) {p : ℕ} (hp : Nat.Prime p)
    (hv : v.asIdeal.absNorm = p) :
    factorialSeries M p ≠ 1 ∧ scalarFactorial M p ≠ 0 ∧ ¬ IsUnit (scalarFactorial M p) := by
  have hval := (scalarFactorial_valuation M hw p).2
  rw [hv, rationalLine_qFactorial p hp] at hval
  have hc : scalarFactorial M p ≠ 0 := by
    intro hz
    rw [hz, map_zero, map_zero] at hval
    exact WithZero.exp_ne_zero hval.symm
  have hmem : scalarFactorial M p ∈ v.asIdeal := by
    apply (v.valuation_lt_one_iff_mem (K := ℚ) _).mp
    rw [hval]
    exact WithZero.exp_lt_one_iff.mpr (by decide)
  have hnu : ¬ IsUnit (scalarFactorial M p) :=
    fun hu ↦ v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hu)
  refine ⟨fun h ↦ hnu ?_, hc, hnu⟩
  change IsUnit ((factorialSeries M p).constantCoeff)
  rw [h, map_one]
  exact isUnit_one

private theorem rationalLine_denoms
    (hpi : ∀ u : HeightOneSpectrum B, c.pi u = (u.asIdeal.absNorm : B)) :
    allDenoms M Unit ≤ P⁰ := by
  apply iSup_le
  intro u
  apply Submonoid.closure_le.mpr
  rintro _ ⟨j, rfl⟩
  apply mem_nonZeroDivisors_of_ne_zero
  refine fun h ↦ ?_
  have hd : (M.divisionFactor u (j + 1)).constantCoeff ≠ 0 := by
    rw [M.divisionFactor_constantCoeff, hpi]
    exact fun hz ↦ (Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨u.asIdeal, mem_nonZeroDivisors_of_ne_zero u.ne_bot⟩)
      (Nat.cast_eq_zero.mp ((RingOfIntegers.mapAlgEquiv (g.sigma (primeIdeal u) ^ j)).map_eq_zero_iff.mp hz))
  exact hd (by rw [MvPolynomial.C_injective Unit S (h.trans MvPolynomial.C_0.symm), map_zero])

private theorem rationalLine_dividedFrobenius {v : HeightOneSpectrum B} {p : ℕ}
    (hp : Nat.Prime p) (hv : v.asIdeal.absNorm = p) (hd : allDenoms M Unit ≤ P⁰) :
    dividedFrobenius M v Unit 2 ≠ 0 := by
  have hins := IsLocalization.injective (Localization (primeDenoms M v Unit))
    ((le_iSup (fun u ↦ primeDenoms M u Unit) v).trans hd)
  intro hz
  have h := (existsUnique_dividedFrobenius M v Unit 2).exists.choose_spec
  change _ * dividedFrobenius M v Unit 2 = _ at h
  rw [hz, mul_zero, map_ofNat, hv, eq_comm, sub_eq_zero] at h
  have he : (2 : P) = 2 ^ p := hins (by simpa only [map_ofNat, map_pow] using h)
  have e := congrArg (presentationMap ℚ (fun _ : Unit ↦ (0 : B))) he
  have en : (2 : ℕ) = 2 ^ p := Nat.cast_injective (R := B) (by
    simpa only [map_ofNat, map_pow, Nat.cast_pow, Nat.cast_ofNat] using e)
  have hlt : 2 < 2 ^ p := calc
    2 < 2 ^ 2 := by decide
    _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp.two_le
  exact hlt.ne en

private theorem rationalLine_envelope {p : ℕ}
    (hb : ¬ IsUnit (scalarFactorial M p)) (hd : allDenoms M Unit ≤ P⁰) :
    ∃ z : adamsEnvelope M
        (Ideal.span {(MvPolynomial.C PowerSeries.X : P), MvPolynomial.X ()}),
      z.val ∉ Set.range (algebraMap P (Localization (allDenoms M Unit))) := by
  obtain ⟨b, hbasis⟩ := line_adamsEnvelope_free_basis M
  refine ⟨b p, ?_⟩
  rintro ⟨f, hf⟩
  have h := hbasis p
  rw [← hf, IsScalarTower.algebraMap_apply S P (Localization (allDenoms M Unit)), ← map_mul] at h
  have hf' := IsLocalization.injective (Localization (allDenoms M Unit)) hd h
  let ev := presentationMap ℚ (fun _ : Unit ↦ (1 : B))
  have hc := congrArg ev hf'
  simp only [map_mul, map_pow, ev, presentationMap, MvPolynomial.algebraMap_eq,
    MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Algebra.algebraMap_self_apply,
    MvPolynomial.eval₂Hom_X', one_pow] at hc
  exact hb (IsUnit.of_mul_eq_one _ hc)

private theorem rationalLine_substitution :
    let u : Unit → B := fun _ ↦ 1
    let J := specialFibreIdeal (RingHom.ker (presentationMap ℚ u))
    let X := toSpecialFibrePoly ℚ Unit (MvPolynomial.X ())
    Function.Surjective (presentationMap ℚ u) ∧
    ∃ φ : specialFibrePoly ℚ Unit →ₐ[B] specialFibrePoly ℚ Unit,
      J.map φ.toRingHom ≤ J ∧ φ X = X ^ 2 ∧ φ X ≠ X := by
  dsimp only
  let I : Ideal P := Ideal.span {MvPolynomial.C PowerSeries.X}
  let σ : P →ₐ[S] P := MvPolynomial.aeval fun i ↦ MvPolynomial.X i ^ 2
  have hσ : I ≤ I.comap σ := by
    apply Ideal.span_le.mpr
    intro z hz
    rcases Set.mem_singleton_iff.mp hz with rfl
    change σ (MvPolynomial.C PowerSeries.X) ∈ I
    rw [← MvPolynomial.algebraMap_eq, σ.commutes,
      MvPolynomial.algebraMap_eq]
    exact Ideal.subset_span (Set.mem_singleton _)
  let φ : specialFibrePoly ℚ Unit →ₐ[B] specialFibrePoly ℚ Unit :=
    Ideal.quotientMapₐ I (σ.restrictScalars B) hσ
  have hX : φ (toSpecialFibrePoly ℚ Unit (MvPolynomial.X ())) =
      toSpecialFibrePoly ℚ Unit (MvPolynomial.X ()) ^ 2 := by
    change Ideal.Quotient.mk I (σ (MvPolynomial.X ())) = Ideal.Quotient.mk I (MvPolynomial.X ()) ^ 2
    rw [MvPolynomial.aeval_X, map_pow]
    rfl
  refine ⟨?_, φ, ?_, hX, ?_⟩
  · intro b
    refine ⟨MvPolynomial.C (PowerSeries.C b), ?_⟩
    simp only [presentationMap, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
      PowerSeries.constantCoeff_C, Algebra.algebraMap_self_apply]
  · rw [specialFibreIdeal, Ideal.map_map]
    have hcomp : φ.toRingHom.comp (toSpecialFibrePoly ℚ Unit) =
        (toSpecialFibrePoly ℚ Unit).comp σ.toRingHom := rfl
    rw [hcomp, ← Ideal.map_map]
    apply Ideal.map_mono
    apply Ideal.map_le_iff_le_comap.mpr
    have hpres : (presentationMap ℚ (fun _ : Unit ↦ (1 : B))).comp σ.toRingHom =
        presentationMap ℚ (fun _ : Unit ↦ (1 : B)) := by
      apply MvPolynomial.ringHom_ext
      · intro b
        simp only [RingHom.comp_apply, ← MvPolynomial.algebraMap_eq, AlgHom.toRingHom_eq_coe,
          AlgHom.coe_toRingHom, σ.commutes]
      · intro i
        change presentationMap ℚ (fun _ : Unit ↦ (1 : B)) (σ (MvPolynomial.X i)) =
          presentationMap ℚ (fun _ : Unit ↦ (1 : B)) (MvPolynomial.X i)
        simp only [σ, MvPolynomial.aeval_X, map_pow, presentationMap,
          MvPolynomial.eval₂Hom_X', one_pow]
    intro f hf
    change ((presentationMap ℚ (fun _ : Unit ↦ (1 : B))).comp σ.toRingHom) f = 0
    rwa [hpres]
  · rw [hX]
    let ev : specialFibrePoly ℚ Unit →+* B :=
      Ideal.Quotient.lift I (presentationMap ℚ (fun _ : Unit ↦ (2 : B)))
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        (presentationMap_ker_mem_h (H := ℚ) (fun _ : Unit ↦ (2 : B)))))
    intro h
    have he := congrArg ev h
    rw [map_pow] at he
    have hval : ev (toSpecialFibrePoly ℚ Unit (MvPolynomial.X ())) = (2 : B) :=
      (Ideal.Quotient.lift_mk I (presentationMap ℚ (fun _ : Unit ↦ (2 : B))) _).trans
        (MvPolynomial.eval₂Hom_X' _ _ _)
    rw [hval] at he
    exact (by norm_num : ¬ ((2 : B) ^ 2 = 2)) he


private theorem rationalLine_ramified {p : ℕ} (hp : Nat.Prime p)
    (hnz : scalarFactorial M p ≠ 0) (hnu : ¬ IsUnit (scalarFactorial M p)) :
    let π : Polynomial B →ₐ[B] B := Polynomial.aeval 0
    (∃ w : ramifiedPDEnvelope M (RingHom.ker π.toRingHom),
      w.val ∉ Set.range (Algebra.TensorProduct.includeLeft :
        Polynomial B →ₐ[B] TensorProduct B (Polynomial B) ℚ)) ∧
    (∃ w' : TensorProduct B (Polynomial B) ℚ,
      w' ∉ ramifiedPDEnvelope M (RingHom.ker π.toRingHom)) := by
  let π : Polynomial B →ₐ[B] B := Polynomial.aeval 0
  let E := ramifiedPDEnvelope M (RingHom.ker π.toRingHom)
  let b := algebraMap B ℚ (scalarFactorial M p)
  have hb : b ≠ 0 := fun h ↦ hnz (RingOfIntegers.coe_injective (by simpa only [map_zero] using h))
  have hinv : b⁻¹ ∉ Set.range (algebraMap B ℚ) := by
    rintro ⟨a, ha⟩
    apply hnu
    refine IsUnit.of_mul_eq_one a ?_
    apply RingOfIntegers.coe_injective
    change algebraMap B ℚ (scalarFactorial M p * a) = algebraMap B ℚ 1
    rw [map_mul, ha, mul_inv_cancel₀ hb, map_one]
  let ev (a : B) : TensorProduct B (Polynomial B) ℚ →ₐ[B] ℚ :=
    Algebra.TensorProduct.lift ((Algebra.ofId B ℚ).comp (Polynomial.aeval a))
      (AlgHom.id B ℚ) fun _ _ ↦ Commute.all _ _
  have hx : Polynomial.X ∈ RingHom.ker π.toRingHom := by
    change π Polynomial.X = 0
    exact Polynomial.aeval_X 0
  constructor
  · have hm : ((Polynomial.X : Polynomial B) ^ p) ⊗ₜ[B] b⁻¹ ∈ E :=
      Algebra.subset_adjoin ⟨Polynomial.X, hx, p, hp.pos, rfl⟩
    refine ⟨⟨_, hm⟩, ?_⟩
    rintro ⟨f, hf⟩
    have he := congrArg (ev 1) hf
    apply hinv
    refine ⟨Polynomial.aeval (1 : B) f, ?_⟩
    simpa only [ev, Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.lift_tmul,
      AlgHom.comp_apply, AlgHom.id_apply, map_pow, Polynomial.aeval_X,
      Algebra.ofId_apply, map_one, one_pow, one_mul, mul_one] using he
  · refine ⟨(1 : Polynomial B) ⊗ₜ[B] b⁻¹, fun hm ↦ ?_⟩
    have hmem (z : TensorProduct B (Polynomial B) ℚ) (hz : z ∈ E) :
        ev 0 z ∈ (Algebra.ofId B ℚ).range := by
      induction hz using Algebra.adjoin_induction with
      | mem z hz =>
        obtain ⟨f, hf, n, hn, rfl⟩ := hz
        have hzero : π f = 0 := hf
        refine ⟨0, ?_⟩
        show _ = (ev 0) _
        simp only [ev, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply,
          AlgHom.id_apply, map_pow, ← show π = Polynomial.aeval 0 from rfl,
          hzero, zero_pow (Nat.ne_of_gt hn), map_zero, zero_mul]
      | algebraMap f =>
        refine ⟨π f, ?_⟩
        change _ = ev 0 (f ⊗ₜ[B] (1 : ℚ))
        simp only [ev, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply,
          AlgHom.id_apply, mul_one, π]
        rfl
      | add x y _ _ hx hy =>
        rw [map_add]
        exact Subalgebra.add_mem _ hx hy
      | mul x y _ _ hx hy =>
        rw [map_mul]
        exact Subalgebra.mul_mem _ hx hy
    have hv := hmem _ hm
    change (ev 0) _ ∈ Set.range (algebraMap B ℚ) at hv
    exact hinv (by
      simpa only [ev, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, AlgHom.id_apply,
        map_one, one_mul] using hv)

end AffineLineAlgebra

/-- Paper: Complete §§III.4.2.1–III.4.2.2, pp. 309–315. Joint-hypothesis non-vacuity and
non-triviality witness over `F = H = ℚ` (`B = 𝓞 ℚ ≃ ℤ`) for any prime `p`: exhibits `g`, `c`, `M`,
`v` (`Q_v = p`), uniformizer `ϖ ∈ ℤ_{(p)}`, smooth `B`-algebra `R ≃ B[X]` (`𝔸^1_ℤ`), generating
set `U`, derived décalage `L` of `C_Ad(R)` at `d_{v,1}`, smooth `B`-scheme `Y = Spec R`, smooth
presentation `π : B[X] ↠ B`, and the identity affine étale hypercover `Ucov` of `Spec R`.
The specialization `X = 1` admits the ideal-preserving substitution `X ↦ X²`, the chosen generating
set admits a strict enlargement, and the divided Frobenius of `2` is nonzero. It also witnesses
nontriviality of `b_p`, `c_p`, `w_p(p)`, `E ⊋ P'`, `P_0 ⊊ D_0 ⊊ P_0 ⊗_B H`,
`Ω^1_{R_{v,1}/K_{v,1}}`, `L`, and both étale and Zariski hypercohomology of `C_0` and `C_Ad` on
`Y`. -/
theorem lubinTateSite_affineLine_witness (p : ℕ) (hp : Nat.Prime p) :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ)) (ϖ : Localization.AtPrime v.asIdeal)
      (R : (smoothBAlgebras ℚ).FullSubcategory) (_eR : R.obj ≃ₐ[𝓞 ℚ] Polynomial (𝓞 ℚ))
      (U : Finset R.obj) (L : DerivedCategory (ModuleCat.{0} (PowerSeries (𝓞 ℚ))))
      (Y : (smoothBSchemes ℚ).FullSubcategory)
      (π : Polynomial (𝓞 ℚ) →ₐ[𝓞 ℚ] 𝓞 ℚ)
      (Ucov : AffineEtaleHypercoverB ((specBFunctor ℚ).obj (op R))),
      v.asIdeal.absNorm = p ∧ v.asIdeal.LiesOver v.asIdeal ∧ Irreducible ϖ ∧
      qFactorialVal p p = 1 ∧ factorialSeries M p ≠ 1 ∧ scalarFactorial M p ≠ 0 ∧
      Algebra.adjoin (𝓞 ℚ) (U : Set R.obj) = ⊤ ∧
      Function.Surjective (presentationMap ℚ (fun x : U ↦ (x : R.obj))) ∧
      (∃ z : adamsEnvelope M
          (Ideal.span {(MvPolynomial.C PowerSeries.X : MvPolynomial Unit (PowerSeries (𝓞 ℚ))),
            MvPolynomial.X ()}),
        z.val ∉ Set.range (algebraMap (MvPolynomial Unit (PowerSeries (𝓞 ℚ)))
          (Localization (allDenoms M Unit)))) ∧
      Algebra.Smooth (𝓞 ℚ) (Polynomial (𝓞 ℚ)) ∧ Algebra.Smooth (𝓞 ℚ) (𝓞 ℚ) ∧
      Function.Surjective π ∧
      (let u : Unit → 𝓞 ℚ := fun _ ↦ 1
       let J := specialFibreIdeal (RingHom.ker (presentationMap ℚ u))
       let X := toSpecialFibrePoly ℚ Unit (MvPolynomial.X ())
       Function.Surjective (presentationMap ℚ u) ∧
       ∃ φ : specialFibrePoly ℚ Unit →ₐ[𝓞 ℚ] specialFibrePoly ℚ Unit,
         J.map φ.toRingHom ≤ J ∧ φ X = X ^ 2 ∧ φ X ≠ X) ∧
      dividedFrobenius M v Unit 2 ≠ 0 ∧
      (∃ V : Finset R.obj, U ⊂ V) ∧
      (∃ w : ramifiedPDEnvelope M (RingHom.ker π.toRingHom),
        w.val ∉ Set.range (Algebra.TensorProduct.includeLeft :
          Polynomial (𝓞 ℚ) →ₐ[𝓞 ℚ] TensorProduct (𝓞 ℚ) (Polynomial (𝓞 ℚ)) ℚ)) ∧
      (∃ w' : TensorProduct (𝓞 ℚ) (Polynomial (𝓞 ℚ)) ℚ,
        w' ∉ ramifiedPDEnvelope M (RingHom.ker π.toRingHom)) ∧
      ¬ IsZero (((deRhamDivisionFunctor M v v 1).obj R).X (1 : ℤ)) ∧
      Masullo.ADII.Hab.IsLEta (M.divisionFactor v 1) ((adamsDerivedFunctor M).obj R.obj) L ∧
      ¬ IsZero L ∧
      Y.obj = (specBFunctor ℚ).obj (op R) ∧
      Nonempty (Ucov.U.obj (op ⦋0⦌)).I ∧
      ¬ IsZero (etaleHypercohomology Y ((smoothBAlgebras ℚ).ι ⋙ specialCechFunctor M)) ∧
      ¬ IsZero (zariskiHypercohomology Y ((smoothBAlgebras ℚ).ι ⋙ specialCechFunctor M)) ∧
      ¬ IsZero (etaleHypercohomology Y ((smoothBAlgebras ℚ).ι ⋙ adamsComplexFunctor M)) ∧
      ¬ IsZero (zariskiHypercohomology Y ((smoothBAlgebras ℚ).ι ⋙ adamsComplexFunctor M)) := by
  classical
  obtain ⟨g, c, v, _, M, _, _, hπall, _, hv, _, _, _, _, hd, _⟩ :=
    multiplicativeGroup_divisionSeries_witness p hp
  have hw : v.asIdeal.LiesOver v.asIdeal := by
    constructor
    rw [Ideal.under, Algebra.algebraMap_self, Ideal.comap_id]
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 ℚ) v.ne_bot
    (Localization.AtPrime v.asIdeal)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime v.asIdeal)
  have hSmooth : Algebra.Smooth (𝓞 ℚ) (Polynomial (𝓞 ℚ)) := ⟨inferInstance, inferInstance⟩
  let R : (smoothBAlgebras ℚ).FullSubcategory :=
    ⟨CommAlgCat.of (𝓞 ℚ) (Polynomial (𝓞 ℚ)), hSmooth⟩
  let eR : R.obj ≃ₐ[𝓞 ℚ] Polynomial (𝓞 ℚ) := AlgEquiv.refl
  let x : R.obj := Polynomial.X
  let U : Finset R.obj := {x}
  let π : Polynomial (𝓞 ℚ) →ₐ[𝓞 ℚ] 𝓞 ℚ := Polynomial.aeval 0
  have hU : Algebra.adjoin (𝓞 ℚ) (U : Set R.obj) = ⊤ := by
    rw [show (U : Set R.obj) = {x} from Finset.coe_singleton x]
    exact Polynomial.adjoin_X
  have hu : Function.Surjective (presentationMap ℚ (fun u : U ↦ (u : R.obj))) := by
    have hRange : Set.range (fun u : U ↦ (u : R.obj)) = (U : Set R.obj) := by
      ext r
      exact ⟨fun ⟨u, h⟩ ↦ h ▸ u.property, fun h ↦ ⟨⟨r, h⟩, rfl⟩⟩
    have hAd := hU
    rw [← hRange, Algebra.adjoin_range_eq_range_aeval] at hAd
    intro r
    have hr : r ∈ (MvPolynomial.aeval (R := 𝓞 ℚ) (fun u : U ↦ (u : R.obj))).range := by
      rw [hAd]
      exact Set.mem_univ r
    obtain ⟨f, hf⟩ := hr
    refine ⟨MvPolynomial.map PowerSeries.C f, ?_⟩
    simp only [presentationMap, MvPolynomial.eval₂Hom_map_hom, RingHom.comp_assoc,
      PowerSeries.constantCoeff_comp_C, RingHom.comp_id, ← MvPolynomial.aeval_eq_eval₂Hom]
    exact hf
  have hU' : ∃ V : Finset R.obj, U ⊂ V :=
    ⟨insert 0 U, Finset.ssubset_insert (by simpa only [U, Finset.mem_singleton] using
      (Polynomial.X_ne_zero (R := 𝓞 ℚ)).symm)⟩
  have hπ : Function.Surjective π := by
    intro b
    refine ⟨Polynomial.C b, ?_⟩
    change Polynomial.aeval (0 : 𝓞 ℚ) (Polynomial.C b) = b
    rw [Polynomial.aeval_C, Algebra.algebraMap_self_apply]
  obtain ⟨hb, hc, hnu⟩ := rationalLine_factorials M hw hp hv
  have hDenoms := rationalLine_denoms M hπall
  obtain ⟨hPD, hproper⟩ := rationalLine_ramified M hp hc hnu
  obtain ⟨hΩ, hDR⟩ := rationalLine_deRham M v hw R eR
  have ht : M.divisionFactor v 1 ≠ 0 := by
    intro h
    apply hd
    rw [h, map_zero, map_zero]
  obtain ⟨L, hL⟩ := Masullo.ADII.Hab.exists_isLEta
    (IsSMulRegular.of_ne_zero ht) ((adamsDerivedFunctor M).obj R.obj)
  let D := CochainComplex.DerivedExtensionScalars.derivedExtensionScalarsGeneral.{0,0,0}
    (toDivisionField M v v 1)
  have : D.functor.Additive := D.additive
  have hLne : ¬ IsZero L := by
    obtain ⟨e⟩ := (adamsComplex_rationalDecalage M hw 1).2 R L hL
    intro hz
    exact hDR ((D.functor.map_isZero hz).of_iso e.symm)
  have hAdne : ¬ IsZero ((adamsDerivedFunctor M).obj R.obj) := by
    obtain ⟨e⟩ := (adamsComplex_rationalHodgeTate M hw 1).1 1
    intro hz
    exact hΩ (((D.functor ⋙
      DerivedCategory.homologyFunctor (ModuleCat.{0} (divisionField M v v 1)) 1).map_isZero
      hz).of_iso (e.app R).symm)
  have hC₀ne := rationalLine_specialCech_nonzero M R (π.comp eR.toAlgHom) U hU
  let Y : (smoothBSchemes ℚ).FullSubcategory :=
    ⟨(specBFunctor ℚ).obj (op R), specBFunctor_smooth ℚ R⟩
  obtain ⟨Ucov, hUcov⟩ := affineIdentityHypercover R
  obtain ⟨e₀⟩ := adamsSpecialFibre_etaleHypercohomology_affine M R
  obtain ⟨e₁⟩ := adamsComplex_etaleHypercohomology_affine M R
  obtain ⟨e₀Z⟩ := adamsSpecialFibre_zariski_eq_etale M Y
  obtain ⟨e₁Z⟩ := adamsComplex_zariski_eq_etale M Y
  exact ⟨g, c, M, v, ϖ, R, eR, U, L, Y, π, Ucov, hv, hw, hϖ, rationalLine_qFactorial p hp,
    hb, hc, hU, hu, rationalLine_envelope M hnu hDenoms, hSmooth, ⟨inferInstance, inferInstance⟩,
    hπ, rationalLine_substitution, rationalLine_dividedFrobenius M hp hv hDenoms,
    hU', hPD, hproper, hΩ, hL, hLne, rfl, hUcov,
    fun hz ↦ hC₀ne (hz.of_iso e₀.symm), fun hz ↦ hC₀ne (hz.of_iso (e₀Z ≪≫ e₀).symm),
    fun hz ↦ hAdne (hz.of_iso e₁.symm), fun hz ↦ hAdne (hz.of_iso (e₁Z ≪≫ e₁).symm)⟩


end NonVacuityWitness

end Masullo.ADIII
