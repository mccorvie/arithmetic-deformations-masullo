module

public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.Crystalline
public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.PointwiseKan
import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.CrystallineSections_Imports

/-! # Crystalline sections from smooth affine sources

Take a single separated injective resolution on the category of all
thickenings. Its compatible values on each smooth scheme form a complex
of flabby sheaves. The comparison to cochains respects every pullback,
so the resulting affine descent map is the required restriction cone.
-/

noncomputable section
namespace Masullo.Complete.UncompletedCrystalline.CrystallineSections

open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Hab HomologicalComplex PointResolution
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)

attribute [local instance] ModuleCat.hasLimitsOfSize AffineCris.cochainSigns
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "M" => (ModuleCat ℤ : Type 2)
local notation "upN" => ComplexShape.up ℕ
local notation "upZ" => ComplexShape.up ℤ
local notation "emb" => ComplexShape.embeddingUpNat
local notation "C(" X ")" => (Functor.obj crystallinePoints X)
local notation "Sp" => smoothSpec.rightOp
local notation "CC" => (Thickening.structureModules ⋙ CochainComplex.single₀ (ModuleCat ℤ : Type 1))
local notation "tot" => HomologicalComplex₂.totalFunctor M upN upN upN
local notation "extN" => ComplexShape.embeddingUpNat.extendFunctor M

section Terms
variable (K : CochainComplex (Thickening ⥤ M) ℕ) (n : ℕ)
local notation "I" => (HomologicalComplex.X K n)
local notation "G" => (crystallinePoints.op ⋙ diagram K ⋙ HomologicalComplex.eval M upN n)

private theorem res {X Y : SmSch} (f : Y ⟶ X) (t : Thickening) (p : Spec t.R ⟶ Y.obj)
    (x : (G).obj (op X)) :
    ev C(Y) I t p ((G).map f.op x) = ev C(X) I t (p ≫ f.hom) x :=
  ConcreteCategory.congr_hom (pull_ev C(X) (crystallinePoints.map f) I t p) x

private theorem extend (hi : Injective I)
    {X : SmSch} {J : Type 1} (u : J → Flabby.OpenMap X)
    (x : ∀ j, (G).obj (op (u j).src)) (hm : Flabby.Match G u x) :
    ∃ z : (G).obj (op X), ∀ j, Flabby.restrict G (u j) z = x j := by
  let U (j) := C((u j).src)
  let v (j) := crystallinePoints.map (u j).map
  let y (j) (t : Thickening) (p : (U j).obj t) := ev (U j) I t p (x j)
  have hn (j) {t s : Thickening} (f : t ⟶ s) (p : (U j).obj t) :
      (I).map f (y j t p) = y j s ((U j).map f p) :=
    ConcreteCategory.congr_hom (ev_res (U j) I f p) _
  have he (i j) (t : Thickening) (p : (U i).obj t) (q : (U j).obj t)
      (e : (v i).app t p = (v j).app t q) : y i t p = y j t q := by
    obtain ⟨V,a,b,r,ha,hb,w,hp,hq⟩ := Flabby.common (u i) (u j) p q e
    have h := congrArg (ev C(V) I t r) (hm i j V a b ha hb w)
    erw [res K n, res K n, hp, hq] at h
    exact h
  obtain ⟨z,hz,ht⟩ := Flabby.extend_family U v I hi y hn he
  obtain ⟨w,hw⟩ := assemble C(X) I z hz
  refine ⟨w, fun j => PointResolution.ext (U j) I ?_⟩
  intro t p
  exact (res K n (u j).map t p w).trans ((hw t _).trans (ht j t p))

private theorem term (hi : Injective I) (hd : SeparatedResolution.Detects I) : Flabby.Good G := by
  refine ⟨extend K n hi, ?_⟩
  intro X x y h
  apply PointResolution.ext C(X) I
  intro t p
  apply sub_eq_zero.mp
  apply hd t X p
  intro b
  obtain ⟨u,hu,he⟩ := h b
  refine ⟨u.src, u.map, u.isOpen, hu, ?_⟩
  intro s f r hr
  have eq (a : (G).obj (op X)) :
      (I).map f (ev C(X) I t p a) =
        ev C(u.src) I s r (Flabby.restrict G u a) := by
    refine (ConcreteCategory.congr_hom (ev_res C(X) I f p) a).trans ?_
    exact (congrArg (fun q => ev C(X) I s q a) hr.symm).trans (res K n u.map s r a).symm
  rw [map_sub, eq, eq, he, sub_self]
end Terms

private theorem all_terms (K : CochainComplex (Thickening ⥤ M) ℕ)
    (hi : ∀ n, Injective (K.X n)) (hd : ∀ n, SeparatedResolution.Detects (K.X n)) (m : ℤ) :
    Flabby.Good ((crystallinePoints.op ⋙ diagram K) ⋙ extN ⋙ HomologicalComplex.eval M upZ m) := by
  let F := crystallinePoints.op ⋙ diagram K
  by_cases hm : ∃ n, (emb).f n = m
  · obtain ⟨n, e⟩ := hm
    refine Flabby.Good.of_iso ?_ (term K n (hi n) (hd n))
    exact NatIso.ofComponents (fun j => (F.obj j).extendXIso emb e) (by
      intro j k f
      change (extendMap (F.map f) emb).f m ≫ _ = _ ≫ (F.map f).f n
      rw [extendMap_f _ _ e, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id])
  · exact Flabby.Good.zero _ fun j => (F.obj j).isZero_extend_X emb m (fun n e => hm ⟨n,e⟩)

/-- Paper: Complete Theorem I.3.1.1.1, p. 74. The canonical restriction cone
on smooth affine points computes the crystalline cochains. -/
public theorem computes (X : SmSch) :
    AffineRestriction.ComputesSections Sp
      (crystallinePoints.op ⋙ pointBicomplex CC ⋙ tot ⋙ extN) (op X) := by
  obtain ⟨I,hd⟩ := SeparatedResolution.exists_resolution
  obtain ⟨u,hu⟩ := PointResolution.resolve Thickening.structureModules I
  let t := Functor.whiskerRight (Functor.whiskerLeft crystallinePoints.op u) extN
  refine Flabby.computes t (fun x => (quasiIso_extendMap_iff _ emb).mpr (hu _))
    (fun x => ?_) (all_terms I.cocomplex I.injective hd) X
  exact inferInstanceAs (CochainComplex.IsStrictlyGE
    (((crystallinePoints.op ⋙ diagram I.cocomplex).obj x).extend emb) 0)

end Masullo.Complete.UncompletedCrystalline.CrystallineSections
