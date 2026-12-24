module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Pullback
import Masullo.PartI.Chapter3.CompletedCrystals.GlobalEtaleCrystalDescent_Cover_Imports

/-! # Affine refinements of an étale family on the actual two-order thickenings -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.EtaleDescent
open CategoryTheory Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
  Masullo.ADII.Site.ChartLabels Masullo.ADII.Site.Lifting
  Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open Masullo.ADII.Site (finiteCartesian)
open TestPull Presented ListDescent
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "Shape" => SimplexCategory × J × J
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)
open CategoryTheory.Limits
namespace Geometric

local notation "Idx" Y:arg => (Test Y × Shape)ᵒᵖᵒᵖ

/-- An arbitrary jointly surjective étale family in smooth schemes. -/
structure Family (Y : SmSch) where
  I : Type*
  U : I → SmSch
  f (a : I) : U a ⟶ Y
  etale (a : I) : Etale (f a).hom
  covers (y : Y.obj) : ∃ a, y ∈ Set.range (f a).hom

variable {Y : SmSch} (F : Family Y) {R A : CommRingCat.{0}}

/-- An affine étale member over an affine test together with its
factorization through the given family. -/
structure Branch (v : Spec R ⟶ Y.obj) where
  B : CommRingCat.{0}
  p : R ⟶ B
  et : p.hom.Etale
  a : F.I
  toMember : Spec B ⟶ (F.U a).obj
  over : Spec.map p ≫ v = toMember ≫ (F.f a).hom

theorem branch_at (v : Spec R ⟶ Y.obj) (x : Spec R) :
    ∃ b : Branch F v, x ∈ Set.range (Spec.map b.p) := by
  obtain ⟨a,y,h⟩ := F.covers (v x)
  have := F.etale a
  let Z := pullback v (F.f a).hom
  obtain ⟨z,hz,_⟩ := Scheme.Pullback.exists_preimage_pullback x y h.symm
  let u := Z.affineOpenCover
  let k := u.idx z
  let g := u.f k ≫ pullback.fst v (F.f a).hom
  let p := Spec.preimage g
  have e : Spec.map p = g := Spec.map_preimage g
  have et : Etale (Spec.map p) := e.symm ▸ (inferInstanceAs (Etale g))
  refine ⟨⟨_,p,HasRingHomProperty.Spec_iff.mp et,a,u.f k ≫ pullback.snd _ _,?_⟩,?_⟩
  · rw [e]
    exact (Category.assoc _ _ _).trans ((congrArg (u.f k ≫ ·) pullback.condition).trans
      (Category.assoc _ _ _).symm)
  · obtain ⟨w,hw⟩ := u.covers z
    refine ⟨w,?_⟩
    change Spec.map p w = x
    rw [e]
    exact (congrArg (pullback.fst v (F.f a).hom) hw).trans hz

/-- A lift of a branch with its specified reduction, including the
identification of the kernel at the finite stage. -/
structure Lift (v : Spec R ⟶ Y.obj) (π : A ⟶ R) extends Branch F v where
  C : CommRingCat.{0}
  q : A ⟶ C
  etale : q.hom.Etale
  red : C ⟶ B
  square : q ≫ red = π ≫ p
  onto : Function.Surjective red.hom
  kernel : RingHom.ker red.hom = (RingHom.ker π.hom).map q.hom

private theorem lift_branch (v : Spec R ⟶ Y.obj) (π : A ⟶ R) (hs : Function.Surjective π.hom)
    (b : Branch F v) : ∃ c : Lift F v π, c.toBranch = b := by
  let := π.hom.toAlgebra
  let := b.p.hom.toAlgebra
  let := (b.p.hom.comp π.hom).toAlgebra
  have : IsScalarTower A R b.B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.Etale R b.B := b.et
  obtain ⟨C,_,_,hc,ψ,hψ,hk⟩ := etale_lift_along_surjection A R b.B hs
  refine ⟨⟨b, CommRingCat.of C, CommRingCat.ofHom (algebraMap A C),
    RingHom.etale_algebraMap.mpr hc, CommRingCat.ofHom ψ.toRingHom, ?_,hψ,hk⟩,rfl⟩
  exact CommRingCat.hom_ext (RingHom.ext ψ.commutes)

private theorem surj (π : A ⟶ R) (hs : Function.Surjective π.hom)
    (hn : ∀ x, π.hom x = 0 → IsNilpotent x) : Function.Surjective (Spec.map π) := by
  intro x
  change x ∈ Set.range (PrimeSpectrum.comap π.hom)
  rw [range_comap_of_surjective _ _ hs]
  intro t ht
  obtain ⟨n,h⟩ := hn t ht
  exact (show PrimeSpectrum A from x).isPrime.mem_of_pow_mem n (by rw [h]; exact Ideal.zero_mem _)

theorem lift_at (v : Spec R ⟶ Y.obj) (π : A ⟶ R) (hs : Function.Surjective π.hom)
    (hn : ∀ x, π.hom x = 0 → IsNilpotent x) (x : Spec A) :
    ∃ c : Lift F v π, x ∈ Set.range (Spec.map c.q) := by
  obtain ⟨y,rfl⟩ := surj π hs hn x
  obtain ⟨b,z,h⟩ := branch_at F v y
  obtain ⟨c,rfl⟩ := lift_branch F v π hs b
  refine ⟨c, Spec.map c.red z,?_⟩
  have e := congrArg Spec.map c.square
  rw [Spec.map_comp,Spec.map_comp] at e
  exact (congrArg (fun g => g z) e).trans (congrArg (Spec.map π) h)

private theorem open_image {C : CommRingCat.{0}} (p : A ⟶ C) (h : p.hom.Etale) :
    IsOpen (Set.range (Spec.map p)) := by
  have : Etale (Spec.map p) := HasRingHomProperty.Spec_iff.mpr h
  exact (Spec.map p).isOpenMap.isOpen_range

theorem finite_lifts (v : Spec R ⟶ Y.obj) (π : A ⟶ R) (hs : Function.Surjective π.hom)
    (hn : ∀ x, π.hom x = 0 → IsNilpotent x) :
    ∃ s : Finset (Spec A), ∃ c : s → Lift F v π,
      ∀ x, ∃ i, x ∈ Set.range (Spec.map (c i).q) := by
  choose b hb using lift_at F v π hs hn
  obtain ⟨s,h⟩ := isCompact_univ.elim_finite_subcover
    (fun x => Set.range (Spec.map (b x).q)) (fun x => open_image _ (b x).etale)
      (fun x _ => Set.mem_iUnion.mpr ⟨x,hb x⟩)
  refine ⟨s,fun i => b i.val,fun x => ?_⟩
  obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (h (Set.mem_univ x))
  exact ⟨⟨i,hi⟩,hx⟩

theorem product_ff {ι : Type} [Fintype ι] (C : ι → CommRingCat.{0}) (q : ∀ i, A ⟶ C i)
    (he : ∀ i, (q i).hom.Etale) (h : ∀ x, ∃ i, x ∈ Set.range (Spec.map (q i))) :
    (RingHom.pi fun i => (q i).hom).FaithfullyFlat := by
  let T := fun i => ↥(C i)
  let : ∀ i, Algebra A (T i) := fun i => (q i).hom.toAlgebra
  have : ∀ i, Algebra.Etale A (T i) := fun i => he i
  have : ∀ i, Module.Flat A (T i) := fun i => inferInstance
  have := Module.Flat.pi T (R := A)
  refine (RingHom.faithfullyFlat_algebraMap_iff (R := A) (S := ∀ i, T i)).mpr ?_
  refine Module.FaithfullyFlat.of_comap_surjective fun p => ?_
  obtain ⟨i,y,hy⟩ := h p
  refine ⟨PrimeSpectrum.comap (Pi.evalRingHom T i) y,?_⟩
  exact hy

end Geometric
end Masullo.Complete.Crystals.EtaleDescent
