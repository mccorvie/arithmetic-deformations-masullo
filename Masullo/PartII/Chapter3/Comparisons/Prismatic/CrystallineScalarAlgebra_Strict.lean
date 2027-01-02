module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineCoefficientAlgebras

/-!
# Scalar extension of the cosimplicial replacement

Paper: Complete Theorem II.3.8.2.1, p. 208, (II.3.8.2.3).
On a principal fibre, taking the class at each last vertex gives the
ordinary algebra base change, even for an infinite set of strings.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineScalarAlgebra

open CategoryTheory CrystallineCoefficientAlgebras MarkedDescent
open _root_.Masullo.ADIV.PrimeComparison.CechCochains

universe u
variable {B : Type u} [CommRing B] (H : Ideal B)
local notation "S" => B ⧸ H
local notation "q" => Ideal.Quotient.mk H

/-- Restrict algebras along the quotient projection. -/
@[expose] def restrict : CommAlgCat.{u} S ⥤ CommAlgCat.{u} B where
  obj X := @CommAlgCat.of B _ X _ (Algebra.compHom X q)
  map g := ConcreteCategory.ofHom (C := CommAlgCat B)
    { g.hom.toRingHom with commutes' := fun r => g.hom.commutes (q r) }
  map_id _ := rfl
  map_comp _ _ := rfl

section Quotient

variable {X : CommAlgCat.{u} B}

/-- The quotient projection on a single algebra. -/
@[expose] def quotientMap (X : CommAlgCat.{u} B) :
    X ⟶ (restrict H).obj ((cartierFibre H).obj X) :=
  ConcreteCategory.ofHom (C := CommAlgCat B)
    { Ideal.Quotient.mk (H.map (algebraMap B X)) with commutes' := fun _ => rfl }

/-- A map into a quotient algebra kills the extended ideal. -/
theorem kills {Y : CommAlgCat.{u} (B ⧸ H)} (g : X ⟶ (restrict H).obj Y) :
    H.map (algebraMap B X) ≤ RingHom.ker g.hom.toRingHom := by
  rw [Ideal.map_le_iff_le_comap]
  intro b hb
  change g.hom (algebraMap B X b) = 0
  rw [g.hom.commutes]
  exact (congrArg (algebraMap S Y) (Ideal.Quotient.eq_zero_iff_mem.mpr hb)).trans (map_zero _)

/-- Descend a map to an algebra in which the scalars already factor through the quotient. -/
@[expose] def descend {Y : CommAlgCat.{u} (B ⧸ H)} (g : X ⟶ (restrict H).obj Y) :
    (cartierFibre H).obj X ⟶ Y :=
  ConcreteCategory.ofHom (C := CommAlgCat S)
    { Ideal.Quotient.lift (H.map (algebraMap B X)) g.hom.toRingHom (fun _ hx => kills H g hx) with
      commutes' := by
        intro s
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective s
        exact g.hom.commutes b }

/-- Descent sends the class of a representative to its prescribed value. -/
theorem descend_mk {Y : CommAlgCat.{u} (B ⧸ H)} (g : X ⟶ (restrict H).obj Y) (x : X) :
    (descend H g).hom ((quotientMap H X).hom x) = g.hom x := by rfl

end Quotient

variable {I : Type u} [SmallCategory I] (D : I ⥤ CommAlgCat.{u} B)
local notation "F" => cartierFibre H

/-- The multiplicative projection, before any regularity assumption. -/
@[expose] def classMap : strings D ⟶ strings (D ⋙ F) ⋙ restrict H where
  app a := ConcreteCategory.ofHom (C := CommAlgCat B)
    { toFun := fun x s => (quotientMap H (D.obj (s.obj (Fin.last a.len)))).hom (x s)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  naturality _ _ _ := CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)

/-- Formula at the last vertex of an arbitrary string. -/
theorem classMap_apply (a : SimplexCategory) (x : (strings D).obj a)
    (s : Fin (a.len + 1) ⥤ I) :
    ((classMap H D).app a).hom x s =
      Ideal.Quotient.mk (H.map (algebraMap B (D.obj (s.obj (Fin.last a.len))))) (x s) := rfl

/-- The class map respects all changes of diagram. -/
theorem classMap_natural {D E : I ⥤ CommAlgCat.{u} B} (g : D ⟶ E) :
    (smallReplacement I B).map g ≫ classMap H E =
      classMap H D ≫ Functor.whiskerRight
        ((smallReplacement I S).map (Functor.whiskerRight g (F))) (restrict H) :=
  NatTrans.ext (funext fun _ => CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl))

/-- Every family of residue classes admits a family of representatives. -/
theorem classMap_surjective (a : SimplexCategory) :
    Function.Surjective ((classMap H D).app a).hom := by
  intro y
  choose x hx using fun s : Fin (a.len + 1) ⥤ I =>
    Ideal.Quotient.mk_surjective (I := H.map (algebraMap B (D.obj (s.obj (Fin.last a.len))))) (y s)
  exact ⟨x, funext hx⟩

/-- The extended ideal in the product equals the product of the extended ideals.
The witnesses for divisibility by the common generator assemble into one family. -/
theorem mem_product_iff (h : Fibre.Regular H (D ⋙ forgetMod B)) (a : SimplexCategory)
    (x : (strings D).obj a) :
    x ∈ H.map (algebraMap B ((strings D).obj a)) ↔
      ∀ s : Fin (a.len + 1) ⥤ I, x s ∈ H.map (algebraMap B (D.obj (s.obj (Fin.last a.len)))) := by
  obtain ⟨d, hd⟩ : ∃ d : B, H = Ideal.span {d} := by
    rcases h with h | ⟨d, _, hd, _⟩
    · exact ⟨0, h.trans Ideal.span_singleton_zero.symm⟩
    · exact ⟨d, hd⟩
  simp only [hd, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton, dvd_def]
  constructor
  · rintro ⟨y, rfl⟩ s
    exact ⟨y s, rfl⟩
  · intro hx
    choose y hy using hx
    exact ⟨y, funext hy⟩

/-- Ordinary scalar extension of the product is the product of the fibres. -/
@[expose] def levelIso (h : Fibre.Regular H (D ⋙ forgetMod B)) (a : SimplexCategory) :
    (F).obj ((strings D).obj a) ≅ (strings (D ⋙ F)).obj a :=
  CommAlgCat.isoMk (AlgEquiv.ofBijective (descend H ((classMap H D).app a)).hom (by
    constructor
    · intro x y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      intro he
      apply Ideal.Quotient.eq.mpr
      apply (mem_product_iff H D h a (x - y)).mpr
      intro s
      exact Ideal.Quotient.eq.mp (congrFun he s)
    · intro y
      obtain ⟨x, hx⟩ := classMap_surjective H D a y
      exact ⟨(quotientMap H _).hom x, hx⟩))

/-- These scalar extensions respect cofaces and codegeneracies. -/
@[expose] def strictIso (h : Fibre.Regular H (D ⋙ forgetMod B)) :
    strings D ⋙ F ≅ strings (D ⋙ F) :=
  NatIso.ofComponents (levelIso H D h) (by
    intro a b θ
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl)

/-- The isomorphism is over the actual class map. -/
theorem strictIso_mk (h : Fibre.Regular H (D ⋙ forgetMod B)) (a : SimplexCategory)
    (x : (strings D).obj a) :
    ((strictIso H D h).hom.app a).hom ((quotientMap H _).hom x) =
      ((classMap H D).app a).hom x := rfl

/-- Naturality of the ordinary algebra comparison in the diagram. -/
theorem strictIso_natural {D E : I ⥤ CommAlgCat.{u} B}
    (h : Fibre.Regular H (D ⋙ forgetMod B)) (k : Fibre.Regular H (E ⋙ forgetMod B)) (g : D ⟶ E) :
    Functor.whiskerRight ((smallReplacement I B).map g) (F) ≫ (strictIso H E k).hom =
      (strictIso H D h).hom ≫ (smallReplacement I S).map (Functor.whiskerRight g (F)) := by
  refine NatTrans.ext (funext fun a => CommAlgCat.hom_ext (AlgHom.ext fun x => ?_))
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- Strict universal property with values in any cosimplicial quotient algebra. -/
theorem classMap_universal (h : Fibre.Regular H (D ⋙ forgetMod B))
    (Y : CosimplicialObject (CommAlgCat.{u} S)) (g : strings D ⟶ Y ⋙ restrict H) :
    ∃! f : strings (D ⋙ F) ⟶ Y, classMap H D ≫ Functor.whiskerRight f (restrict H) = g := by
  let t : strings D ⋙ F ⟶ Y :=
    { app := fun a => descend H (g.app a)
      naturality := by
        intro a b θ
        refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact ConcreteCategory.congr_hom (g.naturality θ) x }
  let e := strictIso H D h
  have he (a : SimplexCategory) (x : (strings D).obj a) :
      ((e.inv ≫ t).app a).hom (((classMap H D).app a).hom x) = (g.app a).hom x := by
    rw [← strictIso_mk H D h]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (e.hom_inv_id_assoc t) a)
      ((quotientMap H _).hom x)
  refine ⟨e.inv ≫ t, NatTrans.ext (funext fun a => CommAlgCat.hom_ext (AlgHom.ext (he a))), ?_⟩
  intro f hf
  refine NatTrans.ext (funext fun a => CommAlgCat.hom_ext (AlgHom.ext fun y => ?_))
  obtain ⟨x, rfl⟩ := classMap_surjective H D a y
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hf a) x).trans (he a x).symm

end Masullo.ADIV.PrimeComparison.CrystallineScalarAlgebra
