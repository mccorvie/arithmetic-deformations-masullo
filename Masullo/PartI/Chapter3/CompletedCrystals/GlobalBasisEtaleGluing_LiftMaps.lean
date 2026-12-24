module

public import Masullo.PartI.Chapter3.CompletedCrystals.GlobalBasisEtaleGluing_Rows

/-! # Descent for maps of global systems from a covering sieve -/

public section
noncomputable section
namespace Masullo.Complete.Crystals.GlobalBasis
open CategoryTheory Limits Opposite AlgebraicGeometry Masullo.ADII Masullo.ADII.Affine
open Masullo.ADII.Site (Frame finiteCartesian)
open Masullo.ADII.Site.Lifting Masullo.ADII.Site.ChartLabels
open Masullo.ADII.Hab.TaylorNatural (smoothSpec)
open ListDescent TestPull Presented
open Masullo.Complete.CrystallineSite CrystallineSite.PairedSite
open EtaleDescent EtaleDescent.Rows
local notation "SmSch" => Descent.smoothSchemes.FullSubcategory
local notation "Sm" => smoothRings.FullSubcategory
local notation "J" => (ℕ+)ᵒᵖ
local notation "K" => (SimplexCategory × J)
local notation "Shape" => SimplexCategory × J × J
local notation:max "Cart" B:arg => ObjectProperty.FullSubcategory (finiteCartesian B)

variable {Y : SmSch} {U V W : Test Y} {A B : Cart (levelsAt U)}

namespace Partial
variable (D : Partial Y) {X Z : Cart (rings Y)}

private theorem congr_trans (X : Cart (rings Y)) {T T' : Test Y} {f : U ⟶ T} {g : U ⟶ T'}
    {p : T ⟶ V} {q : T' ⟶ V} (w : f ≫ p = g ≫ q) (s x) :
    (transition X p).app s ((transition X f).app s x) =
      (transition X q).app s ((transition X g).app s x) := by
  rw [← transition_comp,w,transition_comp]

variable (l : (T : Test Y) → D.good T → ((row T).obj X ⟶ (row T).obj Z))

private def onGood (i : D.Index U) : Sample ((row U).obj X) ((row U).obj Z) :=
  ⟨_,i.f,_,_,transition X i.f,transition Z i.f,l i.V i.h⟩

private theorem compat
    (hl : ∀ {U V} (f : U ⟶ V) (h : D.good U) (k : D.good V),
      Move.Square (transition X f) (transition Z f) (l U h) (l V k)) (i j : D.Index U) :
    (D.onGood l i).Compatible (D.onGood l j) := by
  intro T p q w C u v h
  change i.V ⟶ T at p
  change j.V ⟶ T at q
  change i.f ≫ p = j.f ≫ q at w
  have k := D.post p i.h
  obtain ⟨r,hr⟩ := (transition Z p).factor u (g := 𝟙 _) (Category.comp_id _)
  have hv (s y) : r.app s ((transition Z q).app s y) = v.app s y := by
    refine ((transition Z j.f).base s).unique (((transition Z q).comp r
      (Category.comp_id _)).base s) (v.base s) ?_ _
    intro x
    exact (congrArg (r.app s) (congr_trans Z w.symm s x)).trans ((hr s _).trans (h s x))
  intro s x
  refine (hr s _).symm.trans (Eq.trans (congrArg (r.app s) ?_) (hv s _))
  exact (hl p i.h k s _).symm.trans ((congrArg ((l T k).hom.app s)
    (congr_trans X w s x)).trans (hl q j.h k s _))

theorem detectRows (m n : X ⟶ Z) (h : ∀ U, D.good U → (row U).map m = (row U).map n) :
    m = n := by
  apply rows_ext
  intro U
  apply locally_ext (D.covers U)
  intro i
  rw [send_eq _ _ _ (Rows.natural m i.f),send_eq _ _ _ (Rows.natural n i.f),h i.V i.h]

/-- Full faithfulness of restriction to an étale covering sieve. -/
theorem liftRows
    (hl : ∀ {U V} (f : U ⟶ V) (h : D.good U) (k : D.good V),
      Move.Square (transition X f) (transition Z f) (l U h) (l V k)) :
    ∃! m : X ⟶ Z, ∀ U h, (row U).map m = l U h := by
  have e (U : Test Y) := (Sample.glue (D.onGood l) (D.covers U) (D.compat l hl)).exists
  let t := fun U => (e U).choose
  have ht {U V} (f : U ⟶ V) (k : D.good V) : send f (t U) = l V k :=
    send_eq _ _ _ ((e U).choose_spec ⟨V,f,k⟩)
  have law {U V} (f : U ⟶ V) :
      Move.Square (transition X f) (transition Z f) (t U) (t V) := by
    have w : send f (t U) = t V := by
      apply locally_ext (D.covers V)
      intro i
      exact (send_comp f i.f (t U)).symm.trans
        ((ht (f ≫ i.f) i.h).trans (ht i.f i.h).symm)
    exact w ▸ sends f (t U)
  obtain ⟨m,hm⟩ := joinRows t law
  have a (U) (h : D.good U) : (row U).map m = l U h :=
    (hm U).trans ((send_id _).symm.trans (ht (𝟙 U) h))
  exact ⟨m,a,fun n hn => D.detectRows _ _ fun U h => (hn U h).trans (a U h).symm⟩

end Partial

end Masullo.Complete.Crystals.GlobalBasis
