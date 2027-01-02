module

public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentNormalizationLimit
public import Masullo.PartI.Chapter3.Periods.Analytic.CoherentQSiteGlobalization_Period
import Masullo.PartI.Chapter3.Periods.Analytic.CoherentNormalizationLimit_Generic
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Coherent idempotent-retract descent for labelled period presentations

Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104, with BS Remark 16.16.
To descend coherent diagram isomorphisms from a simultaneous labelled
presentation `P` to a smooth affine cover diagram `D` exhibiting `D` as a
retract of `P.rings`, we enlarge the finite label set by the images under the
retract idempotent `e = r.r ≫ r.i`. The idempotent lifts to a strict
idempotent endomorphism `e : SystemHom P P`, and all strict and derived
diagram constructions on `PeriodLabels.System` are functorial in `SystemHom`.
-/

public section
noncomputable section

/-! ### Abstract idempotent-retract descent -/

namespace CategoryTheory.Retract

section IdempotentDescent

variable {C : Type*} [Category* C]

/-- Descend an intertwining pair of isomorphisms `ψ₀, ψ₁ : X ≅ Y` along retracts
`rA : Retract A X` and `rB : Retract B Y` whenever
`(rA.r ≫ rA.i) ≫ ψ₁.hom = ψ₀.hom ≫ (rB.r ≫ rB.i)`. -/
@[expose] def isoOfIdempotentIntertwine {A B X Y : C}
    (rA : Retract A X) (rB : Retract B Y) (ψ₀ ψ₁ : X ≅ Y)
    (hcomm : (rA.r ≫ rA.i) ≫ ψ₁.hom = ψ₀.hom ≫ (rB.r ≫ rB.i)) : A ≅ B where
  hom := rA.i ≫ ψ₀.hom ≫ rB.r
  inv := rB.i ≫ ψ₁.inv ≫ rA.r
  hom_inv_id := by
    calc
      (rA.i ≫ ψ₀.hom ≫ rB.r) ≫ (rB.i ≫ ψ₁.inv ≫ rA.r)
          = rA.i ≫ (ψ₀.hom ≫ (rB.r ≫ rB.i)) ≫ ψ₁.inv ≫ rA.r := by simp only [Category.assoc]
      _ = rA.i ≫ ((rA.r ≫ rA.i) ≫ ψ₁.hom) ≫ ψ₁.inv ≫ rA.r := by rw [← hcomm]
      _ = (rA.i ≫ rA.r) ≫ rA.i ≫ (ψ₁.hom ≫ ψ₁.inv) ≫ rA.r := by simp only [Category.assoc]
      _ = 𝟙 A := by simp only [rA.retract, Iso.hom_inv_id, Category.id_comp]
  inv_hom_id := by
    have hhom : rA.i ≫ ψ₀.hom ≫ rB.r = rA.i ≫ ψ₁.hom ≫ rB.r := by
      calc
        rA.i ≫ ψ₀.hom ≫ rB.r
            = rA.i ≫ ψ₀.hom ≫ (rB.r ≫ (rB.i ≫ rB.r)) := by rw [rB.retract, Category.comp_id]
        _ = rA.i ≫ (ψ₀.hom ≫ (rB.r ≫ rB.i)) ≫ rB.r := by simp only [Category.assoc]
        _ = rA.i ≫ ((rA.r ≫ rA.i) ≫ ψ₁.hom) ≫ rB.r := by rw [← hcomm]
        _ = (rA.i ≫ rA.r) ≫ rA.i ≫ ψ₁.hom ≫ rB.r := by simp only [Category.assoc]
        _ = rA.i ≫ ψ₁.hom ≫ rB.r := by rw [rA.retract, Category.id_comp]
    have hleft : (rB.i ≫ ψ₀.inv ≫ rA.r) ≫ (rA.i ≫ ψ₀.hom ≫ rB.r) = 𝟙 B := by
      rw [hhom]
      calc
        (rB.i ≫ ψ₀.inv ≫ rA.r) ≫ (rA.i ≫ ψ₁.hom ≫ rB.r)
            = rB.i ≫ ψ₀.inv ≫ ((rA.r ≫ rA.i) ≫ ψ₁.hom) ≫ rB.r := by simp only [Category.assoc]
        _ = rB.i ≫ ψ₀.inv ≫ (ψ₀.hom ≫ (rB.r ≫ rB.i)) ≫ rB.r := by rw [hcomm]
        _ = rB.i ≫ (ψ₀.inv ≫ ψ₀.hom) ≫ rB.r ≫ (rB.i ≫ rB.r) := by simp only [Category.assoc]
        _ = 𝟙 B := by simp only [Iso.inv_hom_id, rB.retract, Category.id_comp, Category.comp_id]
    have hright : (rA.i ≫ ψ₀.hom ≫ rB.r) ≫ (rB.i ≫ ψ₁.inv ≫ rA.r) = 𝟙 A := by
      calc
        (rA.i ≫ ψ₀.hom ≫ rB.r) ≫ (rB.i ≫ ψ₁.inv ≫ rA.r)
            = rA.i ≫ (ψ₀.hom ≫ (rB.r ≫ rB.i)) ≫ ψ₁.inv ≫ rA.r := by simp only [Category.assoc]
        _ = rA.i ≫ ((rA.r ≫ rA.i) ≫ ψ₁.hom) ≫ ψ₁.inv ≫ rA.r := by rw [← hcomm]
        _ = (rA.i ≫ rA.r) ≫ rA.i ≫ (ψ₁.hom ≫ ψ₁.inv) ≫ rA.r := by simp only [Category.assoc]
        _ = 𝟙 A := by simp only [rA.retract, Iso.hom_inv_id, Category.id_comp]
    have hinv : rB.i ≫ ψ₁.inv ≫ rA.r = rB.i ≫ ψ₀.inv ≫ rA.r := by
      calc
        rB.i ≫ ψ₁.inv ≫ rA.r
            = ((rB.i ≫ ψ₀.inv ≫ rA.r) ≫ (rA.i ≫ ψ₀.hom ≫ rB.r)) ≫
                (rB.i ≫ ψ₁.inv ≫ rA.r) := by rw [hleft, Category.id_comp]
        _ = (rB.i ≫ ψ₀.inv ≫ rA.r) ≫
              ((rA.i ≫ ψ₀.hom ≫ rB.r) ≫ (rB.i ≫ ψ₁.inv ≫ rA.r)) := Category.assoc _ _ _
        _ = rB.i ≫ ψ₀.inv ≫ rA.r := by rw [hright, Category.comp_id]
    rw [hinv]
    exact hleft

theorem isoOfIdempotentIntertwine_hom {A B X Y : C}
    (rA : Retract A X) (rB : Retract B Y) (ψ₀ ψ₁ : X ≅ Y)
    (hcomm : (rA.r ≫ rA.i) ≫ ψ₁.hom = ψ₀.hom ≫ (rB.r ≫ rB.i)) :
    (isoOfIdempotentIntertwine rA rB ψ₀ ψ₁ hcomm).hom = rA.i ≫ ψ₀.hom ≫ rB.r :=
  rfl

theorem isoOfIdempotentIntertwine_hom_eq_right {A B X Y : C}
    (rA : Retract A X) (rB : Retract B Y) (ψ₀ ψ₁ : X ≅ Y)
    (hcomm : (rA.r ≫ rA.i) ≫ ψ₁.hom = ψ₀.hom ≫ (rB.r ≫ rB.i)) :
    (isoOfIdempotentIntertwine rA rB ψ₀ ψ₁ hcomm).hom = rA.i ≫ ψ₁.hom ≫ rB.r := by
  change rA.i ≫ ψ₀.hom ≫ rB.r = rA.i ≫ ψ₁.hom ≫ rB.r
  calc
    rA.i ≫ ψ₀.hom ≫ rB.r
        = rA.i ≫ ψ₀.hom ≫ (rB.r ≫ (rB.i ≫ rB.r)) := by rw [rB.retract, Category.comp_id]
    _ = rA.i ≫ (ψ₀.hom ≫ (rB.r ≫ rB.i)) ≫ rB.r := by simp only [Category.assoc]
    _ = rA.i ≫ ((rA.r ≫ rA.i) ≫ ψ₁.hom) ≫ rB.r := by rw [← hcomm]
    _ = (rA.i ≫ rA.r) ≫ rA.i ≫ ψ₁.hom ≫ rB.r := by simp only [Category.assoc]
    _ = rA.i ≫ ψ₁.hom ≫ rB.r := by rw [rA.retract, Category.id_comp]

theorem isoOfIdempotentIntertwine_inv {A B X Y : C}
    (rA : Retract A X) (rB : Retract B Y) (ψ₀ ψ₁ : X ≅ Y)
    (hcomm : (rA.r ≫ rA.i) ≫ ψ₁.hom = ψ₀.hom ≫ (rB.r ≫ rB.i)) :
    (isoOfIdempotentIntertwine rA rB ψ₀ ψ₁ hcomm).inv = rB.i ≫ ψ₁.inv ≫ rA.r :=
  rfl

theorem isoOfIdempotentIntertwine_map {D : Type*} [Category* D] (F : C ⥤ D)
    {A B X Y : C} (rA : Retract A X) (rB : Retract B Y) (ψ₀ ψ₁ : X ≅ Y)
    (hcomm : (rA.r ≫ rA.i) ≫ ψ₁.hom = ψ₀.hom ≫ (rB.r ≫ rB.i)) :
    F.mapIso (isoOfIdempotentIntertwine rA rB ψ₀ ψ₁ hcomm) =
      isoOfIdempotentIntertwine (rA.map F) (rB.map F) (F.mapIso ψ₀) (F.mapIso ψ₁) (by
        simp only [Retract.map_r, Retract.map_i, Functor.mapIso_hom, ← F.map_comp, hcomm]) := by
  apply Iso.ext
  simp only [Functor.mapIso_hom, isoOfIdempotentIntertwine_hom, Retract.map_i, Retract.map_r,
    F.map_comp]

/-- If an isomorphism `iso : X ≅ Y` commutes with the retract idempotents
`rA.r ≫ rA.i` and `rB.r ≫ rB.i`, then it descends to an explicit isomorphism `A ≅ B`. -/
@[expose] def isoOfIdempotentComm {A B X Y : C}
    (rA : Retract A X) (rB : Retract B Y) (iso : X ≅ Y)
    (hcomm : (rA.r ≫ rA.i) ≫ iso.hom = iso.hom ≫ (rB.r ≫ rB.i)) : A ≅ B where
  hom := rA.i ≫ iso.hom ≫ rB.r
  inv := rB.i ≫ iso.inv ≫ rA.r
  hom_inv_id := (isoOfIdempotentIntertwine rA rB iso iso hcomm).hom_inv_id
  inv_hom_id := (isoOfIdempotentIntertwine rA rB iso iso hcomm).inv_hom_id

theorem isoOfIdempotentComm_hom {A B X Y : C}
    (rA : Retract A X) (rB : Retract B Y) (iso : X ≅ Y)
    (hcomm : (rA.r ≫ rA.i) ≫ iso.hom = iso.hom ≫ (rB.r ≫ rB.i)) :
    (isoOfIdempotentComm rA rB iso hcomm).hom = rA.i ≫ iso.hom ≫ rB.r :=
  rfl

theorem isoOfIdempotentComm_inv {A B X Y : C}
    (rA : Retract A X) (rB : Retract B Y) (iso : X ≅ Y)
    (hcomm : (rA.r ≫ rA.i) ≫ iso.hom = iso.hom ≫ (rB.r ≫ rB.i)) :
    (isoOfIdempotentComm rA rB iso hcomm).inv = rB.i ≫ iso.inv ≫ rA.r :=
  rfl

theorem isoOfIdempotentComm_comm_inv {A B X Y : C}
    (rA : Retract A X) (rB : Retract B Y) (iso : X ≅ Y)
    (hcomm : (rA.r ≫ rA.i) ≫ iso.hom = iso.hom ≫ (rB.r ≫ rB.i)) :
    (rB.r ≫ rB.i) ≫ iso.inv = iso.inv ≫ (rA.r ≫ rA.i) := by
  calc
    (rB.r ≫ rB.i) ≫ iso.inv
        = iso.inv ≫ (iso.hom ≫ (rB.r ≫ rB.i)) ≫ iso.inv := by
          simp only [Iso.inv_hom_id_assoc, Category.assoc]
    _ = iso.inv ≫ ((rA.r ≫ rA.i) ≫ iso.hom) ≫ iso.inv := by rw [← hcomm]
    _ = iso.inv ≫ (rA.r ≫ rA.i) := by
          simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem isoOfIdempotentComm_hom_comp_i {A B X Y : C}
    (rA : Retract A X) (rB : Retract B Y) (iso : X ≅ Y)
    (hcomm : (rA.r ≫ rA.i) ≫ iso.hom = iso.hom ≫ (rB.r ≫ rB.i)) :
    (isoOfIdempotentComm rA rB iso hcomm).hom ≫ rB.i = rA.i ≫ iso.hom := by
  calc
    (rA.i ≫ iso.hom ≫ rB.r) ≫ rB.i
        = rA.i ≫ iso.hom ≫ (rB.r ≫ rB.i) := by simp only [Category.assoc]
    _ = rA.i ≫ (rA.r ≫ rA.i) ≫ iso.hom := by rw [← hcomm]
    _ = (rA.i ≫ rA.r) ≫ rA.i ≫ iso.hom := by simp only [Category.assoc]
    _ = rA.i ≫ iso.hom := by rw [rA.retract, Category.id_comp]

theorem r_comp_isoOfIdempotentComm_hom {A B X Y : C}
    (rA : Retract A X) (rB : Retract B Y) (iso : X ≅ Y)
    (hcomm : (rA.r ≫ rA.i) ≫ iso.hom = iso.hom ≫ (rB.r ≫ rB.i)) :
    rA.r ≫ (isoOfIdempotentComm rA rB iso hcomm).hom = iso.hom ≫ rB.r := by
  calc
    rA.r ≫ (rA.i ≫ iso.hom ≫ rB.r)
        = ((rA.r ≫ rA.i) ≫ iso.hom) ≫ rB.r := by simp only [Category.assoc]
    _ = (iso.hom ≫ (rB.r ≫ rB.i)) ≫ rB.r := by rw [hcomm]
    _ = iso.hom ≫ rB.r ≫ (rB.i ≫ rB.r) := by simp only [Category.assoc]
    _ = iso.hom ≫ rB.r := by rw [rB.retract, Category.comp_id]

/-- Applying any functor commutes with `isoOfIdempotentComm`. -/
theorem isoOfIdempotentComm_map {D : Type*} [Category* D] (F : C ⥤ D)
    {A B X Y : C} (rA : Retract A X) (rB : Retract B Y) (iso : X ≅ Y)
    (hcomm : (rA.r ≫ rA.i) ≫ iso.hom = iso.hom ≫ (rB.r ≫ rB.i)) :
    F.mapIso (isoOfIdempotentComm rA rB iso hcomm) =
      isoOfIdempotentComm (rA.map F) (rB.map F) (F.mapIso iso) (by
        simp only [Retract.map_r, Retract.map_i, Functor.mapIso_hom, ← F.map_comp, hcomm]) := by
  apply Iso.ext
  simp only [Functor.mapIso_hom, isoOfIdempotentComm_hom, Retract.map_i, Retract.map_r,
    F.map_comp]

/-- Descending the identity isomorphism recovers `Iso.refl`. -/
theorem isoOfIdempotentComm_refl {A X : C} (rA : Retract A X) :
    isoOfIdempotentComm rA rA (Iso.refl X) (by simp only [Iso.refl_hom, Category.comp_id,
      Category.id_comp]) = Iso.refl A := by
  apply Iso.ext
  simp only [isoOfIdempotentComm_hom, Iso.refl_hom, Category.id_comp, rA.retract]

/-- Descending an inverse isomorphism yields the inverse descended isomorphism. -/
theorem isoOfIdempotentComm_symm {A B X Y : C}
    (rA : Retract A X) (rB : Retract B Y) (iso : X ≅ Y)
    (hcomm : (rA.r ≫ rA.i) ≫ iso.hom = iso.hom ≫ (rB.r ≫ rB.i)) :
    (isoOfIdempotentComm rA rB iso hcomm).symm =
      isoOfIdempotentComm rB rA iso.symm (isoOfIdempotentComm_comm_inv rA rB iso hcomm) := by
  apply Iso.ext
  rfl

/-- Idempotent-retract descent respects composition of commuting isomorphisms. -/
theorem isoOfIdempotentComm_trans {A B E X Y Z : C}
    (rA : Retract A X) (rB : Retract B Y) (rE : Retract E Z)
    (iso₁ : X ≅ Y) (iso₂ : Y ≅ Z)
    (h₁ : (rA.r ≫ rA.i) ≫ iso₁.hom = iso₁.hom ≫ (rB.r ≫ rB.i))
    (h₂ : (rB.r ≫ rB.i) ≫ iso₂.hom = iso₂.hom ≫ (rE.r ≫ rE.i)) :
    isoOfIdempotentComm rA rB iso₁ h₁ ≪≫ isoOfIdempotentComm rB rE iso₂ h₂ =
      isoOfIdempotentComm rA rE (iso₁ ≪≫ iso₂) (by
        rw [Iso.trans_hom, ← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]) := by
  apply Iso.ext
  simp only [Iso.trans_hom, isoOfIdempotentComm_hom]
  calc
    (rA.i ≫ iso₁.hom ≫ rB.r) ≫ (rB.i ≫ iso₂.hom ≫ rE.r)
        = rA.i ≫ (iso₁.hom ≫ (rB.r ≫ rB.i)) ≫ iso₂.hom ≫ rE.r := by simp only [Category.assoc]
    _ = rA.i ≫ ((rA.r ≫ rA.i) ≫ iso₁.hom) ≫ iso₂.hom ≫ rE.r := by rw [← h₁]
    _ = (rA.i ≫ rA.r) ≫ rA.i ≫ (iso₁.hom ≫ iso₂.hom) ≫ rE.r := by simp only [Category.assoc]
    _ = rA.i ≫ (iso₁.hom ≫ iso₂.hom) ≫ rE.r := by rw [rA.retract, Category.id_comp]

/-- Naturality of idempotent-retract descent with respect to morphisms commuting with
the retract idempotents. -/
theorem isoOfIdempotentComm_natural {A B A' B' X Y X' Y' : C}
    (rA : Retract A X) (rB : Retract B Y) (rA' : Retract A' X') (rB' : Retract B' Y')
    (iso : X ≅ Y) (iso' : X' ≅ Y')
    (hcomm : (rA.r ≫ rA.i) ≫ iso.hom = iso.hom ≫ (rB.r ≫ rB.i))
    (hcomm' : (rA'.r ≫ rA'.i) ≫ iso'.hom = iso'.hom ≫ (rB'.r ≫ rB'.i))
    (f : X ⟶ X') (g : Y ⟶ Y')
    (hf : (rA.r ≫ rA.i) ≫ f = f ≫ (rA'.r ≫ rA'.i))
    (hsq : f ≫ iso'.hom = iso.hom ≫ g) :
    (rA.i ≫ f ≫ rA'.r) ≫ (isoOfIdempotentComm rA' rB' iso' hcomm').hom =
      (isoOfIdempotentComm rA rB iso hcomm).hom ≫ (rB.i ≫ g ≫ rB'.r) := by
  simp only [isoOfIdempotentComm_hom]
  calc
    (rA.i ≫ f ≫ rA'.r) ≫ (rA'.i ≫ iso'.hom ≫ rB'.r)
        = rA.i ≫ (f ≫ (rA'.r ≫ rA'.i)) ≫ iso'.hom ≫ rB'.r := by simp only [Category.assoc]
    _ = rA.i ≫ ((rA.r ≫ rA.i) ≫ f) ≫ iso'.hom ≫ rB'.r := by rw [← hf]
    _ = (rA.i ≫ rA.r) ≫ rA.i ≫ (f ≫ iso'.hom) ≫ rB'.r := by simp only [Category.assoc]
    _ = (rA.i ≫ rA.r) ≫ rA.i ≫ (iso.hom ≫ g) ≫ rB'.r := by rw [hsq]
    _ = rA.i ≫ ((rA.r ≫ rA.i) ≫ iso.hom) ≫ g ≫ rB'.r := by simp only [Category.assoc]
    _ = rA.i ≫ (iso.hom ≫ (rB.r ≫ rB.i)) ≫ g ≫ rB'.r := by rw [hcomm]
    _ = (rA.i ≫ iso.hom ≫ rB.r) ≫ (rB.i ≫ g ≫ rB'.r) := by simp only [Category.assoc]

/-- Naturality of idempotent-retract descent along any natural transformation of functors. -/
theorem isoOfIdempotentComm_natTrans {D : Type*} [Category* D] {F G : C ⥤ D} (η : F ⟶ G)
    {A B X Y : C} (rA : Retract A X) (rB : Retract B Y) (iso : X ≅ Y)
    (hcomm : (rA.r ≫ rA.i) ≫ iso.hom = iso.hom ≫ (rB.r ≫ rB.i)) :
    η.app A ≫ (isoOfIdempotentComm (rA.map G) (rB.map G) (G.mapIso iso) (by
        simp only [Retract.map_r, Retract.map_i, Functor.mapIso_hom, ← G.map_comp, hcomm])).hom =
      (isoOfIdempotentComm (rA.map F) (rB.map F) (F.mapIso iso) (by
        simp only [Retract.map_r, Retract.map_i, Functor.mapIso_hom, ← F.map_comp, hcomm])).hom ≫
        η.app B := by
  rw [← isoOfIdempotentComm_map F rA rB iso hcomm, ← isoOfIdempotentComm_map G rA rB iso hcomm]
  exact (η.naturality (isoOfIdempotentComm rA rB iso hcomm).hom).symm

end IdempotentDescent

end CategoryTheory.Retract

/-! ### Strict morphisms of labelled systems and idempotent enlargement -/

namespace Masullo.Foundations.PrismaticSite

open CategoryTheory Limits Opposite DerivedCategory AlgebraicTopology TauCeti
open Masullo.ADII Masullo.ADII.Scholze ToricNerve
open Masullo.Complete.BettiLattices FiniteAffines
open Masullo.Foundations.ChartSite ChartSite.NormalizedLimit PointResolution
open Masullo.Foundations.PrismaticSite.CoherentLimit
open scoped Simplicial NormedField Valued

attribute [local instance] HasDerivedCategory.standard

local notation "SmoothZ" => smoothZ.FullSubcategory
local notation "S" => Polynomial ℤ
local notation "red(" R ")" => R ⧸ Ideal.span {algebraMap S R h}

namespace PeriodLabels

/-- A strict label-compatible morphism between simultaneous labelled presentations
over the same poset `I`. -/
structure SystemHom {I : Type} [PartialOrder I] (P Q : System I) where
  map : ∀ i, (P.B i).A ⟶ (Q.B i).A
  naturality : ∀ {i j : I} (f : i ⟶ j), P.map f ≫ map j = map i ≫ Q.map f
  label : ∀ i, Fin (P.B i).l → Fin (Q.B i).l
  label_naturality : ∀ {i j : I} (f : i ⟶ j) (a : Fin (P.B i).l),
    label j (P.label f a) = Q.label f (label i a)
  value : ∀ (i : I) (a : Fin (P.B i).l),
    (map i).hom.hom ((P.B i).φ (Ideal.Quotient.mk _ ((P.B i).V.ε (MvPolynomial.X a)))) =
      (Q.B i).φ (Ideal.Quotient.mk _ ((Q.B i).V.ε (MvPolynomial.X (label i a))))

namespace SystemHom

section Basic

variable {I : Type} [PartialOrder I]

@[ext]
theorem ext {P Q : System I} {φ ψ : SystemHom P Q}
    (hmap : φ.map = ψ.map) (hlabel : φ.label = ψ.label) : φ = ψ := by
  cases φ
  cases ψ
  cases hmap
  cases hlabel
  rfl

/-- The underlying natural transformation of smooth ring diagrams. -/
@[expose] def rings {P Q : System I} (φ : SystemHom P Q) : P.rings ⟶ Q.rings where
  app := φ.map
  naturality _ _ f := φ.naturality f

/-- The identity morphism of a labelled system. -/
@[expose] def id (P : System I) : SystemHom P P where
  map _ := 𝟙 _
  naturality f := by rw [Category.comp_id, Category.id_comp]
  label _ := _root_.id
  label_naturality _ _ := rfl
  value _ _ := rfl

/-- Composition of strict morphisms of labelled systems. -/
@[expose] def comp {P Q R : System I} (φ : SystemHom P Q) (ψ : SystemHom Q R) :
    SystemHom P R where
  map i := φ.map i ≫ ψ.map i
  naturality f := by
    rw [← Category.assoc, φ.naturality f, Category.assoc, ψ.naturality f, Category.assoc]
  label i := ψ.label i ∘ φ.label i
  label_naturality f a := by
    simp only [Function.comp_apply, φ.label_naturality f a, ψ.label_naturality f]
  value i a := by
    change (ψ.map i).hom.hom ((φ.map i).hom.hom _) = _
    rw [φ.value i a, ψ.value i (φ.label i a)]
    rfl

theorem id_rings (P : System I) : (SystemHom.id P).rings = 𝟙 P.rings := rfl

theorem comp_rings {P Q R : System I} (φ : SystemHom P Q) (ψ : SystemHom Q R) :
    (φ.comp ψ).rings = φ.rings ≫ ψ.rings := rfl

theorem id_comp {P Q : System I} (φ : SystemHom P Q) : (SystemHom.id P).comp φ = φ := by
  apply ext
  · funext i
    exact Category.id_comp _
  · rfl

theorem comp_id {P Q : System I} (φ : SystemHom P Q) : φ.comp (SystemHom.id Q) = φ := by
  apply ext
  · funext i
    exact Category.comp_id _
  · rfl

theorem comp_assoc {P Q R T : System I} (φ : SystemHom P Q) (ψ : SystemHom Q R)
    (χ : SystemHom R T) : (φ.comp ψ).comp χ = φ.comp (ψ.comp χ) := by
  apply ext
  · funext i
    exact Category.assoc _ _ _
  · rfl

/-- Special-fibre compatibility in the form required by `ToricNerve.substitution`. -/
theorem compatible {P Q : System I} (φ : SystemHom P Q) (i : I) (a : Fin (P.B i).l) :
    ((Q.B i).φ.symm.toRingHom.comp ((φ.map i).hom.hom.comp (P.B i).φ.toRingHom))
      (Ideal.Quotient.mk _ ((P.B i).V.ε (MvPolynomial.X a))) =
      Ideal.Quotient.mk _ ((Q.B i).V.ε (MvPolynomial.X (φ.label i a))) :=
  (congrArg (Q.B i).φ.symm (φ.value i a)).trans ((Q.B i).φ.symm_apply_apply _)

end Basic

/-! ### The paired `I × Fin 2` arrow system for a `SystemHom` -/

section Arrow

variable {I : Type} [PartialOrder I]

/-- The slice inclusion `i ↦ (i, 0)` into the poset category `I × Fin 2`. -/
@[expose] def arrowInl₀ : @Functor I (Preorder.smallCategory I) (I × Fin 2)
    (Preorder.smallCategory (I × Fin 2)) :=
  Monotone.functor (f := fun i : I => (i, (0 : Fin 2))) (fun _ _ h => ⟨h, le_refl _⟩)

/-- The slice inclusion `i ↦ (i, 1)` into the poset category `I × Fin 2`. -/
@[expose] def arrowInl₁ : @Functor I (Preorder.smallCategory I) (I × Fin 2)
    (Preorder.smallCategory (I × Fin 2)) :=
  Monotone.functor (f := fun i : I => (i, (1 : Fin 2))) (fun _ _ h => ⟨h, le_refl _⟩)

/-- The canonical natural transformation `(i, 0) ⟶ (i, 1)` in the poset category `I × Fin 2`. -/
@[expose] def arrowNat : @NatTrans I (Preorder.smallCategory I) (I × Fin 2)
    (Preorder.smallCategory (I × Fin 2)) arrowInl₀ arrowInl₁ :=
  @NatTrans.mk I (Preorder.smallCategory I) (I × Fin 2)
    (Preorder.smallCategory (I × Fin 2)) arrowInl₀ arrowInl₁
    (fun i => @homOfLE (I × Fin 2) _ _ _ ⟨le_refl i, Fin.zero_le (1 : Fin 2)⟩)
    (fun _ _ _ => rfl)

/-- Underlying period basis at each vertex of `I × Fin 2`. -/
@[expose] def arrowBasis {P Q : System I} (x : I × Fin 2) : PeriodBasis :=
  match x.2 with
  | ⟨0, _⟩ => P.B x.1
  | ⟨1, _⟩ => Q.B x.1

/-- Transition morphism in the paired `I × Fin 2` arrow system. -/
@[expose] def arrowMap {P Q : System I} (φ : SystemHom P Q) {x y : I × Fin 2}
    (f : @Quiver.Hom (I × Fin 2) (Preorder.smallCategory (I × Fin 2)).toQuiver x y) :
    (arrowBasis (P := P) (Q := Q) x).A ⟶ (arrowBasis (P := P) (Q := Q) y).A :=
  match x, y, f with
  | (i, ⟨0, _⟩), (j, ⟨0, _⟩), f => P.map (homOfLE (@leOfHom (I × Fin 2) _ (i, 0) (j, 0) f).1)
  | (i, ⟨1, _⟩), (j, ⟨1, _⟩), f => Q.map (homOfLE (@leOfHom (I × Fin 2) _ (i, 1) (j, 1) f).1)
  | (i, ⟨0, _⟩), (j, ⟨1, _⟩), f =>
      φ.map i ≫ Q.map (homOfLE (@leOfHom (I × Fin 2) _ (i, 0) (j, 1) f).1)
  | (i, ⟨1, _⟩), (j, ⟨0, _⟩), f =>
      False.elim (not_le_of_gt (by decide : (0 : Fin 2) < 1)
        (@leOfHom (I × Fin 2) _ (i, 1) (j, 0) f).2)

/-- Label transition map in the paired `I × Fin 2` arrow system. -/
@[expose] def arrowLabel {P Q : System I} (φ : SystemHom P Q) {x y : I × Fin 2}
    (f : @Quiver.Hom (I × Fin 2) (Preorder.smallCategory (I × Fin 2)).toQuiver x y) :
    Fin (arrowBasis (P := P) (Q := Q) x).l → Fin (arrowBasis (P := P) (Q := Q) y).l :=
  match x, y, f with
  | (i, ⟨0, _⟩), (j, ⟨0, _⟩), f => P.label (homOfLE (@leOfHom (I × Fin 2) _ (i, 0) (j, 0) f).1)
  | (i, ⟨1, _⟩), (j, ⟨1, _⟩), f => Q.label (homOfLE (@leOfHom (I × Fin 2) _ (i, 1) (j, 1) f).1)
  | (i, ⟨0, _⟩), (j, ⟨1, _⟩), f =>
      Q.label (homOfLE (@leOfHom (I × Fin 2) _ (i, 0) (j, 1) f).1) ∘ φ.label i
  | (i, ⟨1, _⟩), (j, ⟨0, _⟩), f =>
      False.elim (not_le_of_gt (by decide : (0 : Fin 2) < 1)
        (@leOfHom (I × Fin 2) _ (i, 1) (j, 0) f).2)

/-- Assemble a strict morphism `φ : SystemHom P Q` into a single simultaneous
labelled system over `I × Fin 2`, with `P` at `0`, `Q` at `1`, and `φ` along
the cross arrows `(i, 0) ⟶ (j, 1)`. -/
@[expose] def arrowSystem {P Q : System I} (φ : SystemHom P Q) : System (I × Fin 2) where
  B := arrowBasis (P := P) (Q := Q)
  map := arrowMap φ
  map_id := by
    rintro ⟨i, a⟩
    rcases a with ⟨_ | _ | n, ha⟩
    · exact P.map_id i
    · exact Q.map_id i
    · exact absurd ha (by omega)
  map_comp := by
    rintro ⟨i, a⟩ ⟨j, b⟩ ⟨k, d⟩ f g
    rcases a with ⟨_ | _ | na, ha⟩
    · rcases b with ⟨_ | _ | nb, hb⟩
      · rcases d with ⟨_ | _ | nd, hd⟩
        · exact P.map_comp (homOfLE (@leOfHom (I × Fin 2) _ _ _ f).1)
            (homOfLE (@leOfHom (I × Fin 2) _ _ _ g).1)
        · dsimp only [arrowBasis, arrowMap]
          erw [← Category.assoc, φ.naturality (homOfLE (@leOfHom (I × Fin 2) _ _ _ f).1),
            Category.assoc, ← Q.map_comp (homOfLE (@leOfHom (I × Fin 2) _ _ _ f).1)
              (homOfLE (@leOfHom (I × Fin 2) _ _ _ g).1)]
          rfl
        · exact absurd hd (by omega)
      · rcases d with ⟨_ | _ | nd, hd⟩
        · exact False.elim (not_le_of_gt (by decide : (0 : Fin 2) < 1)
            (@leOfHom (I × Fin 2) _ _ _ g).2)
        · dsimp only [arrowBasis, arrowMap]
          erw [Category.assoc, ← Q.map_comp (homOfLE (@leOfHom (I × Fin 2) _ _ _ f).1)
            (homOfLE (@leOfHom (I × Fin 2) _ _ _ g).1)]
          rfl
        · exact absurd hd (by omega)
      · exact absurd hb (by omega)
    · rcases b with ⟨_ | _ | nb, hb⟩
      · exact False.elim (not_le_of_gt (by decide : (0 : Fin 2) < 1)
          (@leOfHom (I × Fin 2) _ _ _ f).2)
      · rcases d with ⟨_ | _ | nd, hd⟩
        · exact False.elim (not_le_of_gt (by decide : (0 : Fin 2) < 1)
            (@leOfHom (I × Fin 2) _ _ _ g).2)
        · exact Q.map_comp (homOfLE (@leOfHom (I × Fin 2) _ _ _ f).1)
            (homOfLE (@leOfHom (I × Fin 2) _ _ _ g).1)
        · exact absurd hd (by omega)
      · exact absurd hb (by omega)
    · exact absurd ha (by omega)
  label := arrowLabel φ
  label_id := by
    rintro ⟨i, a⟩
    rcases a with ⟨_ | _ | n, ha⟩
    · exact P.label_id i
    · exact Q.label_id i
    · exact absurd ha (by omega)
  label_comp := by
    rintro ⟨i, a⟩ ⟨j, b⟩ ⟨k, d⟩ f g
    rcases a with ⟨_ | _ | na, ha⟩
    · rcases b with ⟨_ | _ | nb, hb⟩
      · rcases d with ⟨_ | _ | nd, hd⟩
        · exact P.label_comp (homOfLE (@leOfHom (I × Fin 2) _ _ _ f).1)
            (homOfLE (@leOfHom (I × Fin 2) _ _ _ g).1)
        · funext t
          change Q.label (homOfLE (le_trans (@leOfHom (I × Fin 2) _ _ _ f).1
            (@leOfHom (I × Fin 2) _ _ _ g).1)) (φ.label i t) =
            Q.label (homOfLE (@leOfHom (I × Fin 2) _ _ _ g).1)
              (φ.label j (P.label (homOfLE (@leOfHom (I × Fin 2) _ _ _ f).1) t))
          rw [φ.label_naturality (homOfLE (@leOfHom (I × Fin 2) _ _ _ f).1) t]
          exact congrFun (Q.label_comp (homOfLE (@leOfHom (I × Fin 2) _ _ _ f).1)
            (homOfLE (@leOfHom (I × Fin 2) _ _ _ g).1)) (φ.label i t)
        · exact absurd hd (by omega)
      · rcases d with ⟨_ | _ | nd, hd⟩
        · exact False.elim (not_le_of_gt (by decide : (0 : Fin 2) < 1)
            (@leOfHom (I × Fin 2) _ _ _ g).2)
        · dsimp only [arrowLabel]
          funext t
          exact congrFun (Q.label_comp (homOfLE (@leOfHom (I × Fin 2) _ _ _ f).1)
            (homOfLE (@leOfHom (I × Fin 2) _ _ _ g).1)) (φ.label i t)
        · exact absurd hd (by omega)
      · exact absurd hb (by omega)
    · rcases b with ⟨_ | _ | nb, hb⟩
      · exact False.elim (not_le_of_gt (by decide : (0 : Fin 2) < 1)
          (@leOfHom (I × Fin 2) _ _ _ f).2)
      · rcases d with ⟨_ | _ | nd, hd⟩
        · exact False.elim (not_le_of_gt (by decide : (0 : Fin 2) < 1)
            (@leOfHom (I × Fin 2) _ _ _ g).2)
        · exact Q.label_comp (homOfLE (@leOfHom (I × Fin 2) _ _ _ f).1)
            (homOfLE (@leOfHom (I × Fin 2) _ _ _ g).1)
        · exact absurd hd (by omega)
      · exact absurd hb (by omega)
    · exact absurd ha (by omega)
  value := by
    rintro ⟨i, a⟩ ⟨j, b⟩ f t
    rcases a with ⟨_ | _ | na, ha⟩
    · rcases b with ⟨_ | _ | nb, hb⟩
      · exact P.value (homOfLE (@leOfHom (I × Fin 2) _ _ _ f).1) t
      · dsimp only [arrowBasis, arrowMap, arrowLabel, Function.comp_apply]
        change (Q.map (homOfLE (@leOfHom (I × Fin 2) _ _ _ f).1)).hom.hom
          ((φ.map i).hom.hom ((P.B i).φ (Ideal.Quotient.mk _ ((P.B i).V.ε (MvPolynomial.X t))))) =
          (Q.B j).φ (Ideal.Quotient.mk _
            ((Q.B j).V.ε (MvPolynomial.X (Q.label (homOfLE (@leOfHom (I × Fin 2) _ _ _ f).1)
              (φ.label i t)))))
        rw [φ.value i t, Q.value (homOfLE (@leOfHom (I × Fin 2) _ _ _ f).1) (φ.label i t)]
      · exact absurd hb (by omega)
    · rcases b with ⟨_ | _ | nb, hb⟩
      · exact False.elim (not_le_of_gt (by decide : (0 : Fin 2) < 1)
          (@leOfHom (I × Fin 2) _ _ _ f).2)
      · exact Q.value (homOfLE (@leOfHom (I × Fin 2) _ _ _ f).1) t
      · exact absurd hb (by omega)
    · exact absurd ha (by omega)

theorem arrowSystem_B_zero {P Q : System I} (φ : SystemHom P Q) (i : I) :
    φ.arrowSystem.B (i, 0) = P.B i := rfl

theorem arrowSystem_B_one {P Q : System I} (φ : SystemHom P Q) (i : I) :
    φ.arrowSystem.B (i, 1) = Q.B i := rfl

theorem arrowSystem_map_zero {P Q : System I} (φ : SystemHom P Q) {i j : I} (f : i ⟶ j) :
    φ.arrowSystem.map (@homOfLE (I × Fin 2) _ (i, 0) (j, 0) ⟨leOfHom f, le_refl 0⟩) =
      P.map f := rfl

theorem arrowSystem_map_one {P Q : System I} (φ : SystemHom P Q) {i j : I} (f : i ⟶ j) :
    φ.arrowSystem.map (@homOfLE (I × Fin 2) _ (i, 1) (j, 1) ⟨leOfHom f, le_refl 1⟩) =
      Q.map f := rfl

theorem arrowSystem_map_cross {P Q : System I} (φ : SystemHom P Q) (i : I) :
    φ.arrowSystem.map (@homOfLE (I × Fin 2) _ (i, 0) (i, 1) ⟨le_refl i, Fin.zero_le 1⟩) =
      φ.map i := by
  change φ.map i ≫ Q.map (𝟙 i) = φ.map i
  rw [Q.map_id i, Category.comp_id]

theorem arrowSystem_label_zero {P Q : System I} (φ : SystemHom P Q) {i j : I} (f : i ⟶ j) :
    φ.arrowSystem.label (@homOfLE (I × Fin 2) _ (i, 0) (j, 0) ⟨leOfHom f, le_refl 0⟩) =
      P.label f := rfl

theorem arrowSystem_label_one {P Q : System I} (φ : SystemHom P Q) {i j : I} (f : i ⟶ j) :
    φ.arrowSystem.label (@homOfLE (I × Fin 2) _ (i, 1) (j, 1) ⟨leOfHom f, le_refl 1⟩) =
      Q.label f := rfl

theorem arrowSystem_label_cross {P Q : System I} (φ : SystemHom P Q) (i : I) :
    φ.arrowSystem.label (@homOfLE (I × Fin 2) _ (i, 0) (i, 1) ⟨le_refl i, Fin.zero_le 1⟩) =
      φ.label i := by
  change Q.label (𝟙 i) ∘ φ.label i = φ.label i
  rw [Q.label_id i, Function.id_comp]

theorem arrowSystem_rings_comp_inl₀ {P Q : System I} (φ : SystemHom P Q) :
    @Functor.comp I _ (I × Fin 2) (Preorder.smallCategory (I × Fin 2)) SmoothZ _
      arrowInl₀ φ.arrowSystem.rings = P.rings := rfl

theorem arrowSystem_rings_comp_inl₁ {P Q : System I} (φ : SystemHom P Q) :
    @Functor.comp I _ (I × Fin 2) (Preorder.smallCategory (I × Fin 2)) SmoothZ _
      arrowInl₁ φ.arrowSystem.rings = Q.rings := rfl

theorem arrowSystem_rings_whisker {P Q : System I} (φ : SystemHom P Q) :
    @Functor.whiskerRight I _ (I × Fin 2) (Preorder.smallCategory (I × Fin 2)) SmoothZ _
      arrowInl₀ arrowInl₁ arrowNat φ.arrowSystem.rings = φ.rings := by
  apply NatTrans.ext
  funext i
  exact φ.arrowSystem_map_cross i

end Arrow

end SystemHom

/-! ### Finite `e`-image label enlargement -/

section IdempotentEnlargement

section LiftRetract
variable {I : Type} [PartialOrder I] {C : Type*} [Category* C] (D : I ⥤ C)
  (X : I → C) (e : ∀ i, Retract (D.obj i) (X i))

open Classical in
private def liftMapIdem {i j : I} (f : i ⟶ j) : X i ⟶ X j :=
  if h : i = j then eqToHom (congrArg X h) else (e i).r ≫ D.map f ≫ (e j).i

private theorem liftMapIdem_diagonal {i : I} (f : i ⟶ i) : liftMapIdem D X e f = 𝟙 _ := by
  simp only [liftMapIdem, dite_eq_left rfl, eqToHom_refl]

private theorem liftMapIdem_comp {i j k : I} (f : i ⟶ j) (g : j ⟶ k) :
    liftMapIdem D X e (f ≫ g) = liftMapIdem D X e f ≫ liftMapIdem D X e g := by
  by_cases h : i = j
  · subst j
    rw [liftMapIdem_diagonal, Category.id_comp, Subsingleton.elim (f ≫ g) g]
  by_cases t : j = k
  · subst k
    rw [liftMapIdem_diagonal D X e g, Category.comp_id, Subsingleton.elim (f ≫ g) f]
  have u : i ≠ k := fun r => h (le_antisymm (leOfHom f) (r.symm ▸ leOfHom g))
  simp only [liftMapIdem, dite_eq_right h, dite_eq_right t, dite_eq_right u, D.map_comp,
    Category.assoc, (e j).retract_assoc]

private def liftIdem : I ⥤ C where
  obj := X
  map := liftMapIdem D X e
  map_id _ := liftMapIdem_diagonal D X e _
  map_comp := liftMapIdem_comp D X e

private def retractIdem : Retract D (liftIdem D X e) where
  i :=
    { app i := (e i).i
      naturality i j f := by
        change D.map f ≫ (e j).i = (e i).i ≫ liftMapIdem D X e f
        by_cases h : i = j
        · subst j
          rw [Subsingleton.elim f (𝟙 i), D.map_id, liftMapIdem_diagonal, Category.id_comp,
            Category.comp_id]
        simp only [liftMapIdem, dite_eq_right h, (e i).retract_assoc] }
  r :=
    { app i := (e i).r
      naturality i j f := by
        change liftMapIdem D X e f ≫ (e j).r = (e i).r ≫ D.map f
        by_cases h : i = j
        · subst j
          rw [Subsingleton.elim f (𝟙 i), D.map_id, liftMapIdem_diagonal, Category.id_comp,
            Category.comp_id]
        simp only [liftMapIdem, dite_eq_right h, Category.assoc, (e j).retract, Category.comp_id] }
  retract := NatTrans.ext (funext fun i => (e i).retract)

end LiftRetract

section TaggedOrigins

variable {I : Type} [PartialOrder I] [Finite I] (B : I → PeriodBasis)

private def idemOrigins (j : I) := Bool × Σ i : Set.Iic j, Fin (B i).l

private local instance finiteIdemOrigins (j : I) : Finite (idemOrigins B j) :=
  inferInstanceAs (Finite (Bool × Σ i : Set.Iic j, Fin (B i).l))

private def forwardIdem {i j : I} (f : i ⟶ j) : idemOrigins B i → idemOrigins B j :=
  fun x => (x.1, ⟨⟨x.2.1.val, le_trans x.2.1.property (leOfHom f)⟩, x.2.2⟩)

private def tagTrue {j : I} (x : idemOrigins B j) : idemOrigins B j :=
  (true, x.2)

private def codesIdem (j : I) := Finite.equivFin (idemOrigins B j)

local notation "m(" j ")" => Nat.card (idemOrigins B j)
local notation "l(" j ")" => PeriodBasis.l (B j)

private def originIdem (j : I) : Fin (m(j) + l(j)) → idemOrigins B j :=
  Fin.append (codesIdem B j).symm (fun a => (false, ⟨⟨j, le_rfl⟩, a⟩))

private def embedIdem (j : I) (x : idemOrigins B j) : Fin (m(j) + l(j)) :=
  Fin.castAdd _ (codesIdem B j x)

private theorem originIdem_embedIdem (j : I) (x : idemOrigins B j) :
    originIdem B j (embedIdem B j x) = x := by
  erw [originIdem, embedIdem, Fin.append_left, Equiv.symm_apply_apply]

open Classical in
private def moveIdem {i j : I} (f : i ⟶ j) : Fin (m(i) + l(i)) → Fin (m(j) + l(j)) :=
  if h : i = j then Fin.cast (congrArg (fun x => m(x) + l(x)) h)
  else embedIdem B j ∘ forwardIdem B f ∘ originIdem B i

private theorem moveIdem_self {i : I} (f : i ⟶ i) : moveIdem B f = _root_.id := by
  rw [moveIdem, dite_eq_left rfl]
  rfl

private theorem moveIdem_origin {i j : I} (f : i ⟶ j) (x : Fin (m(i) + l(i))) :
    originIdem B j (moveIdem B f x) = forwardIdem B f (originIdem B i x) := by
  by_cases h : i = j
  · subst j
    rw [moveIdem_self]
    rfl
  rw [moveIdem, dite_eq_right h, Function.comp_apply, originIdem_embedIdem]
  rfl

private theorem moveIdem_comp {i j k : I} (f : i ⟶ j) (g : j ⟶ k) :
    moveIdem B (f ≫ g) = moveIdem B g ∘ moveIdem B f := by
  by_cases h : j = k
  · subst k
    rw [moveIdem_self B g, Function.id_comp, Subsingleton.elim (f ≫ g) f]
  have h' : i ≠ k := fun r => h (le_antisymm (leOfHom g) (r ▸ leOfHom f))
  funext x
  have step {a b : I} (u : a ⟶ b) (hu : a ≠ b) :
      moveIdem B u = embedIdem B b ∘ forwardIdem B u ∘ originIdem B a := by
    rw [moveIdem, dite_eq_right hu]
  rw [Function.comp_apply, step g h, Function.comp_apply, Function.comp_apply,
    moveIdem_origin, step (f ≫ g) h']
  rfl

private def idemLabel (j : I) : Fin (m(j) + l(j)) → Fin (m(j) + l(j)) :=
  fun a => embedIdem B j (tagTrue B (originIdem B j a))

private theorem idemLabel_idem (j : I) : idemLabel B j ∘ idemLabel B j = idemLabel B j := by
  funext a
  simp only [Function.comp_apply, idemLabel, originIdem_embedIdem]
  rfl

private theorem idemLabel_naturality {i j : I} (f : i ⟶ j) (a : Fin (m(i) + l(i))) :
    idemLabel B j (moveIdem B f a) = moveIdem B f (idemLabel B i a) := by
  by_cases h : i = j
  · subst j
    rw [moveIdem_self]
    rfl
  rw [moveIdem, dite_eq_right h]
  simp only [idemLabel, Function.comp_apply, originIdem_embedIdem]
  rfl

variable (D : I ⥤ SmoothZ) (e : (i : I) → Retract (D.obj i) (B i).A)
local notation "L" => liftIdem D (fun i => PeriodBasis.A (B i)) e

private def idemNat : (L) ⟶ (L) :=
  (retractIdem D (fun i => (B i).A) e).r ≫ (retractIdem D (fun i => (B i).A) e).i

private def baseVal (j : I) (y : Σ i : Set.Iic j, Fin (B i).l) : (B j).A.obj :=
  ((L).map (homOfLE y.1.property)).hom.hom
    ((B y.1).φ (Ideal.Quotient.mk _ ((B y.1).V.ε (MvPolynomial.X y.2))))

private theorem baseVal_forward {i j : I} (f : i ⟶ j) (y : Σ a : Set.Iic i, Fin (B a).l) :
    ((L).map f).hom.hom (baseVal B D e i y) =
      baseVal B D e j ⟨⟨y.1.val, le_trans y.1.property (leOfHom f)⟩, y.2⟩ := by
  have eq := (L).map_comp (homOfLE y.1.property) f
  exact congrArg (fun a : (L).obj y.1.val ⟶ (L).obj j => a.hom.hom
    ((B y.1).φ (Ideal.Quotient.mk _ ((B y.1).V.ε (MvPolynomial.X y.2))))) eq.symm

private def valIdem (j : I) (x : idemOrigins B j) : (B j).A.obj :=
  match x.1 with
  | false => baseVal B D e j x.2
  | true => ((idemNat B D e).app j).hom.hom (baseVal B D e j x.2)

private theorem idemNat_comp (j : I) :
    (idemNat B D e).app j ≫ (idemNat B D e).app j = (idemNat B D e).app j := by
  change ((e j).r ≫ (e j).i) ≫ ((e j).r ≫ (e j).i) = (e j).r ≫ (e j).i
  rw [Category.assoc, (e j).retract_assoc]

private theorem valIdem_forward {i j : I} (f : i ⟶ j) (x : idemOrigins B i) :
    ((L).map f).hom.hom (valIdem B D e i x) = valIdem B D e j (forwardIdem B f x) := by
  rcases x with ⟨b, y⟩
  cases b
  · exact baseVal_forward B D e f y
  · change ((L).map f).hom.hom (((idemNat B D e).app i).hom.hom (baseVal B D e i y)) =
      ((idemNat B D e).app j).hom.hom
        (baseVal B D e j ⟨⟨y.1.val, le_trans y.1.property (leOfHom f)⟩, y.2⟩)
    have hnat : ((idemNat B D e).app i ≫ (L).map f).hom.hom (baseVal B D e i y) =
        ((L).map f ≫ (idemNat B D e).app j).hom.hom (baseVal B D e i y) :=
      congrArg (fun u : (B i).A ⟶ (B j).A => u.hom.hom (baseVal B D e i y))
        ((idemNat B D e).naturality f).symm
    change ((idemNat B D e).app i ≫ (L).map f).hom.hom (baseVal B D e i y) = _
    rw [hnat]
    exact congrArg ((idemNat B D e).app j).hom.hom (baseVal_forward B D e f y)

private theorem valIdem_idem (j : I) (x : idemOrigins B j) :
    ((idemNat B D e).app j).hom.hom (valIdem B D e j x) = valIdem B D e j (tagTrue B x) := by
  rcases x with ⟨b, y⟩
  cases b
  · rfl
  · change ((idemNat B D e).app j ≫ (idemNat B D e).app j).hom.hom (baseVal B D e j y) =
      ((idemNat B D e).app j).hom.hom (baseVal B D e j y)
    rw [idemNat_comp B D e j]

private theorem enlargedIdem (j : I) :
    ∃ V : ToricPresentation (m(j) + l(j)) (B j).R, Nonempty (Equations V) ∧
      ∀ a, (B j).φ (Ideal.Quotient.mk _ (V.ε (MvPolynomial.X a))) =
        valIdem B D e j (originIdem B j a) := by
  let y := fun z => (B j).φ.symm (valIdem B D e j ((codesIdem B j).symm z))
  obtain ⟨V, q, hold, hnew⟩ := period_graph_enlargement (B j).q y
  refine ⟨V, q, ?_⟩
  intro a
  refine Fin.addCases (m := m(j)) (n := l(j)) ?_ ?_ a
  · intro i
    erw [hnew, originIdem, Fin.append_left]
    exact (B j).φ.apply_symm_apply _
  · intro i
    erw [hold, originIdem, Fin.append_right]
    have he : (L).map (homOfLE (le_refl j)) = 𝟙 _ := (L).map_id j
    change (B j).φ (Ideal.Quotient.mk _ ((B j).V.ε (MvPolynomial.X i))) =
      ((L).map (homOfLE (le_refl j))).hom.hom
        ((B j).φ (Ideal.Quotient.mk _ ((B j).V.ε (MvPolynomial.X i))))
    erw [he]
    rfl

end TaggedOrigins

section ExistenceWithIdempotent

variable {I : Type} [PartialOrder I] [Finite I] (D : I ⥤ SmoothZ)

private theorem withRetractsIdem (B : I → PeriodBasis) (e₀ : ∀ i, Retract (D.obj i) (B i).A) :
    ∃ P : System I, ∃ r : Retract D P.rings, ∃ e : SystemHom P P,
      e.rings = r.r ≫ r.i ∧ e.comp e = e := by
  choose V q hV using enlargedIdem B D e₀
  let A := liftIdem D (fun i => (B i).A) e₀
  let r := retractIdem D (fun i => (B i).A) e₀
  let B' (i : I) : PeriodBasis := ⟨(B i).A, (B i).R, _, V i, (q i).some, (B i).φ⟩
  let P : System I :=
    { B := B'
      map := @A.map
      map_id := A.map_id
      map_comp := @A.map_comp
      label := @moveIdem _ _ _ B
      label_id := fun i => moveIdem_self B (𝟙 i)
      label_comp := @moveIdem_comp _ _ _ B
      value := by
        intro i j f a
        erw [hV, hV, moveIdem_origin]
        exact valIdem_forward B D e₀ f _ }
  let e : SystemHom P P :=
    { map := fun i => (idemNat B D e₀).app i
      naturality := fun f => (idemNat B D e₀).naturality f
      label := idemLabel B
      label_naturality := fun f a => idemLabel_naturality B f a
      value := by
        intro j a
        erw [hV, hV]
        have h1 : ((idemNat B D e₀).app j).hom.hom (valIdem B D e₀ j (originIdem B j a)) =
            valIdem B D e₀ j (tagTrue B (originIdem B j a)) :=
          valIdem_idem B D e₀ j (originIdem B j a)
        have h2 : originIdem B j (idemLabel B j a) = tagTrue B (originIdem B j a) :=
          originIdem_embedIdem B j _
        rw [h2]
        exact h1 }
  refine ⟨P, r, e, rfl, ?_⟩
  apply SystemHom.ext
  · funext i
    exact idemNat_comp B D e₀ i
  · funext i
    exact idemLabel_idem B i

/-- Paper: Complete I.3.5.3.1, p. 102. Every finite poset diagram of smooth
integral rings is a retract of a simultaneous labelled presentation whose
retract idempotent `r.r ≫ r.i` lifts to a strict idempotent `SystemHom P P`. -/
theorem exists_retract_with_idempotent :
    ∃ P : System I, ∃ r : Retract D P.rings, ∃ e : SystemHom P P,
      e.rings = r.r ≫ r.i ∧ e.comp e = e := by
  choose B r using fun i => periodBasis_retract (D.obj i)
  exact withRetractsIdem D B (fun i => (r i).some)

end ExistenceWithIdempotent

/-- Simultaneous labelled presentations with strict idempotent endomorphism
for every finite affine cover of a smooth scheme. -/
theorem cover_with_idempotent (Y : Descent.smoothSchemes.FullSubcategory) (U : FiniteAffines Y.obj) :
    ∃ P : System U.intersections, ∃ r : Retract (rings Y U) P.rings, ∃ e : SystemHom P P,
      e.rings = r.r ≫ r.i ∧ e.comp e = e :=
  exists_retract_with_idempotent (rings Y U)

end IdempotentEnlargement

/-! ### Strict functoriality of `PeriodLabels.System` constructions on `SystemHom` -/

section Functoriality

section WhiskerHelpers

private theorem whiskerRight_id_eq {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (F : C ⥤ D) (G : D ⥤ E) : Functor.whiskerRight (𝟙 F) G = 𝟙 (F ⋙ G) := by
  apply NatTrans.ext
  funext x
  exact G.map_id (F.obj x)

private theorem whiskerRight_comp_eq {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F₁ F₂ F₃ : C ⥤ D} (α : F₁ ⟶ F₂) (β : F₂ ⟶ F₃) (G : D ⥤ E) :
    Functor.whiskerRight (α ≫ β) G =
      Functor.whiskerRight α G ≫ Functor.whiskerRight β G := by
  apply NatTrans.ext
  funext x
  exact G.map_comp (α.app x) (β.app x)

end WhiskerHelpers

section Charts

variable {I : Type} [PartialOrder I]

private theorem chart_ext_idemp {D E : Chart}
    (f g : PresentationMap D.pres.toAmbient D.pres.J E.pres.toAmbient E.pres.J)
    (h : f.toRingHom = g.toRingHom) : f = g := by
  cases f with
  | mk f _ _ =>
    cases g with
    | mk g _ _ =>
      have hh : f = g := PreLambdaHom.ext (RingHom.congr_fun h)
      subst g
      rfl

private theorem chart_comp_idemp {D E F : Chart} (f : D ⟶ E) (g : E ⟶ F) :
    (f ≫ g).toRingHom = g.toRingHom.comp f.toRingHom := by
  apply RingHom.ext
  intro x
  change (g.toPreLambdaHom.comp f.toPreLambdaHom).toRingHom x = _
  simp only [PreLambdaHom.coe_toRingHom, PreLambdaHom.comp_apply, RingHom.comp_apply]

private theorem chart_id_idemp (D : Chart) :
    (PresentationMap.id D.pres.toAmbient D.pres.J).toRingHom = RingHom.id _ := by
  apply RingHom.ext
  intro x
  change PreLambdaHom.id _ x = x
  rw [PreLambdaHom.coe_id, id_eq]

/-- Strict map of cosimplicial chart diagrams induced by a `SystemHom`. -/
@[expose] def SystemHom.chartsMap {P Q : System I} (φ : SystemHom P Q) : P.charts ⟶ Q.charts where
  app i := ToricNerve.substitution (P.B i).q (Q.B i).q _ (φ.label i) (φ.compatible i)
  naturality i j f := by
    apply NatTrans.ext
    funext m
    apply chart_ext_idemp (D := (cech (P.B i).q).obj m) (E := (cech (Q.B j).q).obj m)
    dsimp only [System.charts, System.substitute, ToricNerve.substitution]
    rw [NatTrans.comp_app, NatTrans.comp_app, chart_comp_idemp, chart_comp_idemp,
      onBlock_map, onBlock_map, onBlock_map, onBlock_map]
    have hr : relabel (φ.label j) m.len ∘ relabel (P.label f) m.len =
        relabel (Q.label f) m.len ∘ relabel (φ.label i) m.len := by
      funext a
      simp only [relabel, Function.comp_apply, Equiv.symm_apply_apply, φ.label_naturality f]
    exact congrArg AlgHom.toRingHom
      ((MvPolynomial.rename_comp_rename _ _).trans
        ((congrArg (MvPolynomial.rename (R := S)) hr).trans
          (MvPolynomial.rename_comp_rename _ _).symm))

theorem SystemHom.chartsMap_id (P : System I) : (SystemHom.id P).chartsMap = 𝟙 P.charts := by
  apply NatTrans.ext
  funext i
  apply NatTrans.ext
  funext m
  apply chart_ext_idemp (D := (cech (P.B i).q).obj m) (E := (cech (P.B i).q).obj m)
  have hr : relabel ((SystemHom.id P).label i) m.len = _root_.id := by
    funext a
    exact finProdFinEquiv.apply_symm_apply a
  change (onBlock (P.B i).q (P.B i).q _ ((SystemHom.id P).label i)
    ((SystemHom.id P).compatible i) m).toRingHom =
      (PresentationMap.id ((cech (P.B i).q).obj m).pres.toAmbient
        ((cech (P.B i).q).obj m).pres.J).toRingHom
  rw [onBlock_map, hr, MvPolynomial.rename_id, chart_id_idemp]
  rfl

theorem SystemHom.chartsMap_comp {P Q R : System I} (φ : SystemHom P Q) (ψ : SystemHom Q R) :
    (φ.comp ψ).chartsMap = φ.chartsMap ≫ ψ.chartsMap := by
  apply NatTrans.ext
  funext i
  apply NatTrans.ext
  funext m
  apply chart_ext_idemp (D := (cech (P.B i).q).obj m) (E := (cech (R.B i).q).obj m)
  have hr : relabel ((φ.comp ψ).label i) m.len =
      relabel (ψ.label i) m.len ∘ relabel (φ.label i) m.len := by
    funext a
    simp only [relabel, SystemHom.comp, Function.comp_apply, Equiv.symm_apply_apply]
  change (onBlock (P.B i).q (R.B i).q _ ((φ.comp ψ).label i)
    ((φ.comp ψ).compatible i) m).toRingHom =
      ((onBlock (P.B i).q (Q.B i).q _ (φ.label i) (φ.compatible i) m) ≫
        (onBlock (Q.B i).q (R.B i).q _ (ψ.label i) (ψ.compatible i) m)).toRingHom
  rw [chart_comp_idemp, onBlock_map, onBlock_map, onBlock_map, hr]
  exact congrArg AlgHom.toRingHom (MvPolynomial.rename_comp_rename _ _).symm

end Charts

section NervesAndRealizations

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) {I : Type} [PartialOrder I]

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic chosenSmallEnvelopes

local notation "b" => QBase.period c
local notation "W" => QBase.ring (QBase.period c)
local notation "Mw" => (ModuleCat W : Type 2)
local notation "A_per" => period p c.C c.ε c.roots

local instance idempNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance idempComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic

/-- Map of cosimplicial period algebras induced by a `SystemHom`. -/
@[expose] def SystemHom.periodNervesMap {P Q : System I} (φ : SystemHom P Q) :
    P.periodNerves c ⟶ Q.periodNerves c :=
  Functor.whiskerRight φ.chartsMap ((Functor.whiskeringRight _ _ _).obj A_per)

theorem SystemHom.periodNervesMap_id (P : System I) :
    (SystemHom.id P).periodNervesMap c = 𝟙 (P.periodNerves c) := by
  dsimp only [SystemHom.periodNervesMap, System.periodNerves]
  rw [SystemHom.chartsMap_id]
  exact whiskerRight_id_eq _ _

theorem SystemHom.periodNervesMap_comp {P Q R : System I} (φ : SystemHom P Q) (ψ : SystemHom Q R) :
    (φ.comp ψ).periodNervesMap c = φ.periodNervesMap c ≫ ψ.periodNervesMap c := by
  dsimp only [SystemHom.periodNervesMap]
  rw [SystemHom.chartsMap_comp]
  exact whiskerRight_comp_eq _ _ _

/-- Pointwise small-envelope nerve substitution at index `i`. -/
@[expose] def SystemHom.smallMapAt {P Q : System I} (φ : SystemHom P Q) (i : I) :
    smallNerve b (P.B i).A (P.presentation c i) ⟶
      smallNerve b (Q.B i).A (Q.presentation c i) :=
  smallNerveSubstitution (t := P.presentation c i) (s := Q.presentation c i)
    (φ.map i) (φ.label i)
    (present_coord_map c (P.B i).q (P.B i).A (P.B i).φ
      (Q.B i).q (Q.B i).φ (φ.map i) (φ.label i) (φ.compatible i))

/-- Pointwise naturality of `blockNerveIso` with respect to a `SystemHom`. -/
theorem SystemHom.blockNerveIso_natural {P Q : System I} (φ : SystemHom P Q) (i : I) :
    (φ.periodNervesMap c).app i ≫ (blockNerveIso c (Q.B i).q (Q.B i).A (Q.B i).φ).hom =
      (blockNerveIso c (P.B i).q (P.B i).A (P.B i).φ).hom ≫ φ.smallMapAt c i :=
  blockNerveIso_substitution c (P.B i).q (P.B i).A (P.B i).φ
    (Q.B i).q (Q.B i).φ (φ.map i) (φ.label i) (φ.compatible i)

theorem SystemHom.smallMapAt_natural {P Q : System I} (φ : SystemHom P Q) {i j : I} (f : i ⟶ j) :
    P.smallMap c f ≫ φ.smallMapAt c j = φ.smallMapAt c i ≫ Q.smallMap c f := by
  apply (Iso.cancel_iso_hom_left (blockNerveIso c (P.B i).q (P.B i).A (P.B i).φ) _ _).mp
  have hP : (P.periodNerves c).map f ≫ (blockNerveIso c (P.B j).q (P.B j).A (P.B j).φ).hom =
      (blockNerveIso c (P.B i).q (P.B i).A (P.B i).φ).hom ≫ P.smallMap c f :=
    blockNerveIso_substitution c (P.B i).q (P.B i).A (P.B i).φ
      (P.B j).q (P.B j).φ (P.map f) (P.label f) (P.compatible f)
  have hQ : (Q.periodNerves c).map f ≫ (blockNerveIso c (Q.B j).q (Q.B j).A (Q.B j).φ).hom =
      (blockNerveIso c (Q.B i).q (Q.B i).A (Q.B i).φ).hom ≫ Q.smallMap c f :=
    blockNerveIso_substitution c (Q.B i).q (Q.B i).A (Q.B i).φ
      (Q.B j).q (Q.B j).φ (Q.map f) (Q.label f) (Q.compatible f)
  have hφi := φ.blockNerveIso_natural c i
  have hφj := φ.blockNerveIso_natural c j
  have hnat := (φ.periodNervesMap c).naturality f
  erw [← Category.assoc, ← hP, Category.assoc, ← hφj, ← Category.assoc, hnat, Category.assoc,
    hQ, ← Category.assoc, hφi, Category.assoc]

theorem SystemHom.smallMapAt_id (P : System I) (i : I) :
    (SystemHom.id P).smallMapAt c i = 𝟙 _ := by
  apply (Iso.cancel_iso_hom_left (blockNerveIso c (P.B i).q (P.B i).A (P.B i).φ) _ _).mp
  have h := (SystemHom.id P).blockNerveIso_natural c i
  have hid : ((SystemHom.id P).periodNervesMap c).app i = 𝟙 _ :=
    congrArg (fun t => t.app i) (SystemHom.periodNervesMap_id c P)
  exact h.symm.trans ((congrArg (· ≫ _) hid).trans ((Category.id_comp _).trans
    (Category.comp_id _).symm))

theorem SystemHom.smallMapAt_comp {P Q R : System I} (φ : SystemHom P Q) (ψ : SystemHom Q R)
    (i : I) : (φ.comp ψ).smallMapAt c i = φ.smallMapAt c i ≫ ψ.smallMapAt c i := by
  apply (Iso.cancel_iso_hom_left (blockNerveIso c (P.B i).q (P.B i).A (P.B i).φ) _ _).mp
  have hcomp : ((φ.comp ψ).periodNervesMap c).app i =
      (φ.periodNervesMap c).app i ≫ (ψ.periodNervesMap c).app i :=
    congrArg (fun t => t.app i) (SystemHom.periodNervesMap_comp c φ ψ)
  erw [← (φ.comp ψ).blockNerveIso_natural c i, hcomp, Category.assoc,
    ψ.blockNerveIso_natural c i, ← Category.assoc, φ.blockNerveIso_natural c i, Category.assoc]

/-- Strict map on the exposed diagram `exactNerves` of cosimplicial small envelopes. -/
@[expose] def SystemHom.exactNervesMap {P Q : System I} (φ : SystemHom P Q) :
    P.exactNerves c ⟶ Q.exactNerves c where
  app := φ.smallMapAt c
  naturality _ _ f := φ.smallMapAt_natural c f

theorem SystemHom.exactNervesMap_id (P : System I) :
    (SystemHom.id P).exactNervesMap c = 𝟙 (P.exactNerves c) := by
  apply NatTrans.ext
  funext i
  exact SystemHom.smallMapAt_id c P i

theorem SystemHom.exactNervesMap_comp {P Q R : System I} (φ : SystemHom P Q) (ψ : SystemHom Q R) :
    (φ.comp ψ).exactNervesMap c = φ.exactNervesMap c ≫ ψ.exactNervesMap c := by
  apply NatTrans.ext
  funext i
  exact SystemHom.smallMapAt_comp c φ ψ i

/-- Exposed block comparison between `periodNerves` and `exactNerves`,
built directly from `blockNerveIso` and `blockNerveIso_substitution`. -/
@[expose] def System.blockNervesIso (P : System I) : P.periodNerves c ≅ P.exactNerves c :=
  NatIso.ofComponents
    (fun i => blockNerveIso c (P.B i).q (P.B i).A (P.B i).φ)
    (fun f => blockNerveIso_substitution c (P.B _).q (P.B _).A (P.B _).φ
      (P.B _).q (P.B _).φ (P.map f) (P.label f) (P.compatible f))

theorem SystemHom.blockNervesIso_natural {P Q : System I} (φ : SystemHom P Q) :
    φ.periodNervesMap c ≫ (Q.blockNervesIso c).hom =
      (P.blockNervesIso c).hom ≫ φ.exactNervesMap c := by
  apply NatTrans.ext
  funext i
  exact φ.blockNerveIso_natural c i

/-- Map on `smallNerves` transported along `nervesIso` (since `smallNerves` and
`nervesIso` are non-`@[expose]` upstream; see `exactNervesMap` and
`blockNervesIso_natural` for the directly exposed `smallNerveSubstitution` comparison). -/
@[expose] def SystemHom.smallNervesMap {P Q : System I} (φ : SystemHom P Q) :
    P.smallNerves c ⟶ Q.smallNerves c :=
  (P.nervesIso c).inv ≫ φ.periodNervesMap c ≫ (Q.nervesIso c).hom

theorem SystemHom.nervesIso_natural {P Q : System I} (φ : SystemHom P Q) :
    φ.periodNervesMap c ≫ (Q.nervesIso c).hom =
      (P.nervesIso c).hom ≫ φ.smallNervesMap c := by
  dsimp only [SystemHom.smallNervesMap]
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

theorem SystemHom.smallNervesMap_id (P : System I) :
    (SystemHom.id P).smallNervesMap c = 𝟙 (P.smallNerves c) := by
  dsimp only [SystemHom.smallNervesMap]
  rw [SystemHom.periodNervesMap_id, Category.id_comp, Iso.inv_hom_id]

theorem SystemHom.smallNervesMap_comp {P Q R : System I} (φ : SystemHom P Q) (ψ : SystemHom Q R) :
    (φ.comp ψ).smallNervesMap c = φ.smallNervesMap c ≫ ψ.smallNervesMap c := by
  simp only [SystemHom.smallNervesMap, SystemHom.periodNervesMap_comp, Category.assoc,
    Iso.hom_inv_id_assoc]

/-- Map of underlying cosimplicial modules of small envelopes. -/
@[expose] def SystemHom.nerveModulesMap {P Q : System I} (φ : SystemHom P Q) :
    P.nerveModules c ⟶ Q.nerveModules c :=
  Functor.whiskerRight (φ.exactNervesMap c) ((Functor.whiskeringRight _ _ _).obj (modules W))

theorem SystemHom.nerveModulesMap_id (P : System I) :
    (SystemHom.id P).nerveModulesMap c = 𝟙 (P.nerveModules c) := by
  dsimp only [SystemHom.nerveModulesMap, System.nerveModules]
  rw [SystemHom.exactNervesMap_id]
  exact whiskerRight_id_eq _ _

theorem SystemHom.nerveModulesMap_comp {P Q R : System I} (φ : SystemHom P Q) (ψ : SystemHom Q R) :
    (φ.comp ψ).nerveModulesMap c = φ.nerveModulesMap c ≫ ψ.nerveModulesMap c := by
  dsimp only [SystemHom.nerveModulesMap]
  rw [SystemHom.exactNervesMap_comp]
  exact whiskerRight_comp_eq _ _ _

/-- Strict map on normalized period cochain complexes induced by a `SystemHom`. -/
@[expose] def SystemHom.normalizedMap {P Q : System I} (φ : SystemHom P Q) :
    P.normalized c ⟶ Q.normalized c :=
  Functor.whiskerRight φ.chartsMap (periodCochains p c.C c.ε c.roots)

theorem SystemHom.normalizedMap_id (P : System I) :
    (SystemHom.id P).normalizedMap c = 𝟙 (P.normalized c) := by
  dsimp only [SystemHom.normalizedMap, System.normalized]
  rw [SystemHom.chartsMap_id]
  exact whiskerRight_id_eq _ _

theorem SystemHom.normalizedMap_comp {P Q R : System I} (φ : SystemHom P Q) (ψ : SystemHom Q R) :
    (φ.comp ψ).normalizedMap c = φ.normalizedMap c ≫ ψ.normalizedMap c := by
  dsimp only [SystemHom.normalizedMap]
  rw [SystemHom.chartsMap_comp]
  exact whiskerRight_comp_eq _ _ _

/-- Strict map on normalized small-envelope cochain complexes. -/
@[expose] def SystemHom.normalizedExactMap {P Q : System I} (φ : SystemHom P Q) :
    P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W ⟶
      Q.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W :=
  Functor.whiskerRight (φ.nerveModulesMap c) (Hab.PeriodNormalization.moduleNormalization W)

theorem SystemHom.normalizedExactMap_id (P : System I) :
    (SystemHom.id P).normalizedExactMap c = 𝟙 _ := by
  dsimp only [SystemHom.normalizedExactMap]
  rw [SystemHom.nerveModulesMap_id]
  exact whiskerRight_id_eq _ _

theorem SystemHom.normalizedExactMap_comp {P Q R : System I} (φ : SystemHom P Q)
    (ψ : SystemHom Q R) :
    (φ.comp ψ).normalizedExactMap c = φ.normalizedExactMap c ≫ ψ.normalizedExactMap c := by
  dsimp only [SystemHom.normalizedExactMap]
  rw [SystemHom.nerveModulesMap_comp]
  exact whiskerRight_comp_eq _ _ _

/-- Exposed normalized block comparison `P.normalized c ≅ P.nerveModules c ⋙ moduleNormalization`. -/
@[expose] def System.normalizedExactIso (P : System I) :
    P.normalized c ≅ P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W :=
  Functor.isoWhiskerRight (P.blockNervesIso c)
    ((Functor.whiskeringRight _ _ _).obj (modules W) ⋙
      Hab.PeriodNormalization.moduleNormalization W)

theorem SystemHom.normalizedExactIso_natural {P Q : System I} (φ : SystemHom P Q) :
    φ.normalizedMap c ≫ (Q.normalizedExactIso c).hom =
      (P.normalizedExactIso c).hom ≫ φ.normalizedExactMap c := by
  let F := (Functor.whiskeringRight SimplexCategory (CommAlgCat.{0} W) (ModuleCat.{0} W)).obj
    (modules W) ⋙ Hab.PeriodNormalization.moduleNormalization W
  change Functor.whiskerRight (φ.periodNervesMap c) F ≫
      Functor.whiskerRight (Q.blockNervesIso c).hom F =
    Functor.whiskerRight (P.blockNervesIso c).hom F ≫
      Functor.whiskerRight (φ.exactNervesMap c) F
  rw [← whiskerRight_comp_eq, ← whiskerRight_comp_eq, φ.blockNervesIso_natural c]

/-- Induced morphism on coherent realizations of normalized period envelopes. -/
@[expose] def SystemHom.periodRealizationMap {P Q : System I} (φ : SystemHom P Q) :
    P.periodRealization c ⟶ Q.periodRealization c :=
  (qRealize W).map (φ.normalizedMap c)

theorem SystemHom.periodRealizationMap_id (P : System I) :
    (SystemHom.id P).periodRealizationMap c = 𝟙 (P.periodRealization c) := by
  dsimp only [SystemHom.periodRealizationMap, System.periodRealization]
  rw [SystemHom.normalizedMap_id, (qRealize W).map_id]

theorem SystemHom.periodRealizationMap_comp {P Q R : System I} (φ : SystemHom P Q)
    (ψ : SystemHom Q R) :
    (φ.comp ψ).periodRealizationMap c =
      φ.periodRealizationMap c ≫ ψ.periodRealizationMap c := by
  dsimp only [SystemHom.periodRealizationMap, System.periodRealization]
  rw [SystemHom.normalizedMap_comp, (qRealize W).map_comp]

/-- Induced morphism on coherent realizations of `smallNerves`. -/
@[expose] def SystemHom.smallRealizationMap {P Q : System I} (φ : SystemHom P Q) :
    P.smallRealization c ⟶ Q.smallRealization c :=
  (qRealize W).map (Functor.whiskerRight (φ.smallNervesMap c)
    ((Functor.whiskeringRight _ _ _).obj (modules W) ⋙
      Hab.PeriodNormalization.moduleNormalization W))

theorem SystemHom.smallRealizationMap_id (P : System I) :
    (SystemHom.id P).smallRealizationMap c = 𝟙 (P.smallRealization c) := by
  dsimp only [SystemHom.smallRealizationMap, System.smallRealization]
  rw [SystemHom.smallNervesMap_id, whiskerRight_id_eq, (qRealize W).map_id]

theorem SystemHom.smallRealizationMap_comp {P Q R : System I} (φ : SystemHom P Q)
    (ψ : SystemHom Q R) :
    (φ.comp ψ).smallRealizationMap c =
      φ.smallRealizationMap c ≫ ψ.smallRealizationMap c := by
  dsimp only [SystemHom.smallRealizationMap, System.smallRealization]
  rw [SystemHom.smallNervesMap_comp, whiskerRight_comp_eq, (qRealize W).map_comp]

/-- Induced morphism on coherent realizations of the exposed `exactNerves`. -/
@[expose] def SystemHom.exactRealizationMap {P Q : System I} (φ : SystemHom P Q) :
    P.exactRealization c ⟶ Q.exactRealization c :=
  (qRealize W).map (φ.normalizedExactMap c)

theorem SystemHom.exactRealizationMap_id (P : System I) :
    (SystemHom.id P).exactRealizationMap c = 𝟙 (P.exactRealization c) := by
  dsimp only [SystemHom.exactRealizationMap, System.exactRealization]
  rw [SystemHom.normalizedExactMap_id, (qRealize W).map_id]

theorem SystemHom.exactRealizationMap_comp {P Q R : System I} (φ : SystemHom P Q)
    (ψ : SystemHom Q R) :
    (φ.comp ψ).exactRealizationMap c =
      φ.exactRealizationMap c ≫ ψ.exactRealizationMap c := by
  dsimp only [SystemHom.exactRealizationMap, System.exactRealization]
  rw [SystemHom.normalizedExactMap_comp, (qRealize W).map_comp]

/-- Exposed block comparison after normalization and realization. -/
@[expose] def System.periodExactRealizationIso (P : System I) :
    P.periodRealization c ≅ P.exactRealization c :=
  (qRealize W).mapIso (P.normalizedExactIso c)

theorem SystemHom.periodExactRealizationIso_natural {P Q : System I} (φ : SystemHom P Q) :
    φ.periodRealizationMap c ≫ (Q.periodExactRealizationIso c).hom =
      (P.periodExactRealizationIso c).hom ≫ φ.exactRealizationMap c := by
  dsimp only [SystemHom.periodRealizationMap, SystemHom.exactRealizationMap,
    System.periodExactRealizationIso, System.periodRealization, System.exactRealization,
    Functor.mapIso_hom]
  rw [← (qRealize W).map_comp, ← (qRealize W).map_comp, φ.normalizedExactIso_natural c]

/-- Induced morphism on the localized q-crystalline complex of diagrams. -/
@[expose] def SystemHom.qDiagramMap {P Q : System I} (φ : SystemHom P Q) :
    DerivedCategory.Q.obj (collectQ.obj (P.rings ⋙ qLowerComplex b)) ⟶
      DerivedCategory.Q.obj (collectQ.obj (Q.rings ⋙ qLowerComplex b)) :=
  DerivedCategory.Q.map (collectQ.map (Functor.whiskerRight φ.rings (qLowerComplex b)))

theorem SystemHom.qDiagramMap_id (P : System I) :
    (SystemHom.id P).qDiagramMap c = 𝟙 _ := by
  dsimp only [SystemHom.qDiagramMap]
  rw [SystemHom.id_rings, whiskerRight_id_eq, collectQ.map_id, DerivedCategory.Q.map_id]

theorem SystemHom.qDiagramMap_comp {P Q R : System I} (φ : SystemHom P Q) (ψ : SystemHom Q R) :
    (φ.comp ψ).qDiagramMap c = φ.qDiagramMap c ≫ ψ.qDiagramMap c := by
  dsimp only [SystemHom.qDiagramMap]
  rw [SystemHom.comp_rings, whiskerRight_comp_eq, collectQ.map_comp, DerivedCategory.Q.map_comp]

end NervesAndRealizations

/-! ### Functoriality on test families, restrictions, and alternating cochains -/

section TestsAndRestriction

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) {I : Type} [PartialOrder I]

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic chosenSmallEnvelopes

local notation "b" => QBase.period c
local notation "W" => QBase.ring (QBase.period c)
local notation "M" => (ModuleCat (ULift W : Type 1) : Type 2)
local notation "Mw" => (ModuleCat W : Type 2)
local notation "N" => QTest.forget b ⋙ testModules (QBase.P b)
local notation "Δ₁" => (AsSmall SimplexCategory : Type 1)
local notation "emb" => ComplexShape.embeddingUpNat
local notation "upN" => ComplexShape.up ℕ
local notation "upZ" => ComplexShape.up ℤ
local notation "Lw" => CategoryTheory.Functor.obj (Functor.whiskeringRight I M Mw) (qLower b)
local notation "U₁" => (ModuleCat.uliftFunctor W : (ModuleCat W : Type 1) ⥤ (ModuleCat W : Type 2))

local instance idempTestNonunit : Fact ¬IsUnit (p.val : valuationRing c.C) := c.nonunit
local instance idempTestComplete :
    IsAdicComplete (Ideal.span {(p.val : valuationRing c.C)}) (valuationRing c.C) := c.adic
local instance idempLimAdditive :
    (lim : (Δ₁ ⥤ M) ⥤ M).Additive :=
  preservesFiniteLimits_le_additiveFunctor _ _ _ inferInstance
local instance idempLimAllAdditive :
    (lim : (Δ₁ ⥤ I ⥤ M) ⥤ (I ⥤ M)).Additive :=
  preservesFiniteLimits_le_additiveFunctor _ _ _ inferInstance
local instance idempLowerAllLimits :
    PreservesFiniteLimits (Lw) :=
  ⟨fun _ _ _ => inferInstance⟩
local instance idempLowerAllColimits :
    PreservesFiniteColimits (Lw) :=
  ⟨fun _ _ _ => inferInstance⟩

private theorem test_ext_idemp {T U : AsSmall.{1} (QTest b)} (f g : T ⟶ U)
    (h : (AsSmall.down.{0, 1, 1} ⋙ QTest.forget b ⋙ underAlgebras (b).P).map f =
      (AsSmall.down.{0, 1, 1} ⋙ QTest.forget b ⋙ underAlgebras (b).P).map g) : f = g := by
  apply ULift.ext
  apply QTest.Hom.ext
  apply Under.UnderMorphism.ext
  apply ObjectProperty.hom_ext
  exact Prism.Hom.ext (congrArg (fun u => u.hom.toRingHom) h)

/-- Pointwise transformation on pointed test indexing diagrams induced by a `SystemHom`. -/
@[expose] def SystemHom.indexMapAt {P Q : System I} (φ : SystemHom P Q) (i : I) :
    P.index c i ⟶ Q.index c i ⋙ (onPoints ((qPoints b).map (φ.map i).op)).op :=
  Functor.whiskerLeft AsSmall.down
    (Functor.whiskerRight
      (smallSubstitutionNat (t := P.presentation c i) (s := Q.presentation c i)
        (φ.map i) (φ.label i)
        (present_coord_map c (P.B i).q (P.B i).A (P.B i).φ
          (Q.B i).q (Q.B i).φ (φ.map i) (φ.label i) (φ.compatible i)))
      (AsSmall.up ⋙ (opOpEquivalence _).inverse))

/-- Strict map on the simultaneous test families induced by a `SystemHom`. -/
@[expose] def SystemHom.testFamilyMap {P Q : System I} (φ : SystemHom P Q) :
    P.testFamily c ⟶ Q.testFamily c where
  app i := Functor.whiskerRight (φ.indexMapAt c i)
    (projection ((qPoints b).obj (op (P.B i).A)))
  naturality i j f := by
    apply NatTrans.ext
    funext m
    apply test_ext_idemp c
    let G := AsSmall.down.{0, 1, 1} ⋙ QTest.forget b ⋙ underAlgebras (b).P
    let a := ((P.testFamily c).map f).app m
    let b₁ := (Functor.whiskerRight (φ.indexMapAt c j)
      (projection ((qPoints b).obj (op (P.B j).A)))).app m
    let a' := (Functor.whiskerRight (φ.indexMapAt c i)
      (projection ((qPoints b).obj (op (P.B i).A)))).app m
    let b' := ((Q.testFamily c).map f).app m
    exact (G.map_comp a b₁).trans
      ((NatTrans.congr_app (φ.smallMapAt_natural c f) (ULift.down m)).trans
        (G.map_comp a' b').symm)

theorem SystemHom.testFamilyMap_id (P : System I) :
    (SystemHom.id P).testFamilyMap c = 𝟙 (P.testFamily c) := by
  apply NatTrans.ext
  funext i
  apply NatTrans.ext
  funext m
  apply test_ext_idemp c
  let G := AsSmall.down.{0, 1, 1} ⋙ QTest.forget b ⋙ underAlgebras (b).P
  exact (NatTrans.congr_app (SystemHom.smallMapAt_id c P i) (ULift.down m)).trans
    (G.map_id (((P.testFamily c).obj i).obj m)).symm

theorem SystemHom.testFamilyMap_comp {P Q R : System I} (φ : SystemHom P Q) (ψ : SystemHom Q R) :
    (φ.comp ψ).testFamilyMap c = φ.testFamilyMap c ≫ ψ.testFamilyMap c := by
  apply NatTrans.ext
  funext i
  apply NatTrans.ext
  funext m
  apply test_ext_idemp c
  let G := AsSmall.down.{0, 1, 1} ⋙ QTest.forget b ⋙ underAlgebras (b).P
  exact (NatTrans.congr_app (SystemHom.smallMapAt_comp c φ ψ i) (ULift.down m)).trans
    (G.map_comp (((φ.testFamilyMap c).app i).app m) (((ψ.testFamilyMap c).app i).app m)).symm

/-- Strict map on the restricted injective resolutions. -/
@[expose] def SystemHom.restrictedMap {P Q : System I} (φ : SystemHom P Q) :
    P.restricted c ⟶ Q.restricted c :=
  Functor.whiskerRight (φ.testFamilyMap c) (evaluateOn N)

theorem SystemHom.restrictedMap_id (P : System I) :
    (SystemHom.id P).restrictedMap c = 𝟙 (P.restricted c) := by
  dsimp only [SystemHom.restrictedMap, System.restricted]
  rw [SystemHom.testFamilyMap_id]
  exact whiskerRight_id_eq _ _

theorem SystemHom.restrictedMap_comp {P Q R : System I} (φ : SystemHom P Q) (ψ : SystemHom Q R) :
    (φ.comp ψ).restrictedMap c = φ.restrictedMap c ≫ ψ.restrictedMap c := by
  dsimp only [SystemHom.restrictedMap]
  rw [SystemHom.testFamilyMap_comp]
  exact whiskerRight_comp_eq _ _ _

/-- Strict naturality of `restrictMap` with respect to any `SystemHom`. -/
theorem SystemHom.restrictMap_naturality {P Q : System I} (φ : SystemHom P Q) :
    Functor.whiskerRight φ.rings ((qPoints b).rightOp ⋙ sections N) ≫ Q.restrictMap c =
      P.restrictMap c ≫ Functor.whiskerRight (φ.restrictedMap c)
        (lim (J := Δ₁) (C := M)).mapCochainComplexPlus := by
  apply NatTrans.ext
  funext i
  exact submap_square N ((qPoints b).map (φ.map i).op) (φ.indexMapAt c i)

/-- Flip a natural transformation between two curried bifunctors. -/
@[expose] def flipNat {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F G : C ⥤ D ⥤ E} (α : F ⟶ G) : F.flip ⟶ G.flip where
  app d :=
    { app c := (α.app c).app d
      naturality _ _ f := congrArg (fun t => t.app d) (α.naturality f) }
  naturality _ _ g := NatTrans.ext (funext fun c => (α.app c).naturality g)

local instance idempSpreadAdditive (P : System I) : (P.spread c).Additive where
  map_add := by
    intros
    rfl

/-- Natural transformation between the spreading functors `P.spread c ⟶ Q.spread c`. -/
@[expose] def SystemHom.spreadMap {P Q : System I} (φ : SystemHom P Q) :
    P.spread c ⟶ Q.spread c where
  app X := Functor.whiskerRight (flipNat (φ.testFamilyMap c))
    ((Functor.whiskeringRight I (AsSmall.{1} (QTest b)) M).obj X)
  naturality X Y f := by
    apply NatTrans.ext
    funext d
    apply NatTrans.ext
    funext i
    exact (f.naturality (((φ.testFamilyMap c).app i).app d)).symm

theorem SystemHom.spreadMap_id (P : System I) :
    (SystemHom.id P).spreadMap c = 𝟙 (P.spread c) := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext d
  apply NatTrans.ext
  funext i
  change X.map ((((SystemHom.id P).testFamilyMap c).app i).app d) = 𝟙 _
  rw [SystemHom.testFamilyMap_id]
  exact X.map_id _

theorem SystemHom.spreadMap_comp {P Q R : System I} (φ : SystemHom P Q) (ψ : SystemHom Q R) :
    (φ.comp ψ).spreadMap c = φ.spreadMap c ≫ ψ.spreadMap c := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext d
  apply NatTrans.ext
  funext i
  change X.map ((((φ.comp ψ).testFamilyMap c).app i).app d) =
    X.map (((φ.testFamilyMap c).app i).app d) ≫ X.map (((ψ.testFamilyMap c).app i).app d)
  rw [SystemHom.testFamilyMap_comp]
  exact X.map_comp _ _

/-- Map on raised cosimplicial nerve modules induced by a `SystemHom`. -/
@[expose] def SystemHom.raisedNervesMap {P Q : System I} (φ : SystemHom P Q) :
    P.raisedNerves c ⟶ Q.raisedNerves c :=
  (φ.spreadMap c).app (AsSmall.down ⋙ N)

theorem SystemHom.raisedNervesMap_id (P : System I) :
    (SystemHom.id P).raisedNervesMap c = 𝟙 (P.raisedNerves c) := by
  dsimp only [SystemHom.raisedNervesMap, System.raisedNerves]
  rw [SystemHom.spreadMap_id]
  rfl

theorem SystemHom.raisedNervesMap_comp {P Q R : System I} (φ : SystemHom P Q) (ψ : SystemHom Q R) :
    (φ.comp ψ).raisedNervesMap c = φ.raisedNervesMap c ≫ ψ.raisedNervesMap c := by
  dsimp only [SystemHom.raisedNervesMap, System.raisedNerves]
  rw [SystemHom.spreadMap_comp]
  rfl

/-- Map on the spread restricted resolutions induced by a `SystemHom`. -/
@[expose] def SystemHom.restrictedAllMap {P Q : System I} (φ : SystemHom P Q) :
    P.restrictedAll c ⟶ Q.restrictedAll c :=
  (φ.spreadMap c).mapCochainComplexPlus.app (model N)

theorem SystemHom.restrictedAllMap_id (P : System I) :
    (SystemHom.id P).restrictedAllMap c = 𝟙 (P.restrictedAll c) := by
  apply ObjectProperty.hom_ext
  ext n : 1
  change ((SystemHom.id P).spreadMap c).app ((model N).obj.X n) = 𝟙 _
  rw [SystemHom.spreadMap_id]
  rfl

theorem SystemHom.restrictedAllMap_comp {P Q R : System I} (φ : SystemHom P Q)
    (ψ : SystemHom Q R) :
    (φ.comp ψ).restrictedAllMap c = φ.restrictedAllMap c ≫ ψ.restrictedAllMap c := by
  apply ObjectProperty.hom_ext
  ext n : 1
  change ((φ.comp ψ).spreadMap c).app ((model N).obj.X n) =
    (φ.spreadMap c).app ((model N).obj.X n) ≫ (ψ.spreadMap c).app ((model N).obj.X n)
  rw [SystemHom.spreadMap_comp]
  rfl

/-- Map on alternating cochain complexes of raised nerves induced by a `SystemHom`. -/
@[expose] def SystemHom.alternatingAllMap {P Q : System I} (φ : SystemHom P Q) :
    P.alternatingAll c ⟶ Q.alternatingAll c :=
  (alternatingCofaceMapComplex (I ⥤ M)).map ((genericReadΔ (I ⥤ M)).map (φ.raisedNervesMap c))

theorem SystemHom.alternatingAllMap_id (P : System I) :
    (SystemHom.id P).alternatingAllMap c = 𝟙 (P.alternatingAll c) := by
  dsimp only [SystemHom.alternatingAllMap, System.alternatingAll]
  rw [SystemHom.raisedNervesMap_id, (genericReadΔ (I ⥤ M)).map_id,
    (alternatingCofaceMapComplex (I ⥤ M)).map_id]

theorem SystemHom.alternatingAllMap_comp {P Q R : System I} (φ : SystemHom P Q)
    (ψ : SystemHom Q R) :
    (φ.comp ψ).alternatingAllMap c = φ.alternatingAllMap c ≫ ψ.alternatingAllMap c := by
  dsimp only [SystemHom.alternatingAllMap, System.alternatingAll]
  rw [SystemHom.raisedNervesMap_comp, (genericReadΔ (I ⥤ M)).map_comp,
    (alternatingCofaceMapComplex (I ⥤ M)).map_comp]

/-! ### Strict naturality of normalized-to-alternating comparison -/

private def loweredAlternatingE (P : System I) : CochainComplex (I ⥤ Mw) ℕ :=
  ((Lw).mapHomologicalComplex upN).obj (P.alternatingAll c)

private theorem lowered_eval_idemp (P : System I) (i : I) :
    (genericReadΔ (I ⥤ M)).obj (P.raisedNerves c) ⋙ ((evaluation I M).obj i ⋙ qLower b) =
      (P.nerveModules c).obj i ⋙ U₁ := rfl

private def alternatingAtE (P : System I) (i : I) :
    ((U₁).mapHomologicalComplex upN).obj
      ((alternatingCofaceMapComplex _).obj ((P.nerveModules c).obj i)) ≅
      (loweredAlternatingE c P).asFunctor.obj i :=
  changeAltIso U₁ ((P.nerveModules c).obj i) ≪≫
    eqToIso (congrArg (alternatingCofaceMapComplex Mw).obj (lowered_eval_idemp c P i).symm) ≪≫
    (changeAltIso ((evaluation I M).obj i ⋙ qLower b)
      ((genericReadΔ (I ⥤ M)).obj (P.raisedNerves c))).symm

/-- Exposed strict cochain map from normalized small nerves to lowered alternating cochains. -/
def System.toAlternatingExposed (P : System I) :
    P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W ⋙
      (U₁).mapHomologicalComplex upN ⟶
      (((Lw).mapHomologicalComplex upN).obj (P.alternatingAll c)).asFunctor where
  app i := ((U₁).mapHomologicalComplex upN).map
      (System.normalizedInclusion ((P.nerveModules c).obj i)) ≫
    (alternatingAtE c P i).hom
  naturality i j f := by
    ext n : 1
    exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

/-- Functorial action of `HomologicalComplex.asFunctor` on a morphism of nonnegative complexes
of `I`-indexed diagrams. -/
@[expose] def asFunctorMap {K L : CochainComplex (I ⥤ Mw) ℕ} (f : K ⟶ L) :
    K.asFunctor ⟶ L.asFunctor where
  app i := (((evaluation I Mw).obj i).mapHomologicalComplex upN).map f
  naturality _ _ u := by
    ext n : 1
    exact (f.f n).naturality u

theorem SystemHom.toAlternatingExposed_natural {P Q : System I} (φ : SystemHom P Q) :
    Functor.whiskerRight (φ.normalizedExactMap c) ((U₁).mapHomologicalComplex upN) ≫
        Q.toAlternatingExposed c =
      P.toAlternatingExposed c ≫
        asFunctorMap c (((Lw).mapHomologicalComplex upN).map (φ.alternatingAllMap c)) := by
  apply NatTrans.ext
  funext i
  ext n : 1
  exact ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)

private def liftExtendE :
    qLiftChains W ≅ (U₁).mapHomologicalComplex upN ⋙ (emb).extendFunctor Mw :=
  NatIso.ofComponents (fun K => (U₁).mapExtendIso K emb)
    (fun f => (U₁).mapExtendIso_hom_naturality f emb)

/-- Exposed strict extended cochain map from normalized small nerves to extended
lowered alternating cochains. -/
def System.toExtendedExposed (P : System I) :
    P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W ⋙ qLiftChains W ⟶
      (((Lw).mapHomologicalComplex upN).obj (P.alternatingAll c)).asFunctor ⋙
        (emb).extendFunctor Mw :=
  Functor.whiskerLeft (P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W)
      (liftExtendE c).hom ≫
    Functor.whiskerRight (P.toAlternatingExposed c) ((emb).extendFunctor Mw)

/-- Strict complex-level naturality of `toExtendedExposed` with respect to any `SystemHom`. -/
theorem SystemHom.toExtendedExposed_natural {P Q : System I} (φ : SystemHom P Q) :
    Functor.whiskerRight (φ.normalizedExactMap c) (qLiftChains W) ≫ Q.toExtendedExposed c =
      P.toExtendedExposed c ≫
        Functor.whiskerRight
          (asFunctorMap c (((Lw).mapHomologicalComplex upN).map (φ.alternatingAllMap c)))
          ((emb).extendFunctor Mw) := by
  dsimp only [System.toExtendedExposed]
  have h1 : Functor.whiskerRight (φ.normalizedExactMap c) (qLiftChains W) ≫
      Functor.whiskerLeft (Q.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W)
        (liftExtendE c).hom =
      Functor.whiskerLeft (P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W)
        (liftExtendE c).hom ≫
      Functor.whiskerRight (φ.normalizedExactMap c)
        ((U₁).mapHomologicalComplex upN ⋙ (emb).extendFunctor Mw) := by
    apply NatTrans.ext
    funext i
    exact (liftExtendE c).hom.naturality ((φ.normalizedExactMap c).app i)
  rw [← Category.assoc, h1, Category.assoc]
  have h2 : Functor.whiskerRight (φ.normalizedExactMap c)
        ((U₁).mapHomologicalComplex upN ⋙ (emb).extendFunctor Mw) ≫
      Functor.whiskerRight (Q.toAlternatingExposed c) ((emb).extendFunctor Mw) =
      Functor.whiskerRight (P.toAlternatingExposed c) ((emb).extendFunctor Mw) ≫
      Functor.whiskerRight
        (asFunctorMap c (((Lw).mapHomologicalComplex upN).map (φ.alternatingAllMap c)))
        ((emb).extendFunctor Mw) := by
    apply NatTrans.ext
    funext i
    have hi := NatTrans.congr_app (φ.toAlternatingExposed_natural c) i
    exact (((emb).extendFunctor Mw).map_comp _ _).symm.trans
      ((congrArg ((emb).extendFunctor Mw).map hi).trans (((emb).extendFunctor Mw).map_comp _ _))
  rw [h2, Category.assoc]

private theorem toExtendedExposed_quasiIso (P : System I) (i : I) :
    QuasiIso ((P.toExtendedExposed c).app i) := by
  have h1 : QuasiIso ((P.toAlternatingExposed c).app i) := by
    have ha := System.normalizedInclusion_quasiIso ((P.nerveModules c).obj i)
    have hb : QuasiIso (((U₁).mapHomologicalComplex upN).map
        (System.normalizedInclusion ((P.nerveModules c).obj i))) := inferInstance
    exact (quasiIso_iff_comp_right _ (alternatingAtE c P i).hom).mpr hb
  have h2 : QuasiIso (HomologicalComplex.extendMap ((P.toAlternatingExposed c).app i) emb) :=
    (HomologicalComplex.quasiIso_extendMap_iff _ emb).mpr h1
  change QuasiIso (_ ≫ HomologicalComplex.extendMap ((P.toAlternatingExposed c).app i) emb)
  infer_instance

/-- Derived comparison between normalized small nerves and lowered alternating cochains,
with explicit naturality in `SystemHom`. -/
def System.normalizedAlternatingExposed (P : System I) :
    P.exactRealization c ≅
      (Lw).mapDerivedCategory.obj ((positive (I ⥤ M)).obj (P.alternatingAll c)) :=
  @asIso _ _ _ _ (DerivedCategory.Q.map (collectQ.map (P.toExtendedExposed c)))
      ((collectQ_isIso_iff _).mpr (toExtendedExposed_quasiIso c P)) ≪≫
    DerivedCategory.Q.mapIso (collectExtendIso (loweredAlternatingE c P)).symm ≪≫
    DerivedCategory.Q.mapIso ((Lw).mapExtendIso (P.alternatingAll c) emb).symm ≪≫
    ((Lw).mapDerivedCategoryFactors.app ((P.alternatingAll c).extend emb)).symm

private theorem collectExtendIso_natural {K L : CochainComplex (I ⥤ Mw) ℕ} (f : K ⟶ L) :
    HomologicalComplex.extendMap f emb ≫ (collectExtendIso L).hom =
      (collectExtendIso K).hom ≫
        collectQ.map (Functor.whiskerRight (asFunctorMap c f) ((emb).extendFunctor Mw)) := by
  ext n : 1
  apply NatTrans.ext
  funext i
  exact congrArg (fun h => h.f n) (((evaluation I Mw).obj i).mapExtendIso_hom_naturality f emb)

private theorem paste4 {C : Type*} [Category* C]
    {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : C}
    {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂} {f₃ : A₃ ⟶ B₃} {f₄ : A₄ ⟶ B₄} {f₅ : A₅ ⟶ B₅}
    {a₁ : A₁ ⟶ A₂} {a₂ : A₂ ⟶ A₃} {a₃ : A₃ ⟶ A₄} {a₄ : A₄ ⟶ A₅}
    {b₁ : B₁ ⟶ B₂} {b₂ : B₂ ⟶ B₃} {b₃ : B₃ ⟶ B₄} {b₄ : B₄ ⟶ B₅}
    (h₁ : f₁ ≫ b₁ = a₁ ≫ f₂) (h₂ : f₂ ≫ b₂ = a₂ ≫ f₃)
    (h₃ : f₃ ≫ b₃ = a₃ ≫ f₄) (h₄ : f₄ ≫ b₄ = a₄ ≫ f₅) :
    f₁ ≫ (b₁ ≫ b₂ ≫ b₃ ≫ b₄) = (a₁ ≫ a₂ ≫ a₃ ≫ a₄) ≫ f₅ := by
  simp only [Category.assoc, reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, h₄]

private theorem paste5 {C : Type*} [Category* C]
    {A₁ A₂ A₃ A₄ A₅ A₆ B₁ B₂ B₃ B₄ B₅ B₆ : C}
    {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂} {f₃ : A₃ ⟶ B₃} {f₄ : A₄ ⟶ B₄} {f₅ : A₅ ⟶ B₅} {f₆ : A₆ ⟶ B₆}
    {a₁ : A₁ ⟶ A₂} {a₂ : A₂ ⟶ A₃} {a₃ : A₃ ⟶ A₄} {a₄ : A₄ ⟶ A₅} {a₅ : A₅ ⟶ A₆}
    {b₁ : B₁ ⟶ B₂} {b₂ : B₂ ⟶ B₃} {b₃ : B₃ ⟶ B₄} {b₄ : B₄ ⟶ B₅} {b₅ : B₅ ⟶ B₆}
    (h₁ : f₁ ≫ b₁ = a₁ ≫ f₂) (h₂ : f₂ ≫ b₂ = a₂ ≫ f₃)
    (h₃ : f₃ ≫ b₃ = a₃ ≫ f₄) (h₄ : f₄ ≫ b₄ = a₄ ≫ f₅)
    (h₅ : f₅ ≫ b₅ = a₅ ≫ f₆) :
    f₁ ≫ (b₁ ≫ b₂ ≫ b₃ ≫ b₄ ≫ b₅) = (a₁ ≫ a₂ ≫ a₃ ≫ a₄ ≫ a₅) ≫ f₆ := by
  simp only [Category.assoc, reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, reassoc_of% h₄, h₅]

/-- Naturality of `normalizedAlternatingExposed` with respect to any `SystemHom`. -/
theorem SystemHom.normalizedAlternatingExposed_natural {P Q : System I} (φ : SystemHom P Q) :
    φ.exactRealizationMap c ≫ (Q.normalizedAlternatingExposed c).hom =
      (P.normalizedAlternatingExposed c).hom ≫
        (Lw).mapDerivedCategory.map ((positive (I ⥤ M)).map (φ.alternatingAllMap c)) := by
  let g := ((Lw).mapHomologicalComplex upN).map (φ.alternatingAllMap c)
  have h1 : DerivedCategory.Q.map
        (collectQ.map (Functor.whiskerRight (φ.normalizedExactMap c) (qLiftChains W))) ≫
      DerivedCategory.Q.map (collectQ.map (Q.toExtendedExposed c)) =
    DerivedCategory.Q.map (collectQ.map (P.toExtendedExposed c)) ≫
      DerivedCategory.Q.map (collectQ.map (Functor.whiskerRight (asFunctorMap c g)
        ((emb).extendFunctor Mw))) := by
    rw [← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp,
      ← collectQ.map_comp, ← collectQ.map_comp, φ.toExtendedExposed_natural c]
  have h2 : DerivedCategory.Q.map (collectQ.map (Functor.whiskerRight (asFunctorMap c g)
        ((emb).extendFunctor Mw))) ≫
      (DerivedCategory.Q.mapIso (collectExtendIso (loweredAlternatingE c Q)).symm).hom =
    (DerivedCategory.Q.mapIso (collectExtendIso (loweredAlternatingE c P)).symm).hom ≫
      DerivedCategory.Q.map (HomologicalComplex.extendMap g emb) := by
    dsimp only [Functor.mapIso_symm, Iso.symm_hom, Functor.mapIso_inv, loweredAlternatingE]
    rw [← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp]
    apply congrArg DerivedCategory.Q.map
    rw [Iso.comp_inv_eq, Category.assoc, collectExtendIso_natural c g,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have h3 : DerivedCategory.Q.map (HomologicalComplex.extendMap g emb) ≫
      (DerivedCategory.Q.mapIso ((Lw).mapExtendIso (Q.alternatingAll c) emb).symm).hom =
    (DerivedCategory.Q.mapIso ((Lw).mapExtendIso (P.alternatingAll c) emb).symm).hom ≫
      DerivedCategory.Q.map (((Lw).mapHomologicalComplex upZ).map
        (HomologicalComplex.extendMap (φ.alternatingAllMap c) emb)) := by
    dsimp only [Functor.mapIso_symm, Iso.symm_hom, Functor.mapIso_inv]
    rw [← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp]
    apply congrArg DerivedCategory.Q.map
    rw [Iso.comp_inv_eq, Category.assoc,
      (Lw).mapExtendIso_hom_naturality (φ.alternatingAllMap c) emb,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have h4 : DerivedCategory.Q.map (((Lw).mapHomologicalComplex upZ).map
        (HomologicalComplex.extendMap (φ.alternatingAllMap c) emb)) ≫
      ((Lw).mapDerivedCategoryFactors.app ((Q.alternatingAll c).extend emb)).inv =
    ((Lw).mapDerivedCategoryFactors.app ((P.alternatingAll c).extend emb)).inv ≫
      (Lw).mapDerivedCategory.map ((positive (I ⥤ M)).map (φ.alternatingAllMap c)) :=
    (Lw).mapDerivedCategoryFactors.inv.naturality
      (HomologicalComplex.extendMap (φ.alternatingAllMap c) emb)
  exact paste4 h1 h2 h3 h4

/-! ### Choice-free canonical comparison between alternating cochains and the q-site -/

section CanonicalSite

private theorem idempEnoughAll : EnoughInjectives (Δ₁ ⥤ I ⥤ M) := by
  let e := (AsSmall.equiv : I ≌ AsSmall.{1} I).congrLeft (E := M)
  exact EnoughInjectives.of_equivalence ((e.congrRight (E := Δ₁)).trans
    (Functor.currying : _ ≌ (Δ₁ × AsSmall.{1} I ⥤ M))).functor

local instance idempEnoughAllInst : EnoughInjectives (Δ₁ ⥤ I ⥤ M) := idempEnoughAll c

private def spreadSingleE (P : System I) :
    (P.spread c).mapCochainComplexPlus.obj (inDegreeZero (AsSmall.down ⋙ N)) ≅
      inDegreeZero (P.raisedNerves c) :=
  ObjectProperty.isoMk _ ((HomologicalComplex.singleMapHomologicalComplex (P.spread c) upZ 0).app
    (AsSmall.down ⋙ N))

private def augmentAllE (P : System I) : inDegreeZero (P.raisedNerves c) ⟶ P.restrictedAll c :=
  (spreadSingleE c P).inv ≫ (P.spread c).mapCochainComplexPlus.map (unit N)

private theorem augmentAllE_quasiIso (P : System I) : QuasiIso (augmentAllE c P).hom := by
  let e := spreadSingleE c P
  have : IsIso e.inv.hom := inferInstanceAs (IsIso ((ObjectProperty.ι _).map e.inv))
  have hsp : QuasiIso (((P.spread c).mapHomologicalComplex upZ).map (unit N).hom) := by
    rw [HomologicalComplex.quasiIso_iff_evaluation]
    intro n
    rw [HomologicalComplex.quasiIso_iff_evaluation]
    intro i
    exact (HomologicalComplex.quasiIso_iff_evaluation (unit N).hom).mp (unit_quasiIso N)
      (((P.testFamily c).obj i).obj n)
  exact (quasiIso_iff_comp_left e.inv.hom _).mpr hsp

private theorem augmentAllE_natural {P Q : System I} (φ : SystemHom P Q) :
    genericAtZero (φ.raisedNervesMap c) ≫ augmentAllE c Q =
      augmentAllE c P ≫ φ.restrictedAllMap c := by
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.from_single_hom_ext
  apply NatTrans.ext
  funext d
  apply NatTrans.ext
  funext i
  exact ((unit N).hom.f 0).naturality (((φ.testFamilyMap c).app i).app d)

private def limRestrictedE (P : System I) :
    (lim.mapHomologicalComplex upZ).obj (P.restrictedAll c).obj ≅
      collectQ.obj (P.restricted c ⋙ lim.mapCochainComplexPlus ⋙ CochainComplex.Plus.ι M) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => NatIso.ofComponents
      (fun i => limitObjIsoLimitCompEvaluation ((P.restrictedAll c).obj.X n) i)
      (fun f => limit_map_limitObjIsoLimitCompEvaluation_hom ((P.restrictedAll c).obj.X n) f))
    (fun n m _ => NatTrans.ext (funext fun i =>
      (limit_eval_natural ((P.restrictedAll c).obj.d n m) i).symm))

private theorem limRestrictedE_natural {P Q : System I} (φ : SystemHom P Q) :
    (lim.mapHomologicalComplex upZ).map (φ.restrictedAllMap c).hom ≫ (limRestrictedE c Q).hom =
      (limRestrictedE c P).hom ≫
        collectQ.map (Functor.whiskerRight (φ.restrictedMap c)
          (lim.mapCochainComplexPlus ⋙ CochainComplex.Plus.ι M)) := by
  ext n : 1
  apply NatTrans.ext
  funext i
  exact limit_eval_natural ((φ.restrictedAllMap c).hom.f n) i

private def restrictRaw (P : System I) :
    collectQ.obj (P.rings ⋙ qComplex b) ⟶
      (lim.mapHomologicalComplex upZ).obj (P.restrictedAll c).obj :=
  collectQ.map (Functor.whiskerRight (P.restrictMap c) (CochainComplex.Plus.ι M)) ≫
    (limRestrictedE c P).inv

private theorem restrictRaw_natural {P Q : System I} (φ : SystemHom P Q) :
    collectQ.map (Functor.whiskerRight φ.rings (qComplex b)) ≫ restrictRaw c Q =
      restrictRaw c P ≫ (lim.mapHomologicalComplex upZ).map (φ.restrictedAllMap c).hom := by
  dsimp only [restrictRaw]
  have h1 : collectQ.map (Functor.whiskerRight φ.rings (qComplex b)) ≫
      collectQ.map (Functor.whiskerRight (Q.restrictMap c) (CochainComplex.Plus.ι M)) =
    collectQ.map (Functor.whiskerRight (P.restrictMap c) (CochainComplex.Plus.ι M)) ≫
      collectQ.map (Functor.whiskerRight (φ.restrictedMap c)
        (lim.mapCochainComplexPlus ⋙ CochainComplex.Plus.ι M)) := by
    ext n : 1
    apply NatTrans.ext
    funext i
    have hi := congrArg (fun t => (t.hom).f n) (NatTrans.congr_app (φ.restrictMap_naturality c) i)
    exact hi
  have h2 : collectQ.map (Functor.whiskerRight (φ.restrictedMap c)
        (lim.mapCochainComplexPlus ⋙ CochainComplex.Plus.ι M)) ≫
      (limRestrictedE c Q).inv =
    (limRestrictedE c P).inv ≫
      (lim.mapHomologicalComplex upZ).map (φ.restrictedAllMap c).hom := by
    rw [Iso.comp_inv_eq, Category.assoc, limRestrictedE_natural c φ,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (limRestrictedE c Q).inv) h1).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) h2).trans (Category.assoc _ _ _).symm)))

private theorem plusQ_iso_idemp {K L : CochainComplex.Plus (Δ₁ ⥤ I ⥤ M)} (f : K ⟶ L)
    (hf : QuasiIso f.hom) : IsIso (DerivedCategory.Plus.Q.map f) :=
  Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ hf

/-- Choice-free canonical morphism from `Q.obj (collectQ.obj (P.rings ⋙ qLowerComplex b))`
to `(Lw).mapDerivedCategory.obj ((positive (I ⥤ M)).obj (P.alternatingAll c))`. -/
private def siteToAlternatingHom (P : System I) :
    DerivedCategory.Q.obj (collectQ.obj (P.rings ⋙ qLowerComplex b)) ⟶
      (Lw).mapDerivedCategory.obj ((positive (I ⥤ M)).obj (P.alternatingAll c)) := by
  have : IsIso (DerivedCategory.Plus.Q.map (augmentAllE c P)) :=
    plusQ_iso_idemp c (augmentAllE c P) (augmentAllE_quasiIso c P)
  exact ((Lw).mapDerivedCategoryFactors.app (collectQ.obj (P.rings ⋙ qComplex b))).inv ≫
    (Lw).mapDerivedCategory.map
      (DerivedCategory.Q.map (restrictRaw c P) ≫
        (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app
          ((lim (J := Δ₁) (C := I ⥤ M)).mapCochainComplexPlus.obj (P.restrictedAll c)) ≫
        DerivedCategory.Plus.ι.map
          ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlusUnit.app (P.restrictedAll c)) ≫
        (DerivedCategory.Plus.ι.mapIso
          ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlus.mapIso
            (asIso (DerivedCategory.Plus.Q.map (augmentAllE c P))))).inv ≫
        (genericCompare (P.raisedNerves c)).inv)

private theorem siteToAlternatingHom_natural {P Q : System I} (φ : SystemHom P Q) :
    φ.qDiagramMap c ≫ siteToAlternatingHom c Q =
      siteToAlternatingHom c P ≫
        (Lw).mapDerivedCategory.map ((positive (I ⥤ M)).map (φ.alternatingAllMap c)) := by
  have : IsIso (DerivedCategory.Plus.Q.map (augmentAllE c P)) :=
    plusQ_iso_idemp c (augmentAllE c P) (augmentAllE_quasiIso c P)
  have : IsIso (DerivedCategory.Plus.Q.map (augmentAllE c Q)) :=
    plusQ_iso_idemp c (augmentAllE c Q) (augmentAllE_quasiIso c Q)
  let limAll := lim (J := Δ₁) (C := I ⥤ M)
  let fSite := collectQ.map (Functor.whiskerRight φ.rings (qComplex b))
  let fRes := φ.restrictedAllMap c
  have hL : φ.qDiagramMap c ≫
      ((Lw).mapDerivedCategoryFactors.app (collectQ.obj (Q.rings ⋙ qComplex b))).inv =
    ((Lw).mapDerivedCategoryFactors.app (collectQ.obj (P.rings ⋙ qComplex b))).inv ≫
      (Lw).mapDerivedCategory.map (DerivedCategory.Q.map fSite) :=
    (Lw).mapDerivedCategoryFactors.inv.naturality fSite
  have h1 : DerivedCategory.Q.map fSite ≫ DerivedCategory.Q.map (restrictRaw c Q) =
      DerivedCategory.Q.map (restrictRaw c P) ≫
        DerivedCategory.Q.map ((limAll.mapHomologicalComplex upZ).map fRes.hom) := by
    rw [← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp, restrictRaw_natural c φ]
  have h2 : DerivedCategory.Q.map ((limAll.mapHomologicalComplex upZ).map fRes.hom) ≫
      (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app (limAll.mapCochainComplexPlus.obj (Q.restrictedAll c)) =
    (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app (limAll.mapCochainComplexPlus.obj (P.restrictedAll c)) ≫
      DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map (limAll.mapCochainComplexPlus.map fRes)) :=
    (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.naturality (limAll.mapCochainComplexPlus.map fRes)
  have h3 : DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map (limAll.mapCochainComplexPlus.map fRes)) ≫
      DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app (Q.restrictedAll c)) =
    DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app (P.restrictedAll c)) ≫
      (genericDerived limAll).map fRes := by
    dsimp only [genericDerived]
    erw [← DerivedCategory.Plus.ι.map_comp, ← DerivedCategory.Plus.ι.map_comp]
    exact congrArg DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.naturality fRes)
  have h4 : (genericDerived limAll).map fRes ≫
      (DerivedCategory.Plus.ι.mapIso (limAll.rightDerivedFunctorPlus.mapIso
        (asIso (DerivedCategory.Plus.Q.map (augmentAllE c Q))))).inv =
    (DerivedCategory.Plus.ι.mapIso (limAll.rightDerivedFunctorPlus.mapIso
      (asIso (DerivedCategory.Plus.Q.map (augmentAllE c P))))).inv ≫
      (genericDerived limAll).map (genericAtZero (φ.raisedNervesMap c)) := by
    dsimp only [genericDerived]
    rw [Iso.comp_inv_eq, Category.assoc]
    have haug : (genericDerived limAll).map (genericAtZero (φ.raisedNervesMap c)) ≫
        (genericDerived limAll).map (augmentAllE c Q) =
      (genericDerived limAll).map (augmentAllE c P) ≫ (genericDerived limAll).map fRes := by
      rw [← (genericDerived limAll).map_comp, ← (genericDerived limAll).map_comp,
        augmentAllE_natural c φ]
    have hl : (DerivedCategory.Plus.ι.mapIso (limAll.rightDerivedFunctorPlus.mapIso
          (asIso (DerivedCategory.Plus.Q.map (augmentAllE c P))))).hom =
        (genericDerived limAll).map (augmentAllE c P) := rfl
    have hr : (DerivedCategory.Plus.ι.mapIso (limAll.rightDerivedFunctorPlus.mapIso
          (asIso (DerivedCategory.Plus.Q.map (augmentAllE c Q))))).hom =
        (genericDerived limAll).map (augmentAllE c Q) := rfl
    erw [hr, haug, ← hl, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rfl
  have h5 : (genericDerived limAll).map (genericAtZero (φ.raisedNervesMap c)) ≫
      (genericCompare (Q.raisedNerves c)).inv =
    (genericCompare (P.raisedNerves c)).inv ≫
      (positive (I ⥤ M)).map (φ.alternatingAllMap c) := by
    dsimp only [limAll, System.alternatingAll, SystemHom.alternatingAllMap]
    rw [Iso.comp_inv_eq, Category.assoc, genericCompare_natural (φ.raisedNervesMap c),
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hmid : DerivedCategory.Q.map fSite ≫
      (DerivedCategory.Q.map (restrictRaw c Q) ≫
        (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app
          (limAll.mapCochainComplexPlus.obj (Q.restrictedAll c)) ≫
        DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app (Q.restrictedAll c)) ≫
        (DerivedCategory.Plus.ι.mapIso (limAll.rightDerivedFunctorPlus.mapIso
          (asIso (DerivedCategory.Plus.Q.map (augmentAllE c Q))))).inv ≫
        (genericCompare (Q.raisedNerves c)).inv) =
      (DerivedCategory.Q.map (restrictRaw c P) ≫
        (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app
          (limAll.mapCochainComplexPlus.obj (P.restrictedAll c)) ≫
        DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app (P.restrictedAll c)) ≫
        (DerivedCategory.Plus.ι.mapIso (limAll.rightDerivedFunctorPlus.mapIso
          (asIso (DerivedCategory.Plus.Q.map (augmentAllE c P))))).inv ≫
        (genericCompare (P.raisedNerves c)).inv) ≫
      (positive (I ⥤ M)).map (φ.alternatingAllMap c) :=
    paste5 h1 h2 h3 h4 h5
  dsimp only [siteToAlternatingHom]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hL).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·)
          (((Lw).mapDerivedCategory.map_comp _ _).symm.trans
            ((congrArg (Lw).mapDerivedCategory.map hmid).trans
              ((Lw).mapDerivedCategory.map_comp _ _)))).trans
          (Category.assoc _ _ _).symm)))

private theorem restrict_resolve_quasiIso (P : System I)
    (R : (P.restrictedAll c).obj.InjectiveResolution) :
    QuasiIso (((Lw).mapHomologicalComplex upZ).map
      (restrictRaw c P ≫ (lim.mapHomologicalComplex upZ).map R.ι)) := by
  let J : CochainComplex.Plus (Δ₁ ⥤ I ⥤ M) := ⟨R.cocomplex, R.boundedBelow⟩
  let rAll : P.restrictedAll c ⟶ J := ObjectProperty.homMk R.ι
  let full := restrictRaw c P ≫ (lim.mapHomologicalComplex upZ).map rAll.hom
  rw [HomologicalComplex.quasiIso_iff_evaluation]
  intro i
  have heval : (((evaluation I M).obj i).mapHomologicalComplex upZ).map full =
      (((P.restrictMap c).app i).hom ≫ (lim.mapHomologicalComplex upZ).map
        ((((Functor.whiskeringRight Δ₁ _ M).obj ((evaluation I M).obj i)).mapHomologicalComplex
          upZ).map rAll.hom)) ≫ (limEvalIso J.obj i).inv := by
    have h₀ : (((evaluation I M).obj i).mapHomologicalComplex upZ).map (limRestrictedE c P).inv =
        (limEvalIso (P.restrictedAll c).obj i).inv := by
      ext n : 1
      rfl
    have h₁ := limEvalIso_natural rAll.hom i
    have h₂ : (limEvalIso (P.restrictedAll c).obj i).inv ≫
        (((evaluation I M).obj i).mapHomologicalComplex upZ).map
          ((lim.mapHomologicalComplex upZ).map rAll.hom) =
        (lim.mapHomologicalComplex upZ).map
          ((((Functor.whiskeringRight Δ₁ _ M).obj ((evaluation I M).obj i)).mapHomologicalComplex
            upZ).map rAll.hom) ≫ (limEvalIso J.obj i).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact h₁
    let E := ((evaluation I M).obj i).mapHomologicalComplex upZ
    dsimp only [full, restrictRaw]
    rw [Category.assoc, E.map_comp, E.map_comp, h₀]
    erw [h₂]
    exact (Category.assoc _ _ _).symm
  have hpt : QuasiIso (((qLower b).mapHomologicalComplex upZ).map (((P.restrictMap c).app i).hom ≫
      (lim.mapHomologicalComplex upZ).map
        ((((Functor.whiskeringRight Δ₁ _ M).obj ((evaluation I M).obj i)).mapHomologicalComplex
          upZ).map rAll.hom))) := by
    let G := (Functor.whiskeringRight Δ₁ (I ⥤ M) M).obj ((evaluation I M).obj i)
    let w : (P.restricted c).obj i ⟶ G.mapCochainComplexPlus.obj J :=
      G.mapCochainComplexPlus.map rAll
    have hw : QuasiIso w.hom := by
      rw [HomologicalComplex.quasiIso_iff_evaluation]
      intro n
      have h := (HomologicalComplex.quasiIso_iff_evaluation R.ι).mp R.quasiIso n
      exact (HomologicalComplex.quasiIso_iff_evaluation _).mp h i
    have hT (n : ℤ) : Injective ((G.mapCochainComplexPlus.obj J).obj.X n) := by
      have : HasCoproducts.{0} M := hasCoproducts_shrink.{0, 1}
      have : AB4OfSize.{0} M := AB4OfSize_shrink.{0, 1} M
      have := whiskerEvaluation_injective (D := Δ₁) (B := M) i
      exact G.injective_obj_of_injective (R.injective n)
    obtain ⟨e, he⟩ := submap_transfer ((qPoints b).obj (op (P.B i).A)) N (P.index c i) w hw hT
    have hi : IsIso ((lowerSections W).map
        (diagramRestriction (qO b (P.B i).A).obj (P.index c i))) :=
      smallRes_isIso_period c (P.B i).A (P.presentation c i)
    have hq : Plus.Q.map (submap ((qPoints b).obj (op (P.B i).A)) N (P.index c i) ≫
          lim.mapCochainComplexPlus.map w) =
        (((sectionsIso N).app (op ((qPoints b).obj (op (P.B i).A)))).hom ≫
          diagramRestriction ((forgetPoint ((qPoints b).obj (op (P.B i).A))).leftOp ⋙ N)
            (P.index c i)) ≫ e.inv :=
      (Iso.eq_comp_inv e).mpr he
    have e₁ : (lowerSections W).map
        (Plus.Q.map (submap ((qPoints b).obj (op (P.B i).A)) N (P.index c i) ≫
          lim.mapCochainComplexPlus.map w)) =
        ((lowerSections W).map (((sectionsIso N).app (op ((qPoints b).obj (op (P.B i).A)))).hom) ≫
          (lowerSections W).map
            (diagramRestriction ((forgetPoint ((qPoints b).obj (op (P.B i).A))).leftOp ⋙ N)
              (P.index c i))) ≫
            (lowerSections W).map e.inv :=
      (congrArg (lowerSections W).map hq).trans (((lowerSections W).map_comp _ _).trans
        (congrArg (· ≫ _) ((lowerSections W).map_comp _ _)))
    have hl : IsIso ((lowerSections W).map
        (Plus.Q.map (submap ((qPoints b).obj (op (P.B i).A)) N (P.index c i) ≫
          lim.mapCochainComplexPlus.map w))) :=
      (congrArg IsIso e₁).mpr (IsIso.comp_isIso' (IsIso.comp_isIso'
        ((lowerSections W).mapIso ((sectionsIso N).app (op ((qPoints b).obj (op (P.B i).A))))).isIso_hom hi)
        ((lowerSections W).mapIso e.symm).isIso_hom)
    have hQ : IsIso (DerivedCategory.Q.map ((lowerChains b).map
        (submap ((qPoints b).obj (op (P.B i).A)) N (P.index c i) ≫
          lim.mapCochainComplexPlus.map w))) :=
      (NatIso.isIso_map_iff (lowerChainsIso b) _).mpr hl
    exact (isIso_Q_map_iff_quasiIso _ _).mp hQ
  have key : QuasiIso (((qLower b).mapHomologicalComplex upZ).map
      ((((evaluation I M).obj i).mapHomologicalComplex upZ).map full)) := by
    rw [heval]
    erw [Functor.map_comp]
    exact (quasiIso_iff_comp_right _ _).mpr hpt
  exact key

private theorem siteToAlternatingHom_isIso (P : System I) :
    IsIso (siteToAlternatingHom c P) := by
  have hge : (P.restrictedAll c).obj.IsStrictlyGE 0 :=
    (CochainComplex.isStrictlyGE_iff _ _).mpr fun n hn => (P.spread c).map_isZero
      ((CochainComplex.isStrictlyGE_iff _ _).mp (model_nonnegative N) n hn)
  obtain ⟨R, -, -⟩ := CochainComplex.exists_injectiveResolution_isStrictlyGE 0 (P.restrictedAll c).obj
  let limAll := lim (J := Δ₁) (C := I ⥤ M)
  let J : CochainComplex.Plus (Δ₁ ⥤ I ⥤ M) := ⟨R.cocomplex, R.boundedBelow⟩
  let rAll : P.restrictedAll c ⟶ J := ObjectProperty.homMk R.ι
  have : IsIso (DerivedCategory.Plus.Q.map (augmentAllE c P)) :=
    plusQ_iso_idemp c (augmentAllE c P) (augmentAllE_quasiIso c P)
  have : IsIso (DerivedCategory.Plus.Q.map rAll) :=
    plusQ_iso_idemp c rAll R.quasiIso
  have : IsIso (limAll.rightDerivedFunctorPlusUnit.app J) :=
    unit_isIso_of_injective limAll J R.injective
  have hq : QuasiIso (((Lw).mapHomologicalComplex upZ).map
      (restrictRaw c P ≫ (limAll.mapHomologicalComplex upZ).map rAll.hom)) :=
    restrict_resolve_quasiIso c P R
  have hQiso : IsIso (DerivedCategory.Q.map (((Lw).mapHomologicalComplex upZ).map
      (restrictRaw c P ≫ (limAll.mapHomologicalComplex upZ).map rAll.hom))) :=
    (isIso_Q_map_iff_quasiIso _ _).mpr hq
  have hLwIso : IsIso ((Lw).mapDerivedCategory.map
      (DerivedCategory.Q.map (restrictRaw c P ≫ (limAll.mapHomologicalComplex upZ).map rAll.hom))) :=
    (NatIso.isIso_map_iff (Lw).mapDerivedCategoryFactors _).mpr hQiso
  have hfac : DerivedCategory.Q.map (restrictRaw c P) ≫
        (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app
          (limAll.mapCochainComplexPlus.obj (P.restrictedAll c)) ≫
        DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app (P.restrictedAll c)) =
      DerivedCategory.Q.map (restrictRaw c P ≫ (limAll.mapHomologicalComplex upZ).map rAll.hom) ≫
        (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app (limAll.mapCochainComplexPlus.obj J) ≫
        DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app J) ≫
        (DerivedCategory.Plus.ι.mapIso
          (limAll.rightDerivedFunctorPlus.mapIso (asIso (DerivedCategory.Plus.Q.map rAll)))).inv := by
    have hnat1 : DerivedCategory.Q.map ((limAll.mapHomologicalComplex upZ).map rAll.hom) ≫
          (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app (limAll.mapCochainComplexPlus.obj J) =
        (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app
          (limAll.mapCochainComplexPlus.obj (P.restrictedAll c)) ≫
        DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map (limAll.mapCochainComplexPlus.map rAll)) :=
      (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.naturality (limAll.mapCochainComplexPlus.map rAll)
    have hnat2 : DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map (limAll.mapCochainComplexPlus.map rAll)) ≫
          DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app J) =
        DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app (P.restrictedAll c)) ≫
          DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map rAll)) := by
      have hn := congrArg DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.naturality rAll)
      rw [DerivedCategory.Plus.ι.map_comp, DerivedCategory.Plus.ι.map_comp] at hn
      exact hn
    have hnat3 : DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app (P.restrictedAll c)) =
        DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map (limAll.mapCochainComplexPlus.map rAll)) ≫
        DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app J) ≫
        (DerivedCategory.Plus.ι.mapIso
          (limAll.rightDerivedFunctorPlus.mapIso (asIso (DerivedCategory.Plus.Q.map rAll)))).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      exact hnat2.symm
    rw [hnat3, ← Category.assoc ((DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app _),
      ← hnat1, DerivedCategory.Q.map_comp]
    simp only [Category.assoc]
  let m1 := DerivedCategory.Q.map (restrictRaw c P) ≫
      (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app
        (limAll.mapCochainComplexPlus.obj (P.restrictedAll c)) ≫
      DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app (P.restrictedAll c))
  let m2 := (DerivedCategory.Plus.ι.mapIso (limAll.rightDerivedFunctorPlus.mapIso
      (asIso (DerivedCategory.Plus.Q.map (augmentAllE c P))))).inv
  let m3 := (genericCompare (P.raisedNerves c)).inv
  have hmidIso : IsIso ((Lw).mapDerivedCategory.map m1) := by
    dsimp only [m1]
    rw [hfac, (Lw).mapDerivedCategory.map_comp, (Lw).mapDerivedCategory.map_comp,
      (Lw).mapDerivedCategory.map_comp]
    infer_instance
  have hsplit : siteToAlternatingHom c P =
      ((Lw).mapDerivedCategoryFactors.app (collectQ.obj (P.rings ⋙ qComplex b))).inv ≫
        (Lw).mapDerivedCategory.map m1 ≫
        (Lw).mapDerivedCategory.map m2 ≫
        (Lw).mapDerivedCategory.map m3 := by
    have hcomp : (Lw).mapDerivedCategory.map (m1 ≫ m2 ≫ m3) =
        (Lw).mapDerivedCategory.map m1 ≫ (Lw).mapDerivedCategory.map m2 ≫
          (Lw).mapDerivedCategory.map m3 :=
      ((Lw).mapDerivedCategory.map_comp m1 (m2 ≫ m3)).trans
        (congrArg (_ ≫ ·) ((Lw).mapDerivedCategory.map_comp m2 m3))
    have hassoc : m1 ≫ m2 ≫ m3 =
        DerivedCategory.Q.map (restrictRaw c P) ≫
          (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app
            (limAll.mapCochainComplexPlus.obj (P.restrictedAll c)) ≫
          DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app (P.restrictedAll c)) ≫
          m2 ≫ m3 := by
      dsimp only [m1]
      simp only [Category.assoc]
    exact congrArg (((Lw).mapDerivedCategoryFactors.app (collectQ.obj (P.rings ⋙ qComplex b))).inv ≫ ·)
      ((congrArg (Lw).mapDerivedCategory.map hassoc.symm).trans hcomp)
  have hm2 : IsIso ((Lw).mapDerivedCategory.map m2) := inferInstance
  have hm3 : IsIso ((Lw).mapDerivedCategory.map m3) := inferInstance
  have hinv : IsIso (((Lw).mapDerivedCategoryFactors.app (collectQ.obj (P.rings ⋙ qComplex b))).inv) :=
    inferInstance
  have hall : IsIso (((Lw).mapDerivedCategoryFactors.app (collectQ.obj (P.rings ⋙ qComplex b))).inv ≫
      (Lw).mapDerivedCategory.map m1 ≫ (Lw).mapDerivedCategory.map m2 ≫
        (Lw).mapDerivedCategory.map m3) :=
    IsIso.comp_isIso' hinv (IsIso.comp_isIso' hmidIso (IsIso.comp_isIso' hm2 hm3))
  exact (congrArg IsIso hsplit).mpr hall

/-- Paper: BS Remark 16.16, p. 113. Choice-free canonical isomorphism from lowered
alternating cochains to the coherent q-crystalline complex of diagrams. -/
def System.alternatingSiteExposed (P : System I) :
    (Lw).mapDerivedCategory.obj ((positive (I ⥤ M)).obj (P.alternatingAll c)) ≅
      DerivedCategory.Q.obj (collectQ.obj (P.rings ⋙ qLowerComplex b)) :=
  (@asIso _ _ _ _ (siteToAlternatingHom c P) (siteToAlternatingHom_isIso c P)).symm

/-- Naturality of `alternatingSiteExposed` with respect to any `SystemHom`. -/
theorem SystemHom.alternatingSiteExposed_natural {P Q : System I} (φ : SystemHom P Q) :
    (Lw).mapDerivedCategory.map ((positive (I ⥤ M)).map (φ.alternatingAllMap c)) ≫
        (Q.alternatingSiteExposed c).hom =
      (P.alternatingSiteExposed c).hom ≫ φ.qDiagramMap c := by
  have : IsIso (siteToAlternatingHom c P) := siteToAlternatingHom_isIso c P
  have : IsIso (siteToAlternatingHom c Q) := siteToAlternatingHom_isIso c Q
  dsimp only [System.alternatingSiteExposed, Iso.symm_hom, asIso_inv]
  rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
  exact (siteToAlternatingHom_natural c φ).symm

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104, with BS Remark 16.16.
Canonical coherent comparison between the realized normalized period envelopes and
the localized q-crystalline diagram, functorial in all strict `SystemHom`s. -/
def System.canonicalPeriodSiteIso (P : System I) :
    P.periodRealization c ≅ DerivedCategory.Q.obj (collectQ.obj (P.rings ⋙ qLowerComplex b)) :=
  P.canonicalPeriodSiteIso_unconditional c

/-- Full strict naturality of `canonicalPeriodSiteIso` with respect to any `SystemHom`. -/
theorem SystemHom.canonicalPeriodSiteIso_natural {P Q : System I} (φ : SystemHom P Q) :
    φ.periodRealizationMap c ≫ (Q.canonicalPeriodSiteIso c).hom =
      (P.canonicalPeriodSiteIso c).hom ≫ φ.qDiagramMap c :=
  (LabelMap.mk φ.map φ.naturality φ.label φ.label_naturality
    φ.value).canonicalPeriodSiteIso_unconditional_natural c

/-- Evaluation naturality of `canonicalPeriodSiteIso` along arrows of `I`. -/
theorem System.canonicalPeriodSiteIso_eval_natural (P : System I) {i j : I} (f : i ⟶ j) :
    (NatTrans.mapDerivedCategory ((evaluation I Mw).map f)).app (P.periodRealization c) ≫
        ((evaluation I Mw).obj j).mapDerivedCategory.map (P.canonicalPeriodSiteIso c).hom =
      ((evaluation I Mw).obj i).mapDerivedCategory.map (P.canonicalPeriodSiteIso c).hom ≫
        (NatTrans.mapDerivedCategory ((evaluation I Mw).map f)).app
          (DerivedCategory.Q.obj (collectQ.obj (P.rings ⋙ qLowerComplex b))) :=
  ((NatTrans.mapDerivedCategory ((evaluation I Mw).map f)).naturality _).symm

private theorem chosen_algebra_ext {K : Type} [CommRing K] {X Y : CommAlgCat.{0} K}
    {f g : X ⟶ Y} (he : f.hom.toRingHom = g.hom.toRingHom) : f = g :=
  CommAlgCat.hom_ext (AlgHom.toRingHom_injective he)

private theorem periodNerveIso_chosen_aux {R : Type} [CommRing R] [Algebra S R] {l : ℕ}
    {V : ToricPresentation l R} (q : Equations V) (A : SmoothZ) (φ : red(R) ≃+* A.obj) :
    (letI := chosenSmallEnvelopes c (present c q A φ); periodNerveIso c q A φ) =
      blockNerveIso c q A φ := by
  let s := chosenSmallEnvelopes c (present c q A φ)
  apply Iso.ext
  apply NatTrans.ext
  funext m
  have h : (periodEnvelopeIso c q A φ (s.env m)).hom.hom = (blockIso c q A φ m).hom.hom := by
    apply periodChartTest_hom_ext c ((cech q).obj m) A φ
    intro z
    obtain ⟨⟨i,j⟩, rfl⟩ := (finProdFinEquiv (m := m.len + 1) (n := l)).surjective z
    exact (periodEnvelopeIso_hom_apply c q A φ _ i j).trans (blockIso_hom_apply c q A φ m i j).symm
  rw [periodNerveIso_hom_app, blockNerveIso_hom_app]
  apply chosen_algebra_ext
  exact (periodNerveIsoAt_hom c q A φ m).trans
    ((congrArg (fun u => u.map.right.hom.toRingHom) h).trans (blockAlgebraIso_hom c q A φ m).symm)

private def chosenEnvelopedAux (P : System I) : EnvelopedSystem c I where
  sys := P
  env i := chosenSmallEnvelopes c (P.presentation c i)

private def siteMapViaAux (P : System I) (g : inDegreeZero (P.raisedNerves c) ⟶ P.restrictedAll c)
    (hg : IsIso (DerivedCategory.Plus.Q.map g)) :
    DerivedCategory.Q.obj (collectQ.obj (P.rings ⋙ qLowerComplex b)) ⟶
      (Lw).mapDerivedCategory.obj ((positive (I ⥤ M)).obj (P.alternatingAll c)) :=
  ((Lw).mapDerivedCategoryFactors.app (collectQ.obj (P.rings ⋙ qComplex b))).inv ≫
    (Lw).mapDerivedCategory.map
      (DerivedCategory.Q.map
          (collectQ.map (Functor.whiskerRight (P.restrictMap c) (CochainComplex.Plus.ι M)) ≫
            (HomologicalComplex.Hom.isoOfComponents
              (fun n => NatIso.ofComponents
                (fun i => limitObjIsoLimitCompEvaluation ((P.restrictedAll c).obj.X n) i)
                (fun f => limit_map_limitObjIsoLimitCompEvaluation_hom
                  ((P.restrictedAll c).obj.X n) f))
              (fun n m _ => NatTrans.ext (funext fun i =>
                (limit_eval_natural ((P.restrictedAll c).obj.d n m) i).symm))).inv) ≫
        (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app
          ((lim (J := Δ₁) (C := I ⥤ M)).mapCochainComplexPlus.obj (P.restrictedAll c)) ≫
        DerivedCategory.Plus.ι.map
          ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlusUnit.app (P.restrictedAll c)) ≫
        (DerivedCategory.Plus.ι.mapIso
          ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlus.mapIso
            (@asIso _ _ _ _ (DerivedCategory.Plus.Q.map g) hg))).inv ≫
        (genericCompare (P.raisedNerves c)).inv)

private theorem siteMapViaAux_congr (P : System I)
    (g g' : inDegreeZero (P.raisedNerves c) ⟶ P.restrictedAll c)
    (hg : IsIso (DerivedCategory.Plus.Q.map g)) (hg' : IsIso (DerivedCategory.Plus.Q.map g'))
    (h : g = g') : siteMapViaAux c P g hg = siteMapViaAux c P g' hg' := by
  subst h; rfl

/-- Defining formula of `canonicalPeriodSiteIso` (additive, task 2476). -/
theorem System.canonicalPeriodSiteIso_hom (P : System I) :
    (P.canonicalPeriodSiteIso c).hom =
      (P.periodExactRealizationIso c).hom ≫
        (P.normalizedAlternatingExposed c).hom ≫
        (P.alternatingSiteExposed c).hom := by
  have hblk : ((chosenEnvelopedAux c P).blockNervesIso c).hom = (P.blockNervesIso c).hom := by
    apply NatTrans.ext; funext i
    exact congrArg Iso.hom (periodNerveIso_chosen_aux c (P.B i).q (P.B i).A (P.B i).φ)
  have hex : ((chosenEnvelopedAux c P).periodExactRealizationIso c).hom =
      (P.periodExactRealizationIso c).hom :=
    congrArg (fun u => (qRealize W).map (Functor.whiskerRight u
      ((Functor.whiskeringRight _ _ _).obj (modules W) ⋙
        Hab.PeriodNormalization.moduleNormalization W))) hblk
  have htoA : (chosenEnvelopedAux c P).toAlternating c = P.toAlternatingExposed c := by
    apply NatTrans.ext; funext i; apply HomologicalComplex.hom_ext; intro n
    exact (chosenEnvelopedAux c P).toAlternating_app_f c i n
  have htoE : (chosenEnvelopedAux c P).toExtended c = P.toExtendedExposed c := by
    apply NatTrans.ext; funext i
    exact ((chosenEnvelopedAux c P).toExtended_app c i).trans
      (congrArg (fun u => _ ≫ HomologicalComplex.extendMap (NatTrans.app u i) emb) htoA)
  have hnorm : ((chosenEnvelopedAux c P).normalizedAlternating c).hom =
      (P.normalizedAlternatingExposed c).hom :=
    ((chosenEnvelopedAux c P).normalizedAlternating_hom c).trans
      (congrArg (fun u => DerivedCategory.Q.map (collectQ.map u) ≫ _) htoE)
  have haug : (chosenEnvelopedAux c P).augmentAll c = augmentAllE c P :=
    ObjectProperty.hom_ext _ ((chosenEnvelopedAux c P).augmentAll_hom c)
  have halt : (chosenEnvelopedAux c P).alternatingSite c = P.alternatingSiteExposed c := by
    apply Iso.ext_inv
    refine ((chosenEnvelopedAux c P).alternatingSite_inv c).trans
      (((chosenEnvelopedAux c P).siteToAlternating_eq c).trans ?_)
    exact siteMapViaAux_congr c P _ _
      (Localization.inverts _ (CochainComplex.Plus.quasiIso _) _
        ((chosenEnvelopedAux c P).augmentAll_quasiIso c))
      (Localization.inverts _ (CochainComplex.Plus.quasiIso _) _ (augmentAllE_quasiIso c P))
      haug
  refine (congrArg Iso.hom (P.canonicalPeriodSiteIso_unconditional_eq_of_envelopes c
    (fun i => chosenSmallEnvelopes c (P.presentation c i)))).trans
      (((chosenEnvelopedAux c P).canonicalPeriodSiteIso_hom c).trans ?_)
  exact congr (congrArg (· ≫ ·) hex)
    (congr (congrArg (· ≫ ·) hnorm) (congrArg Iso.hom halt))

/-- Evaluated at an index, `normalizedAlternatingExposed` agrees with the lift of the
inclusion of joint kernels, matching `System.normalizedAlternating_eval`
(additive, task 2476). -/
theorem System.normalizedAlternatingExposed_eval (P : System I) (i : I) :
    ((evaluation I Mw).obj i).mapDerivedCategory.map ((P.normalizedAlternatingExposed c).hom ≫
        ((Lw).mapDerivedCategoryFactors.app ((P.alternatingAll c).extend emb)).hom ≫
        DerivedCategory.Q.map (((Lw).mapExtendIso (P.alternatingAll c) emb).hom ≫
          (collectExtendIso (((Lw).mapHomologicalComplex upN).obj (P.alternatingAll c))).hom)) ≫
      (collectQEval ((((Lw).mapHomologicalComplex upN).obj (P.alternatingAll c)).asFunctor ⋙
        (emb).extendFunctor Mw) i).hom =
    (collectQEval (P.nerveModules c ⋙ Hab.PeriodNormalization.moduleNormalization W ⋙
        qLiftChains W) i).hom ≫
      DerivedCategory.Q.map (((U₁).mapExtendIso _ emb).hom ≫ HomologicalComplex.extendMap
        (((U₁).mapHomologicalComplex upN).map (System.normalizedInclusion ((P.nerveModules c).obj i)) ≫
          (changeAltIso (U₁) ((P.nerveModules c).obj i)).hom ≫
          (changeAltIso ((evaluation I M).obj i ⋙ qLower b)
            ((genericReadΔ (I ⥤ M)).obj (P.raisedNerves c))).inv) emb) := by
  have h₀ : (P.normalizedAlternatingExposed c).hom ≫
      ((Lw).mapDerivedCategoryFactors.app ((P.alternatingAll c).extend emb)).hom ≫
        DerivedCategory.Q.map (((Lw).mapExtendIso (P.alternatingAll c) emb).hom ≫
          (collectExtendIso (((Lw).mapHomologicalComplex upN).obj (P.alternatingAll c))).hom) =
      DerivedCategory.Q.map (collectQ.map (P.toExtendedExposed c)) := by
    let E := DerivedCategory.Q.mapIso
        (collectExtendIso (((Lw).mapHomologicalComplex upN).obj (P.alternatingAll c))).symm ≪≫
      DerivedCategory.Q.mapIso ((Lw).mapExtendIso (P.alternatingAll c) emb).symm ≪≫
      ((Lw).mapDerivedCategoryFactors.app ((P.alternatingAll c).extend emb)).symm
    have e₁ : (P.normalizedAlternatingExposed c).hom ≫ E.inv =
        DerivedCategory.Q.map (collectQ.map (P.toExtendedExposed c)) := by
      show (@asIso _ _ _ _ (DerivedCategory.Q.map (collectQ.map (P.toExtendedExposed c)))
        ((collectQ_isIso_iff _).mpr (toExtendedExposed_quasiIso c P)) ≪≫ E).hom ≫ E.inv = _
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) E.hom_inv_id).trans (Category.comp_id _))
    simp only [E, Iso.trans_inv, Iso.symm_inv, Category.assoc] at e₁
    rw [DerivedCategory.Q.map_comp]
    exact e₁
  have h₁ := ((evaluation I Mw).obj i).mapDerivedCategoryFactors_hom_naturality
    (collectQ.map (P.toExtendedExposed c))
  exact (congrArg (fun x => ((evaluation I Mw).obj i).mapDerivedCategory.map x ≫
    ((evaluation I Mw).obj i).mapDerivedCategoryFactors.hom.app _) h₀).trans h₁

/-- The choice-free canonical comparison `alternatingSiteExposed` coincides with
`alternatingSite`, independent of the choice of injective replacement
(additive, task 2476). -/
theorem System.alternatingSiteExposed_eq_alternatingSite (P : System I) :
    P.alternatingSiteExposed c = P.alternatingSite c := by
  let limAll := lim (J := Δ₁) (C := I ⥤ M)
  let J := P.injectiveAll c
  let rAll := P.resolveAll c
  have : IsIso (DerivedCategory.Plus.Q.map (augmentAllE c P)) :=
    plusQ_iso_idemp c (augmentAllE c P) (augmentAllE_quasiIso c P)
  have : IsIso (DerivedCategory.Plus.Q.map rAll) :=
    plusQ_iso_idemp c rAll (P.resolveAll_quasiIso c)
  have : IsIso (DerivedCategory.Q.map (((Lw).mapHomologicalComplex upZ).map (P.restrictAll c))) :=
    (isIso_Q_map_iff_quasiIso _ _).mpr (P.restrictAll_quasiIso c)
  have haug : augmentAllE c P = P.augmentAll c := by
    apply ObjectProperty.hom_ext
    exact (P.augmentAll_hom c).symm
  have hres : restrictRaw c P ≫ (limAll.mapHomologicalComplex upZ).map rAll.hom =
      P.restrictAll c := by
    ext n : 1
    apply NatTrans.ext
    funext i
    have h₀ : (((evaluation I M).obj i).mapHomologicalComplex upZ).map (limRestrictedE c P).inv =
        (limEvalIso (P.restrictedAll c).obj i).inv := by
      ext m : 1
      rfl
    have h₁ := limEvalIso_natural rAll.hom i
    have h₂ : (limEvalIso (P.restrictedAll c).obj i).inv ≫
        (((evaluation I M).obj i).mapHomologicalComplex upZ).map
          ((limAll.mapHomologicalComplex upZ).map rAll.hom) =
        (lim.mapHomologicalComplex upZ).map
          ((((Functor.whiskeringRight Δ₁ _ M).obj ((evaluation I M).obj i)).mapHomologicalComplex
            upZ).map rAll.hom) ≫ (limEvalIso J.obj i).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact h₁
    let E := ((evaluation I M).obj i).mapHomologicalComplex upZ
    have hL : E.map (restrictRaw c P ≫ (limAll.mapHomologicalComplex upZ).map rAll.hom) =
        (((P.restrictMap c).app i).hom ≫ (lim.mapHomologicalComplex upZ).map
          ((((Functor.whiskeringRight Δ₁ _ M).obj ((evaluation I M).obj i)).mapHomologicalComplex
            upZ).map rAll.hom)) ≫ (limEvalIso J.obj i).inv := by
      dsimp only [restrictRaw]
      rw [Category.assoc, E.map_comp, E.map_comp, h₀]
      erw [h₂]
      exact (Category.assoc _ _ _).symm
    exact congrArg (fun f => f.f n) (hL.trans (P.restrictAll_evaluation c i).symm)
  have hfac : DerivedCategory.Q.map (restrictRaw c P) ≫
        (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app
          (limAll.mapCochainComplexPlus.obj (P.restrictedAll c)) ≫
        DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app (P.restrictedAll c)) =
      DerivedCategory.Q.map (P.restrictAll c) ≫
        (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app (limAll.mapCochainComplexPlus.obj J) ≫
        DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app J) ≫
        (DerivedCategory.Plus.ι.mapIso
          (limAll.rightDerivedFunctorPlus.mapIso (asIso (DerivedCategory.Plus.Q.map rAll)))).inv := by
    have hnat1 : DerivedCategory.Q.map ((limAll.mapHomologicalComplex upZ).map rAll.hom) ≫
          (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app (limAll.mapCochainComplexPlus.obj J) =
        (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app
          (limAll.mapCochainComplexPlus.obj (P.restrictedAll c)) ≫
        DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map (limAll.mapCochainComplexPlus.map rAll)) :=
      (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.naturality (limAll.mapCochainComplexPlus.map rAll)
    have hnat2 : DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map (limAll.mapCochainComplexPlus.map rAll)) ≫
          DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app J) =
        DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app (P.restrictedAll c)) ≫
          DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlus.map (DerivedCategory.Plus.Q.map rAll)) := by
      have hn := congrArg DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.naturality rAll)
      rw [DerivedCategory.Plus.ι.map_comp, DerivedCategory.Plus.ι.map_comp] at hn
      exact hn
    have hnat3 : DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app (P.restrictedAll c)) =
        DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map (limAll.mapCochainComplexPlus.map rAll)) ≫
        DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app J) ≫
        (DerivedCategory.Plus.ι.mapIso
          (limAll.rightDerivedFunctorPlus.mapIso (asIso (DerivedCategory.Plus.Q.map rAll)))).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      exact hnat2.symm
    rw [hnat3, ← Category.assoc ((DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app _),
      ← hnat1, ← Category.assoc (DerivedCategory.Q.map (restrictRaw c P)),
      ← Category.assoc (DerivedCategory.Q.map (restrictRaw c P)),
      ← DerivedCategory.Q.map_comp, hres]
    simp only [Category.assoc]
  have hmid :
      DerivedCategory.Q.map (restrictRaw c P) ≫
          (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app
            (limAll.mapCochainComplexPlus.obj (P.restrictedAll c)) ≫
          DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app (P.restrictedAll c)) ≫
          (DerivedCategory.Plus.ι.mapIso
            (limAll.rightDerivedFunctorPlus.mapIso
              (asIso (DerivedCategory.Plus.Q.map (augmentAllE c P))))).inv ≫
          (genericCompare (P.raisedNerves c)).inv =
        DerivedCategory.Q.map (P.restrictAll c) ≫ (P.derivedAll c).hom := by
    let eAug := DerivedCategory.Plus.ι.mapIso
      (limAll.rightDerivedFunctorPlus.mapIso (asIso (DerivedCategory.Plus.Q.map (augmentAllE c P))))
    let eRes := DerivedCategory.Plus.ι.mapIso
      (limAll.rightDerivedFunctorPlus.mapIso (asIso (DerivedCategory.Plus.Q.map rAll)))
    have h1 := congrArg (· ≫ eAug.inv ≫ (genericCompare (P.raisedNerves c)).inv) hfac
    have hL :
        DerivedCategory.Q.map (restrictRaw c P) ≫
            (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app
              (limAll.mapCochainComplexPlus.obj (P.restrictedAll c)) ≫
            DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app (P.restrictedAll c)) ≫
            eAug.inv ≫ (genericCompare (P.raisedNerves c)).inv =
          (DerivedCategory.Q.map (restrictRaw c P) ≫
            (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app
              (limAll.mapCochainComplexPlus.obj (P.restrictedAll c)) ≫
            DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app (P.restrictedAll c))) ≫
            eAug.inv ≫ (genericCompare (P.raisedNerves c)).inv :=
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
    have hcomp : DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlus.map
          (DerivedCategory.Plus.Q.map (P.augmentAll c ≫ rAll))) =
        eAug.hom ≫ eRes.hom := by
      dsimp only [eAug, eRes]
      rw [← haug]
      simp only [Functor.mapIso_hom, asIso_hom, Functor.map_comp]
    have hcancel :
        DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app J) ≫
            eRes.inv ≫ eAug.inv ≫ (genericCompare (P.raisedNerves c)).inv =
          (P.derivedAll c).hom := by
      have hd := P.derivedAll_hom_fac c
      rw [hcomp] at hd
      rw [← hd]
      have ha :
          ((P.derivedAll c).hom ≫ (genericCompare (P.raisedNerves c)).hom ≫ eAug.hom ≫ eRes.hom) ≫
              eRes.inv ≫ eAug.inv ≫ (genericCompare (P.raisedNerves c)).inv =
            (P.derivedAll c).hom ≫ (genericCompare (P.raisedNerves c)).hom ≫
              eAug.hom ≫ (eRes.hom ≫ eRes.inv) ≫ eAug.inv ≫ (genericCompare (P.raisedNerves c)).inv :=
        (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
            ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)))))
      have ha' :
          (P.derivedAll c).hom ≫ (genericCompare (P.raisedNerves c)).hom ≫
              eAug.hom ≫ (eRes.hom ≫ eRes.inv) ≫ eAug.inv ≫ (genericCompare (P.raisedNerves c)).inv =
            (P.derivedAll c).hom ≫ (genericCompare (P.raisedNerves c)).hom ≫
              eAug.hom ≫ eAug.inv ≫ (genericCompare (P.raisedNerves c)).inv :=
        congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
          ((congrArg (· ≫ _) eRes.hom_inv_id).trans (Category.id_comp _))))
      have hb :
          (P.derivedAll c).hom ≫ (genericCompare (P.raisedNerves c)).hom ≫
              eAug.hom ≫ eAug.inv ≫ (genericCompare (P.raisedNerves c)).inv =
            (P.derivedAll c).hom ≫ (genericCompare (P.raisedNerves c)).hom ≫
              (genericCompare (P.raisedNerves c)).inv :=
        congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) eAug.hom_inv_id).trans (Category.id_comp _))))
      have hc :
          (P.derivedAll c).hom ≫ (genericCompare (P.raisedNerves c)).hom ≫
              (genericCompare (P.raisedNerves c)).inv =
            (P.derivedAll c).hom :=
        (congrArg (_ ≫ ·) (Iso.hom_inv_id (genericCompare (P.raisedNerves c)))).trans
          (Category.comp_id _)
      exact ha.trans (ha'.trans (hb.trans hc))
    have hR :
        (DerivedCategory.Q.map (P.restrictAll c) ≫
            (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app (limAll.mapCochainComplexPlus.obj J) ≫
            DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app J) ≫
            eRes.inv) ≫
          eAug.inv ≫ (genericCompare (P.raisedNerves c)).inv =
        DerivedCategory.Q.map (P.restrictAll c) ≫ (P.derivedAll c).hom := by
      refine (Category.assoc _ _ _).trans ?_
      refine congrArg (_ ≫ ·) ?_
      have h0 : ((DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app (limAll.mapCochainComplexPlus.obj J) ≫
          DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app J) ≫ eRes.inv) =
        DerivedCategory.Plus.ι.map (limAll.rightDerivedFunctorPlusUnit.app J) ≫ eRes.inv :=
        Category.id_comp _
      exact (congrArg (· ≫ _) h0).trans ((Category.assoc _ _ _).trans hcancel)
    exact hL.trans (h1.trans hR)
  have hinv : siteToAlternatingHom c P = (P.alternatingSite c).inv := by
    have hs : siteToAlternatingHom c P =
        ((Lw).mapDerivedCategoryFactors.app (collectQ.obj (P.rings ⋙ qComplex b))).inv ≫
          (Lw).mapDerivedCategory.map (DerivedCategory.Q.map (P.restrictAll c) ≫ (P.derivedAll c).hom) := by
      dsimp only [siteToAlternatingHom]
      exact congrArg (((Lw).mapDerivedCategoryFactors.app _).inv ≫ (Lw).mapDerivedCategory.map ·) hmid
    have hnat : ((Lw).mapDerivedCategoryFactors.app (collectQ.obj (P.rings ⋙ qComplex b))).inv ≫
          (Lw).mapDerivedCategory.map (DerivedCategory.Q.map (P.restrictAll c)) =
        DerivedCategory.Q.map (((Lw).mapHomologicalComplex upZ).map (P.restrictAll c)) ≫
          ((Lw).mapDerivedCategoryFactors.app ((limAll.mapHomologicalComplex upZ).obj J.obj)).inv :=
      ((Lw).mapDerivedCategoryFactors.inv.naturality (P.restrictAll c)).symm
    have hsite : siteToAlternatingHom c P =
        DerivedCategory.Q.map (((Lw).mapHomologicalComplex upZ).map (P.restrictAll c)) ≫
          ((Lw).mapDerivedCategoryFactors.app ((limAll.mapHomologicalComplex upZ).obj J.obj)).inv ≫
          (Lw).mapDerivedCategory.map (P.derivedAll c).hom := by
      rw [hs, (Lw).mapDerivedCategory.map_comp, ← Category.assoc, hnat, Category.assoc]
    have hprod : (P.alternatingSite c).hom ≫ siteToAlternatingHom c P = 𝟙 _ := by
      have h1 : (P.alternatingSite c).hom ≫ siteToAlternatingHom c P =
          ((P.alternatingSite c).hom ≫
            DerivedCategory.Q.map (((Lw).mapHomologicalComplex upZ).map (P.restrictAll c))) ≫
          ((Lw).mapDerivedCategoryFactors.app ((limAll.mapHomologicalComplex upZ).obj J.obj)).inv ≫
          (Lw).mapDerivedCategory.map (P.derivedAll c).hom :=
        (congrArg ((P.alternatingSite c).hom ≫ ·) hsite).trans (Category.assoc _ _ _).symm
      have h2 : ((P.alternatingSite c).hom ≫
            DerivedCategory.Q.map (((Lw).mapHomologicalComplex upZ).map (P.restrictAll c))) ≫
          ((Lw).mapDerivedCategoryFactors.app ((limAll.mapHomologicalComplex upZ).obj J.obj)).inv ≫
          (Lw).mapDerivedCategory.map (P.derivedAll c).hom =
          ((Lw).mapDerivedCategory.map (P.derivedAll c).inv ≫
            ((Lw).mapDerivedCategoryFactors.app ((limAll.mapHomologicalComplex upZ).obj J.obj)).hom) ≫
          ((Lw).mapDerivedCategoryFactors.app ((limAll.mapHomologicalComplex upZ).obj J.obj)).inv ≫
          (Lw).mapDerivedCategory.map (P.derivedAll c).hom :=
        congrArg (· ≫ _) (P.alternatingSite_hom_fac c)
      have h3 : ((Lw).mapDerivedCategory.map (P.derivedAll c).inv ≫
            ((Lw).mapDerivedCategoryFactors.app ((limAll.mapHomologicalComplex upZ).obj J.obj)).hom) ≫
          ((Lw).mapDerivedCategoryFactors.app ((limAll.mapHomologicalComplex upZ).obj J.obj)).inv ≫
          (Lw).mapDerivedCategory.map (P.derivedAll c).hom = 𝟙 _ := by
        rw [Category.assoc, Iso.hom_inv_id_assoc, ← (Lw).mapDerivedCategory.map_comp,
          Iso.inv_hom_id, (Lw).mapDerivedCategory.map_id]
      exact h1.trans (h2.trans h3)
    exact (Iso.cancel_iso_hom_left (P.alternatingSite c) _ _).mp
      (hprod.trans (Iso.hom_inv_id (P.alternatingSite c)).symm)
  have : IsIso (siteToAlternatingHom c P) := siteToAlternatingHom_isIso c P
  have hsymm : (P.alternatingSiteExposed c).symm = (P.alternatingSite c).symm :=
    Iso.ext hinv
  exact Iso.ext (congrArg Iso.inv hsymm)

/-- Componentwise formula for `toAlternatingExposed` (additive, task 2497). -/
theorem System.toAlternatingExposed_app_f (P : System I) (i : I) (n : ℕ) :
    ((P.toAlternatingExposed c).app i).f n =
      (U₁).map ((System.normalizedInclusion ((P.nerveModules c).obj i)).f n) := by
  rfl

/-- Defining formula of `toExtendedExposed` at an index (additive, task 2497). -/
theorem System.toExtendedExposed_app (P : System I) (i : I) :
    (P.toExtendedExposed c).app i =
      ((U₁).mapExtendIso
          ((Hab.PeriodNormalization.moduleNormalization W).obj ((P.nerveModules c).obj i))
          emb).hom ≫
        HomologicalComplex.extendMap ((P.toAlternatingExposed c).app i) emb := by
  rfl

/-- Defining formula of `normalizedAlternatingExposed` (additive, task 2497). -/
theorem System.normalizedAlternatingExposed_hom (P : System I) :
    (P.normalizedAlternatingExposed c).hom =
      DerivedCategory.Q.map (collectQ.map (P.toExtendedExposed c)) ≫
      DerivedCategory.Q.map
        (collectExtendIso (((Lw).mapHomologicalComplex upN).obj (P.alternatingAll c))).inv ≫
      DerivedCategory.Q.map ((Lw).mapExtendIso (P.alternatingAll c) emb).inv ≫
      ((Lw).mapDerivedCategoryFactors.app ((P.alternatingAll c).extend emb)).inv := by
  rfl

private theorem augmentAllE_eq (P : System I) : augmentAllE c P = P.augmentAll c := by
  apply ObjectProperty.hom_ext
  rw [P.augmentAll_hom c]
  rfl

/-- Defining formula of the inverse of `alternatingSiteExposed` (additive, task 2497). -/
theorem System.alternatingSiteExposed_inv (P : System I) :
    (P.alternatingSiteExposed c).inv =
      ((Lw).mapDerivedCategoryFactors.app (collectQ.obj (P.rings ⋙ qComplex b))).inv ≫
      (Lw).mapDerivedCategory.map
        (DerivedCategory.Q.map
            (collectQ.map (Functor.whiskerRight (P.restrictMap c) (CochainComplex.Plus.ι M)) ≫
              (HomologicalComplex.Hom.isoOfComponents
                (fun n => NatIso.ofComponents
                  (fun i => limitObjIsoLimitCompEvaluation ((P.restrictedAll c).obj.X n) i)
                  (fun f => limit_map_limitObjIsoLimitCompEvaluation_hom
                    ((P.restrictedAll c).obj.X n) f))
                (fun n m _ => NatTrans.ext (funext fun i =>
                  (limit_eval_natural ((P.restrictedAll c).obj.d n m) i).symm))).inv) ≫
          (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app
            ((lim (J := Δ₁) (C := I ⥤ M)).mapCochainComplexPlus.obj (P.restrictedAll c)) ≫
          DerivedCategory.Plus.ι.map
            ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlusUnit.app (P.restrictedAll c)) ≫
          (DerivedCategory.Plus.ι.mapIso
            ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlus.mapIso
              (@asIso _ _ _ _ (DerivedCategory.Plus.Q.map (P.augmentAll c))
                (Localization.inverts _ (CochainComplex.Plus.quasiIso _) _
                  (P.augmentAll_quasiIso c))))).inv ≫
          (genericCompare (P.raisedNerves c)).inv) := by
  have key : ∀ (g : inDegreeZero (P.raisedNerves c) ⟶ P.restrictedAll c)
      (_ : g = P.augmentAll c) (hg : IsIso (DerivedCategory.Plus.Q.map g)),
      ((Lw).mapDerivedCategoryFactors.app (collectQ.obj (P.rings ⋙ qComplex b))).inv ≫
        (Lw).mapDerivedCategory.map
          (DerivedCategory.Q.map (restrictRaw c P) ≫
            (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app
              ((lim (J := Δ₁) (C := I ⥤ M)).mapCochainComplexPlus.obj (P.restrictedAll c)) ≫
            DerivedCategory.Plus.ι.map
              ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlusUnit.app (P.restrictedAll c)) ≫
            (DerivedCategory.Plus.ι.mapIso
              ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlus.mapIso
                (@asIso _ _ _ _ (DerivedCategory.Plus.Q.map g) hg))).inv ≫
            (genericCompare (P.raisedNerves c)).inv) =
      ((Lw).mapDerivedCategoryFactors.app (collectQ.obj (P.rings ⋙ qComplex b))).inv ≫
        (Lw).mapDerivedCategory.map
          (DerivedCategory.Q.map (restrictRaw c P) ≫
            (DerivedCategory.Plus.QCompιIso (I ⥤ M)).inv.app
              ((lim (J := Δ₁) (C := I ⥤ M)).mapCochainComplexPlus.obj (P.restrictedAll c)) ≫
            DerivedCategory.Plus.ι.map
              ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlusUnit.app (P.restrictedAll c)) ≫
            (DerivedCategory.Plus.ι.mapIso
              ((lim (J := Δ₁) (C := I ⥤ M)).rightDerivedFunctorPlus.mapIso
                (@asIso _ _ _ _ (DerivedCategory.Plus.Q.map (P.augmentAll c))
                  (Localization.inverts _ (CochainComplex.Plus.quasiIso _) _
                    (P.augmentAll_quasiIso c))))).inv ≫
            (genericCompare (P.raisedNerves c)).inv) := by
    rintro g rfl hg
    rfl
  exact key (augmentAllE c P) (augmentAllE_eq c P)
    (plusQ_iso_idemp c (augmentAllE c P) (augmentAllE_quasiIso c P))

end CanonicalSite

end TestsAndRestriction

/-! ### Idempotent retraction descent on `periodRealization` and `qDiagram` -/

section IdempotentRetracts

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) {I : Type} [PartialOrder I]

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic chosenSmallEnvelopes

local notation "b" => QBase.period c
local notation "W" => QBase.ring (QBase.period c)
local notation "Mw" => (ModuleCat W : Type 2)

/-- When `e : SystemHom P P` represents the retract idempotent `r.r ≫ r.i` on rings,
`e.qDiagramMap c` is literally the retract idempotent on
`DerivedCategory.Q.obj (collectQ.obj (P.rings ⋙ qLowerComplex b))`. -/
theorem SystemHom.qDiagramMap_idem {D : I ⥤ SmoothZ} {P : System I}
    (r : Retract D P.rings) (e : SystemHom P P) (he : e.rings = r.r ≫ r.i) :
    let rQ := r.map ((Functor.whiskeringRight I SmoothZ _).obj (qLowerComplex b) ⋙
      collectQ ⋙ DerivedCategory.Q)
    e.qDiagramMap c = rQ.r ≫ rQ.i := by
  intro rQ
  dsimp only [SystemHom.qDiagramMap, rQ, Retract.map_r, Retract.map_i, Functor.comp_map]
  rw [he, whiskerRight_comp_eq, collectQ.map_comp, DerivedCategory.Q.map_comp]
  rfl

/-- An idempotent `SystemHom` induces an idempotent on `P.periodRealization c`. -/
theorem SystemHom.periodRealizationMap_idem {P : System I} (e : SystemHom P P)
    (hidem : e.comp e = e) :
    e.periodRealizationMap c ≫ e.periodRealizationMap c = e.periodRealizationMap c := by
  rw [← e.periodRealizationMap_comp c e, hidem]

/-- An idempotent `SystemHom` induces an idempotent on `P.exactRealization c`. -/
theorem SystemHom.exactRealizationMap_idem {P : System I} (e : SystemHom P P)
    (hidem : e.comp e = e) :
    e.exactRealizationMap c ≫ e.exactRealizationMap c = e.exactRealizationMap c := by
  rw [← e.exactRealizationMap_comp c e, hidem]

/-- Transport the q-diagram retract to `P.periodRealization c` along `canonicalPeriodSiteIso`. -/
@[expose] def SystemHom.retract_periodRealization {D : I ⥤ SmoothZ} {P : System I}
    (r : Retract D P.rings) :
    Retract (DerivedCategory.Q.obj (collectQ.obj (D ⋙ qLowerComplex b)))
      (P.periodRealization c) :=
  (r.map ((Functor.whiskeringRight I SmoothZ _).obj (qLowerComplex b) ⋙
    collectQ ⋙ DerivedCategory.Q)).trans
    (Retract.ofIso (P.canonicalPeriodSiteIso c).symm)

/-- The retract idempotent on `P.periodRealization c` agrees on the nose with
`e.periodRealizationMap c`. -/
theorem SystemHom.retract_periodRealization_idem {D : I ⥤ SmoothZ} {P : System I}
    (r : Retract D P.rings) (e : SystemHom P P) (he : e.rings = r.r ≫ r.i) :
    (SystemHom.retract_periodRealization c r).r ≫
        (SystemHom.retract_periodRealization c r).i =
      e.periodRealizationMap c := by
  let rQ := r.map ((Functor.whiskeringRight I SmoothZ _).obj (qLowerComplex b) ⋙
    collectQ ⋙ DerivedCategory.Q)
  have hq : e.qDiagramMap c = rQ.r ≫ rQ.i := e.qDiagramMap_idem c r he
  have hnat := e.canonicalPeriodSiteIso_natural c
  change ((P.canonicalPeriodSiteIso c).hom ≫ rQ.r) ≫ (rQ.i ≫ (P.canonicalPeriodSiteIso c).inv) =
    e.periodRealizationMap c
  calc
    ((P.canonicalPeriodSiteIso c).hom ≫ rQ.r) ≫ (rQ.i ≫ (P.canonicalPeriodSiteIso c).inv)
        = (P.canonicalPeriodSiteIso c).hom ≫ (rQ.r ≫ rQ.i) ≫
            (P.canonicalPeriodSiteIso c).inv := by simp only [Category.assoc]
    _ = ((P.canonicalPeriodSiteIso c).hom ≫ e.qDiagramMap c) ≫
          (P.canonicalPeriodSiteIso c).inv := by rw [← hq, Category.assoc]
    _ = (e.periodRealizationMap c ≫ (P.canonicalPeriodSiteIso c).hom) ≫
          (P.canonicalPeriodSiteIso c).inv := by rw [← hnat]
    _ = e.periodRealizationMap c := by
          rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Paper: Complete Theorems I.3.5.3.1–I.3.5.3.2, pp. 102–104, with BS Remark 16.16.
Every finite affine cover of a smooth scheme admits a simultaneous labelled
presentation `P`, a retract `r : Retract (rings Y U) P.rings`, a strict
idempotent `e : SystemHom P P` lifting `r.r ≫ r.i`, and a coherent retract of
`qDiagram (.period c) Y U` onto `P.periodRealization c` whose idempotent is
strictly `e.periodRealizationMap c` and intertwines `canonicalPeriodSiteIso`. -/
theorem cover_periodRealization_retract_with_idempotent
    (Y : Descent.smoothSchemes.FullSubcategory) (U : FiniteAffines Y.obj) :
    ∃ P : System U.intersections, ∃ r : Retract (rings Y U) P.rings, ∃ e : SystemHom P P,
      ∃ rP : Retract (qDiagram (.period c) Y U) (P.periodRealization c),
        e.rings = r.r ≫ r.i ∧
        e.comp e = e ∧
        rP.r ≫ rP.i = e.periodRealizationMap c ∧
        e.periodRealizationMap c ≫ (P.canonicalPeriodSiteIso c).hom =
          (P.canonicalPeriodSiteIso c).hom ≫ e.qDiagramMap c := by
  obtain ⟨P, r, e, he, hidem⟩ := cover_with_idempotent Y U
  exact ⟨P, r, e, SystemHom.retract_periodRealization c r, he, hidem,
    e.retract_periodRealization_idem c r he, e.canonicalPeriodSiteIso_natural c⟩

/-- `canonicalPeriodSiteIso` is definitionally `canonicalPeriodSiteIso_unconditional`
(additive, Batch 437). -/
theorem System.canonicalPeriodSiteIso_eq_unconditional (P : System I) :
    P.canonicalPeriodSiteIso c = P.canonicalPeriodSiteIso_unconditional c := by rfl

end IdempotentRetracts

end Functoriality

end PeriodLabels
end Masullo.Foundations.PrismaticSite
