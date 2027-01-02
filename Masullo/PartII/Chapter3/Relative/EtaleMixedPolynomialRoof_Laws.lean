module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedPolynomialRoof

/-!
# Functoriality on both complexes of the polynomial nerve

We test equality before regrouping restrictions of scalars. The outer
totalization uses the sum in each total degree. For the alternating
complex one only needs the projections to each precision.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.PolynomialRoof

open CategoryTheory Limits AffineCris PolynomialChange JointForms VerticalForms
open ModuleCat (restrictScalars)
open scoped Simplicial

universe u
local notation "Idx" => SimplexCategory × ℕᵒᵖ
local notation "upN" => ComplexShape.up ℕ
attribute [local instance] cochainSigns ModuleCat.hasLimitsOfShape

section Abstract

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  {σ : R →+* S} {τ : S →+* T} {ρ : R →+* T}
  {X : Idx ⥤ CochainComplex (ModuleCat.{u} R) ℕ}
  {Y : Idx ⥤ CochainComplex (ModuleCat.{u} S) ℕ}
  {Z : Idx ⥤ CochainComplex (ModuleCat.{u} T) ℕ}


private theorem total_id {ε : R →+* R} (h : ε = RingHom.id R)
    (i : X ⟶ X ⋙ ((restrictScalars.{u} ε).mapHomologicalComplex upN)) (hi : ∀ l k x, ((i.app l).f k) x = x)
    (k : ℕ) (x : ((totalAlexander _).obj (VerticalTotal.degreewise.obj X)).X k) : (TotalChange.map ε (Y := X) i).f k x = x := by
  subst ε
  have he : i = 𝟙 X := NatTrans.ext (funext fun l ↦ HomologicalComplex.Hom.ext
    (funext fun k ↦ ModuleCat.hom_ext (LinearMap.ext (hi l k))))
  subst i
  exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom (TotalChange.map_id X) k) x

private theorem total_comp (h : τ.comp σ = ρ)
    (i : X ⟶ Y ⋙ ((restrictScalars.{u} σ).mapHomologicalComplex upN)) (j : Y ⟶ Z ⋙ ((restrictScalars.{u} τ).mapHomologicalComplex upN)) (p : X ⟶ Z ⋙ ((restrictScalars.{u} ρ).mapHomologicalComplex upN))
    (he : ∀ l k x, (j.app l).f k ((i.app l).f k x) = (p.app l).f k x)
    (k : ℕ) (x : ((totalAlexander _).obj (VerticalTotal.degreewise.obj X)).X k) :
    (TotalChange.map τ j).f k ((TotalChange.map σ i).f k x) = (TotalChange.map ρ p).f k x := by
  subst ρ
  have hp : p = i ≫ Functor.whiskerRight j ((restrictScalars.{u} σ).mapHomologicalComplex upN) :=
    NatTrans.ext (funext fun l ↦ HomologicalComplex.Hom.ext
      (funext fun k ↦ ModuleCat.hom_ext (LinearMap.ext (fun x ↦ (he l k x).symm))))
  subst p
  exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
    (TotalChange.map_comp σ τ i j).symm k) x

variable {L : Idx ⥤ ModuleCat.{u} R} {M : Idx ⥤ ModuleCat.{u} S}
  {N : Idx ⥤ ModuleCat.{u} T}

private theorem cech_id {ε : R →+* R} (h : ε = RingHom.id R)
    (i : L ⟶ L ⋙ (restrictScalars.{u} (ε))) (hi : ∀ l x, i.app l x = x)
    (k : ℕ) (x : ((cechAlexander _).obj L).X k) : (TotalChange.cechMap (restrictScalars.{u} (ε)) i).f k x = x := by
  subst ε
  suffices (TotalChange.cechMap (restrictScalars.{u} (RingHom.id R)) i).f k = 𝟙 _ from
    ConcreteCategory.congr_hom this x
  apply TotalChange.tower_ext (restrictScalars.{u} (RingHom.id R)) ((Functor.curry.obj L).obj ⦋k⦌)
  intro m
  erw [TotalChange.cechMap_apply, Category.id_comp]
  have he : i = 𝟙 L := NatTrans.ext (funext fun l ↦ ModuleCat.hom_ext (LinearMap.ext (hi l)))
  subst i
  exact Category.comp_id _

private theorem cech_comp (h : τ.comp σ = ρ)
    (i : L ⟶ M ⋙ (restrictScalars.{u} (σ))) (j : M ⟶ N ⋙ (restrictScalars.{u} (τ))) (p : L ⟶ N ⋙ (restrictScalars.{u} (ρ)))
    (he : ∀ l x, j.app l (i.app l x) = p.app l x)
    (k : ℕ) (x : ((cechAlexander _).obj L).X k) :
    (TotalChange.cechMap (restrictScalars.{u} (τ)) j).f k ((TotalChange.cechMap (restrictScalars.{u} (σ)) i).f k x) =
      (TotalChange.cechMap (restrictScalars.{u} (ρ)) p).f k x := by
  subst ρ
  suffices (TotalChange.cechMap (restrictScalars.{u} (σ)) i).f k ≫
      (restrictScalars.{u} (σ)).map ((TotalChange.cechMap (restrictScalars.{u} (τ)) j).f k) =
      (TotalChange.cechMap (restrictScalars.{u} (τ.comp σ)) p).f k from ConcreteCategory.congr_hom this x
  apply TotalChange.tower_ext (restrictScalars.{u} (τ.comp σ)) ((Functor.curry.obj N).obj ⦋k⦌)
  intro m
  refine Eq.trans ?_ (TotalChange.cechMap_apply (restrictScalars.{u} (τ.comp σ)) p k m).symm
  let π := limit.π ((Functor.curry.obj N).obj ⦋k⦌) m
  change (_ ≫ _) ≫ (restrictScalars.{u} (σ)).map ((restrictScalars.{u} (τ)).map π) = _
  erw [Category.assoc, ← Functor.map_comp, TotalChange.cechMap_apply, Functor.map_comp,
    ← Category.assoc, TotalChange.cechMap_apply, Category.assoc]
  exact congrArg (_ ≫ ·) (ModuleCat.hom_ext (LinearMap.ext (he (⦋k⦌, m))))

end Abstract

section Powers

variable {A B E : DividedPowerRing.{u}} {S : CrisBase A} {U : CrisBase B} {V : CrisBase E}
  [Algebra.FiniteType A S.R] [Algebra.FiniteType B U.R] [Algebra.FiniteType E V.R]
  {P : CrystalPresentation S} {Q : CrystalPresentation U} {T : CrystalPresentation V}
  {c : BaseMap S U} {d : BaseMap U V} {b : BaseMap S V}

private theorem level_forms_id {e : BaseMap S S} (p : Change e P P)
    (h : ∀ x, p.hom x = x) (i : ℕᵒᵖ) (k : ℕ) (x : ((D S).obj (P.fiber i.unop)).X k) :
    (p.levels.app i).f k x = x := by
  refine DFunLike.congr_fun (Slot.word_ext (structureCrystal S) (P.fiber i.unop) k
    (f := ((p.levels.app i).f k).hom.toAddMonoidHom)
    (g := AddMonoidHom.id _) ?_) x
  intro m w
  have he := RingHom.congr_fun (level_id p h i.unop)
  exact (p.levels_word i m w).trans
    (congrArg₂ (word (P.fiber i.unop)) (he m) (funext fun a ↦ he (w a)))

private theorem forms_comp (p : Change c P Q) (v : Change d Q T) (w : Change b P T)
    (h : ∀ x, v.hom (p.hom x) = w.hom x) (i : Idx) (k : ℕ)
    (x : (((HorizontalForms.levels P.π P.surjective ⋙ D S).obj i).X k)) :
    ((powerForms v).app i).f k (((powerForms p).app i).f k x) =
      ((powerForms w).app i).f k x := by
  let Y := (HorizontalForms.levels P.π P.surjective).obj i
  let Z := (HorizontalForms.levels T.π T.surjective).obj i
  refine DFunLike.congr_fun (Slot.word_ext (structureCrystal S) Y k
    (f := (((powerForms v).app i).f k).hom.toAddMonoidHom.comp
      (((powerForms p).app i).f k).hom.toAddMonoidHom)
    (g := (((powerForms w).app i).f k).hom.toAddMonoidHom) ?_) x
  intro m z
  have hp := power_comp p v w h (𝟙 i.1) (𝟙 i.1)
  rw [Category.id_comp] at hp
  have he := RingHom.congr_fun (level_comp (power p (𝟙 i.1)) (power v (𝟙 i.1))
    (power w (𝟙 i.1)) (RingHom.congr_fun hp) i.2.unop)
  exact (congrArg (((powerForms v).app i).f k) ((power p (𝟙 i.1)).levels_word i.2 m z)).trans
    (((power v (𝟙 i.1)).levels_word i.2 _ _).trans ((congrArg₂ (word Z) (he m)
      (funext fun l ↦ he (z l))).trans ((power w (𝟙 i.1)).levels_word i.2 m z).symm))

/-- Identity substitution fixes the middle complex in every degree. -/
theorem middle_id {e : BaseMap S S} (p : Change e P P)
    (hσ : e.σ = RingHom.id A) (h : ∀ x, p.hom x = x)
    (k : ℕ) (x : (middle P).X k) : (middleMap p).f k x = x :=
  total_id hσ (powerForms p) (fun i ↦ level_forms_id (power p (𝟙 i.1))
    (RingHom.congr_fun (power_id p h i.1)) i.2) k x

/-- Successive substitutions compose on the total complex. -/
theorem middle_comp (p : Change c P Q) (v : Change d Q T) (w : Change b P T)
    (hσ : d.σ.comp c.σ = b.σ) (h : ∀ x, v.hom (p.hom x) = w.hom x)
    (k : ℕ) (x : (middle P).X k) :
    (middleMap v).f k ((middleMap p).f k x) = (middleMap w).f k x :=
  total_comp (X := HorizontalForms.levels P.π P.surjective ⋙ D S)
    (Y := HorizontalForms.levels Q.π Q.surjective ⋙ D U)
    (Z := HorizontalForms.levels T.π T.surjective ⋙ D V)
    hσ (powerForms p) (powerForms v) (powerForms w) (forms_comp p v w h) k x

/-- Identity substitution fixes the alternating complex. -/
theorem alternating_id {e : BaseMap S S} (p : Change e P P)
    (hσ : e.σ = RingHom.id A) (h : ∀ x, p.hom x = x)
    (k : ℕ) (x : (alternating P).X k) : (alternatingMap p).f k x = x :=
  cech_id hσ (siteRings p) (fun i ↦ RingHom.congr_fun (siteMap_id p h i)) k x

/-- Successive substitutions compose on the alternating complex. -/
theorem alternating_comp (p : Change c P Q) (v : Change d Q T) (w : Change b P T)
    (hσ : d.σ.comp c.σ = b.σ) (h : ∀ x, v.hom (p.hom x) = w.hom x)
    (k : ℕ) (x : (alternating P).X k) :
    (alternatingMap v).f k ((alternatingMap p).f k x) = (alternatingMap w).f k x :=
  cech_comp (L := thickenings P ⋙ rings S) (M := thickenings Q ⋙ rings U)
    (N := thickenings T ⋙ rings V) hσ (siteRings p) (siteRings v) (siteRings w)
    (fun i ↦ RingHom.congr_fun (siteMap_comp p v w h i)) k x

end Powers

end Masullo.PartII.Chapter3.EtaleMixed.PolynomialRoof
