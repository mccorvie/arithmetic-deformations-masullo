module

public import Masullo.PartII.Chapter3.PrimeBase.AdamsCompletion_Regular
public import TauCeti.RingTheory.AdicCompletion.Iterated

/-!
# Two successive derived reflections

Paper: Complete Theorem II.3.6.4.1, p. 197. It suffices that the second parameter act injectively on all the reductions by powers of the first.
-/

public section
noncomputable section

namespace Masullo.ADIV.AllOrders.AdamsCompletion

open TauCeti CategoryTheory CategoryTheory.Limits
attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory

universe u

variable {A : Type u} [CommRing A]
variable (M : Type u) [AddCommGroup M] [Module A M]

/-- Regularity on every quotient passes to the inverse limit. -/
theorem regular_limit (I : Ideal A) (p : A)
    (hp : ∀ n : ℕ, IsSMulRegular (M ⧸ (I ^ n • ⊤ : Submodule A M)) p) :
    IsSMulRegular (AdicCompletion I M) p := by
  intro x y h
  apply AdicCompletion.ext
  intro n
  exact hp n (congrArg (fun z : AdicCompletion I M => z.val n) h)

private theorem first (I : Ideal A)
    (hI : I = ⊥ ∨ ∃ h : A, IsSMulRegular M h ∧ I = Ideal.span {h})
    (Y : DerivedCategory (ModuleCat.{u} A)) (hc : _root_.IsDerivedComplete I Y) :
    let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
    Function.Bijective (fun g : S.obj (ModuleCat.of A (AdicCompletion I M)) ⟶ Y =>
      S.map (ModuleCat.ofHom (AdicCompletion.of I M)) ≫ g) := by
  rcases hI with rfl | ⟨x,hx,rfl⟩
  · let : IsIso (ModuleCat.ofHom (AdicCompletion.of (⊥ : Ideal A) M)) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr (AdicCompletion.ofLinearEquiv ⊥ M).bijective
    let u := (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).map
      (ModuleCat.ofHom (AdicCompletion.of (⊥ : Ideal A) M))
    exact ⟨fun _ _ h => (cancel_epi u).mp h, fun f => ⟨inv u ≫ f, IsIso.hom_inv_id_assoc u f⟩⟩
  · exact principal M x hx Y (hc x (Ideal.mem_span_singleton_self _))

/-- Joint completion has the universal property on complexes, with the ordinary unit. -/
theorem joint (I : Ideal A) (p : A)
    (hI : I = ⊥ ∨ ∃ h : A, IsSMulRegular M h ∧ I = Ideal.span {h})
    (hp : ∀ n : ℕ, IsSMulRegular (M ⧸ (I ^ n • ⊤ : Submodule A M)) p)
    (Y : DerivedCategory (ModuleCat.{u} A))
    (hc : _root_.IsDerivedComplete (Ideal.span {p} ⊔ I) Y) :
    let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
    let H := Ideal.span {p} ⊔ I
    Function.Bijective (fun g : S.obj (ModuleCat.of A (AdicCompletion H M)) ⟶ Y =>
      S.map (ModuleCat.ofHom (AdicCompletion.of H M)) ≫ g) := by
  let S := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
  let J := Ideal.span {p}
  let H := J ⊔ I
  let c := AdicCompletion.iteratedEquivSup M hp
  let u := ModuleCat.ofHom (AdicCompletion.of I M)
  let v := ModuleCat.ofHom (AdicCompletion.of J (AdicCompletion I M))
  let e := S.mapIso c.toModuleIso
  have he : Function.Bijective (fun g : S.obj (ModuleCat.of A (AdicCompletion H M)) ⟶ Y =>
      e.hom ≫ g) :=
    ⟨fun _ _ h => (cancel_epi e.hom).mp h, fun f => ⟨e.inv ≫ f, e.hom_inv_id_assoc f⟩⟩
  have h : Function.Bijective (fun g : S.obj (ModuleCat.of A (AdicCompletion H M)) ⟶ Y =>
      S.map u ≫ S.map v ≫ S.map c.toModuleIso.hom ≫ g) :=
    (first M I hI Y (fun x hx => hc x (Ideal.mem_sup_right hx))).comp
      ((principal _ p (regular_limit M I p hp) Y
        (hc p (Ideal.mem_sup_left (Ideal.mem_span_singleton_self p)))).comp he)
  have hu : ModuleCat.ofHom (AdicCompletion.of H M) = u ≫ v ≫ c.toModuleIso.hom := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x =>
      ((AdicCompletion.iteratedEquivSup_apply hp
        (AdicCompletion.of J _ (AdicCompletion.of I M x))).trans
        (AdicCompletion.iteratedToSup_of_of J I M x)).symm
  change Function.Bijective (fun g : S.obj (ModuleCat.of A (AdicCompletion H M)) ⟶ Y =>
      S.map (ModuleCat.ofHom (AdicCompletion.of H M)) ≫ g)
  rw [hu, S.map_comp, S.map_comp]
  simpa only [Category.assoc] using h

end Masullo.ADIV.AllOrders.AdamsCompletion
