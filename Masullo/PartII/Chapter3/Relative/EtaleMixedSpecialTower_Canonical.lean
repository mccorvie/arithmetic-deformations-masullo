module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedSpecialTower_Exchange
public import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusComparisons
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusNatIsoGlue
import StacksFrontier.Algebra.Homology.DerivedCategory.CompositionComparisonAssoc

/-!
# The exchange map and the composition isomorphisms of derived functors

General statements for Complete, Part II, Theorem II.3.5.2.2, proof, p. 189, where two limits are taken
in either order. There are two ways to write the comparison of `RG` of a complex `A L` with `RH (RB L)`
for functors `A ⋙ G ≅ B ⋙ H`: the map `exchangeUnit`, which is determined by derived units of complexes,
and the composite of the isomorphisms `R(A ⋙ G) ≅ RA ⋙ RG` and `R(B ⋙ H) ≅ RB ⋙ RH`, which are
determined by derived units on the homotopy category.

* `composeDerived_eq`: the map `composeDerived` is the composition map of derived functors.
* `exchangeUnit_eq`: the two comparisons agree.
* `exchangeTower_eq`: the case of the limits over the charts and over the orders.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.SpecialTower

open CategoryTheory CategoryTheory.Limits DerivedCategory

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-! ### The units on complexes and on the homotopy category -/

section Units

variable {C E : Type*} [Category* C] [Category* E] [Abelian C] [Abelian E] [EnoughInjectives C]
variable (F : C ⥤ E) [F.Additive]

private theorem drop_id {T : Type*} [Category* T] {a b c : T} {u : a ⟶ b} {i : b ⟶ b} {v : b ⟶ c}
    (h : i = 𝟙 b) : u ≫ i ≫ v = u ≫ v := by rw [h, Category.id_comp]

private theorem unit_split (K : CochainComplex.Plus C) : F.rightDerivedFunctorPlusUnit.app K =
    (Plus.quotientCompQhIso E).inv.app (F.mapCochainComplexPlus.obj K) ≫
      F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.quotient C).obj K) ≫
        F.rightDerivedFunctorPlus.map ((Plus.quotientCompQhIso C).hom.app K) := by
  have h : F.rightDerivedFunctorPlusUnit.app K =
      (Plus.quotientCompQhIso E).inv.app (F.mapCochainComplexPlus.obj K) ≫
        Plus.Qh.map (F.quotientCompMapHomotopyCategoryPlusIso.inv.app K) ≫
          F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.quotient C).obj K) ≫
            F.rightDerivedFunctorPlus.map ((Plus.quotientCompQhIso C).hom.app K) :=
    F.rightDerivedFunctorPlusUnit_app K
  exact h.trans (drop_id (Plus.Qh.map_id _))

private theorem unit_paste {T : Type*} [Category* T] {a b c d x y : T} {i : a ⟶ b} {u : b ⟶ c}
    {m : c ⟶ d} {t : d ⟶ y} {t' : c ⟶ x} {m' : x ⟶ y} {z : b ⟶ x} (h : m ≫ t = t' ≫ m')
    (h' : u ≫ t' = z) : (i ≫ u ≫ m) ≫ t = i ≫ z ≫ m' := by
  rw [Category.assoc, Category.assoc, h, ← h', Category.assoc]

private theorem unit_of_homotopy {W : DerivedCategory.Plus C ⥤ DerivedCategory.Plus E}
    (τ : F.rightDerivedFunctorPlus ⟶ W) (K : CochainComplex.Plus C)
    {z : Plus.Qh.obj (F.mapHomotopyCategoryPlus.obj ((HomotopyCategory.Plus.quotient C).obj K)) ⟶
      W.obj (Plus.Qh.obj ((HomotopyCategory.Plus.quotient C).obj K))}
    (h : F.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.quotient C).obj K) ≫
      τ.app (Plus.Qh.obj ((HomotopyCategory.Plus.quotient C).obj K)) = z) :
    F.rightDerivedFunctorPlusUnit.app K ≫ τ.app (Plus.Q.obj K) =
      (Plus.quotientCompQhIso E).inv.app (F.mapCochainComplexPlus.obj K) ≫ z ≫
        W.map ((Plus.quotientCompQhIso C).hom.app K) :=
  (congrArg (· ≫ τ.app (Plus.Q.obj K)) (unit_split F K)).trans
    (unit_paste (τ.naturality ((Plus.quotientCompQhIso C).hom.app K)) h)

end Units

/-! ### The composition map -/

section Compose

variable {C Y E : Type*} [Category* C] [Category* Y] [Category* E]
  [Abelian C] [Abelian Y] [Abelian E] [EnoughInjectives C] [EnoughInjectives Y]
variable (F : C ⥤ E) (B : C ⥤ Y) (H : Y ⥤ E) [F.Additive] [B.Additive] [H.Additive]

private theorem natIso_comp_unit (e : F ≅ B ⋙ H) (K : HomotopyCategory.Plus C) :
    F.rightDerivedFunctorPlusUnith.app K ≫ ((Functor.rightDerivedFunctorPlusNatIso e).hom ≫
        Functor.rightDerivedFunctorPlusComp B H).app (Plus.Qh.obj K) =
      Plus.Qh.map ((Functor.mapHomotopyCategoryPlusNatIso e).hom.app K) ≫
        H.rightDerivedFunctorPlusUnith.app (B.mapHomotopyCategoryPlus.obj K) ≫
          H.rightDerivedFunctorPlus.map (B.rightDerivedFunctorPlusUnith.app K) :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (Functor.rightDerivedFunctorPlusNatIso_hom_fac_app e K)).trans
      ((Category.assoc _ _ _).trans (congrArg (Plus.Qh.map _ ≫ ·)
        ((Functor.rightDerivedFunctorPlusComp_fac_app B H K).trans
          (Functor.qhMapCompIsoReflInv_comp B H K _)))))

private theorem compose_paste {T T' : Type*} [Category* T] [Category* T'] (R : T' ⥤ T) {a b c d : T}
    {x y z w : T'} {i : a ⟶ b} {m : b ⟶ c} {q : a ⟶ d} {j : d ⟶ c} {u : c ⟶ R.obj x}
    {p : x ⟶ y} {p' : y ⟶ x} {s : x ⟶ z} {r : z ⟶ w} (h : i ≫ m = q ≫ j) (hp : p ≫ p' = 𝟙 x) :
    i ≫ (m ≫ u ≫ R.map s) ≫ R.map r = q ≫ (j ≫ u ≫ R.map p) ≫ R.map (p' ≫ s ≫ r) := by
  have h' : R.map s ≫ R.map r = R.map p ≫ R.map (p' ≫ s ≫ r) := by
    rw [← R.map_comp, ← R.map_comp, ← Category.assoc p, hp, Category.id_comp]
  simp only [Category.assoc]
  rw [h', ← Category.assoc, h, Category.assoc]

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The map `composeDerived` of an isomorphism
`F ≅ B ⋙ H` is the isomorphism `RF ≅ R(B ⋙ H)` followed by the composition map of derived functors. -/
theorem composeDerived_eq (e : F ≅ B ⋙ H) (K : CochainComplex.Plus C) :
    (composeDerived F B H e.hom).app (Plus.Q.obj K) =
      ((Functor.rightDerivedFunctorPlusNatIso e).hom ≫
        Functor.rightDerivedFunctorPlusComp B H).app (Plus.Q.obj K) := by
  refine congrArg (fun a => a.app K) (ext_of_unit
    (s := Functor.whiskerLeft Plus.Q (composeDerived F B H e.hom))
    (r := Functor.whiskerLeft Plus.Q ((Functor.rightDerivedFunctorPlusNatIso e).hom ≫
      Functor.rightDerivedFunctorPlusComp B H))
    F.rightDerivedFunctorPlusUnit (fun J hJ => ?_) (inverts_of_derived _) fun K => ?_)
  · have := unit_isIso_of_injective F J hJ
    infer_instance
  · refine (composeDerived_unit F B H e.hom K).trans (Eq.symm ?_)
    refine (unit_of_homotopy F _ K (natIso_comp_unit F B H e _)).trans ?_
    refine (compose_paste H.rightDerivedFunctorPlus
      ((Plus.quotientCompQhIso E).inv.naturality (e.hom.mapCochainComplexPlus.app K)).symm
      ((Plus.quotientCompQhIso Y).hom_inv_id_app (B.mapCochainComplexPlus.obj K))).trans ?_
    exact congrArg (Plus.Q.map _ ≫ ·) (congrArg₂ (fun a b => a ≫ H.rightDerivedFunctorPlus.map b)
      (unit_split H (B.mapCochainComplexPlus.obj K)).symm (unit_split B K).symm)

end Compose

/-! ### The exchange map -/

section Exchange

variable {C X Y E : Type*} [Category* C] [Category* X] [Category* Y] [Category* E]
  [Abelian C] [Abelian X] [Abelian Y] [Abelian E]
  [EnoughInjectives C] [EnoughInjectives X] [EnoughInjectives Y]
variable (A : C ⥤ X) (G : X ⥤ E) (B : C ⥤ Y) (H : Y ⥤ E)
  [A.Additive] [G.Additive] [B.Additive] [H.Additive] (e : A ⋙ G ≅ B ⋙ H)

private theorem inv_paste {T : Type*} [Category* T] {a b c d : T} {k : b ⟶ a} [IsIso k] (i : b ≅ a)
    {u : d ⟶ a} {m n : b ⟶ c} (h : k = i.hom) (h' : m = n) :
    u ≫ inv k ≫ m = u ≫ i.inv ≫ n := by
  subst h
  rw [IsIso.Iso.inv_hom, h']

private theorem compose_refl (L : CochainComplex.Plus C) :
    (composeDerived (A ⋙ G) A G (𝟙 _)).app (Plus.Q.obj L) =
      (Functor.rightDerivedFunctorPlusComp A G).app (Plus.Q.obj L) := by
  refine (composeDerived_eq (A ⋙ G) A G (Iso.refl _) L).trans ?_
  rw [Functor.rightDerivedFunctorPlusNatIso_refl]
  exact Category.id_comp _

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The map `exchangeUnit` is the derived unit of `A`
followed by the inverse of the isomorphism `R(A ⋙ G) ≅ RA ⋙ RG`, the isomorphism
`R(A ⋙ G) ≅ R(B ⋙ H)` and the composition map `R(B ⋙ H) ⟶ RB ⋙ RH`. -/
theorem exchangeUnit_eq (e : B ⋙ H ≅ A ⋙ G) (hA : ∀ I, Injective I → G.rightAcyclic (A.obj I))
    (L : CochainComplex.Plus C) :
    (exchangeUnit A G B H e.symm hA).app L =
      G.rightDerivedFunctorPlus.map (A.rightDerivedFunctorPlusUnit.app L) ≫
        (Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic A G hA).inv.app (Plus.Q.obj L) ≫
          (Functor.rightDerivedFunctorPlusNatIso e).inv.app (Plus.Q.obj L) ≫
            (Functor.rightDerivedFunctorPlusComp B H).app (Plus.Q.obj L) := by
  let k := Functor.whiskerLeft Plus.Q (composeDerived (A ⋙ G) A G (𝟙 _))
  have hk (K : CochainComplex.Plus C) : IsIso (k.app K) :=
    composeDerived_isIso (A ⋙ G) A G (Iso.refl _) hA K
  have hk' : IsIso k := NatIso.isIso_of_isIso_app k
  have h₀ : (exchangeUnit A G B H e.symm hA).app L =
      G.rightDerivedFunctorPlus.map (A.rightDerivedFunctorPlusUnit.app L) ≫ inv (k.app L) ≫
        (composeDerived (A ⋙ G) B H e.inv).app (Plus.Q.obj L) :=
    congrArg (fun z => G.rightDerivedFunctorPlus.map (A.rightDerivedFunctorPlusUnit.app L) ≫ z ≫
      (composeDerived (A ⋙ G) B H e.inv).app (Plus.Q.obj L)) (NatIso.isIso_inv_app k L)
  refine h₀.trans (inv_paste
    ((Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic A G hA).app (Plus.Q.obj L))
    (compose_refl A G L) ?_)
  exact composeDerived_eq (A ⋙ G) B H e.symm L

end Exchange

section Tower

open Masullo.Foundations.ChartSite

universe u v

attribute [local instance 2000] instHasLimitsModule
attribute [local instance] orders_enoughInjectives

variable (K : Type v) [Category.{u} K] [EssentiallySmall.{u} K] (R : Type u) [CommRing R]

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The map `exchangeTower` is the derived unit of the
limit over the orders followed by the isomorphisms of derived functors which exchange the derived limit
over the charts with the derived limit over the orders. -/
theorem exchangeTower_eq (L : CochainComplex.Plus (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R))
    (h : ∀ M, Injective M →
      (lim : (K ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R).rightAcyclic ((orderLimit K R).obj M)) :
    (exchangeTower K R).app L =
      (derivedLimit R K).map ((orderLimit K R).rightDerivedFunctorPlusUnit.app L) ≫
        (Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic (orderLimit K R) lim h).inv.app
            (Plus.Q.obj L) ≫
          (Functor.rightDerivedFunctorPlusNatIso (exchangeLimits R K)).inv.app (Plus.Q.obj L) ≫
            (Functor.rightDerivedFunctorPlusComp (chartLimit K R) lim).app (Plus.Q.obj L) :=
  exchangeUnit_eq (orderLimit K R) lim (chartLimit K R) lim (exchangeLimits R K) _ L

end Tower

end Masullo.PartII.Chapter3.EtaleMixed.SpecialTower
