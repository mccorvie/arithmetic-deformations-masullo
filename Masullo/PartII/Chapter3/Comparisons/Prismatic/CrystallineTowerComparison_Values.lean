module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineSiteTower_Sections
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ULiftUnit

/-!
# Evaluation of sheaves of modules on thickenings

Complete, Theorem II.3.8.2.1, pp. 208–209.

Let `B` be the small crystalline site over `D`. The value of a sheaf of modules at a thickening is a
module over the functions on the thickening, hence over `D`. This gives the functor `values` from
sheaves of modules to diagrams of `D`-modules on all thickenings. On the structure sheaf it is the
diagram `functions` of rings of functions, in the next module universe.

Let `V` be a thickening which has an arrow to an object of the finite site `Tₙ`. Then a section of a
sheaf over `Tₙ` has a value at `V` (`levelValue`). It does not depend on the arrow. These values are
natural in `V` and in the sheaf, and they are compatible with restriction from `Tₙ₊₁` to `Tₙ`.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Evaluation

open CategoryTheory AlgebraicGeometry Opposite Crystalline
open Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite
open Masullo.ADIV.PrimeComparison.CrystallineTower.SiteTower
open Stacks.SheafOfModules (uliftUnit)

universe u

variable {D : Type u} [CommRing D] (p : Nat.Primes)
local instance valuesFactPrime : Fact p.val.Prime := ⟨p.property⟩
variable [Algebra (DividedPowers.IntegersAtPrime p.val) D]
  (γ : DividedPowers (Ideal.span {(p.val : D)}))
  {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of (D ⧸ Ideal.span {(p.val : D)})))

attribute [local instance high] instHasSheafifyAddCommGrpCat
  instWEqualsLocallyBijectiveAddCommGrpCat
attribute [local instance] continuous cocontinuous

section Scalars

/-- The structure map from the base to the functions on a thickening. -/
@[expose] def scalarsAt (V : (CrystallineThickening (site p γ g))ᵒᵖ) :
    D →+* (structurePresheaf (site p γ g)).obj V :=
  (V.unop.obj.toBase.hom.appTop).hom.comp (scalars p γ g)

/-- Arrows of thickenings respect the structure maps. -/
theorem scalarsAt_map {V W : (CrystallineThickening (site p γ g))ᵒᵖ} (t : V ⟶ W) (d : D) :
    (structurePresheaf (site p γ g)).map t (scalarsAt p γ g V d) = scalarsAt p γ g W d := by
  have h := congrArg (fun a => (DividedPowerScheme.Hom.hom a).appTop) t.unop.hom.base_naturality
  refine Eq.trans ?_ (ConcreteCategory.congr_hom h (scalars p γ g d))
  rfl

/-- The functions on thickenings, as modules over the base. -/
@[expose] def functions : (CrystallineThickening (site p γ g))ᵒᵖ ⥤ ModuleCat.{u} D where
  obj V := (ModuleCat.restrictScalars (scalarsAt p γ g V)).obj
    (ModuleCat.of ((structurePresheaf (site p γ g)).obj V)
      ((structurePresheaf (site p γ g)).obj V))
  map {V W} t := ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars (scalarsAt p γ g V)).obj
      (ModuleCat.of ((structurePresheaf (site p γ g)).obj V)
        ((structurePresheaf (site p γ g)).obj V)))
    (Y := (ModuleCat.restrictScalars (scalarsAt p γ g W)).obj
      (ModuleCat.of ((structurePresheaf (site p γ g)).obj W)
        ((structurePresheaf (site p γ g)).obj W)))
    { toFun := (structurePresheaf (site p γ g)).map t
      map_add' := map_add ((structurePresheaf (site p γ g)).map t).hom
      map_smul' := fun d x =>
        (map_mul ((structurePresheaf (site p γ g)).map t).hom (scalarsAt p γ g V d) x).trans
          (congrArg (· * (structurePresheaf (site p γ g)).map t x) (scalarsAt_map p γ g t d)) }
  map_id V := ModuleCat.hom_ext (LinearMap.ext fun x =>
    ConcreteCategory.congr_hom ((structurePresheaf (site p γ g)).map_id V) x)
  map_comp t t' := ModuleCat.hom_ext (LinearMap.ext fun x =>
    ConcreteCategory.congr_hom ((structurePresheaf (site p γ g)).map_comp t t') x)

end Scalars

section Values

/-- The value of a sheaf of modules at a thickening, as a module over the base. -/
@[expose] def valueModule (N : ModuleSheaf (site p γ g))
    (V : (CrystallineThickening (site p γ g))ᵒᵖ) : ModuleCat.{u+1} D :=
  (ModuleCat.restrictScalars (show D →+* (SmallSite.structureSheaf (site p γ g)).obj.obj V from
    scalarsAt p γ g V)).obj (N.val.obj V)

/-- Restriction along an arrow of thickenings. -/
@[expose] def valueRestrict (N : ModuleSheaf (site p γ g))
    {V W : (CrystallineThickening (site p γ g))ᵒᵖ} (t : V ⟶ W) :
    valueModule p γ g N V ⟶ valueModule p γ g N W :=
  ModuleCat.ofHom (X := valueModule p γ g N V) (Y := valueModule p γ g N W)
    { toFun := fun x => N.val.presheaf.map t x
      map_add' := fun x y => map_add (N.val.presheaf.map t).hom x y
      map_smul' := fun d x => (N.val.map_smul t (scalarsAt p γ g V d) x).trans
        (congrArg (· • N.val.presheaf.map t x) (scalarsAt_map p γ g t d)) }

/-- Paper: Complete Theorem II.3.8.2.1, p. 208. Evaluation of sheaves of modules at all
thickenings, as diagrams of modules over the base. -/
@[expose] def values : ModuleSheaf (site p γ g) ⥤
    (CrystallineThickening (site p γ g))ᵒᵖ ⥤ ModuleCat.{u+1} D where
  obj N :=
    { obj := valueModule p γ g N
      map := valueRestrict p γ g N
      map_id := fun V => ModuleCat.hom_ext (LinearMap.ext fun x =>
        ConcreteCategory.congr_hom (N.val.presheaf.map_id V) x)
      map_comp := fun t t' => ModuleCat.hom_ext (LinearMap.ext fun x =>
        ConcreteCategory.congr_hom (N.val.presheaf.map_comp t t') x) }
  map {N N'} k :=
    { app := fun V => ModuleCat.ofHom (X := valueModule p γ g N V) (Y := valueModule p γ g N' V)
        { toFun := fun x => k.val.app V x
          map_add' := fun x y => map_add (k.val.app V).hom x y
          map_smul' := fun d x => map_smul (k.val.app V).hom
            (show (SmallSite.structureSheaf (site p γ g)).obj.obj V from scalarsAt p γ g V d)
            (show N.val.obj V from x) }
      naturality := fun _ _ t => ModuleCat.hom_ext (LinearMap.ext fun x =>
        PresheafOfModules.naturality_apply k.val t x) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Evaluation is additive. -/
instance values_additive : (values p γ g).Additive where
  map_add := NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

/-- The values of the structure sheaf are the functions, in the next module universe. -/
@[expose] def valuesUnit :
    (values p γ g).obj (uliftUnit.{u+1} (SmallSite.structureSheaf (site p γ g))) ≅
      functions p γ g ⋙ ModuleCat.uliftFunctor.{u+1,u} D :=
  Iso.refl _

end Values

section Levels

variable {p γ g} {n : ℕ} {N N' : ModuleSheaf (site p γ g)}

private theorem map_twice (N : ModuleSheaf (site p γ g))
    {U V W : (CrystallineThickening (site p γ g))ᵒᵖ} (s : U ⟶ V) (t : V ⟶ W)
    (x : N.val.presheaf.obj U) :
    N.val.presheaf.map t (N.val.presheaf.map s x) = N.val.presheaf.map (s ≫ t) x :=
  (ConcreteCategory.congr_hom (N.val.presheaf.map_comp s t) x).symm

private theorem value_unique (x : ((restrict p γ g n).obj N).sections)
    {V : CrystallineThickening (site p γ g)} {A A' : CrystallineThickening (finiteSite p γ g n)}
    (f : V ⟶ (inclusion p γ g n).obj A) (f' : V ⟶ (inclusion p γ g n).obj A') :
    N.val.presheaf.map f.op (x.val (op A)) = N.val.presheaf.map f'.op (x.val (op A')) := by
  obtain ⟨Z, ⟨e⟩⟩ := sieve p γ g n f
  have key {C : CrystallineThickening (finiteSite p γ g n)} (k : V ⟶ (inclusion p γ g n).obj C) :
      N.val.presheaf.map k.op (x.val (op C)) = N.val.presheaf.map e.hom.op (x.val (op Z)) := by
    let t := (fullyFaithful p γ g n).preimage (e.inv ≫ k)
    have h : e.hom ≫ (inclusion p γ g n).map t = k := by
      rw [(fullyFaithful p γ g n).map_preimage, e.hom_inv_id_assoc]
    have hx : N.val.presheaf.map ((inclusion p γ g n).map t).op (x.val (op C)) = x.val (op Z) :=
      x.property t.op
    rw [← h, op_comp, ← hx]
    exact (map_twice N ((inclusion p γ g n).map t).op e.hom.op
      (show N.val.presheaf.obj (op ((inclusion p γ g n).obj C)) from x.val (op C))).symm
  exact (key f).trans (key f').symm

variable (n N) in
/-- The value of a section over the finite site `Tₙ` at a thickening `V` with an arrow to an object
of `Tₙ`. -/
@[expose] def levelValue (V : (CrystallineThickening (site p γ g))ᵒᵖ)
    (hV : ∃ A, Nonempty (V.unop ⟶ (inclusion p γ g n).obj A)) :
    (levelSections p γ g n).obj N ⟶ valueModule p γ g N V :=
  ModuleCat.ofHom (X := (levelSections p γ g n).obj N) (Y := valueModule p γ g N V)
    { toFun := fun x => N.val.presheaf.map hV.choose_spec.some.op
        ((show ((restrict p γ g n).obj N).sections from x).val (op hV.choose))
      map_add' := fun _ _ => map_add (N.val.presheaf.map hV.choose_spec.some.op).hom _ _
      map_smul' := fun d _ => (N.val.map_smul hV.choose_spec.some.op _ _).trans
        (congrArg (· • _) (scalarsAt_map p γ g hV.choose_spec.some.op d)) }

/-- Every arrow to an object of `Tₙ` computes the value. -/
theorem levelValue_eq (x : ((restrict p γ g n).obj N).sections)
    {V : (CrystallineThickening (site p γ g))ᵒᵖ} {A : CrystallineThickening (finiteSite p γ g n)}
    (f : V.unop ⟶ (inclusion p γ g n).obj A)
    (hV : ∃ A, Nonempty (V.unop ⟶ (inclusion p γ g n).obj A)) :
    (levelValue n N V hV).hom x = N.val.presheaf.map f.op (x.val (op A)) :=
  value_unique x _ f

/-- The values are natural in the thickening. -/
theorem levelValue_restrict {V W : (CrystallineThickening (site p γ g))ᵒᵖ} (t : V ⟶ W)
    (hV : ∃ A, Nonempty (V.unop ⟶ (inclusion p γ g n).obj A))
    (hW : ∃ A, Nonempty (W.unop ⟶ (inclusion p γ g n).obj A)) :
    levelValue n N V hV ≫ valueRestrict p γ g N t = levelValue n N W hW := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨A, ⟨f⟩⟩ := hV
  refine (congrArg (N.val.presheaf.map t) (levelValue_eq x f _)).trans ?_
  exact (map_twice N f.op t _).trans (levelValue_eq x (t.unop ≫ f) hW).symm

/-- The values are natural in the sheaf. -/
theorem levelValue_natural (k : N ⟶ N') (V : (CrystallineThickening (site p γ g))ᵒᵖ)
    (hV : ∃ A, Nonempty (V.unop ⟶ (inclusion p γ g n).obj A)) :
    (levelSections p γ g n).map k ≫ levelValue n N' V hV =
      levelValue n N V hV ≫ ((values p γ g).map k).app V :=
  ModuleCat.hom_ext (LinearMap.ext fun x =>
    (PresheafOfModules.naturality_apply k.val hV.choose_spec.some.op
      (show N.val.obj (op ((inclusion p γ g n).obj hV.choose)) from
        (show ((restrict p γ g n).obj N).sections from x).val (op hV.choose))).symm)

/-- The values are compatible with restriction from `Tₙ₊₁` to `Tₙ`. -/
theorem levelValue_step (V : (CrystallineThickening (site p γ g))ᵒᵖ)
    (hV : ∃ A, Nonempty (V.unop ⟶ (inclusion p γ g n).obj A))
    (hV' : ∃ A, Nonempty (V.unop ⟶ (inclusion p γ g (n+1)).obj A)) :
    (SiteTower.restrictStep p γ g n).app N ≫ levelValue n N V hV = levelValue (n+1) N V hV' := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨A, ⟨f⟩⟩ := hV
  refine (levelValue_eq ((SiteTower.restrictStep p γ g n).app N x) f _).trans ?_
  exact (map_twice N (stepComparison p γ g n A).op f.op _).trans
    (levelValue_eq x (f ≫ stepComparison p γ g n A) hV').symm

end Levels

end Masullo.ADIV.PrimeComparison.CrystallineTower.Evaluation
