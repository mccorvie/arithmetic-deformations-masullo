module
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_Shift
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_Restrict
import StacksFrontier.CategoryTheory.Abelian.ExtMapFunctorial
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.Restriction

/-!
# The classes on small étale sites given by sections of a big complex

Paper: Complete Theorem I.3.5.3.2, p. 103. Let `T` be a complex of sheaves on the big étale site
whose only cohomology sheaf is `H¹(T)`, and suppose that `H¹(T)` restricts to the constant sheaf
`M` on every small étale site. A section over `X` of the cycles of degree `n + 1` then gives a
class in `Hⁿ(X, M)`. These classes are natural in `X` for every morphism of schemes.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open Stacks.EtaleCohomology HomologicalComplex
universe w w' w₁ w₂ v v₁ v₂ u u₁ u₂

section Abstract
variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A] [EnoughInjectives A]
  {B : Type u₁} [Category.{v₁} B] [Abelian B] [HasExt.{w₁} B]
  {B' : Type u₂} [Category.{v₂} B'] [Abelian B'] [HasExt.{w₂} B']
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (L : B ⥤ B') [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  (G : A ⥤ B') [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- The class obtained from `e` by applying `F` and composing with maps on both sides. -/
@[expose] public def carry {Z H : A} {n : ℕ} (e : Ext.{w} Z H n) {P M : B} (s : P ⟶ F.obj Z)
    (a : F.obj H ⟶ M) : Ext.{w₁} P M n :=
  ((Ext.mk₀ s).comp (e.mapExactFunctor F) (zero_add n)).comp (Ext.mk₀ a) (add_zero n)

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

/-- A natural transformation between exact functors respects the classes. -/
public theorem carry_natural [EnoughInjectives B] (r : F ⋙ L ⟶ G) {Z H : A} {n : ℕ}
    (e : Ext.{w} Z H n)
    {P M : B} {P' M' : B'} (s : P ⟶ F.obj Z) (a : F.obj H ⟶ M) (s' : P' ⟶ G.obj Z)
    (a' : G.obj H ⟶ M') (i : P' ⟶ L.obj P) (j : L.obj M ⟶ M')
    (hs : i ≫ L.map s ≫ r.app Z = s') (ha : L.map a ≫ j = r.app H ≫ a') :
    carry L (carry.{w,w₁} F e s a) i j = carry.{w,w₂} G e s' a' := by
  have k := Stacks.ExtFunctorial.mk₀_comp_mapExactFunctor.{w,w₂} r Z n e
  have c := Stacks.ExtFunctorial.mapExactFunctor_comp_functor.{w,w₁,w₂} F L Z n e
  simp only [carry, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    Ext.mk₀_comp_mk₀_assoc]
  have t : (e.mapExactFunctor (F ⋙ L)).comp (Ext.mk₀.{w₂} (r.app H ≫ a')) (add_zero n) =
      (Ext.mk₀ (r.app Z)).comp ((e.mapExactFunctor G).comp (Ext.mk₀ a') (add_zero n))
        (zero_add n) := by
    rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero, ← k,
      Ext.comp_assoc_of_third_deg_zero]
  rw [c, ha, t, Ext.mk₀_comp_mk₀_assoc, Category.assoc, hs]
end Abstract

attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "BigSheaf" => Sheaf
  (Scheme.etaleTopology : GrothendieckTopology (Scheme : Type 1)) (AddCommGrpCat : Type 2)
local notation "ℤ₁" => (AddCommGrpCat.of (ULift ℤ) : (AddCommGrpCat : Type 2))


section Restriction
variable {X Y : Scheme.{0}} (f : X ⟶ Y)
  [HasExt.{w'} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1})]
  [HasExt.{w'} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{1})]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Pullback of étale cohomology with constant
coefficients, with extension groups in any universe. -/
@[expose] public def constantPullback (M : Ab₁) (n : ℕ) :
    Sheaf.H.{w'} ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{1}).obj M) n →+
      Sheaf.H.{w'} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{1}).obj M) n :=
  (Sheaf.H.map.{w'} ((etaleAbelianInverseImageConstantIso.{0,0} f).hom.app M) n).comp
    (etaleCohomologyRestrictionMap.{0,0,w'} f _ n)

private instance : (etaleAbelianInverseImage.{0,0} f).Additive :=
  etaleAbelianInverseImage_additive.{0,0} _

private instance : PreservesFiniteLimits (etaleAbelianInverseImage.{0,0} f) :=
  etaleAbelianInverseImage_preservesFiniteLimits.{0,0} _

private theorem pullback_carry (M : Ab₁) (n : ℕ)
    (x : Sheaf.H.{w'} ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{1}).obj M) n) :
    constantPullback f M n x = carry (etaleAbelianInverseImage.{0,0} f) x
      ((etaleAbelianInverseImageConstantIso.{0,0} f).inv.app ℤ₁)
      ((etaleAbelianInverseImageConstantIso.{0,0} f).hom.app M) := by rfl

end Restriction

variable {T : CochainComplex BigSheaf ℕ} {M : Ab₁}
  (a : ∀ X : Scheme.{0}, M ⟶ (T.homology 1).obj.obj (op X)) (n : ℕ)

attribute [local instance] HasExt.standard
attribute [local instance 10000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

section One
variable (X : Scheme.{0}) [HasExt.{w'} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1})]
  [IsIso (fromConstant X (T.homology 1) M (a X))]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The class in `Hⁿ(X, M)` of a section over `X` of
the cycles of degree `n + 1`. -/
public def sectionClass (hT : OnlyFirst T) : (T.cycles (n + 1)).obj.obj (op X) →+
    Sheaf.H.{w'} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{1}).obj M) n :=
  AddMonoidHom.mk' (fun z ↦ carry (restrictSmall X) (shiftClass hT n)
    (fromConstant X (T.cycles (n + 1)) ℤ₁ ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm z))
    (inv (fromConstant X (T.homology 1) M (a X)))) fun y z ↦ by
      rw [map_add, fromConstant_add, carry, Ext.mk₀_add, Ext.add_comp, Ext.add_comp]
      rfl

/-- Computation on a section of cycles. -/
public theorem sectionClass_apply (hT : OnlyFirst T) (z : (T.cycles (n+1)).obj.obj (op X)) :
    sectionClass.{w'} a n X hT z = carry.{2,w'} (restrictSmall X) (shiftClass hT n)
      (fromConstant X (T.cycles (n+1)) ℤ₁ ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm z))
      (inv (fromConstant X (T.homology 1) M (a X))) := by rfl

private theorem multiples_comp {G H : Ab₁} (g : G ⟶ H) (z : G) :
    (AddCommGrpCat.uliftZMultiplesAddEquiv G).symm z ≫ g =
      (AddCommGrpCat.uliftZMultiplesAddEquiv H).symm (g z) := by
  apply (AddCommGrpCat.uliftZMultiplesAddEquiv H).injective
  rw [AddEquiv.apply_symm_apply]
  have h := (AddCommGrpCat.uliftZMultiplesAddEquiv G).apply_symm_apply z
  rw [AddCommGrpCat.uliftZMultiplesAddEquiv_apply] at h ⊢
  exact congrArg g h

variable {X}

private theorem carry_inv {n : ℕ} {Z H : BigSheaf} (e : Ext.{2} Z H n)
    {P Q : Sheaf X.smallEtaleTopology AddCommGrpCat.{1}} (s : P ⟶ (restrictSmall X).obj Z)
    (b : Q ⟶ (restrictSmall X).obj H) [IsIso b] (y : Ext.{w'} P Q n) :
    y = carry (restrictSmall X) e s (inv b) ↔
      y.comp (Ext.mk₀ b) (add_zero n) =
        (Ext.mk₀ s).comp (e.mapExactFunctor (restrictSmall X)) (zero_add n) := by
  constructor
  · rintro rfl
    rw [carry, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, IsIso.inv_hom_id,
      Ext.comp_mk₀_id]
  · intro h
    rw [carry, ← h, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, IsIso.hom_inv_id,
      Ext.comp_mk₀_id]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Every class in `Hⁿ(X, M)` comes from a section. -/
public theorem sectionClass_surjective (hT : OnlyFirst T)
    (ht : TermsAcyclic.{w'} (restrictSmall X)
      ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{1}).obj ℤ₁) T) :
    Function.Surjective (sectionClass.{w'} a n X hT) := by
  intro y
  obtain ⟨s, hs⟩ := (shift_spec hT ht n).1
    (y.comp (Ext.mk₀ (fromConstant X (T.homology 1) M (a X))) (add_zero n))
  obtain ⟨s, rfl⟩ := fromConstant_surjective _ _ s
  refine ⟨AddCommGrpCat.uliftZMultiplesAddEquiv _ s, ?_⟩
  refine Eq.symm ((carry_inv _ _ _ _).mpr ?_)
  rw [AddEquiv.symm_apply_apply]
  exact hs.symm

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. A section gives the zero class exactly when it is
the differential of a section over `X`. -/
public theorem sectionClass_eq_zero (hT : OnlyFirst T)
    (ht : TermsAcyclic.{w'} (restrictSmall X)
      ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{1}).obj ℤ₁) T)
    (z : (T.cycles (n + 1)).obj.obj (op X)) :
    sectionClass.{w'} a n X hT z = 0 ↔
      ∃ t : (T.X n).obj.obj (op X), (T.toCycles n (n + 1)).hom.app (op X) t = z := by
  have h₀ : sectionClass.{w'} a n X hT z = 0 ↔ _ :=
    eq_comm.trans (carry_inv (shiftClass hT n) (fromConstant X (T.cycles (n + 1)) ℤ₁
      ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm z)) (fromConstant X (T.homology 1) M (a X)) 0)
  rw [h₀, Ext.zero_comp, eq_comm, (shift_spec hT ht n).2]
  constructor
  · rintro ⟨t, h⟩
    obtain ⟨t, rfl⟩ := fromConstant_surjective _ _ t
    refine ⟨AddCommGrpCat.uliftZMultiplesAddEquiv _ t, ?_⟩
    apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm.injective
    apply fromConstant_injective
    rw [← h, fromConstant_comp, ← multiples_comp, AddEquiv.symm_apply_apply]
  · rintro ⟨t, rfl⟩
    exact ⟨fromConstant X (T.X n) ℤ₁ ((AddCommGrpCat.uliftZMultiplesAddEquiv _).symm t),
      (fromConstant_comp _ _ _).trans (congrArg _ (multiples_comp _ _))⟩

end One

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The class of the restriction of a section along
`f : X ⟶ Y` is the pullback of the class. -/
public theorem sectionClass_natural (hT : OnlyFirst T) {X Y : Scheme.{0}} (f : X ⟶ Y)
    [HasExt.{w'} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1})]
    [HasExt.{w'} (Sheaf Y.smallEtaleTopology AddCommGrpCat.{1})]
    [IsIso (fromConstant X (T.homology 1) M (a X))]
    [IsIso (fromConstant Y (T.homology 1) M (a Y))]
    (ha : a Y ≫ (T.homology 1).obj.map f.op = a X) (z : (T.cycles (n + 1)).obj.obj (op Y)) :
    constantPullback.{w'} f M n (sectionClass.{w'} a n Y hT z) =
      sectionClass.{w'} a n X hT ((T.cycles (n + 1)).obj.map f.op z) := by
  have := Masullo.ADIV.Interpolation.NearbyCycles.Descent.Big.enough.{0}
  rw [pullback_carry]
  refine carry_natural.{2,w',w'} (restrictSmall Y) (etaleAbelianInverseImage.{0,0} f)
    (restrictSmall X) (restrictChange f) (shiftClass hT n) _ _ _ _ _ _ ?_ ?_
  · refine (congrArg (_ ≫ ·) (restrictChange_fromConstant f _ _ _)).trans ?_
    refine (Iso.inv_hom_id_app_assoc _ _ _).trans ?_
    exact congrArg _ (multiples_comp _ _)
  · have h := restrictChange_fromConstant f (T.homology 1) M (a Y)
    rw [ha] at h
    rw [Functor.map_inv, IsIso.inv_comp_eq, ← Category.assoc, h, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]

end Masullo.Complete.BettiLattices.FormalGluing
