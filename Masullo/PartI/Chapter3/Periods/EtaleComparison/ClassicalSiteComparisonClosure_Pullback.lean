module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.ClassicalSiteComparisonClosure_Torsion
import Masullo.PartI.Chapter3.Periods.EtaleComparison.ClassicalSiteComparisonClosure_Pullback_Imports

/-!
# Geometric pullback and change of coefficient universe

Paper: Complete Theorem I.3.5.3.2, p. 103. The square of inverse images
induces a square of maps on Ext. The constant sheaf units fix the two endpoints.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison
open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace
open Masullo.ADI.Scholze EtaleToClassicalSite Stacks.EtaleCohomology

local notation "pt" => Spec (CommRingCat.of ℂ)
local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "Ab₀" => (AddCommGrpCat : Type 1)
local notation "J(" T ")" => Opens.grothendieckTopology T
local notation "C(" s ")" => complexPointSpace s
local notation "Z₁" => AddCommGrpCat.of (ULift ℤ : Type 1)

attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

@[reassoc]
private theorem scalar_naturality {B : Type*} [Category* B] (σ : 𝟭 B ⟶ 𝟭 B)
    {X Y : B} (f : X ⟶ Y) : f ≫ σ.app Y = σ.app X ≫ f := σ.naturality f

section Transport

universe w w' w''

variable {A B D : Type*} [Category* A] [Category* B] [Category* D]
  [Abelian A] [Abelian B] [Abelian D]
  [HasExt.{w} A] [HasExt.{w'} B] [HasExt.{w''} D]
  {Z M : A} {Z' M' : B} {Z'' M'' : D} {n : ℕ}

private def moveExt (L : A ⥤ B) [L.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    (i : Z' ⟶ L.obj Z) (j : L.obj M ⟶ M') (x : Ext.{w} Z M n) : Ext.{w'} Z' M' n :=
  (Ext.mk₀ i).comp ((Ext.mapExactFunctor L x).comp (Ext.mk₀ j) (add_zero n)) (zero_add n)

private theorem move_comp (L : A ⥤ B) (K : B ⥤ D) [L.Additive] [K.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [PreservesFiniteLimits K] [PreservesFiniteColimits K]
    (i : Z' ⟶ L.obj Z) (j : L.obj M ⟶ M') (a : Z'' ⟶ K.obj Z') (b : K.obj M' ⟶ M'')
    (x : Ext.{w} Z M n) :
    moveExt.{w',w''} K a b (moveExt.{w,w'} L i j x) =
      moveExt.{w,w''} (L ⋙ K) (a ≫ K.map i) (K.map j ≫ b) x := by
  simp only [moveExt, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_mapExactFunctor.{w,w',w''}, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀_assoc]

private theorem move_nat {L K : A ⥤ B} [L.Additive] [K.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [PreservesFiniteLimits K] [PreservesFiniteColimits K] (τ : L ⟶ K)
    {i : Z' ⟶ L.obj Z} {j : L.obj M ⟶ M'} {a : Z' ⟶ K.obj Z} {b : K.obj M ⟶ M'}
    (hi : i ≫ τ.app Z = a) (hj : τ.app M ≫ b = j) (x : Ext.{w} Z M n) :
    moveExt.{w,w'} L i j x = moveExt.{w,w'} K a b x := by
  subst a j
  unfold moveExt
  rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero (Ext.mapExactFunctor.{w,w'} L x),
    Ext.mapExactFunctor_comp_mk₀_natTransApp, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀_assoc]

-- A discrepancy on the constant integers is a scalar on the target site.
-- An epimorphism from the integers then determines its value on the coefficients.
private theorem move_iso {T : TopCat.{0}} {L K : A ⥤ Sheaf J(T) Ab₁}
    [L.Additive] [K.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [PreservesFiniteLimits K] [PreservesFiniteColimits K] (τ : L ≅ K)
    {P : Sheaf J(T) Ab₁} (i : (constantSheaf J(T) Ab₁).obj Z₁ ≅ L.obj Z)
    (j : L.obj M ≅ P) (a : (constantSheaf J(T) Ab₁).obj Z₁ ≅ K.obj Z) (b : K.obj M ≅ P)
    (p : Z ⟶ M) [Epi p] (hp : i.hom ≫ L.map p ≫ j.hom = a.hom ≫ K.map p ≫ b.hom)
    (x : Ext.{w} Z M n) :
    moveExt.{w,2} L i.hom j.hom x = moveExt.{w,2} K a.hom b.hom x := by
  obtain ⟨σ, hσ⟩ := classicalScalar (a.hom ≫ τ.inv.app Z ≫ i.inv)
  let u : L ⟶ K := { app := fun X ↦ σ.app (L.obj X) ≫ τ.hom.app X,
                       naturality := by
                        intro X Y f
                        rw [scalar_naturality_assoc, τ.hom.naturality, Category.assoc] }
  have hi : i.hom ≫ u.app Z = a.hom := by
    change i.hom ≫ σ.app _ ≫ τ.hom.app _ = _
    rw [scalar_naturality_assoc, hσ]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id_app, Category.comp_id]
  refine move_nat u hi ?_ x
  rw [← cancel_epi (L.map p), ← cancel_epi i.hom, u.naturality_assoc,
    ← Category.assoc, hi, hp]

end Transport

section Geometry

local notation "K(" T ")" => constantSheaf J(T) Ab₁
local notation "D(" T ")" => constantSheafAdj J(T) Ab₁ isTerminalTop

variable {T W : TopCat.{0}}

/-- Pullback on opens, normalized on constant sheaves by uniqueness of left adjoints. -/
private def topIso (f : T ⟶ W) :
    K(W) ⋙ classicalPullback f ≅ K(T) :=
  ((D(W)).comp (classicalAdjunction f)).leftAdjointUniq (D(T))

private def topMap (f : T ⟶ W) (M : Ab₁) (n : ℕ)
    (x : Sheaf.H.{2} ((K(W)).obj M) n) : Sheaf.H.{2} ((K(T)).obj M) n :=
  moveExt.{2,2} (classicalPullback f) ((topIso f).inv.app Z₁) ((topIso f).hom.app M) x

variable {X Y : Scheme.{0}} {s : X ⟶ pt} {t : Y ⟶ pt}

private theorem endpoint {A B D E : Type*} [Category* A] [Category* B] [Category* D]
    [Category* E] {U : A ⥤ B} {V : A ⥤ D} {W : A ⥤ E}
    {L : B ⥤ D} {K : D ⥤ E} (i : U ⋙ L ≅ V) (j : V ⋙ K ≅ W)
    {Z M : A} (p : Z ⟶ M) :
    (j.inv.app Z ≫ K.map (i.inv.app Z)) ≫
      (L ⋙ K).map (U.map p) ≫ K.map (i.hom.app M) ≫ j.hom.app M = W.map p := by
  rw [Functor.comp_map, Category.assoc, ← K.map_comp_assoc,
    ← K.map_comp_assoc, ← Functor.comp_map, Category.assoc (i.inv.app Z), i.hom.naturality,
    Iso.inv_hom_id_app_assoc, ← Functor.comp_map, j.hom.naturality,
    Iso.inv_hom_id_app_assoc]

private theorem comparison_square (g : X ⟶ Y) (hg : g ≫ t = s) {M : Ab₁}
    (p : Z₁ ⟶ M) [Epi p] (n : ℕ)
    (x : Sheaf.H.{2} ((constantSheaf Y.smallEtaleTopology Ab₁).obj M) n) :
    comparisonMap s M n ((finiteEtaleMap g n).app M x) =
      topMap (pointMap g hg) M n (comparisonMap t M n x) := by
  rw [comparisonMap_apply, finiteEtaleMap_eq_pullback, comparisonMap_apply]
  change moveExt.{2,2} (inverseImage s) _ _ (moveExt.{2,2} (smallEtalePullbackAb g) _ _ x) =
    moveExt.{2,2} (classicalPullback (pointMap g hg)) _ _ (moveExt.{2,2} (inverseImage t) _ _ x)
  rw [move_comp, move_comp]
  let i := smallEtalePullbackAbConstantIso g
  let j := constantIso s
  let a := constantIso t
  let b := topIso (pointMap g hg)
  let L := inverseImage s
  let K := classicalPullback (pointMap g hg)
  exact move_iso (inverseImageIso g hg)
    ((j.app Z₁).symm ≪≫ L.mapIso (i.app Z₁).symm) (L.mapIso (i.app M) ≪≫ j.app M)
    ((b.app Z₁).symm ≪≫ K.mapIso (a.app Z₁).symm) (K.mapIso (a.app M) ≪≫ b.app M)
    ((constantSheaf Y.smallEtaleTopology Ab₁).map p)
    ((endpoint i j p).trans (endpoint a b p).symm) x

end Geometry

section Small

open Opposite
local notation "Z₀" => AddCommGrpCat.of (ULift ℤ : Type)
local notation "S(" T ")" => constantSheaf J(T) Ab₀
local notation "D₀(" T ")" => constantSheafAdj J(T) Ab₀ isTerminalTop
local notation "Z(" T ")" => Functor.obj S(T) Z₀
local notation "L(" f ")" => SingularSheafComparison.inverseImage f
local notation "R(" f ")" => SingularSheafComparison.directImage f
local notation "ModZ" => (ModuleCat ℤ : Type 1)
local notation "A" => forget₂ ModZ Ab₀

variable {T W : TopCat.{0}} (f : T ⟶ W)

private def smallAdj : L(f) ⊣ R(f) := TopCat.Sheaf.pullbackPushforwardAdjunction Ab₀ f

private instance smallLimits : PreservesFiniteLimits L(f) := by
  apply Functor.sheafPullbackConstruction.preservesFiniteLimits

private instance smallColimits : PreservesFiniteColimits L(f) :=
  inferInstanceAs (PreservesFiniteColimits (TopCat.Sheaf.pullback Ab₀ f))

private instance smallAdd : L(f).Additive := by
  have : L(f).PreservesZeroMorphisms :=
    inferInstanceAs ((TopCat.Sheaf.pullback Ab₀ f).PreservesZeroMorphisms)
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts L(f)
  exact Functor.additive_of_preservesBinaryBiproducts _

private def smallIso : S(W) ⋙ L(f) ≅ S(T) :=
  ((D₀(W)).comp (smallAdj f)).leftAdjointUniq (D₀(T))

private theorem small_base :
    let z := Sheaf.H.equiv₀.{0} Z(W) isTerminalTop (Ext.mk₀ (𝟙 _))
    Ext.homEquiv₀ ((Sheaf.H.equiv₀.{0} (L(f).obj Z(W)) isTerminalTop).symm
      (((smallAdj f).unit.app Z(W)).hom.app (op ⊤) z)) = (smallIso f).inv.app Z₀ := by
  dsimp only
  apply (Ext.mk₀_bijective.{0} _ _).injective
  rw [Ext.mk₀_homEquiv₀_apply]
  apply (Sheaf.H.equiv₀.{0} (L(f).obj Z(W)) isTerminalTop).symm_apply_eq.mpr
  have e : (D₀(T)).homEquiv Z₀ _ ((smallIso f).inv.app Z₀) =
      (D₀(W)).unit.app Z₀ ≫ ((smallAdj f).unit.app Z(W)).hom.app (op ⊤) :=
    (Adjunction.homEquiv_leftAdjointUniq_hom_app (D₀(T)) ((D₀(W)).comp (smallAdj f)) Z₀).trans
      (Adjunction.comp_unit_app _ _ _)
  have ev {X : TopCat.{0}} {G : Sheaf J(X) Ab₀} (g : Z(X) ⟶ G) :
      Sheaf.H.equiv₀.{0} G isTerminalTop (Ext.mk₀ g) =
        ((D₀(X)).homEquiv Z₀ G g) (ULift.up 1) := by
    change ((D₀(X)).homEquiv Z₀ G (Ext.homEquiv₀ (Ext.mk₀.{0} g))) _ = _
    rw [show Ext.homEquiv₀ (Ext.mk₀.{0} g) = g from Ext.homEquiv₀.{0}.right_inv g]
    rfl
  rw [ev, ev, Adjunction.homEquiv_id]
  exact ConcreteCategory.congr_hom e.symm (ULift.up 1)

private theorem small_unit (X : TopCat.{0}) (M : Ab₀) :
    (D₀(X)).unit.app M = (toSheafify J(X) ((Functor.const (Opens X)ᵒᵖ).obj M)).app (op ⊤) := by
  simp only [constantSheafAdj, Adjunction.comp_unit_app, constantPresheafAdj_unit_app, Functor.comp_obj,
    Functor.constCompEvaluationObj, NatIso.ofComponents_hom_app, Iso.refl_hom]
  exact Category.id_comp _

private theorem small_coeff (M : ModZ) :
    ((smallAdj f).homEquiv _ _).symm (SingularSheafComparison.constantsMap f (𝟙 M)) =
      (smallIso f).hom.app ((A).obj M) := by
  apply ((smallAdj f).homEquiv _ _).injective
  rw [Equiv.apply_symm_apply]
  apply ((D₀(W)).homEquiv _ _).injective
  refine Eq.trans ?_ (Adjunction.homEquiv_leftAdjointUniq_hom_app
    ((D₀(W)).comp (smallAdj f)) (D₀(T)) ((A).obj M)).symm
  erw [Adjunction.homEquiv_unit, small_unit,
    small_unit]
  have h := NatTrans.congr_app (SingularSheafComparison.constantsMap_unit f (𝟙 M)) (op ⊤)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, CategoryTheory.Functor.map_id] at h
  exact h

private theorem small_map (M : ModZ) (n : ℕ)
    (x : Sheaf.H.{0} ((S(W)).obj ((A).obj M)) n) :
    SingularSheafComparison.pullback f M n x =
      moveExt.{0,0} L(f) ((smallIso f).inv.app Z₀)
        ((smallIso f).hom.app ((A).obj M)) x := by
  rw [SingularSheafComparison.pullback, SingularSheafComparison.siteMap_apply]
  dsimp only
  erw [← small_coeff f M, ← small_base f, Sheaf.H.map_apply, Ext.comp_assoc_of_third_deg_zero]
  rfl

end Small

section Universe

open Stacks.Sheaves.UniverseLift
local notation "S(" T ")" => constantSheaf J(T) Ab₀
local notation "D₀(" T ")" => constantSheafAdj J(T) Ab₀ isTerminalTop
local notation "K(" T ")" => constantSheaf J(T) Ab₁
local notation "D₁(" T ")" => constantSheafAdj J(T) Ab₁ isTerminalTop
local notation "L(" f ")" => SingularSheafComparison.inverseImage f
local notation "U" => (AddCommGrpCat.uliftFunctor : Ab₀ ⥤ Ab₁)
local notation "Z₀" => AddCommGrpCat.of (ULift ℤ : Type)

private instance largeLocal (T : TopCat.{0}) : J(T).WEqualsLocallyBijective Ab₁ :=
  CategoryTheory.wEqualsLocallyBijective_addCommGrpCat_of_essentiallySmall.{1,0,0} _

private def upSh (T : TopCat.{0}) : Sheaf J(T) Ab₀ ⥤ Sheaf J(T) Ab₁ :=
  uliftSheafFunctor.{1,0} J(T)

private def upIso (T : TopCat.{0}) : S(T) ⋙ upSh T ≅ U ⋙ K(T) :=
  have := preservesSheafification_uliftFunctor.{0,0,0,1} (J := J(T))
  constantCommuteCompose J(T) U

variable {T W : TopCat.{0}} (f : T ⟶ W)

private theorem up_hom (M : Ab₀) (G : Sheaf J(T) Ab₀) (u : (S(T)).obj M ⟶ G) :
    (D₁(T)).homEquiv _ _ ((upIso T).inv.app M ≫ (upSh T).map u) =
      (U).map ((D₀(T)).homEquiv _ _ u) := by
  have := preservesSheafification_uliftFunctor.{0,0,0,1} (J := J(T))
  let a := (D₀(T)).homEquiv _ _ u
  have ha : (S(T)).map a ≫ (D₀(T)).counit.app G = u :=
    ((D₀(T)).homEquiv _ _).symm_apply_apply u
  apply ((D₁(T)).homEquiv _ _).symm.injective
  erw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit]
  erw [← cancel_epi ((upIso T).hom.app M), Iso.hom_inv_id_app_assoc]
  change (upSh T).map u = (upIso T).hom.app M ≫ (U ⋙ K(T)).map a ≫ _
  erw [← (upIso T).hom.naturality_assoc, Functor.comp_map]
  have hw : (upIso T).hom.app _ ≫ (D₁(T)).counit.app ((upSh T).obj G) =
      (upSh T).map ((D₀(T)).counit.app G) :=
    constantSheafAdj_counit_w J(T) U G isTerminalTop
  erw [hw, ← Functor.map_comp, ha]

private def upMate : upSh W ⋙ classicalPullback f ⟶ L(f) ⋙ upSh T where
  app G := ((classicalAdjunction f).homEquiv _ _).symm ((upSh W).map ((smallAdj f).unit.app G))
  naturality G H i := by
    apply ((classicalAdjunction f).homEquiv _ _).injective
    rw [Functor.comp_map, Functor.comp_map, Adjunction.homEquiv_naturality_left,
      Adjunction.homEquiv_naturality_right]
    erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change _ = _ ≫ (upSh W).map ((SingularSheafComparison.directImage f).map (L(f).map i))
    erw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (upSh W).map ((smallAdj f).unit.naturality i)

private theorem upMate_paste {G : Sheaf J(W) Ab₀} {H : Sheaf J(T) Ab₀}
    (u : L(f).obj G ⟶ H) :
    (classicalAdjunction f).homEquiv _ _ ((upMate f).app G ≫ (upSh T).map u) =
      (upSh W).map ((smallAdj f).homEquiv _ _ u) := by
  have ha : (classicalAdjunction f).homEquiv _ _ ((upMate f).app G) =
      (upSh W).map ((smallAdj f).unit.app G) := Equiv.apply_symm_apply _ _
  rw [Adjunction.homEquiv_naturality_right, ha, Adjunction.homEquiv_unit, Functor.map_comp]
  rfl

private theorem uniq_comp {A B : Type*} [Category* A] [Category* B]
    {L K : A ⥤ B} {R : B ⥤ A} (d : L ⊣ R) (e : K ⊣ R) (X : A) {Y : B}
    (u : K.obj X ⟶ Y) :
    d.homEquiv _ _ ((d.leftAdjointUniq e).hom.app X ≫ u) = e.homEquiv _ _ u := by
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_leftAdjointUniq_hom_app,
    Adjunction.homEquiv_unit]

private theorem upMate_transpose (M : Ab₀) :
    (classicalPullback f).map ((upIso W).inv.app M) ≫
      (upMate f).app ((S(W)).obj M) ≫ (upSh T).map ((smallIso f).hom.app M) =
      (topIso f).hom.app ((U).obj M) ≫ (upIso T).inv.app M := by
  let d := (D₁(W)).comp (classicalAdjunction f)
  apply (d.homEquiv _ _).injective
  refine Eq.trans ?_ (uniq_comp d (D₁(T)) _
    ((upIso T).inv.app M)).symm
  unfold d
  rw [Adjunction.comp_homEquiv, Equiv.trans_apply,
    Adjunction.homEquiv_naturality_left]
  erw [upMate_paste f ((smallIso f).hom.app M)]
  have h := up_hom M ((S(T)).obj M) (𝟙 _)
  erw [CategoryTheory.Functor.map_id, Category.comp_id, Adjunction.homEquiv_id] at h
  erw [h]
  refine (up_hom M _ ((smallAdj f).homEquiv _ _ ((smallIso f).hom.app M))).trans ?_
  exact congrArg (U).map (Adjunction.homEquiv_leftAdjointUniq_hom_app
    ((D₀(W)).comp (smallAdj f)) (D₀(T)) M)

private theorem upMate_const (M : Ab₀) :
    (upMate f).app ((S(W)).obj M) ≫ (upSh T).map ((smallIso f).hom.app M) ≫ (upIso T).hom.app M =
      (classicalPullback f).map ((upIso W).hom.app M) ≫ (topIso f).hom.app ((U).obj M) := by
  rw [← cancel_epi ((classicalPullback f).map ((upIso W).inv.app M)), ← Functor.map_comp_assoc,
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  have h :=
    congrArg (· ≫ (upIso T).hom.app M) (upMate_transpose f M)
  simp only [Category.assoc, Iso.inv_hom_id_app] at h
  erw [Category.comp_id] at h
  exact h

private instance upAdd (T : TopCat.{0}) : (upSh T).Additive :=
  inferInstanceAs (uliftSheafFunctor.{1,0} J(T)).Additive

private instance upLimits (T : TopCat.{0}) : PreservesFiniteLimits (upSh T) :=
  inferInstanceAs (PreservesFiniteLimits (uliftSheafFunctor.{1,0} J(T)))

private instance upColimits (T : TopCat.{0}) : PreservesFiniteColimits (upSh T) :=
  inferInstanceAs (PreservesFiniteColimits (uliftSheafFunctor.{1,0} J(T)))

private instance upInjectives (T : TopCat.{0}) : (upSh T).PreservesInjectiveObjects := by
  have : HasSeparator (Sheaf J(T) Ab₀) :=
    @IsGrothendieckAbelian.hasSeparator.{0} _ _ _ inferInstance
  have : IsGrothendieckAbelian.{1} (Sheaf J(T) Ab₁) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _
  exact preservesInjectiveObjects_uliftSheafFunctor_of_hasSeparator.{1,1,0} _

private def intUp : (U).obj Z₀ ≅ Z₁ :=
  (AddEquiv.ulift.trans (AddEquiv.ulift.trans AddEquiv.ulift.symm)).toAddCommGrpIso

private def upInt (T : TopCat.{0}) :
    (upSh T).obj ((S(T)).obj Z₀) ≅ (K(T)).obj Z₁ :=
  (upIso T).app Z₀ ≪≫ (K(T)).mapIso intUp

private theorem upMate_int :
    ((topIso f).inv.app Z₁ ≫ (classicalPullback f).map (upInt W).inv) ≫
        (upMate f).app ((S(W)).obj Z₀) =
      (upInt T).inv ≫ (upSh T).map ((smallIso f).inv.app Z₀) := by
  rw [← cancel_mono ((upSh T).map ((smallIso f).hom.app Z₀) ≫ (upIso T).hom.app Z₀),
    Category.assoc, Category.assoc, upMate_const, ← Functor.map_comp_assoc,
    Category.assoc (upInt T).inv, ← Functor.map_comp_assoc, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp]
  have h (X : TopCat.{0}) : (upInt X).inv ≫ (upIso X).hom.app Z₀ = (K(X)).map intUp.inv := by
    simp only [upInt, Iso.trans_inv, Functor.mapIso_inv, Iso.app_inv, Category.assoc,
      Iso.inv_hom_id_app, Category.comp_id]
  rw [h, h, ← Functor.comp_map, (topIso f).hom.naturality, Iso.inv_hom_id_app_assoc]

/-- The change of universe computed on extensions, with both constant
sheaves transported along the comparison with sheafification. -/
public def classicalLift (T : TopCat.{0}) (M : Ab₀) (n : ℕ) :
    Sheaf.H.{0} ((S(T)).obj M) n ≃+ Sheaf.H.{2} ((K(T)).obj ((U).obj M)) n :=
  have : (upSh T).Full := (fullyFaithfulUliftSheafFunctor.{1,0} J(T)).full
  have : (upSh T).Faithful := (fullyFaithfulUliftSheafFunctor.{1,0} J(T)).faithful
  let F := (S(T)).obj M
  ((AddEquiv.ofBijective _
    ((upSh T).mapExt_bijective_of_preservesInjectiveObjects.{0,2} ((S(T)).obj Z₀) F n)).trans
    (((extFunctor.{2} n).mapIso (upInt T).symm.op).app
      ((upSh T).obj F)).addCommGroupIsoToAddEquiv).trans
        ((Sheaf.functorH.{2,1} J(T) n).mapIso ((upIso T).app M)).addCommGroupIsoToAddEquiv

private theorem classicalLift_apply (T : TopCat.{0}) (M : Ab₀) (n : ℕ)
    (x : Sheaf.H.{0} ((S(T)).obj M) n) :
    classicalLift T M n x = moveExt.{0,2} (upSh T) (upInt T).inv ((upIso T).hom.app M) x := by
  change ((Ext.mk₀.{2} (upInt T).inv).comp
    (Ext.mapExactFunctor.{0,2} (upSh T) x) (zero_add n)).comp
    (Ext.mk₀.{2} ((upIso T).hom.app M)) (add_zero n) = _
  rw [Ext.comp_assoc_of_third_deg_zero]
  rfl

private theorem classicalLift_space (M : ModuleCat.{0} ℤ) (n : ℕ)
    (x : Sheaf.H.{0} ((S(W)).obj ((forget₂ (ModuleCat ℤ) Ab₀).obj M)) n) :
    topMap f _ n (classicalLift W _ n x) =
      classicalLift T _ n (SingularSheafComparison.pullback f M n x) := by
  rw [classicalLift_apply, classicalLift_apply, small_map, topMap, move_comp, move_comp]
  exact move_nat (upMate f) (upMate_int f) (upMate_const f _) x

/-- The Ext formula determines the change of universe uniquely. It suffices
to know the formula with the usual exactness instances on sheaf composition. -/
public theorem classicalLift_eq_of_apply (T : TopCat.{0}) (M : Ab₀) (n : ℕ)
    (c : Sheaf.H.{0} ((S(T)).obj M) n ≃+ Sheaf.H.{2} ((K(T)).obj ((U).obj M)) n)
    (h : ∀ (x : Sheaf.H.{0} ((S(T)).obj M) n)
      [J(T).PreservesSheafification U]
      [(sheafCompose J(T) U).Additive] [PreservesFiniteLimits (sheafCompose J(T) U)]
      [PreservesFiniteColimits (sheafCompose J(T) U)],
      let e := constantCommuteCompose J(T) U
      let i := e.app Z₀ ≪≫ (K(T)).mapIso
        (AddEquiv.ulift.trans (AddEquiv.ulift.trans AddEquiv.ulift.symm)).toAddCommGrpIso
      c x =
        ((Ext.mk₀.{2} i.inv).comp
          (Ext.mapExactFunctor.{0,2} (sheafCompose J(T) U) x) (zero_add n)).comp
            (Ext.mk₀.{2} (e.hom.app M)) (add_zero n)) :
    c = classicalLift T M n := by
  apply AddEquiv.ext
  intro x
  exact @h x (preservesSheafification_uliftFunctor.{0,0,0,1} (J := J(T)))
    (upAdd T) (upLimits T) (upColimits T)

/-- The change of universe commutes with all coefficient maps. -/
public theorem classicalLift_map (T : TopCat.{0}) {M N : Ab₀} (u : M ⟶ N) (n : ℕ)
    (x : Sheaf.H.{0} ((S(T)).obj M) n) :
    classicalLift T N n (Sheaf.H.map.{0} ((S(T)).map u) n x) =
      Sheaf.H.map.{2} ((K(T)).map ((U).map u)) n (classicalLift T M n x) := by
  rw [classicalLift_apply, classicalLift_apply, Sheaf.H.map_apply]
  change _ = (moveExt.{0,2} (upSh T) (upInt T).inv ((upIso T).hom.app M) x).comp
    (Ext.mk₀.{2} ((K(T)).map ((U).map u))) (add_zero n)
  simp only [moveExt, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
  exact congrArg (fun a ↦ (Ext.mk₀.{2} (upInt T).inv).comp
    ((Ext.mapExactFunctor.{0,2} (upSh T) x).comp (Ext.mk₀.{2} a) (add_zero n)) (zero_add n))
    ((upIso T).hom.naturality u)


/-- The comparison square for any coefficient group generated by the image
of the integers. The two rows use different coefficient universes. -/
public theorem classicalLift_pullback {X Y : Scheme.{0}} {s : X ⟶ pt} {t : Y ⟶ pt}
    (g : X ⟶ Y) (hg : g ≫ t = s) (f : C(s) ⟶ C(t)) (hf : pointMap g hg = f)
    (M : ModuleCat.{0} ℤ) (p : Z₁ ⟶ (U).obj ((forget₂ (ModuleCat ℤ) Ab₀).obj M)) [Epi p]
    (n : ℕ) (x : Sheaf.H.{2} ((constantSheaf Y.smallEtaleTopology Ab₁).obj
      ((U).obj ((forget₂ (ModuleCat ℤ) Ab₀).obj M))) n)
    (y : Sheaf.H.{0} ((S(C(t))).obj ((forget₂ (ModuleCat ℤ) Ab₀).obj M)) n)
    (hy : classicalLift C(t) _ n y = comparisonMap t _ n x) :
    comparisonMap s _ n ((finiteEtaleMap g n).app _ x) =
      classicalLift C(s) _ n (SingularSheafComparison.pullback f M n y) := by
  subst f
  exact (comparison_square g hg p n x).trans ((congrArg
    (topMap (pointMap g hg) _ n) hy.symm).trans (classicalLift_space _ M n y))

end Universe

end Masullo.Complete.BettiLattices.EtaleComparison
