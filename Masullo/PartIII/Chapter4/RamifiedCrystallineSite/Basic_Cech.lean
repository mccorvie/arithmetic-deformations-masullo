module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Flat.Basic
public import StacksFrontier.CategoryTheory.Sites.CechNerveHomology
import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Basic_Cech_Imports

/-! Complete Theorem III.4.2.3.1, p. 317. The Čech comparison for a diagram of
covers, followed by passage from finite presentations to the affine charts.
The two augmentations of the double complex are checked separately before taking
a common source in nonnegative degrees. -/

noncomputable section

namespace Masullo.ADIII.ChartCech
open CategoryTheory Limits Opposite HomologicalComplex DerivedCategory Masullo.ADII.Affine.ClassicalCech
open HomologicalComplex₂
attribute [local instance] HasDerivedCategory.standard Masullo.AffineCris.cochainSigns

local notation "uN" => ComplexShape.up ℕ

section Total
variable {A V : Type*} [Category* A] [Category* V] [Abelian A] [Abelian V]

private theorem roof {K L : CochainComplex V ℕ} {T : CochainComplex V ℕ}
    (a : K ⟶ T) (b : L ⟶ T) [QuasiIso a] [QuasiIso b] :
    ∃ (C : CochainComplex V ℕ) (f : C ⟶ K) (g : C ⟶ L), QuasiIso f ∧ QuasiIso g := by
  let e := ComplexShape.embeddingUpNat
  let E := e.extendFunctor V
  have ha := (isIso_Q_map_iff_quasiIso V (extendMap a e)).mpr ((quasiIso_extendMap_iff _ _).mpr inferInstance)
  have hb := (isIso_Q_map_iff_quasiIso V (extendMap b e)).mpr ((quasiIso_extendMap_iff _ _).mpr inferInstance)
  let w := Q.map (extendMap a e) ≫ inv (Q.map (extendMap b e))
  obtain ⟨C, f, hf, g, hg⟩ := DerivedCategory.right_fac w
  have hg' : IsIso (Q.map g) := by
    rw [show Q.map g = Q.map f ≫ w by rw [hg, IsIso.hom_inv_id_assoc]]
    dsimp only [w]
    infer_instance
  have h (X : CochainComplex V ℕ) (i : C ⟶ X.extend e) (hi : IsIso (Q.map i)) :
      ∃ u : C.truncGE' e ⟶ X, QuasiIso u := by
    have qi := (isIso_Q_map_iff_quasiIso _ _).mp hi
    have : QuasiIso (truncGEMap i e) := (quasiIso_truncGEMap_iff _ _).mpr fun _ n _ ↦ qi.quasiIsoAt n
    have : IsIso ((X.extend e).πTruncGE e) := (isIso_πTruncGE_iff _ _).mpr inferInstance
    let p := truncGEMap i e ≫ inv ((X.extend e).πTruncGE e)
    refine ⟨E.preimage p, (quasiIso_extendMap_iff _ e).mp ?_⟩
    change QuasiIso (E.map (E.preimage p))
    rw [E.map_preimage]
    dsimp only [p]
    infer_instance
  obtain ⟨s, hs⟩ := h K f hf
  obtain ⟨t, ht⟩ := h L g hg'
  exact ⟨_, s, t, hs, ht⟩

variable [HasCountableCoproducts V]
    (F : A ⥤ CochainComplex V ℕ) [F.Additive] (P : A ⥤ V) [P.Additive]

private def vertical {X : A} {I : CochainComplex A ℕ}
    (i : (CochainComplex.single₀ A).obj X ⟶ I) :
    ((CochainComplex.single₀ V).mapHomologicalComplex uN).obj (F.obj X) ⟶
      HomologicalComplex₂.flip ((F.mapHomologicalComplex uN).obj I) where
  f n := (singleMapHomologicalComplex (F ⋙ eval V uN n) uN 0).inv.app X ≫
    ((F ⋙ eval V uN n).mapHomologicalComplex uN).map i
  comm' p q _ := by
    apply HomologicalComplex.from_single_hom_ext
    simp only [comp_f, singleMapHomologicalComplex_inv_app_self, singleObjXSelf, singleObjXIsoOfEq,
      eqToIso.hom, eqToIso.inv, eqToHom_refl, Category.id_comp]
    erw [CochainComplex.single₀_map_f_zero, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]
    exact (F.map (i.f 0)).comm p q

private theorem comparison
    (ε : P ⋙ CochainComplex.single₀ V ⟶ F)
    (hε : ∀ J, Injective J → QuasiIso (ε.app J))
    {X : A} {I : CochainComplex A ℕ} (i : (CochainComplex.single₀ A).obj X ⟶ I)
    (hI : ∀ n, Injective (I.X n))
    (hc : ∀ n, QuasiIso (((F ⋙ eval V uN n).mapHomologicalComplex uN).map i)) :
    ∃ (C : CochainComplex V ℕ) (f : C ⟶ F.obj X)
      (g : C ⟶ (P.mapHomologicalComplex uN).obj I), QuasiIso f ∧ QuasiIso g := by
  let Z : HomologicalComplex₂ V uN uN := (F.mapHomologicalComplex uN).obj I
  let R := (P.mapHomologicalComplex uN).obj I
  let D := (Functor.const (Discrete Unit)).obj Z
  let r : (Functor.const (Discrete Unit)).obj R ⋙
      (CochainComplex.single₀ V).mapHomologicalComplex uN ⟶ D :=
    { app := fun _ ↦ ((NatTrans.mapHomologicalComplex ε uN).app I)
      naturality := by
        intro _ _ _
        simp only [D, Functor.comp_map, Functor.const_obj_map]
        erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] }
  let c : (Functor.const (Discrete Unit)).obj (F.obj X) ⋙
      (CochainComplex.single₀ V).mapHomologicalComplex uN ⟶ D ⋙ flipFunctor V uN uN :=
    { app := fun _ ↦ (vertical F i)
      naturality := by
        intro _ _ _
        simp only [D, Functor.comp_map, Functor.const_obj_map]
        erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] }
  have hr := fromRow_quasiIso r (fun _ n ↦ hε _ (hI n)) ⟨()⟩
  have hv := fromColumn_quasiIso (D := D) c (fun _ n ↦
    (quasiIso_iff_comp_left ((singleMapHomologicalComplex (F ⋙ eval V uN n) uN 0).inv.app X)
      _).mpr (hc n)) ⟨()⟩
  exact roof ((fromColumn (D := D) c).app ⟨()⟩) ((fromRow r).app ⟨()⟩)

end Total

section Towers
variable {A : Type 2} [Category.{1} A] [Abelian A] (R : Type 1) [CommRing R] [Linear R A]

local notation "V" => (ModuleCat R : Type 2)
local notation "h" => linearCoyoneda R A

private theorem difference_epi (X : ℕ → V) (t : ∀ n, X (n+1) ⟶ X n) (ht : ∀ n, Epi (t n)) :
    Epi (Pi.lift fun n ↦ Pi.π X n - Pi.π X (n+1) ≫ t n) := by
  refine (ModuleCat.epi_iff_surjective _).mpr fun y ↦ ?_
  obtain ⟨x, hx⟩ := Stacks.InverseSystem.surjective_pi_sub_shift (M := fun n ↦ ↥(X n))
    (fun n ↦ t n) (fun n ↦ (ModuleCat.epi_iff_surjective _).mp (ht n)) ((ModuleCat.piIsoPi X).hom y)
  refine ⟨(ModuleCat.piIsoPi X).inv x, ?_⟩
  apply (ModuleCat.piIsoPi X).toLinearEquiv.injective
  funext n
  change ((Pi.lift (fun n ↦ Pi.π X n - Pi.π X (n+1) ≫ t n) ≫ Pi.π X n)
    ((ModuleCat.piIsoPi X).inv x)) = _
  rw [Pi.lift_comp_π]
  change (Pi.π X n) ((ModuleCat.piIsoPi X).inv x) -
    (t n) ((Pi.π X (n+1)) ((ModuleCat.piIsoPi X).inv x)) = (ModuleCat.piIsoPi X).hom y n
  rw [ModuleCat.piIsoPi_inv_kernel_ι_apply, ModuleCat.piIsoPi_inv_kernel_ι_apply]
  exact congrFun hx n

private theorem tower_zero (T : ℕᵒᵖ ⥤ Aᵒᵖ) :
    (T ⋙ h).flip.PreservesZeroMorphisms where
  map_zero X Y := by
    apply NatTrans.ext
    funext r
    exact ((h).obj (T.obj r)).map_zero _ _

attribute [local instance] tower_zero

private theorem tower_quasi {O : A} {I : CochainComplex A ℕ}
    (i : (CochainComplex.single₀ A).obj O ⟶ I) (hI : ∀ n, Injective (I.X n))
    (T : ℕᵒᵖ ⥤ Aᵒᵖ)
    (hm : ∀ n, Mono (T.map (homOfLE (Nat.le_succ n)).op).unop)
    (he : ∀ n, Epi (((h).map (T.map (homOfLE (Nat.le_succ n)).op)).app O))
    (hq : ∀ n, QuasiIso ((((h).obj (T.obj n)).mapHomologicalComplex uN).map i))
    (W : Aᵒᵖ) (e : (h).obj W ≅ (T ⋙ h).flip ⋙ lim) :
    QuasiIso ((((h).obj W).mapHomologicalComplex uN).map i) := by
  let S := (T ⋙ h).flip
  let u := NatIso.mapHomologicalComplex e uN
  refine (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (u.app _) (u.app _)
    (u.hom.naturality i).symm)).mpr ?_
  refine quasiIso_tower_sections (difference_epi R) S (𝟭 V) i ?_ ?_ hq
  · intro p n
    cases p with
    | zero => exact he n
    | succ p =>
      have hz := isZero_single_obj_X uN 0 O (p+1) (Nat.succ_ne_zero p)
      exact (((h).obj (T.obj (op n))).map_isZero hz).epi _
  · intro p n
    have := hI p
    have := hm n
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro a
    exact Injective.factors (J := I.X p) a (T.map (homOfLE (Nat.le_succ n)).op).unop

end Towers

section Cochains
variable {A : Type 2} [Category.{1} A] [Abelian A] (R : Type 1) [CommRing R] [Linear R A]
    {D : Type 1} [Category.{0} D]
local notation "V" => (ModuleCat R : Type 2)
local notation "LY" => linearYoneda R A
local notation "W" => (Functor.whiskeringRight D Aᵒᵖ V)

variable (K : CochainComplex (D ⥤ Aᵒᵖ) ℕ) (P : D ⥤ Aᵒᵖ)

/-- Sections with coefficients indexed by a diagram of representing objects. -/
@[expose] public def sections : A ⥤ D ⥤ V := (P ⋙ linearCoyoneda R A).flip

public instance sectionsAdditive : (sections R P).Additive where
  map_add := by
    intro X Y f g
    apply NatTrans.ext
    funext d
    exact ((linearCoyoneda R A).obj (P.obj d)).map_add (f := f) (g := g)

/-- The complex of sections on a simplicial family, written contravariantly in its terms. -/
@[expose] public def cochains : A ⥤ CochainComplex (D ⥤ V) ℕ where
  obj X := (((W).obj ((LY).obj X)).mapHomologicalComplex uN).obj K
  map f := (NatTrans.mapHomologicalComplex ((W).map ((LY).map f)) uN).app K
  map_id X := by
    apply HomologicalComplex.hom_ext
    intro n
    exact (sections R (K.X n)).map_id X
  map_comp f g := by
    apply HomologicalComplex.hom_ext
    intro n
    exact (sections R (K.X n)).map_comp f g

public instance cochainsAdditive : (cochains R K).Additive where
  map_add := by
    intro X Y f g
    apply HomologicalComplex.hom_ext
    intro n
    exact (sections R (K.X n)).map_add (f := f) (g := g)

variable (a : (CochainComplex.single₀ _).obj P ⟶ K)

private def augment :
    sections R P ⋙ CochainComplex.single₀ _ ⟶ cochains R K where
  app X :=
    (singleMapHomologicalComplex ((W).obj ((LY).obj X)) uN 0).inv.app P ≫
      (((W).obj ((LY).obj X)).mapHomologicalComplex uN).map a
  naturality X Y f := by
    apply HomologicalComplex.from_single_hom_ext
    erw [comp_f, comp_f, comp_f, comp_f, CochainComplex.single₀_map_f_zero,
      singleMapHomologicalComplex_inv_app_self, singleMapHomologicalComplex_inv_app_self]
    simp only [singleObjXSelf, singleObjXIsoOfEq, eqToIso.hom, eqToIso.inv, eqToHom_refl, Category.id_comp]
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]
    exact (((W).map ((LY).map f)).naturality (a.f 0)).symm

private theorem quasiYoneda {K L : CochainComplex Aᵒᵖ ℕ} (f : K ⟶ L) [QuasiIso f]
    (X : A) [Injective X] :
    QuasiIso ((((LY).obj X).mapHomologicalComplex uN).map f) := by
  let G := forget₂ V Ab.{1}
  apply (quasiIso_map_iff_of_preservesHomology _ G).mp
  have h := quasiIso_map_of_preservesHomology f (preadditiveYonedaObj X)
  exact quasiIso_map_of_preservesHomology _ (forget₂ (ModuleCat.{1} (End X)) Ab.{1}) (hφ := h)

private theorem quasiAugment [QuasiIso a] (X : A) (hX : Injective X) :
    QuasiIso ((augment R K P a).app X) := by
  refine (quasiIso_iff_comp_left
    ((singleMapHomologicalComplex ((W).obj ((LY).obj X)) uN 0).inv.app P)
    ((((W).obj ((LY).obj X)).mapHomologicalComplex uN).map a)).mpr ?_
  apply (quasiIso_iff_evaluation _).mpr
  intro d
  exact quasiYoneda R ((((evaluation D Aᵒᵖ).obj d).mapHomologicalComplex uN).map a) X

/-- The result of applying the two augmentations to a diagram of resolutions and
an injective resolution of the coefficients. -/
private theorem resolve [QuasiIso a] {O : A} {I : CochainComplex A ℕ}
    (i : (CochainComplex.single₀ A).obj O ⟶ I) (hI : ∀ n, Injective (I.X n))
    (ht : ∀ n d, ∃ T : ℕᵒᵖ ⥤ Aᵒᵖ,
      (∀ r, Mono (T.map (homOfLE (Nat.le_succ r)).op).unop) ∧
      (∀ r, Epi (((linearCoyoneda R A).map (T.map (homOfLE (Nat.le_succ r)).op)).app O)) ∧
      (∀ r, QuasiIso ((((linearCoyoneda R A).obj (T.obj r)).mapHomologicalComplex uN).map i)) ∧
      Nonempty ((linearCoyoneda R A).obj ((K.X n).obj d) ≅ (T ⋙ linearCoyoneda R A).flip ⋙ lim)) :
    ∃ (C : CochainComplex (D ⥤ V) ℕ) (f : C ⟶ (cochains R K).obj O)
      (g : C ⟶ ((sections R P).mapHomologicalComplex uN).obj I), QuasiIso f ∧ QuasiIso g := by
  refine comparison (cochains R K) (sections R P) (augment R K P a) (quasiAugment R K P a)
    i hI (fun n ↦ (quasiIso_iff_evaluation _).mpr fun d ↦ ?_)
  obtain ⟨T, hm, he, hq, ⟨e⟩⟩ := ht n d
  exact tower_quasi R i hI T hm he hq _ e

end Cochains

section Transpose
variable {D A : Type*} [Category* D] [Category* A] [Abelian A]
local notation "dN" => ComplexShape.down ℕ

/-- A diagram of chain complexes as a cochain complex in the opposite category. -/
@[expose] public def transpose (K : Dᵒᵖ ⥤ ChainComplex A ℕ) :
    CochainComplex (D ⥤ Aᵒᵖ) ℕ where
  X n := (K ⋙ eval A dN n).rightOp
  d i j := NatTrans.rightOp (Functor.whiskerLeft K (dNatTrans A dN j i))
  shape i j hij := by
    apply NatTrans.ext
    funext d
    exact ((opFunctor A dN).obj (op (K.obj (op d)))).shape i j hij
  d_comp_d' i j k _ _ := by
    apply NatTrans.ext
    funext d
    exact ((opFunctor A dN).obj (op (K.obj (op d)))).d_comp_d i j k

private def transposeMap {K L : Dᵒᵖ ⥤ ChainComplex A ℕ} (a : K ⟶ L) :
    transpose L ⟶ transpose K where
  f n := NatTrans.rightOp (Functor.whiskerRight a (eval A dN n))
  comm' i j _ := by
    apply NatTrans.ext
    funext d
    exact ((opFunctor A dN).map (a.app (op d)).op).comm i j

private def transposeSingle (P : Dᵒᵖ ⥤ A) :
    (CochainComplex.single₀ _).obj P.rightOp ≅ transpose (P ⋙ ChainComplex.single₀ A) := by
  let K := transpose (P ⋙ ChainComplex.single₀ A)
  have hz (n : ℕ) : IsZero (K.X (n+1)) := by
    refine (CategoryTheory.Functor.isZero_iff _).mpr fun d ↦ ?_
    exact (isZero_single_obj_X dN 0 (P.obj (op d)) _ (Nat.succ_ne_zero n)).op
  let s := (CochainComplex.single₀ _).obj P.rightOp
  have hs (n : ℕ) : IsZero (s.X (n+1)) := isZero_single_obj_X uN 0 P.rightOp _ (Nat.succ_ne_zero n)
  refine HomologicalComplex.Hom.isoOfComponents (fun n ↦ ?_) ?_
  · cases n with
    | zero =>
      exact NatIso.ofComponents (fun d ↦ Iso.refl _) (fun f ↦ by
        erw [Category.comp_id, Category.id_comp]
        exact congrArg Quiver.Hom.op (ChainComplex.single₀_map_f_zero (P.map f.op)).symm)
    | succ n => exact (hs n).iso (hz n)
  · rintro i j rfl
    exact (hz i).eq_of_tgt _ _

private theorem transposeResolution (P : Dᵒᵖ ⥤ A) (K : Dᵒᵖ ⥤ ChainComplex A ℕ)
    (a : K ⟶ P ⋙ ChainComplex.single₀ A) (ha : ∀ d, QuasiIso (a.app d)) :
    ∃ b : (CochainComplex.single₀ _).obj P.rightOp ⟶ transpose K, QuasiIso b := by
  refine ⟨(transposeSingle P).hom ≫ transposeMap a,
    (quasiIso_iff_comp_left _ _).mpr ((quasiIso_iff_evaluation _).mpr fun d ↦ ?_)⟩
  exact (quasiIso_opFunctor_map_iff (a.app (op d))).mpr (ha _)

end Transpose

section Cover

open AlgebraicTopology
variable {C D : Type 1} [Category.{0} C] [Category.{0} D] (J : GrothendieckTopology C)
    [HasSheafify J Ab.{1}] {A : Type 2} [Category.{1} A] [Abelian A]
    (G : Sheaf J Ab.{1} ⥤ A) [G.Additive] [G.PreservesHomology]
    (L : Dᵒᵖ ⥤ Arrow (Cᵒᵖ ⥤ Type 1))

local notation "dN" => ComplexShape.down ℕ
local notation "abS" => Sheaf J (Ab : Type 2)

/-- Apply the free abelian sheaf functor to the augmented Čech nerves. -/
@[expose] public def nerve : Dᵒᵖ ⥤ SimplicialObject.Augmented (abS) :=
  L ⋙ SimplicialObject.augmentedCechNerve ⋙
    (SimplicialObject.Augmented.whiskering _ _).obj (Presheaf.freeAbelianSheaf J)

/-- Free sheaves on the bases of a diagram of covering maps. -/
@[expose] public def bases : D ⥤ Aᵒᵖ :=
  (L ⋙ Arrow.rightFunc ⋙ Presheaf.freeAbelianSheaf J ⋙ G).rightOp

/-- Free sheaves on the simplices of the Čech nerves, with differential given by
the alternating sum of the faces. The opposite category makes evaluation covariant. -/
@[expose] public def lifts : CochainComplex (D ⥤ Aᵒᵖ) ℕ :=
  transpose (nerve J L ⋙ SimplicialObject.Augmented.drop ⋙
    alternatingFaceMapComplex (abS) ⋙ G.mapHomologicalComplex dN)

/-- Evaluation in each degree gives the free sheaf on tuples of lifts. -/
public theorem lifts_X (n : ℕ) (d : D) :
    ((lifts J G L).X n).obj d =
      op ((Presheaf.freeAbelianSheaf J ⋙ G).obj
        ((L.obj (op d)).cechNerve.obj (op (SimplexCategory.mk n)))) := by rfl

/-- A diagram of covers resolves the free sheaves on the represented charts. -/
private theorem resolution (hl : ∀ d, Presheaf.IsLocallySurjective J (L.obj d).hom) :
    ∃ a : (CochainComplex.single₀ _).obj (bases J G L) ⟶ lifts J G L, QuasiIso a := by
  let N := nerve J L
  let P := L ⋙ Arrow.rightFunc ⋙ Presheaf.freeAbelianSheaf J
  let K := N ⋙ SimplicialObject.Augmented.drop ⋙ alternatingFaceMapComplex (abS)
  let t : K ⟶ P ⋙ ChainComplex.single₀ (abS) :=
    Functor.whiskerLeft N AlternatingFaceMapComplex.ε
  refine transposeResolution (P ⋙ G) (K ⋙ G.mapHomologicalComplex dN)
    (Functor.whiskerRight t (G.mapHomologicalComplex dN) ≫
      Functor.whiskerLeft P (singleMapHomologicalComplex G dN 0).hom) (fun d ↦ ?_)
  have ht : QuasiIso (t.app d) := Presheaf.quasiIso_cechNerveSheafAugmentation J _ (hl d)
  exact (quasiIso_iff_comp_right _ ((singleMapHomologicalComplex G dN 0).hom.app (P.obj d))).mpr
    (quasiIso_map_of_preservesHomology (t.app d) G)

end Cover

section ForgetScalars
attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts
variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) (R : Type 1) [CommRing R]
    [HasSheafify J (ModuleCat.{1} R)] [HasSheafify J Ab.{1}]
    [J.HasSheafCompose (forget₂ (ModuleCat.{1} R) Ab.{1})]

/-- Flatness over the integers makes extension of scalars preserve monomorphisms. -/
private theorem extend_mono [Module.Flat ℤ R] :
    (ModuleCat.extendScalars.{0, 1, 1} (Int.castRingHom R)).PreservesMonomorphisms where
  preserves {X Y} f hf := by
    let N := (ModuleCat.restrictScalars (Int.castRingHom R)).obj (ModuleCat.of R R)
    let e : N ≃+ R := AddEquiv.refl R
    have : Module.Flat ℤ N := Module.Flat.of_linearEquiv e.toIntLinearEquiv
    exact (ModuleCat.mono_iff_injective _).2
      (Module.Flat.lTensor_preserves_injective_linearMap (M := N) f.hom
        ((ModuleCat.mono_iff_injective _).mp hf))

/-- Over a flat base, the left adjoint to the forgetful functor preserves
monomorphisms pointwise. This applies both to presheaves and to diagrams. -/
private theorem forget_leftAdjoint (D : Type 1) [Category.{0} D] [Module.Flat ℤ R] :
    ∃ L : Ab.{1} ⥤ ModuleCat.{1} R,
      Nonempty (L ⊣ forget₂ (ModuleCat.{1} R) Ab.{1}) ∧
      ((Functor.whiskeringRight D _ _).obj L).PreservesMonomorphisms := by
  let E := (forget₂ (ModuleCat.{1} ℤ) Ab.{1}).asEquivalence
  let L := E.symm.functor ⋙ ModuleCat.extendScalars.{0, 1, 1} (Int.castRingHom R)
  have := extend_mono R
  refine ⟨L, ⟨E.symm.toAdjunction.comp
    (ModuleCat.extendRestrictScalarsAdj.{1} (Int.castRingHom R))⟩, ⟨fun {X Y} f hf => ?_⟩⟩
  have h' (i : D) : Mono ((Functor.whiskerRight f L).app i) := by
    have := (NatTrans.mono_iff_mono_app _).mp hf i
    exact L.map_mono _
  exact NatTrans.mono_of_mono_app (Functor.whiskerRight f L)

/-- Extension from abelian sheaves to module sheaves over a flat ring is exact. -/
public theorem extend_exact [Module.Flat ℤ R] :
    ∃ G : Sheaf J Ab.{1} ⥤ Sheaf J (ModuleCat.{1} R), ∃ _ : G.Additive, G.PreservesHomology ∧
      Nonempty (G ⊣ sheafCompose J (forget₂ (ModuleCat.{1} R) Ab.{1})) := by
  obtain ⟨L, ⟨adj⟩, hL⟩ := forget_leftAdjoint R Cᵒᵖ
  let G := Sheaf.composeAndSheafify J L
  have : G.PreservesMonomorphisms := by
    have : (sheafToPresheaf J Ab.{1}).PreservesMonomorphisms := inferInstance
    have : (presheafToSheaf J (ModuleCat.{1} R)).PreservesMonomorphisms := inferInstance
    infer_instance
  have ha := Sheaf.adjunction J adj
  have : G.IsLeftAdjoint := ha.isLeftAdjoint
  have : G.Additive := G.additive_of_preservesBinaryBiproducts
  exact ⟨G, this, G.preservesHomology_of_preservesMonos_and_cokernels, ⟨ha⟩⟩

end ForgetScalars

section Presentations

variable {C : Type 1} [Category.{0} C] {B : Type} [CommRing B]
  (R : C ⥤ CommAlgCat.{0} B)

/-- A chart with a finite set of algebra generators. -/
public structure Presentation where
  chart : C
  vars : Finset (R.obj chart)
  generates : Algebra.adjoin B (vars : Set (R.obj chart)) = ⊤

public instance presentationCategory : Category.{0} (Presentation R) where
  Hom U V := { f : U.chart ⟶ V.chart // ∀ x ∈ U.vars, (R.map f).hom x ∈ V.vars }
  id U := ⟨𝟙 _, by intro x hx; rw [R.map_id]; exact hx⟩
  comp f g := ⟨f.val ≫ g.val, by
    intro x hx
    rw [R.map_comp]
    exact g.property _ (f.property x hx)⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

/-- The functor forgetting the chosen generators. -/
@[expose] public def chart : Presentation R ⥤ C where
  obj U := U.chart
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

section

private def choice (h : ∀ U, Algebra.FiniteType B (R.obj U)) (U : C) : Presentation R :=
  ⟨U, (h U).out.choose, (h U).out.choose_spec⟩

open scoped Classical

private def enlarge (h : ∀ U, Algebra.FiniteType B (R.obj U)) (U : C) (s : Finset (R.obj U)) : Presentation R :=
  ⟨U, (choice R h U).vars ∪ s,
    top_unique (((choice R h U).generates.symm.le).trans
      (Algebra.adjoin_mono (Finset.coe_subset.mpr Finset.subset_union_left)))⟩

private theorem pair (h : ∀ U, Algebra.FiniteType B (R.obj U)) {U : C}
    (X Y : Presentation R) (f : X.chart ⟶ U) (g : Y.chart ⟶ U) :
    ∃ (Z : Presentation R) (i : X ⟶ Z) (j : Y ⟶ Z) (u : Z.chart ⟶ U),
      (chart R).map i ≫ u = f ∧ (chart R).map j ≫ u = g := by
  let Z := enlarge R h U (X.vars.image (R.map f).hom ∪ Y.vars.image (R.map g).hom)
  let i : X ⟶ Z := ⟨f, fun _ hx ↦ Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))⟩
  let j : Y ⟶ Z := ⟨g, fun _ hx ↦ Finset.mem_union_right _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))⟩
  exact ⟨Z, i, j, 𝟙 U, Category.comp_id f, Category.comp_id g⟩

private theorem filtered (h : ∀ U, Algebra.FiniteType B (R.obj U)) (U : C) :
    IsFiltered (CostructuredArrow (chart R) U) where
  nonempty := ⟨CostructuredArrow.mk (Y := choice R h U) (𝟙 U)⟩
  cocone_objs X Y := by
    obtain ⟨Z, i, j, u, hi, hj⟩ := pair R h X.left Y.left X.hom Y.hom
    exact ⟨CostructuredArrow.mk (Y := Z) u, CostructuredArrow.homMk i hi,
      CostructuredArrow.homMk j hj, trivial⟩
  cocone_maps X Y f g := by
    let t := enlarge R h U (Y.left.vars.image (R.map Y.hom).hom)
    let a : Y.left ⟶ t := ⟨Y.hom, fun _ hx ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)⟩
    refine ⟨CostructuredArrow.mk (Y := t) (𝟙 U), CostructuredArrow.homMk a (Category.comp_id _), ?_⟩
    apply CostructuredArrow.hom_ext
    exact Subtype.ext ((CostructuredArrow.w f).trans (CostructuredArrow.w g).symm)


variable {V : Type*} [Category* V]
local notation "res" => CategoryTheory.Functor.obj (Functor.whiskeringLeft _ _ V) (chart R)

private theorem extend_natural (h : ∀ U, Algebra.FiniteType B (R.obj U)) {X Y : C ⥤ V}
    (a : (chart R) ⋙ X ⟶ (chart R) ⋙ Y)
    (U : Presentation R) (W : C) (f : U.chart ⟶ W) :
    X.map f ≫ a.app (choice R h W) = a.app U ≫ Y.map f := by
  let Z := enlarge R h W (U.vars.image (R.map f).hom)
  let i : U ⟶ Z := ⟨f, fun _ hx ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)⟩
  let j : choice R h W ⟶ Z := ⟨𝟙 _, by
    intro x hx
    erw [R.map_id]
    exact Finset.mem_union_left _ hx⟩
  have hj : X.map (𝟙 W) ≫ a.app Z = a.app (choice R h W) ≫ Y.map (𝟙 W) := a.naturality j
  erw [X.map_id, Y.map_id, Category.comp_id, Category.id_comp] at hj
  erw [← hj]
  exact a.naturality i

private def restrictionFF (h : ∀ U, Algebra.FiniteType B (R.obj U)) : (res).FullyFaithful where
  preimage a := {
    app := fun U ↦ a.app (choice R h U)
    naturality := fun U W f ↦ extend_natural R h a (choice R h U) W f }
  map_preimage {X Y} a := by
    apply NatTrans.ext
    funext U
    have ha := extend_natural R h a U U.chart (𝟙 _)
    erw [X.map_id, Y.map_id, Category.comp_id, Category.id_comp] at ha
    exact ha
  preimage_map a := rfl

end

section Assembly
variable (Λ : Type 1) [CommRing Λ] [HasColimitsOfSize.{0,1} (ModuleCat.{1} Λ)]
local notation "M" => (ModuleCat Λ : Type 2)
local notation "S" => (CategoryTheory.Functor.lan (chart R) : (Presentation R ⥤ M) ⥤ C ⥤ M)
local notation "res" => CategoryTheory.Functor.obj (Functor.whiskeringLeft _ _ M) (chart R)

/-- Passing to the colimit over finite presentations is exact. In the pointwise Kan
formula, a common target is obtained by adding the images of both sets of generators. -/
private theorem lan_exact (h : ∀ U, Algebra.FiniteType B (R.obj U)) :
    PreservesFiniteLimits S := by
  have : AB5OfSize.{0,1} M := AB5OfSize_shrink.{0,1,1,1} (ModuleCat.{1} Λ)
  constructor
  intro I _ _
  apply preservesLimitsOfShape_of_evaluation S I
  intro U
  have := filtered R h U
  exact preservesLimitsOfShape_of_natIso
    (Stacks.Sites.LocalizationShriek.lanCompEvaluationIsoColim (chart R) U).symm

/-- A diagram independent of the generators is recovered unchanged. -/
private def lanRestrictionIso (h : ∀ U, Algebra.FiniteType B (R.obj U)) :
    (res) ⋙ S ≅ 𝟭 (C ⥤ M) := by
  have := (restrictionFF R h (V := M)).full
  have := (restrictionFF R h (V := M)).faithful
  exact asIso ((chart R).lanAdjunction M).counit

/-- Extend a comparison on finite generating presentations to the whole chart category.
The left quasi-isomorphism is composed with the specified colimit identification. -/
private theorem assemble (h : ∀ U, Algebra.FiniteType B (R.obj U))
    (K : CochainComplex (Presentation R ⥤ M) ℕ) (L N : CochainComplex (C ⥤ M) ℕ)
    (e : ((S).mapHomologicalComplex (.up ℕ)).obj K ≅ L)
    (Z : CochainComplex (Presentation R ⥤ M) ℕ)
    (f : Z ⟶ K) (g : Z ⟶ ((res).mapHomologicalComplex (.up ℕ)).obj N)
    (hf : QuasiIso f) (hg : QuasiIso g) :
    ∃ (T : CochainComplex (C ⥤ M) ℕ) (a : T ⟶ L) (b : T ⟶ N),
      QuasiIso a ∧ QuasiIso b := by
  have := lan_exact R Λ h
  have := CategoryTheory.Functor.additive_of_preserves_binary_products S
  have : (S).PreservesHomology := CategoryTheory.Functor.preservesHomologyOfExact _
  let F := (S).mapHomologicalComplex (.up ℕ)
  let t : F.obj (((res).mapHomologicalComplex (.up ℕ)).obj N) ≅ N :=
    (NatIso.mapHomologicalComplex (lanRestrictionIso R Λ h) (.up ℕ)).app N
  refine ⟨F.obj Z, F.map f ≫ e.hom, F.map g ≫ t.hom, ?_, ?_⟩
  · exact (quasiIso_iff_comp_right _ e.hom).mpr (quasiIso_map_of_preservesHomology f S)
  · exact (quasiIso_iff_comp_right _ t.hom).mpr (quasiIso_map_of_preservesHomology g S)

end Assembly

end Presentations

section Kan

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] (J : GrothendieckTopology C)
  (R : Type 1) [CommRing R]
  [HasLimitsOfSize.{0,1} (ModuleCat.{1} R)]
  [PreservesLimitsOfSize.{0,1} (forget (ModuleCat.{1} R))]
local notation "V" => (ModuleCat R : Type 2)
local notation "A" => Sheaf J V
local notation "U" => (forget V)
variable {G : (Cᵒᵖ ⥤ Type 1) ⥤ Sheaf J (ModuleCat.{1} R)}
    (adj : G ⊣ sheafToPresheaf J (ModuleCat.{1} R) ⋙ (Functor.whiskeringRight _ _ _).obj (forget (ModuleCat.{1} R)))
    (p : C ⥤ D)

private def base (Y : D) := p.op ⋙ uliftYoneda.{1}.obj Y

private def ranEquiv (X : A) (Y : D) :
    ((p.op.ran.obj X.obj).obj (op Y)) ≃ (G.obj (base p Y) ⟶ X) :=
  let Z := p.op.ran.obj X.obj
  let ε := p.op.ranCounit.app X.obj
  let φ : p.op ⋙ (Z ⋙ U) ⟶ X.obj ⋙ U :=
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight ε U
  have : (Z ⋙ U).IsRightKanExtension φ :=
    CategoryTheory.Functor.PreservesRightKanExtension.preserves Z ε
  (uliftYonedaEquiv.{1} (X := Y) (F := Z ⋙ U)).symm.trans
    ((CategoryTheory.Functor.homEquivOfIsRightKanExtension (Z ⋙ U) φ _).trans
      (adj.homEquiv (base p Y) X).symm)

private theorem ranEquiv_apply (X : A) (Y : D) (x : (p.op.ran.obj X.obj).obj (op Y))
    (c : Cᵒᵖ) (t : ULift.{1} (p.obj c.unop ⟶ Y)) :
    (adj.homEquiv _ _ (ranEquiv J R adj p X Y x)).app c t =
      (p.op.ranCounit.app X.obj).app c ((p.op.ran.obj X.obj).map t.down.op x) := by
  dsimp only [ranEquiv, Equiv.trans_apply]
  erw [Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

private theorem unit_apply {P : Cᵒᵖ ⥤ Type 1} {X : A} (f : G.obj P ⟶ X)
    (c : Cᵒᵖ) (t : P.obj c) :
    (adj.homEquiv _ _ f).app c t = f.hom.app c ((adj.unit.app P).app c t) := by
  rw [Adjunction.homEquiv_unit]
  rfl

private theorem ranEval (X : A) (Y : D) (x : (p.op.ran.obj X.obj).obj (op Y))
    (c : Cᵒᵖ) (t : ULift.{1} (p.obj c.unop ⟶ Y)) :
    (ranEquiv J R adj p X Y x).hom.app c ((adj.unit.app (base p Y)).app c t) =
      (p.op.ranCounit.app X.obj).app c ((p.op.ran.obj X.obj).map t.down.op x) :=
  (unit_apply J R adj _ _ _).symm.trans (ranEquiv_apply J R adj p X Y x c t)

private def ranLinear (X : A) (Y : D) :
    ((p.op.ran.obj X.obj).obj (op Y)) ≃ₗ[R] (G.obj (base p Y) ⟶ X) where
  toEquiv := ranEquiv J R adj p X Y
  map_add' x y := by
    apply (adj.homEquiv _ _).injective
    apply NatTrans.ext
    funext c
    apply ConcreteCategory.hom_ext
    intro t
    rw [unit_apply, unit_apply]
    change (ranEquiv J R adj p X Y (x + y)).hom.app c _ =
      (ranEquiv J R adj p X Y x).hom.app c _ + (ranEquiv J R adj p X Y y).hom.app c _
    erw [ranEval, ranEval, ranEval, map_add, map_add]
  map_smul' r x := by
    apply (adj.homEquiv _ _).injective
    apply NatTrans.ext
    funext c
    apply ConcreteCategory.hom_ext
    intro t
    rw [unit_apply, unit_apply]
    change (ranEquiv J R adj p X Y (r • x)).hom.app c _ =
      r • (ranEquiv J R adj p X Y x).hom.app c _
    erw [ranEval, ranEval, map_smul, map_smul]

/-- The presheaf of maps from the projection to each chart. -/
@[expose] public def baseFunctor : D ⥤ Cᵒᵖ ⥤ Type 1 :=
  uliftYoneda.{1} ⋙ (Functor.whiskeringLeft _ _ _).obj p.op

private theorem ranBase (X : A) {Y Z : Dᵒᵖ} (f : Y ⟶ Z) (x : (p.op.ran.obj X.obj).obj Y) :
    ranEquiv J R adj p X Z.unop ((p.op.ran.obj X.obj).map f x) =
      G.map ((baseFunctor p).map f.unop) ≫ ranEquiv J R adj p X Y.unop x := by
    apply (adj.homEquiv _ _).injective
    erw [adj.homEquiv_naturality_left ((baseFunctor p).map f.unop) (ranEquiv J R adj p X Y.unop x)]
    apply NatTrans.ext
    funext c
    apply ConcreteCategory.hom_ext
    intro t
    let v : ULift.{1} (p.obj c.unop ⟶ Z.unop) := t
    refine (ranEquiv_apply J R adj p X Z.unop _ c v).trans ?_
    refine Eq.trans ?_ (ranEquiv_apply J R adj p X Y.unop x c ⟨v.down ≫ f.unop⟩).symm
    exact congrArg ((p.op.ranCounit.app X.obj).app c)
      ((p.op.ran.obj X.obj).map_comp_apply f v.down.op x).symm

private theorem ranCoeff {X Y : A} (f : X ⟶ Y) (Z : Dᵒᵖ) (x : (p.op.ran.obj X.obj).obj Z) :
    ranEquiv J R adj p Y Z.unop ((p.op.ran.map f.hom).app Z x) =
      ranEquiv J R adj p X Z.unop x ≫ f := by
    apply (adj.homEquiv _ _).injective
    rw [adj.homEquiv_naturality_right]
    apply NatTrans.ext
    funext c
    apply ConcreteCategory.hom_ext
    intro t
    let v : ULift.{1} (p.obj c.unop ⟶ Z.unop) := t
    refine (ranEquiv_apply J R adj p Y Z.unop _ c v).trans ?_
    refine Eq.trans ?_ (congrArg (f.hom.app c) (ranEquiv_apply J R adj p X Z.unop x c v)).symm
    have n := (p.op.ran.map f.hom).naturality v.down.op
    have m := NatTrans.congr_app (p.op.ranCounit.naturality f.hom) c
    exact (congrArg ((p.op.ranCounit.app Y.obj).app c) (ConcreteCategory.congr_hom n x).symm).trans
      (ConcreteCategory.congr_hom m _)

variable [HasSheafify J (ModuleCat.{1} R)]

private def ranDiagram (X : A) :
    p.op.ran.obj X.obj ≅ (sections R (baseFunctor p ⋙ G).op).obj X :=
  NatIso.ofComponents (fun Y ↦ (ranLinear J R adj p X Y.unop).toModuleIso) (by
    intro Y Z f
    exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ ranBase J R adj p X f x))

/-- A chart represents evaluation of the right Kan extension along the projection. -/
public def ranIso :
    sheafToPresheaf J V ⋙ p.op.ran ≅ sections R (baseFunctor p ⋙ G).op :=
  NatIso.ofComponents (ranDiagram J R adj p) (by
    intro X Y f
    apply NatTrans.ext
    funext Z
    exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ ranCoeff J R adj p f Z x))
end Kan

section Compare

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
  {B : Type} [CommRing B] (Y : D ⥤ CommAlgCat.{0} B)
  (J : GrothendieckTopology C) (R : Type 1) [CommRing R]
  [HasColimitsOfSize.{0,1} (ModuleCat.{1} R)]
  {A : Type 2} [Category.{1} A] [Abelian A] [Linear R A] [HasSheafify J Ab.{1}]
  (G : Sheaf J Ab.{1} ⥤ A) [G.Additive] [G.PreservesHomology]
  (L : (Presentation Y)ᵒᵖ ⥤ Arrow (Cᵒᵖ ⥤ Type 1))

local notation "V" => (ModuleCat R : Type 2)
local notation "Lan" => (CategoryTheory.Functor.lan (chart Y) : (Presentation Y ⥤ V) ⥤ D ⥤ V)
local notation "res" => CategoryTheory.Functor.obj (Functor.whiskeringLeft _ _ V) (chart Y)

/-- Apply the resolution of each chart by the lift cover, compute each term by
its tower, and descend the resulting quasi-isomorphisms along the chart functor. -/
public theorem compareCharts (h : ∀ U, Algebra.FiniteType B (Y.obj U))
    (hl : ∀ d, Presheaf.IsLocallySurjective J (L.obj d).hom)
    {O : A} {I : CochainComplex A ℕ}
    (i : (CochainComplex.single₀ A).obj O ⟶ I) (hI : ∀ n, Injective (I.X n))
    (P N : CochainComplex (D ⥤ V) ℕ)
    (ht : ∀ n d, ∃ T : ℕᵒᵖ ⥤ (A)ᵒᵖ,
      (∀ r, Mono (T.map (homOfLE (Nat.le_succ r)).op).unop) ∧
      (∀ r, Epi (((linearCoyoneda R A).map (T.map (homOfLE (Nat.le_succ r)).op)).app O)) ∧
      (∀ r, QuasiIso ((((linearCoyoneda R A).obj (T.obj r)).mapHomologicalComplex uN).map i)) ∧
      Nonempty ((linearCoyoneda R A).obj (((lifts J G L).X n).obj d) ≅
        (T ⋙ linearCoyoneda R A).flip ⋙ lim))
    (e : Nonempty (((Lan).mapHomologicalComplex uN).obj ((cochains R (lifts J G L)).obj O) ≅ P))
    (eI : ((res).mapHomologicalComplex uN).obj N ≅
        ((sections R (bases J G L)).mapHomologicalComplex uN).obj I) :
    ∃ (C : CochainComplex (D ⥤ V) ℕ) (a : C ⟶ P) (b : C ⟶ N), QuasiIso a ∧ QuasiIso b := by
  obtain ⟨a, ha⟩ := resolution J G L hl
  obtain ⟨Z, f, g, hf, hg⟩ := resolve R (lifts J G L) (bases J G L) a i hI ht
  obtain ⟨e⟩ := e
  have hg' : QuasiIso (g ≫ eI.inv) := (quasiIso_iff_comp_right g eI.inv).mpr hg
  exact assemble Y R h ((cochains R (lifts J G L)).obj O) P N e Z f (g ≫ eI.inv) hf hg'

end Compare

end Masullo.ADIII.ChartCech
