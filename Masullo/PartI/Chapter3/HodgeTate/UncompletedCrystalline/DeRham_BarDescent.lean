module

public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.SmoothBar
import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.DeRham_BarDescent_Imports

/-! # Restriction of point cochains to a family of charts

For a resolution on the ambient category, compare the two augmentations
from sections. On all points the augmentation is detected on affines by
derived right Kan extension. On charts it is the limit augmentation of
injective diagrams. Restricting a point cochain carries the first
augmentation to the second.
-/

noncomputable section
namespace Masullo.Complete.UncompletedCrystalline.BarDescent

open CategoryTheory Limits Opposite HomologicalComplex HomologicalComplex₂
open Masullo.ADII.Affine AffineRestriction AlgebraicTopology
attribute [local instance] HasDerivedCategory.standard AffineCris.cochainSigns

local notation "M" => (ModuleCat ℤ : Type 1)
local notation "B" => (ModuleCat ℤ : Type 2)
local notation "upN" => ComplexShape.up ℕ
local notation "Cx" => CochainComplex B ℤ
local notation "N" => CochainComplex M ℕ
local notation "emb" => ComplexShape.embeddingUpNat
local notation "extN" => ComplexShape.embeddingUpNat.extendFunctor B
local notation "liftN" => liftModules.mapHomologicalComplex upN

section Detection

variable {A J : Type 1} [Category.{0} A] [Category.{0} J]

private def weak (J : Type 1) [Category.{0} J] : MorphismProperty (J ⥤ Cx) :=
  fun _ _ f => ∀ j, QuasiIso (f.app j)

local notation "L(" C ")" => MorphismProperty.Q (weak C)

-- In the localization, lift the inverse of the restricted map using
-- fullness for F. Faithfulness for both F and G gives the inverse laws.
private theorem detect (i : A ⥤ J) {F G : J ⥤ Cx} (t : F ⟶ G)
    (hf : ∀ j, (F.obj j).IsStrictlyGE 0) (hg : ∀ j, (G.obj j).IsStrictlyGE 0)
    (hF : ∀ n, LocalTerm i (F ⋙ HomologicalComplex.eval _ _ n))
    (hG : ∀ n, LocalTerm i (G ⋙ HomologicalComplex.eval _ _ n))
    (ht : ∀ a, QuasiIso (t.app (i.obj a))) (j : J) : QuasiIso (t.app j) := by
  let R := (Functor.whiskeringLeft _ _ Cx).obj i ⋙ L(A)
  have hr : (weak J).IsInvertedBy R :=
    fun _ _ f h => (weak A).Q_inverts (Functor.whiskerLeft i f) (fun a => h (i.obj a))
  let U := Localization.Construction.lift R hr
  let e := eqToIso (Localization.Construction.fac R hr)
  let r {X Y : J ⥤ Cx} (f : (L(J)).obj X ⟶ (L(J)).obj Y) :=
    e.inv.app X ≫ U.map f ≫ e.hom.app Y
  have rm {X Y : J ⥤ Cx} (f : X ⟶ Y) : r ((L(J)).map f) = R.map f :=
    (congrArg (e.inv.app X ≫ ·) (e.hom.naturality f)).trans (e.inv_hom_id_app_assoc X _)
  have rc {X Y Z : J ⥤ Cx} (f : (L(J)).obj X ⟶ (L(J)).obj Y)
      (g : (L(J)).obj Y ⟶ (L(J)).obj Z) : r (f ≫ g) = r f ≫ r g := by
    simp only [r, Functor.map_comp, Category.assoc, Iso.hom_inv_id_app_assoc]
  have ri (X : J ⥤ Cx) : r (𝟙 ((L(J)).obj X)) = 𝟙 (R.obj X) := by
    rw [← (L(J)).map_id, rm, R.map_id]
  have intoF (X : J ⥤ Cx) := bijective i (weak J) (weak A) (fun _ => Iff.rfl)
    (fun _ => Iff.rfl) X F 0 hf hF r rm
  have intoG := bijective i (weak J) (weak A) (fun _ => Iff.rfl)
    (fun _ => Iff.rfl) G G 0 hg hG r rm
  have : IsIso (R.map t) := (weak A).Q_inverts (Functor.whiskerLeft i t) ht
  obtain ⟨s, hs⟩ := (intoF G).surjective (inv (R.map t))
  have : IsIso ((L(J)).map t) := by
    refine ⟨s, (intoF F).injective ?_, intoG.injective ?_⟩
    · rw [rc, rm, hs, ri, IsIso.hom_inv_id]
    · rw [rc, rm, hs, ri, IsIso.inv_hom_id]
  let E := (evaluation J Cx).obj j ⋙ DerivedCategory.Q
  have he : (weak J).IsInvertedBy E :=
    fun _ _ f h => (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (h j)
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp
  change IsIso (E.map t)
  rw [← Localization.Construction.fac E he, Functor.comp_map]
  infer_instance

end Detection

section Single

open Preadditive

-- A total degree has just one nonzero summand for coefficients in degree zero.
private theorem summand {D : Type*} {X : D → B} {c : Cofan X} (hc : IsColimit c)
    (i : D) (hz : ∀ j, j ≠ i → IsZero (X j)) : IsIso (c.inj i) := by
  classical
  let r (j : D) : X j ⟶ X i := if e : j = i then eqToHom (congrArg X e) else 0
  refine ⟨Cofan.IsColimit.desc hc r, ?_, ?_⟩
  · simp only [Cofan.IsColimit.fac, r, dite_true, eqToHom_refl]
  · apply Cofan.IsColimit.hom_ext hc
    intro j
    by_cases e : j = i
    · subst j
      rw [← Category.assoc, Cofan.IsColimit.fac, Category.comp_id]
      simp only [r, dite_true, eqToHom_refl, Category.id_comp]
    · exact (hz j e).eq_of_src _ _

local notation "Bi" => HomologicalComplex₂ B upN upN

private def column (C : Bi) (h : ∀ n, n ≠ 0 → IsZero (C.X n)) : C.X 0 ⟶ C.total upN :=
  CochainComplex.ofHom (fun q => C.ιTotal upN 0 q q (Nat.zero_add q)) (fun q => by
    have hd : C.d 0 1 = 0 := (h 1 (by decide)).eq_of_tgt _ _
    symm
    rw [total_d, comp_add, C.ι_D₁, C.ι_D₂,
      C.d₁_eq upN (show (upN).Rel 0 1 from rfl) q (q+1) (Nat.add_comm 1 q),
      C.d₂_eq upN 0 (show (upN).Rel q (q+1) from rfl) (q+1) (Nat.zero_add _),
      hd, zero_f, zero_comp, smul_zero, zero_add]
    exact one_smul ℤˣ _)

private theorem column_iso (C : Bi) (h : ∀ n, n ≠ 0 → IsZero (C.X n)) :
    IsIso (column C h) := by
  apply +allowSynthFailures HomologicalComplex.Hom.isIso_of_components
  intro n
  change IsIso (C.ιTotal upN 0 n n _)
  apply summand (C.toGradedObject.isColimitCofanMapObj _ n)
  rintro ⟨⟨p,q⟩,e⟩ hne
  apply (HomologicalComplex.eval _ _ q).map_isZero
  apply h p
  rintro rfl
  exact hne (Subtype.ext (Prod.ext rfl ((Nat.zero_add q).symm.trans e)))

private theorem single_quasiIso {C D : Bi} (f : C ⟶ D)
    (h : ∀ n, n ≠ 0 → IsZero (C.X n)) (k : ∀ n, n ≠ 0 → IsZero (D.X n))
    (hf : IsIso (totalize.map f)) : QuasiIso (f.f 0) := by
  have := column_iso C h
  have := column_iso D k
  have : QuasiIso (total.map f upN) :=
    (quasiIso_extendMap_iff _ emb).mp ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp hf)
  have he : column C h ≫ total.map f upN = f.f 0 ≫ column D k :=
    HomologicalComplex.Hom.ext (funext fun q => ιTotal_map _ _ f upN 0 q q (Nat.zero_add q))
  rw [← quasiIso_iff_comp_right _ (column D k), ← he]
  infer_instance

end Single

section Restriction

variable {A C : Type 1} [Category.{0} A] [Category.{0} C]
  (v : C ⥤ A) {h : A ⥤ Type} {k : C ⥤ Type} (u : k ⟶ v ⋙ h)

private def restriction (F : A ⥤ N) :
    (pointBicomplex F).obj (op h) ⟶ (pointBicomplex (v ⋙ F)).obj (op k) :=
  (pointBicomplexRestrict v F).app (op h) ≫ (pointBicomplex (v ⋙ F)).map u.op

private theorem change_coefficients {F G : A ⥤ N} (t : F ⟶ G)
    (ht : ∀ a, QuasiIso (t.app a)) (hg : IsIso (totalize.map (restriction v u G))) :
    IsIso (totalize.map (restriction v u F)) := by
  let s := (pointBicomplexMap (Functor.whiskerLeft v t)).app (op k)
  have : IsIso (totalize.map s) :=
    pointSectionsMap_isIso k (v ⋙ F) (Functor.whiskerLeft v t) (fun c => ht (v.obj c))
  have : IsIso (totalize.map ((pointBicomplexMap t).app (op h))) :=
    pointSectionsMap_isIso h F t ht
  have he : restriction v u F ≫ s = (pointBicomplexMap t).app (op h) ≫ restriction v u G :=
    HomologicalComplex.Hom.ext (funext fun _ => HomologicalComplex.Hom.ext (funext fun _ => rfl))
  rw [← isIso_comp_right_iff _ (totalize.map s), ← totalize.map_comp, he, totalize.map_comp]
  infer_instance

private theorem zero_column (F : A ⥤ N) (h : A ⥤ Type)
    (hf : ∀ n, n ≠ 0 → ∀ a, IsZero ((F.obj a).X n)) (n : ℕ) (hn : n ≠ 0) :
    IsZero (((pointBicomplex F).obj (op h)).X n) :=
  (pointComplex h).map_isZero (Functor.isZero ((termDiagrams F).X n) (hf n hn))

end Restriction

section Comparison

variable {J A C : Type 1} [Category.{0} J] [Category.{0} A] [Category.{0} C]
  (i : Aᵒᵖ ⥤ J) (I : Jᵒᵖ ⥤ N)

/-- Pullback along all affine points of each object. -/
@[expose] public def family : PointFamily I (points i).op (i.rightOp ⋙ I) where
  map _ _ x := I.map x.op
  map_arrow _ {_ _} _ _ := (I.map_comp _ _).symm
  map_index _ _ _ := (I.map_comp _ _).symm

private theorem local_lift
    (h : ∀ n, LocalTerm i.rightOp ((termDiagrams I).X n ⋙ liftModules)) (m : ℤ) :
    LocalTerm i.rightOp (I ⋙ liftN ⋙ extN ⋙ HomologicalComplex.eval _ _ m) := by
  by_cases hm : ∃ n, (emb).f n = m
  · obtain ⟨n, e⟩ := hm
    exact LocalTerm.of_iso (Functor.isoWhiskerLeft (I ⋙ liftN)
      ((emb).extendFunctorCompEvalIso B e)) (h n)
  · exact LocalTerm.zero fun j =>
      ((liftN).obj (I.obj j)).isZero_extend_X emb m (fun n e => hm ⟨n, e⟩)

-- Replace the point bar by a diagram of local injectives. The affine
-- contractions now detect the augmentation on the entire category.
private theorem allPoints [EssentiallySmall.{0} A] (ff : i.rightOp.FullyFaithful)
    (h : ∀ n, LocalTerm i.rightOp ((termDiagrams I).X n ⋙ liftModules))
    (ha : ∀ a n, QuasiIso ((family i I).edge (i.rightOp.obj a) n)) (j : Jᵒᵖ) :
    QuasiIso ((ClassicalCech.fromRow (family i I).rows).app j) := by
  let X := I ⋙ liftN ⋙ extN
  let f := ClassicalCech.fromRow (family i I).rows
  let g := Functor.whiskerRight f extN
  obtain ⟨K, t, ht, hd, hk⟩ := bar_resolution i ff (i.rightOp ⋙ I)
  have hx (j : Jᵒᵖ) : CochainComplex.IsStrictlyGE (X.obj j) 0 :=
    inferInstanceAs (CochainComplex.IsStrictlyGE (((liftN).obj (I.obj j)).extend emb) 0)
  have hg (a : A) : QuasiIso (g.app (i.rightOp.obj a)) := by
    let b := i.rightOp.obj a
    apply (quasiIso_extendMap_iff (f.app b) emb).mpr
    apply AffineCris.quasiIso_of_rowEdge _ ((family i I).row b) (ha a)
    intro n
    exact (ClassicalCech.fromRow_app_f (family i I).rows b n).trans
      (ιTotal_map _ _ ((family i I).rows.app b) upN n 0 n rfl)
  have hgt := detect i.rightOp (g ≫ t) hx hd (local_lift i I h) hk
    (fun a => quasiIso_comp _ _ (hφ := hg a) (hφ' := ht (i.rightOp.obj a))) j
  have := ht j
  exact (quasiIso_extendMap_iff (f.app j) emb).mp ((quasiIso_iff_comp_right (g.app j) (t.app j)).mp hgt)

variable (v : C ⥤ A) {Y : J} (u : ((Functor.const C).obj PUnit) ⟶ v ⋙ (points i).obj Y)

/-- The cone of restriction maps from an object to its charts. -/
@[expose] public def cone (E : Jᵒᵖ ⥤ M) : Cone (v ⋙ i.rightOp ⋙ E) where
  pt := E.obj (op Y)
  π :=
    { app c := E.map (u.app c PUnit.unit).op
      naturality c d f := by
        have e : (u.app c PUnit.unit).op ≫ i.rightOp.map (v.map f) =
            (u.app d PUnit.unit).op :=
          congrArg Quiver.Hom.op (ConcreteCategory.congr_hom (u.naturality f) PUnit.unit).symm
        exact (Category.id_comp _).trans ((congrArg E.map e.symm).trans (E.map_comp _ _)) }

-- Composing the first augmentation with restriction gives the second
-- one on each vertex, hence on the total complex.
private theorem resolved [EssentiallySmall.{0} A] [EssentiallySmall.{0} C]
    (ff : i.rightOp.FullyFaithful)
    (h : ∀ n, LocalTerm i.rightOp ((termDiagrams I).X n ⋙ liftModules))
    (ha : ∀ a n, QuasiIso ((family i I).edge (i.rightOp.obj a) n))
    (hi : ∀ n, Injective (v ⋙ i.rightOp ⋙ (termDiagrams I).X n))
    (hc : ∀ n, Nonempty (IsLimit (cone i v u ((termDiagrams I).X n)))) :
    IsIso (totalize.map (restriction v u (i.rightOp ⋙ I))) := by
  let a := family i I
  let f := (ClassicalCech.fromRow a.rows).app (op Y)
  let r := restriction v u (i.rightOp ⋙ I)
  have := allPoints i I ff h ha (op Y)
  apply (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr
  apply (quasiIso_extendMap_iff (total.map r upN) emb).mpr
  apply (quasiIso_iff_comp_left f (total.map r upN)).mp
  apply AffineCris.quasiIso_of_rowEdge _ (a.row (op Y) ≫ r)
  · intro n
    obtain ⟨hn⟩ := hc n
    refine pointLimitEdge_quasiIso _ _ hn (hi n) _ ?_
    intro x σ p
    change (show PointCochain ((Functor.const C).obj PUnit) _ _ from
      ((a.edge (op Y) n).f 0 ≫ (r.f n).f 0) x) σ p = _
    rw [PointFamily.edge_f]
    rfl
  · intro n
    dsimp only [f]
    erw [comp_f, ClassicalCech.fromRow_app_f, ιTotal_map, Category.assoc, ιTotal_map]
    exact (Category.assoc _ _ _).symm

/-- If the affine coefficient object has a resolution by diagrams recovered
from injectives on the affine basis, with injective restrictions to the charts
and the stated limit property, restriction computes its point cohomology. -/
public theorem compare [EssentiallySmall.{0} A] [EssentiallySmall.{0} C]
    (ff : i.rightOp.FullyFaithful)
    (F : A ⥤ N) (hz : ∀ n, n ≠ 0 → ∀ a, IsZero ((F.obj a).X n))
    (t : F ⟶ i.rightOp ⋙ I) (ht : ∀ a, QuasiIso (t.app a))
    (h : ∀ n, LocalTerm i.rightOp ((termDiagrams I).X n ⋙ liftModules))
    (ha : ∀ a n, QuasiIso ((family i I).edge (i.rightOp.obj a) n))
    (hi : ∀ n, Injective (v ⋙ i.rightOp ⋙ (termDiagrams I).X n))
    (hc : ∀ n, Nonempty (IsLimit (cone i v u ((termDiagrams I).X n)))) :
    QuasiIso (((alternatingCofaceMapComplex _).map
      (pointCochainsRestrict v ((points i).obj Y) ((termDiagrams F).X 0))) ≫
      (pointComplexPullback u).app (v ⋙ (termDiagrams F).X 0)) :=
  single_quasiIso (restriction v u F) (zero_column F _ hz)
    (zero_column _ _ (fun n hn c => hz n hn (v.obj c)))
    (change_coefficients v u t ht (resolved i I v u ff h ha hi hc))

end Comparison

end Masullo.Complete.UncompletedCrystalline.BarDescent
