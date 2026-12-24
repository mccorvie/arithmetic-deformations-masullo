module

public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
import Masullo.PartIII.Chapter4.EtaleComparison.PeriodComparison_FinalCover_Imports

/-! # A single object covering the final sheaf

For Complete III.4.4.2.1, p. 339. The extra degeneracy on sections over each
test object contracts the complex for a cofree presheaf in positive degrees.
The sheaf condition identifies the kernel in degree zero.
-/

public section
noncomputable section
namespace Masullo.ADIII.FinalCover

open CategoryTheory Limits Opposite AlgebraicTopology
open scoped Simplicial

variable {C : Type 1} [Category.{0} C] {A : Type 1} [CommRing A]
variable (D : CosimplicialObject Cᵒᵖ)

private def cofree (F : Cᵒᵖ ⥤ ModuleCat.{1} A) : Cᵒᵖ ⥤ ModuleCat.{1} A where
  obj X := ModuleCat.of A (∀ Y : Cᵒᵖ, (X ⟶ Y) → F.obj Y)
  map {X Y} f := ModuleCat.ofHom {
    toFun := fun z Z g => z Z (f ≫ g)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  map_id X := by ext z Y g; exact congrArg (z Y) (Category.id_comp g)
  map_comp f g := by ext z Z h; exact congrArg (z Z) (Category.assoc f g h)

private def embed (F : Cᵒᵖ ⥤ ModuleCat.{1} A) : F ⟶ cofree F where
  app X := ModuleCat.ofHom {
    toFun := fun x Y f => F.map f x
    map_add' := by intros; funext Y f; exact map_add _ _ _
    map_smul' := by intros; funext Y f; exact map_smul _ _ _ }
  naturality X Y f := by
    ext x
    funext Z g
    exact (ConcreteCategory.congr_hom (F.map_comp f g) x).symm

private instance embed_mono (F : Cᵒᵖ ⥤ ModuleCat.{1} A) : Mono (embed F) := by
  suffices ∀ X, Mono ((embed F).app X) from NatTrans.mono_of_mono_app _
  intro X
  apply (ModuleCat.mono_iff_injective _).mpr
  intro x y h
  have hh : F.map (𝟙 X) x = F.map (𝟙 X) y := congrFun (congrFun h X) (𝟙 X)
  rwa [F.map_id] at hh

private def complex (F : Cᵒᵖ ⥤ ModuleCat.{1} A) :=
  (alternatingCofaceMapComplex (ModuleCat.{1} A)).obj (D ⋙ F)

private theorem differential (F : Cᵒᵖ ⥤ ModuleCat.{1} A) (n : ℕ)
    (x : (cofree F).obj (D.obj ⦋n⦌)) (Y : Cᵒᵖ) (f : D.obj ⦋n+1⦌ ⟶ Y) :
    (complex D (cofree F)).d n (n+1) x Y f =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ i.val • x Y (D.δ i ≫ f) := by
  unfold complex
  rw [Stacks.CechPushforward.alternatingCofaceMapComplex_obj_d,
    AlternatingCofaceMapComplex.objD]
  let ev : ((cofree F).obj (D.obj ⦋n⦌) ⟶ (cofree F).obj (D.obj ⦋n+1⦌)) →+ F.obj Y :=
    ⟨⟨fun u => u x Y f, rfl⟩, fun _ _ => rfl⟩
  change ev (∑ i : Fin (n+2), (-1 : ℤ) ^ i.val • (cofree F).map (D.δ i)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  rfl

private theorem cofree_exact
    (s : ∀ (n : ℕ) (Y : Cᵒᵖ), (D.obj ⦋n⦌ ⟶ Y) → (D.obj ⦋n+1⦌ ⟶ Y))
    (hs : ∀ n Y f, D.δ 0 ≫ s n Y f = f)
    (ht : ∀ (n : ℕ) Y f (i : Fin (n+2)),
      D.δ i.succ ≫ s (n+1) Y f = s n Y (D.δ i ≫ f))
    (F : Cᵒᵖ ⥤ ModuleCat.{1} A) (n : ℕ)
    (x : (complex D (cofree F)).X (n+1)) (hx : (complex D (cofree F)).d (n+1) (n+2) x = 0) :
    ∃ y, (complex D (cofree F)).d n (n+1) y = x := by
  let y : (cofree F).obj (D.obj ⦋n⦌) := fun Y f => x Y (s n Y f)
  refine ⟨y, ?_⟩
  funext Y f
  have h : (complex D (cofree F)).d (n+1) (n+2) x Y (s (n+1) Y f) = 0 :=
    congrFun (congrFun hx Y) _
  erw [differential D F (n+1), Fin.sum_univ_succ] at h
  simp only [hs, ht, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one,
    neg_smul, Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero] at h
  erw [differential D F n]
  exact h.symm

private theorem inj_exact
    (s : ∀ (n : ℕ) (Y : Cᵒᵖ), (D.obj ⦋n⦌ ⟶ Y) → (D.obj ⦋n+1⦌ ⟶ Y))
    (hs : ∀ n Y f, D.δ 0 ≫ s n Y f = f)
    (ht : ∀ (n : ℕ) Y f (i : Fin (n+2)),
      D.δ i.succ ≫ s (n+1) Y f = s n Y (D.δ i ≫ f))
    (F : Cᵒᵖ ⥤ ModuleCat.{1} A) [Injective F] (n : ℕ)
    (x : (complex D F).X (n+1)) (hx : (complex D F).d (n+1) (n+2) x = 0) :
    ∃ y, (complex D F).d n (n+1) y = x := by
  let G := (Functor.whiskeringLeft _ _ (ModuleCat.{1} A)).obj D ⋙ alternatingCofaceMapComplex _
  let r := Injective.factorThru (𝟙 F) (embed F)
  have h : G.map (embed F) ≫ G.map r = 𝟙 _ := by
    rw [← Functor.map_comp, Injective.comp_factorThru, G.map_id]
  have hw := (G.map (embed F)).comm (n+1) (n+2)
  have hz : (G.obj (cofree F)).d (n+1) (n+2) ((G.map (embed F)).f (n+1) x) = 0 := by
    exact (ConcreteCategory.congr_hom hw x).trans
      ((congrArg ((G.map (embed F)).f (n+2)) hx).trans (map_zero _))
  obtain ⟨y,hy⟩ := cofree_exact D s hs ht F n _ hz
  refine ⟨(G.map r).f n y, ?_⟩
  exact (ConcreteCategory.congr_hom ((G.map r).comm n (n+1)) y).trans
    ((congrArg ((G.map r).f (n+1)) hy).trans
      (ConcreteCategory.congr_hom (congrArg (fun k => k.f (n+1)) h) x))

variable {J : GrothendieckTopology C}
    [HasLimitsOfSize.{0,1} (ModuleCat.{1} A)]
    [PreservesLimitsOfSize.{0,1} (forget (ModuleCat.{1} A))]

private theorem zero_exact
    (hE : J.CoversTop (fun _ : Unit => (D.obj ⦋0⦌).unop))
    (h₂ : ∀ (Y : Cᵒᵖ) (f g : D.obj ⦋0⦌ ⟶ Y), ∃ u : D.obj ⦋1⦌ ⟶ Y, D.δ 0 ≫ u = f ∧ D.δ 1 ≫ u = g)
    (F : Sheaf J (ModuleCat.{1} A))
    (x : F.obj.obj (D.obj ⦋0⦌)) (hx : (complex D F.obj).d 0 1 x = 0) :
    ∃ y, limit.π F.obj (D.obj ⦋0⦌) y = x := by
  have hd : (complex D F.obj).d 0 1 = F.obj.map (D.δ 0) - F.obj.map (D.δ 1) := by
    unfold complex
    erw [Stacks.CechPushforward.alternatingCofaceMapComplex_obj_d (D ⋙ F.obj) 0,
      AlternatingCofaceMapComplex.objD, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul]
    erw [sub_eq_add_neg]
    rfl
  rw [hd] at hx
  have hx' : F.obj.map (D.δ 0) x = F.obj.map (D.δ 1) x := sub_eq_zero.mp hx
  let X := F.obj ⋙ forget _
  let z : Presheaf.FamilyOfElementsOnObjects X (fun _ : Unit => (D.obj ⦋0⦌).unop) := fun _ => x
  have hz : z.IsCompatible := by
    intro W _ _ f g
    change F.obj.map f.op x = F.obj.map g.op x
    obtain ⟨u, hu, hv⟩ := h₂ (op W) f.op g.op
    rw [← hu, ← hv, F.obj.map_comp, F.obj.map_comp]
    exact congrArg (F.obj.map u) hx'
  have hf : Presheaf.IsSheaf J X :=
    (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget _)).mp F.property
  obtain ⟨y, hy, _⟩ := hz.existsUnique_section hE hf
  let i := isLimitOfPreserves (forget (ModuleCat.{1} A)) (limit.isLimit F.obj)
  exact ⟨(Types.isLimitEquivSections i).symm y,
    (Types.isLimitEquivSections_symm_apply i y (D.obj ⦋0⦌)).trans (hy ())⟩

/-- The augmented alternating complex computes the global sections of an
injective sheaf if its vertices cover the final sheaf, pairs of vertices lift
to edges and the simplices admit an extra degeneracy on each test object. -/
theorem augmentation
    (s : ∀ (n : ℕ) (Y : Cᵒᵖ), (D.obj ⦋n⦌ ⟶ Y) → (D.obj ⦋n+1⦌ ⟶ Y))
    (hs : ∀ n Y f, D.δ 0 ≫ s n Y f = f)
    (ht : ∀ (n : ℕ) Y f (i : Fin (n+2)),
      D.δ i.succ ≫ s (n+1) Y f = s n Y (D.δ i ≫ f))
    (hE : J.CoversTop (fun _ : Unit => (D.obj ⦋0⦌).unop))
    (h₂ : ∀ (Y : Cᵒᵖ) (f g : D.obj ⦋0⦌ ⟶ Y), ∃ u : D.obj ⦋1⦌ ⟶ Y, D.δ 0 ≫ u = f ∧ D.δ 1 ≫ u = g)
    [HasSheafify J (ModuleCat.{1} A)] (F : Sheaf J (ModuleCat.{1} A))
    [Injective F] (ε : (CochainComplex.single₀ _).obj (limit F.obj) ⟶
      (alternatingCofaceMapComplex (ModuleCat.{1} A)).obj (D ⋙ F.obj))
    (hε : ε.f 0 = limit.π F.obj (D.obj ⦋0⦌)) : QuasiIso ε := by
  constructor
  rintro (_ | n)
  · rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
    · constructor
      · rw [ShortComplex.moduleCat_exact_iff]
        intro x hx
        change ∃ y, ε.f 0 y = x
        rw [hε]
        exact zero_exact D hE h₂ F x hx
      · change Mono (ε.f 0)
        rw [hε]
        exact ⟨fun _ _ h => hE.ext F (limit.isLimit _) (fun _ => h)⟩
    all_goals rfl
  · have := F.injective_obj
    rw [quasiIsoAt_iff_exactAt _ (n+1) (CochainComplex.exactAt_succ_single_obj _ _),
      HomologicalComplex.exactAt_iff' _ n (n+1) (n+2) (by simp) (by simp),
      ShortComplex.moduleCat_exact_iff]
    exact inj_exact D s hs ht F.obj n

end Masullo.ADIII.FinalCover
