module
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.GenericTotal
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Abelian.Injective.Basic
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.Functor
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_Cech_Imports

/-!
# Čech descent for complexes of injective sheaves

Paper: Complete Theorem I.3.5.3.2, p. 103. An auxiliary fact used for the invariance of
cohomology with support under completion. On any site, the sections of a complex of
injective abelian sheaves satisfy Čech descent for one covering morphism. The Čech
diagram is only required to have the expected maps into its terms, so the statement
applies both to rings and to a category of schemes of bounded size.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.Support
open CategoryTheory CategoryTheory.Limits Opposite
open Masullo.ADIV.Interpolation.NearbyCycles.Descent.Generic
open scoped Simplicial
universe v

variable {C : Type (v+1)} [Category.{v} C]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. A coaugmented cosimplicial diagram in the
opposite category is a Čech nerve if maps into level `n` over the base are the same as
families of `n + 1` maps into level zero over the base. -/
public structure IsCech {X : C} (D : SimplexCategory ⥤ Cᵒᵖ)
    (e : (Functor.const SimplexCategory).obj (op X) ⟶ D) : Prop where
  lift : ∀ (n : SimplexCategory) (U : C) (g : U ⟶ X)
    (a : Fin (n.len + 1) → (U ⟶ (D.obj ⦋0⦌).unop)),
    (∀ i, a i ≫ (e.app ⦋0⦌).unop = g) →
      ∃ h : U ⟶ (D.obj n).unop, ∀ i, h ≫ (D.map (SimplexCategory.const ⦋0⦌ n i)).unop = a i
  ext : ∀ (n : SimplexCategory) (U : C) (h k : U ⟶ (D.obj n).unop),
    (∀ i, h ≫ (D.map (SimplexCategory.const ⦋0⦌ n i)).unop =
      k ≫ (D.map (SimplexCategory.const ⦋0⦌ n i)).unop) → h = k

variable {T : GrothendieckTopology C} [HasSheafify T AddCommGrpCat.{v+1}]

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Termwise sections of a complex of sheaves. -/
@[expose] public def sect (K : CochainComplex (Sheaf T AddCommGrpCat.{v+1}) ℕ) :
    Cᵒᵖ ⥤ CochainComplex AddCommGrpCat.{v+1} ℕ :=
  (((sheafToPresheaf T AddCommGrpCat.{v+1}).mapHomologicalComplex (.up ℕ)).obj K).asFunctor

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Restriction of sections to the terms of a
coaugmented diagram. -/
@[expose] public def cechAug {X : Cᵒᵖ} {D : SimplexCategory ⥤ Cᵒᵖ}
    (e : (Functor.const SimplexCategory).obj X ⟶ D) (P : Cᵒᵖ ⥤ CochainComplex AddCommGrpCat.{v+1} ℕ) :
    (Functor.const SimplexCategory).obj (P.obj X) ⟶ D ⋙ P where
  app n := P.map (e.app n)
  naturality n m f := by
    have h := e.naturality f
    dsimp only [Functor.const_obj_obj, Functor.const_obj_map] at h
    rw [Category.id_comp] at h
    dsimp only [Functor.const_obj_obj, Functor.const_obj_map, Functor.comp_map]
    rw [Category.id_comp, h, P.map_comp]

section Points
open AlgebraicTopology Masullo.ADIV.Interpolation.NearbyCycles.Descent
variable {X : C} {D : SimplexCategory ⥤ Cᵒᵖ}
    (e : (Functor.const SimplexCategory).obj (op X) ⟶ D)

private theorem aug_map {n m : SimplexCategory} (f : n ⟶ m) :
    (D.map f).unop ≫ (e.app n).unop = (e.app m).unop := by
  have h := e.naturality f
  dsimp only [Functor.const_obj_obj, Functor.const_obj_map] at h
  rw [Category.id_comp] at h
  rw [h, unop_comp]

private def image : Sieve X := Sieve.generate (Presieve.singleton (e.app ⦋0⦌).unop)

private theorem mem_image (n : SimplexCategory) {U : C} (x : U ⟶ (D.obj n).unop) :
    (image e).arrows (x ≫ (e.app n).unop) := by
  refine ⟨_, x ≫ (D.map (SimplexCategory.const ⦋0⦌ n 0)).unop, _, .mk, ?_⟩
  rw [Category.assoc, aug_map]

private def nerve : SimplicialObject.Augmented (Cᵒᵖ ⥤ Type v) where
  left := D.leftOp ⋙ yoneda
  right := (image e).functor
  hom :=
    { app a := { app U := ↾(fun x ↦ ⟨x ≫ (e.app a.unop).unop, mem_image e a.unop x⟩)
                 naturality U W g := by
                    ext x
                    exact Subtype.ext (Category.assoc _ _ _) }
      naturality a b f := by
        ext U x
        refine Subtype.ext ?_
        change (x ≫ (D.map f.unop).unop) ≫ _ = x ≫ _
        rw [Category.assoc, aug_map] }

private def vertex {n : SimplexCategory} {U : C} (x : U ⟶ (D.obj n).unop) (i : Fin (n.len+1)) :
    U ⟶ (D.obj ⦋0⦌).unop :=
  x ≫ (D.map (SimplexCategory.const ⦋0⦌ n i)).unop

private theorem vertex_map {n m : SimplexCategory} (f : n ⟶ m) {U : C}
    (x : U ⟶ (D.obj m).unop) (i : Fin (n.len+1)) :
    vertex (x ≫ (D.map f).unop) i = vertex x (f.toOrderHom i) := by
  unfold vertex
  rw [Category.assoc, ← unop_comp, ← D.map_comp]
  rfl

private theorem vertex_aug {n : SimplexCategory} {U : C} (x : U ⟶ (D.obj n).unop)
    (i : Fin (n.len+1)) : vertex x i ≫ (e.app ⦋0⦌).unop = x ≫ (e.app n).unop := by
  unfold vertex
  rw [Category.assoc, aug_map]

variable {e}

private theorem insert_exists (he : IsCech D e) {U : C} (s : ∀ g : U ⟶ X, (image e).arrows g → (U ⟶ (D.obj ⦋0⦌).unop))
    (hs : ∀ g hg, s g hg ≫ (e.app ⦋0⦌).unop = g) (n : ℕ) (x : U ⟶ (D.obj ⦋n⦌).unop) :
    ∃ y : U ⟶ (D.obj ⦋n+1⦌).unop,
      vertex y 0 = s _ (mem_image e _ x) ∧ ∀ i : Fin (n+1), vertex y i.succ = vertex x i := by
  obtain ⟨y, hy⟩ := he.lift ⦋n+1⦌ U (x ≫ (e.app ⦋n⦌).unop)
    (Fin.cons (s _ (mem_image e _ x)) (fun i : Fin (n+1) ↦ vertex x i)) (by
      intro i
      cases i using Fin.cases with
      | zero => exact hs _ _
      | succ i => exact vertex_aug e x i)
  exact ⟨y, hy 0, fun i ↦ hy i.succ⟩

private theorem section_exists (e : (Functor.const SimplexCategory).obj (op X) ⟶ D) (U : C) :
    ∃ s : ∀ g : U ⟶ X, (image e).arrows g → (U ⟶ (D.obj ⦋0⦌).unop),
      ∀ g hg, s g hg ≫ (e.app ⦋0⦌).unop = g := by
  have h : ∀ g : U ⟶ X, (image e).arrows g → ∃ l, l ≫ (e.app ⦋0⦌).unop = g := by
    rintro g ⟨_, l, _, ⟨⟩, h⟩
    exact ⟨l, h⟩
  choose s hs using h
  exact ⟨s, hs⟩

private def extra (he : IsCech D e) {U : C} (s : ∀ g : U ⟶ X, (image e).arrows g → (U ⟶ (D.obj ⦋0⦌).unop))
    (hs : ∀ g hg, s g hg ≫ (e.app ⦋0⦌).unop = g)
    (t : ∀ n : ℕ, (U ⟶ (D.obj ⦋n⦌).unop) → (U ⟶ (D.obj ⦋n+1⦌).unop))
    (t0 : ∀ n x, vertex (t n x) 0 = s _ (mem_image e _ x))
    (tS : ∀ n x (i : Fin (n+1)), vertex (t n x) i.succ = vertex x i) :
    SimplicialObject.Augmented.ExtraDegeneracy
    (((SimplicialObject.Augmented.whiskering _ _).obj
      ((evaluation _ _).obj (op U))).obj (nerve e)) where
  s' := ↾(fun g ↦ s g.1 g.2)
  s n := ↾(t n)
  s'_comp_ε := by
    ext g
    exact Subtype.ext (hs g.1 g.2)
  s₀_comp_δ₁ := by
    ext x
    change t 0 x ≫ (D.map (SimplexCategory.δ 1)).unop = s _ (mem_image e _ x)
    refine he.ext _ U _ _ fun i ↦ ?_
    change vertex _ i = vertex _ i
    rw [Subsingleton.elim (α := Fin 1) i 0, vertex_map]
    refine (t0 0 x).trans ?_
    unfold vertex
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, D.map_id, unop_id,
      Category.comp_id]
  s_comp_δ₀ n := by
    ext x
    change t n x ≫ (D.map (SimplexCategory.δ 0)).unop = x
    refine he.ext _ U _ _ fun i ↦ ?_
    change vertex _ i = vertex _ i
    rw [vertex_map]
    exact tS n x i
  s_comp_δ n i := by
    ext x
    change t (n+1) x ≫ (D.map (SimplexCategory.δ i.succ)).unop =
      t n (x ≫ (D.map (SimplexCategory.δ i)).unop)
    refine he.ext _ U _ _ fun j ↦ ?_
    change vertex _ j = vertex _ j
    rw [vertex_map]
    change vertex (t (n+1) x) (i.succ.succAbove j) = _
    cases j using Fin.cases with
    | zero =>
      rw [Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero _)]
      refine (t0 _ _).trans (Eq.trans ?_ (t0 _ _).symm)
      congr 1
      exact ((Category.assoc _ _ _).trans (congrArg (x ≫ ·) (aug_map e (SimplexCategory.δ i)))).symm
    | succ j =>
      rw [Fin.succ_succAbove_succ]
      exact (tS _ _ _).trans ((vertex_map (SimplexCategory.δ i) x j).symm.trans (tS _ _ _).symm)
  s_comp_σ n i := by
    ext x
    change t n x ≫ (D.map (SimplexCategory.σ i.succ)).unop =
      t (n+1) (x ≫ (D.map (SimplexCategory.σ i)).unop)
    refine he.ext _ U _ _ fun j ↦ ?_
    change vertex _ j = vertex _ j
    rw [vertex_map]
    change vertex (t n x) (i.succ.predAbove j) = _
    cases j using Fin.cases with
    | zero =>
      rw [Fin.predAbove_right_zero]
      refine (t0 _ _).trans (Eq.trans ?_ (t0 _ _).symm)
      congr 1
      exact ((Category.assoc _ _ _).trans (congrArg (x ≫ ·) (aug_map e (SimplexCategory.σ i)))).symm
    | succ j =>
      rw [Fin.succ_predAbove_succ]
      exact (tS _ _ _).trans ((vertex_map (SimplexCategory.σ i) x j).symm.trans (tS _ _ _).symm)

private def free (e : (Functor.const SimplexCategory).obj (op X) ⟶ D) :
    SimplicialObject.Augmented (Cᵒᵖ ⥤ AddCommGrpCat.{v+1}) :=
  ((SimplicialObject.Augmented.whiskering _ _).obj
    ((Functor.whiskeringRight _ _ _).obj Global.linearize)).obj (nerve e)

private theorem free_quasi (he : IsCech D e) : QuasiIso (AlternatingFaceMapComplex.ε.app (free e)) := by
  apply (HomologicalComplex.quasiIso_iff_evaluation _).mpr
  intro U
  apply (ArcResolution.map_iff _ _).mpr
  obtain ⟨s, hs⟩ := section_exists e U.unop
  choose t t0 tS using insert_exists he s hs
  exact ((extra he s hs t t0 tS).map Global.linearize).homotopyEquiv.quasiIso_hom

end Points

section Hom
open AlgebraicTopology Masullo.ADIV.Interpolation.NearbyCycles.Descent
variable {V W : Cᵒᵖ ⥤ Type v} (P : Cᵒᵖ ⥤ AddCommGrpCat.{v+1})

private def value {V : Cᵒᵖ ⥤ Type v} {P : Cᵒᵖ ⥤ AddCommGrpCat.{v+1}}
    (f : V ⋙ Global.linearize ⟶ P) (U : Cᵒᵖ) (x : V.obj U) : P.obj U :=
  f.app U (FreeAddCommGroup.of (ULift.up x))

private theorem value_ext {P : Cᵒᵖ ⥤ AddCommGrpCat.{v+1}} {f g : V ⋙ Global.linearize ⟶ P}
    (h : ∀ U x, value f U x = value g U x) : f = g := by
  apply NatTrans.ext
  funext U
  exact AddCommGrpCat.hom_ext (FreeAddCommGroup.lift_ext _ _ (fun x ↦ h U x.down))

private theorem value_map {P : Cᵒᵖ ⥤ AddCommGrpCat.{v+1}} (f : V ⋙ Global.linearize ⟶ P)
    {U U' : Cᵒᵖ} (g : U ⟶ U') (x : V.obj U) : value f U' (V.map g x) = P.map g (value f U x) := by
  have h := ConcreteCategory.congr_hom (f.naturality g) (FreeAddCommGroup.of (ULift.up x))
  exact h

private theorem value_pre {P : Cᵒᵖ ⥤ AddCommGrpCat.{v+1}} (a : W ⟶ V)
    (f : V ⋙ Global.linearize ⟶ P) (U : Cᵒᵖ) (x : W.obj U) :
    value (Functor.whiskerRight a Global.linearize ≫ f) U x = value f U (a.app U x) := by
  rfl

private def mk (φ : ∀ U, V.obj U → P.obj U)
    (hφ : ∀ U U' (g : U ⟶ U') x, φ U' (V.map g x) = P.map g (φ U x)) :
    V ⋙ Global.linearize ⟶ P where
  app U := AddCommGrpCat.ofHom (FreeAddCommGroup.lift fun x ↦ φ U x.down)
  naturality U U' g := by
    refine AddCommGrpCat.hom_ext (FreeAddCommGroup.lift_ext _ _ fun x ↦ ?_)
    change FreeAddCommGroup.lift (fun x ↦ φ U' x.down) (FreeAddCommGroup.of
      (ULift.up (V.map g x.down))) = P.map g (FreeAddCommGroup.lift (fun x ↦ φ U x.down)
        (FreeAddCommGroup.of x))
    rw [FreeAddCommGroup.lift_apply_of, FreeAddCommGroup.lift_apply_of]
    exact hφ U U' g x.down

private theorem value_mk (φ : ∀ U, V.obj U → P.obj U) (hφ) (U : Cᵒᵖ) (x : V.obj U) :
    value (mk P φ hφ) U x = φ U x :=
  FreeAddCommGroup.lift_apply_of _ _

private theorem yoneda_nat (B : C) (x : P.obj (op B)) (U U' : Cᵒᵖ) (g : U ⟶ U')
    (h : (yoneda.obj B).obj U) :
    P.map (Quiver.Hom.op ((yoneda.obj B).map g h)) x = P.map g (P.map (Quiver.Hom.op h) x) := by
  change P.map (g.unop ≫ h).op x = _
  rw [op_comp, P.map_comp]
  rfl

private def atPoint (B : C) : (yoneda.obj B ⋙ Global.linearize ⟶ P) ≃+ P.obj (op B) where
  toFun f := value f (op B) (𝟙 B)
  invFun x := mk P (fun U g ↦ P.map g.op x) (yoneda_nat P B x)
  left_inv f := by
    refine value_ext fun U g ↦ ?_
    rw [value_mk, ← value_map]
    exact congrArg (value f U) (Category.comp_id g)
  right_inv x := by
    refine (value_mk P (V := yoneda.obj B) (fun U g ↦ P.map g.op x) (yoneda_nat P B x) (op B) (𝟙 B)).trans ?_
    rw [op_id, P.map_id]
    rfl
  map_add' _ _ := rfl

private theorem atPoint_symm (B : C) (x : P.obj (op B)) (U : Cᵒᵖ) (g : U.unop ⟶ B) :
    value ((atPoint P B).symm x) U g = P.map g.op x :=
  value_mk P (V := yoneda.obj B) (fun _ g ↦ P.map g.op x) (yoneda_nat P B x) U g

private def onSieve {X : C} (S : Sieve X) : P.obj (op X) →+ (S.functor ⋙ Global.linearize ⟶ P) where
  toFun x := Functor.whiskerRight S.functorInclusion Global.linearize ≫ (atPoint P X).symm x
  map_zero' := by rw [map_zero, comp_zero]
  map_add' x y := by rw [map_add, Preadditive.comp_add]

private theorem onSieve_value {X : C} (S : Sieve X) (x : P.obj (op X)) (U : Cᵒᵖ)
    (g : S.functor.obj U) :
    value (V := S.functor) (onSieve P S x) U g = P.map (S.functorInclusion.app U g).op x :=
  (value_pre _ _ _ _).trans (atPoint_symm P X x U (S.functorInclusion.app U g))

private theorem onSieve_bijective {X : C} (S : Sieve X)
    (h : Presieve.IsSheafFor (P ⋙ forget _) S.arrows) :
    Function.Bijective (onSieve P S) := by
  constructor
  · intro x y hxy
    refine h.isSeparatedFor.ext fun U g hg ↦ ?_
    let g' : S.functor.obj (op U) := ⟨g, hg⟩
    have h' : value (onSieve P S x) (op U) g' = value (onSieve P S y) (op U) g' := by rw [hxy]
    rwa [onSieve_value, onSieve_value] at h'
  · intro f
    let y : Presieve.FamilyOfElements (P ⋙ forget _) S.arrows := fun U g hg ↦
      value f (op U) (⟨g, hg⟩ : S.functor.obj (op U))
    have hy : y.Compatible := by
      rw [Presieve.compatible_iff_sieveCompatible]
      intro U U' g k hg
      exact value_map f k.op (⟨g, hg⟩ : S.functor.obj (op U))
    obtain ⟨x, hx, -⟩ := h y hy
    refine ⟨x, value_ext fun U g ↦ ?_⟩
    rw [onSieve_value]
    exact hx g.1 g.2

end Hom


section Rows
open AlgebraicTopology Masullo.ADIV.Interpolation.NearbyCycles.Descent
variable {X : C} {D : SimplexCategory ⥤ Cᵒᵖ}
    {e : (Functor.const SimplexCategory).obj (op X) ⟶ D}

private def sectionsIso (P : Cᵒᵖ ⥤ AddCommGrpCat.{v+1}) :
    (free e).left.rightOp ⋙ preadditiveYoneda.obj P ≅ D ⋙ P :=
  NatIso.ofComponents (fun a ↦ (atPoint P (D.obj a).unop).toAddCommGrpIso) (by
    intro a b θ
    refine ConcreteCategory.hom_ext _ _ fun f ↦ ?_
    let f' : yoneda.obj (D.obj a).unop ⋙ Global.linearize ⟶ P := f
    change value (Functor.whiskerRight (yoneda.map (D.map θ).unop) Global.linearize ≫ f') _
      (𝟙 _) = P.map (D.map θ) (value f' _ (𝟙 _))
    rw [value_pre, ← value_map]
    exact congrArg (value f' _) ((Category.id_comp _).trans (Category.comp_id _).symm))

private theorem row (he : IsCech D e)
    (hc : Sieve.generate (Presieve.singleton (e.app ⦋0⦌).unop) ∈ T X)
    (I : Sheaf T AddCommGrpCat.{v+1}) [Injective I]
    (f : (CochainComplex.single₀ _).obj (I.obj.obj (op X)) ⟶
      (alternatingCofaceMapComplex _).obj (D ⋙ I.obj))
    (hf : f.f 0 = I.obj.map (e.app ⦋0⦌)) : QuasiIso f := by
  have hi : Injective I.obj :=
    (sheafificationAdjunction T AddCommGrpCat.{v+1}).map_injective I inferInstance
  have hs : Presieve.IsSheafFor (I.obj ⋙ forget _) (image e).arrows :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      ((Presheaf.isSheaf_iff_isSheaf_forget T I.obj (forget AddCommGrpCat.{v+1})).mp I.property)
        _ hc
  let o : I.obj.obj (op X) ≅ (preadditiveYoneda.obj I.obj).obj (op (free e).right) :=
    (AddEquiv.ofBijective (onSieve I.obj (image e)) (onSieve_bijective _ _ hs)).toAddCommGrpIso
  refine ArcResolution.cochains I.obj (free e) (free_quasi he) o (sectionsIso I.obj) f ?_
  rw [hf]
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  symm
  change value (V := yoneda.obj (D.obj ⦋0⦌).unop) (Functor.whiskerRight ((nerve e).hom.app (op ⦋0⦌))
    Global.linearize ≫ onSieve I.obj (image e) x) _ (𝟙 _) = _
  refine (value_pre (V := (image e).functor) ((nerve e).hom.app (op ⦋0⦌))
    (onSieve I.obj (image e) x) _ _).trans ?_
  refine (onSieve_value I.obj (image e) x _ _).trans ?_
  exact congrArg (fun g ↦ I.obj.map g x) (congrArg Quiver.Hom.op (Category.id_comp _))

end Rows

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Sections of a complex of injective sheaves
satisfy Čech descent along a covering morphism. -/
public theorem cech_injective {X : C} {D : SimplexCategory ⥤ Cᵒᵖ}
    {e : (Functor.const SimplexCategory).obj (op X) ⟶ D} (he : IsCech D e)
    (hc : Sieve.generate (Presieve.singleton (e.app ⦋0⦌).unop) ∈ T X)
    (K : CochainComplex (Sheaf T AddCommGrpCat.{v+1}) ℕ) [∀ n, Injective (K.X n)] :
    QuasiIso (totalAugmentation (cechAug e (sect K))) := by
  refine totalAugmentation_quasiIso _ fun n ↦ ?_
  let u := Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution.evaluateRow (D ⋙ sect K) n
  apply (quasiIso_iff_comp_right (rowAugmentation (cechAug e (sect K)) n) u.hom).mp
  exact row he hc (K.X n) (rowAugmentation (cechAug e (sect K)) n ≫ u.hom)
    (Masullo.ADIV.Interpolation.NearbyCycles.Descent.ArcResolution.evaluateRow_zero (cechAug e (sect K)) n)

end Masullo.Complete.BettiLattices.FormalGluing.Support
