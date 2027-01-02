module

public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Injective diagrams on a partially ordered set

Let `J` be a thin category, for instance `ℕᵒᵖ`, and let `E` be an abelian category with enough
injectives.

* The levels of an injective diagram `J ⥤ E` are injective.
* The transitions of an injective diagram are split epimorphisms.
* If `E` has products indexed by `J`, then `J ⥤ E` has enough injectives. Every diagram embeds in
  a product of diagrams induced from single levels.
* If an additive functor `F` preserves injective objects and these products, then applying `F` on
  every level preserves injective diagrams.

Scope: general category theory for the towers of Complete, Theorem II.3.8.2.1, pp. 208–209.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent

open CategoryTheory CategoryTheory.Limits

universe w

section Thin

variable {J : Type w} [Category* J] [Quiver.IsThin J] {E : Type*} [Category* E] [Abelian E]

private theorem thin_coproducts (a b : J) : HasCoproductsOfShape (a ⟶ b) E :=
  have : Finite (a ⟶ b) := Finite.of_subsingleton
  inferInstance

private theorem thin_products (a b : J) : HasProductsOfShape (a ⟶ b) E :=
  have : Finite (a ⟶ b) := Finite.of_subsingleton
  inferInstance

private theorem coproduct_mono {K : Type*} [Subsingleton K] [HasCoproductsOfShape K E]
    {X Y : E} (f : X ⟶ Y) [Mono f] :
    Mono (Sigma.desc fun h : K => f ≫ Sigma.ι (fun _ => Y) h) := by
  rcases isEmpty_or_nonempty K with hK | ⟨⟨k⟩⟩
  · have h : IsZero (∐ fun _ : K => X) := (IsZero.iff_id_eq_zero _).mpr
      (Sigma.hom_ext _ _ fun k => hK.elim k)
    exact ⟨fun a b _ => h.eq_of_tgt a b⟩
  · let := uniqueOfSubsingleton k
    have hι (Z : E) : IsIso (Sigma.ι (fun _ : K => Z) k) :=
      ⟨Sigma.desc (fun _ => 𝟙 Z), Sigma.ι_comp_desc _ _, Sigma.hom_ext _ _ fun j => by
        obtain rfl := Subsingleton.elim j k
        rw [Sigma.ι_comp_desc_assoc, Category.id_comp, Category.comp_id]⟩
    have := hι X
    have := hι Y
    have e : Sigma.ι (fun _ : K => X) k ≫ (Sigma.desc fun h : K => f ≫ Sigma.ι (fun _ => Y) h) =
        f ≫ Sigma.ι (fun _ => Y) k := Sigma.ι_comp_desc _ _
    have h : (Sigma.desc fun h : K => f ≫ Sigma.ι (fun _ => Y) h) =
        inv (Sigma.ι (fun _ : K => X) k) ≫ f ≫ Sigma.ι (fun _ => Y) k := by
      rw [IsIso.eq_inv_comp, e]
    rw [h]
    infer_instance

/-- The levels of an injective diagram on a thin category are injective. -/
instance evaluation_preservesInjective (j : J) :
    ((evaluation J E).obj j).PreservesInjectiveObjects where
  injective_obj {T} hT := by
    have := thin_coproducts (J := J) (E := E)
    have : (evaluationLeftAdjoint E j).PreservesMonomorphisms := ⟨fun f _ => by
      have (t : J) : Mono (((evaluationLeftAdjoint E j).map f).app t) := coproduct_mono f
      exact NatTrans.mono_of_mono_app _⟩
    exact (evaluationAdjunctionRight E j).map_injective T hT

-- The map between the diagrams induced from `X` at two levels.
private def leftStep {m n : J} (a : m ⟶ n) (X : E) :
    letI := thin_coproducts (J := J) (E := E)
    (evaluationLeftAdjoint E n).obj X ⟶ (evaluationLeftAdjoint E m).obj X :=
  letI := thin_coproducts (J := J) (E := E)
  { app := fun t => Sigma.desc fun g : n ⟶ t => Sigma.ι (fun _ : m ⟶ t => X) (a ≫ g)
    naturality := fun s t b => by
      have h : (Sigma.desc fun g : n ⟶ s => Sigma.ι (fun _ : n ⟶ t => X) (g ≫ b)) ≫
            (Sigma.desc fun g : n ⟶ t => Sigma.ι (fun _ : m ⟶ t => X) (a ≫ g)) =
          (Sigma.desc fun g : n ⟶ s => Sigma.ι (fun _ : m ⟶ s => X) (a ≫ g)) ≫
            Sigma.desc fun g : m ⟶ s => Sigma.ι (fun _ : m ⟶ t => X) (g ≫ b) :=
        Sigma.hom_ext _ _ fun g => by
          rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc,
            Sigma.ι_comp_desc, Category.assoc]
      exact h }

private theorem leftStep_mono {m n : J} (a : m ⟶ n) (X : E) : Mono (leftStep a X) := by
  have := thin_coproducts (J := J) (E := E)
  have (t : J) : Mono ((leftStep a X).app t) := by
    change Mono (Sigma.desc fun g : n ⟶ t => Sigma.ι (fun _ : m ⟶ t => X) (a ≫ g))
    rcases isEmpty_or_nonempty (n ⟶ t) with hK | ⟨⟨k⟩⟩
    · have h : IsZero (∐ fun _ : n ⟶ t => X) := (IsZero.iff_id_eq_zero _).mpr
        (Sigma.hom_ext _ _ fun k => hK.elim k)
      exact ⟨fun a b _ => h.eq_of_tgt a b⟩
    · have w : (Sigma.desc fun g : n ⟶ t => Sigma.ι (fun _ : m ⟶ t => X) (a ≫ g)) ≫
          (Sigma.desc fun _ : m ⟶ t => Sigma.ι (fun _ : n ⟶ t => X) k) = 𝟙 _ :=
        Sigma.hom_ext _ _ fun g => by
          rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, Category.comp_id,
            Subsingleton.elim g k]
      exact mono_of_mono_fac w
  exact NatTrans.mono_of_mono_app _

/-- The transitions of an injective diagram on a thin category are split epimorphisms. -/
theorem injective_transition_split (T : J ⥤ E) [Injective T] {m n : J} (a : m ⟶ n) :
    ∃ s : T.obj n ⟶ T.obj m, s ≫ T.map a = 𝟙 _ := by
  have := thin_coproducts (J := J) (E := E)
  have := leftStep_mono a (T.obj n)
  let g : (evaluationLeftAdjoint E n).obj (T.obj n) ⟶ T :=
    { app := fun t => Sigma.desc fun h : n ⟶ t => T.map h
      naturality := fun s t b => Sigma.hom_ext _ _ fun h => by
        change Sigma.ι (fun _ : n ⟶ s => T.obj n) h ≫
            (Sigma.desc fun g => Sigma.ι (fun _ : n ⟶ t => T.obj n) (g ≫ b)) ≫ Sigma.desc _ =
          Sigma.ι (fun _ : n ⟶ s => T.obj n) h ≫ Sigma.desc _ ≫ T.map b
        rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc, T.map_comp] }
  let e := Injective.factorThru g (leftStep a (T.obj n))
  have he : leftStep a (T.obj n) ≫ e = g := Injective.comp_factorThru _ _
  refine ⟨Sigma.ι (fun _ : m ⟶ m => T.obj n) (𝟙 m) ≫ e.app m, ?_⟩
  have h₁ : Sigma.ι (fun _ : m ⟶ m => T.obj n) (𝟙 m) ≫
      (Sigma.desc fun g => Sigma.ι (fun _ : m ⟶ n => T.obj n) (g ≫ a)) =
        Sigma.ι (fun _ : m ⟶ n => T.obj n) a := by
    rw [Sigma.ι_comp_desc, Category.id_comp]
  have h₂ : Sigma.ι (fun _ : n ⟶ n => T.obj n) (𝟙 n) ≫
      (Sigma.desc fun g : n ⟶ n => Sigma.ι (fun _ : m ⟶ n => T.obj n) (a ≫ g)) =
        Sigma.ι (fun _ : m ⟶ n => T.obj n) a := by
    rw [Sigma.ι_comp_desc, Category.comp_id]
  have h₃ : Sigma.ι (fun _ : n ⟶ n => T.obj n) (𝟙 n) ≫
      (Sigma.desc fun g : n ⟶ n => T.map g) = 𝟙 _ := by
    rw [Sigma.ι_comp_desc, T.map_id]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (e.naturality a).symm).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.app n) (h₁.trans h₂.symm)).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (NatTrans.congr_app he n)).trans h₃)

private theorem induced_injective (j : J) (X : E) [Injective X] :
    letI := thin_products (J := J) (E := E)
    Injective ((evaluationRightAdjoint E j).obj X) :=
  letI := thin_products (J := J) (E := E)
  Injective.injective_of_adjoint (evaluationAdjunctionLeft E j) X

variable [EnoughInjectives E] [HasProductsOfShape J E]

-- Embed a diagram in the product of the diagrams induced from its levels.
private def hull (T : J ⥤ E) : J ⥤ E :=
  letI := thin_products (J := J) (E := E)
  ∏ᶜ fun j => (evaluationRightAdjoint E j).obj (Injective.under (T.obj j))

private theorem hull_injective (T : J ⥤ E) : Injective (hull T) := by
  have := thin_products (J := J) (E := E)
  have (j : J) := induced_injective j (Injective.under (T.obj j))
  exact inferInstanceAs (Injective
    (∏ᶜ fun j => (evaluationRightAdjoint E j).obj (Injective.under (T.obj j))))

private def toHull (T : J ⥤ E) : T ⟶ hull T :=
  letI := thin_products (J := J) (E := E)
  Pi.lift fun j => (evaluationAdjunctionLeft E j).homEquiv _ _ (Injective.ι (T.obj j))

private theorem toHull_mono (T : J ⥤ E) : Mono (toHull T) := by
  have := thin_products (J := J) (E := E)
  have (j : J) : Mono ((toHull T).app j) := by
    let a := evaluationAdjunctionLeft E j
    have h : (toHull T).app j ≫ (Pi.π (fun j => (evaluationRightAdjoint E j).obj
        (Injective.under (T.obj j))) j).app j ≫ a.counit.app _ = Injective.ι (T.obj j) := by
      have e : toHull T ≫ Pi.π (fun j => (evaluationRightAdjoint E j).obj
        (Injective.under (T.obj j))) j = a.homEquiv _ _ (Injective.ι (T.obj j)) :=
      Pi.lift_comp_π _ _
      have e' := congrArg (fun t => (t.app j) ≫ a.counit.app _) e
      refine (Category.assoc _ _ _).symm.trans (e'.trans ?_)
      exact (a.homEquiv_counit _ _ _).symm.trans ((a.homEquiv _ _).symm_apply_apply _)
    exact mono_of_mono_fac h
  exact NatTrans.mono_of_mono_app _

variable (J E) in
/-- Diagrams on a thin category have enough injectives. -/
theorem diagram_enoughInjectives : EnoughInjectives (J ⥤ E) where
  presentation T :=
    letI := hull_injective T
    letI := toHull_mono T
    ⟨{ J := hull T, f := toHull T }⟩

section Functor

variable {A : Type*} [Category* A] [Abelian A] (F : E ⥤ A) [F.Additive]
  [F.PreservesInjectiveObjects]

omit [EnoughInjectives E] [HasProductsOfShape J E] in
private theorem induced_image (j : J) (X : E) [Injective X] :
    letI := thin_products (J := J) (E := E)
    Injective ((evaluationRightAdjoint E j).obj X ⋙ F) := by
  have := thin_products (J := J) (E := E)
  have := thin_products (J := J) (E := A)
  have (a b : J) : PreservesLimitsOfShape (Discrete (a ⟶ b)) F :=
    have : Finite (a ⟶ b) := Finite.of_subsingleton
    inferInstance
  let e : (evaluationRightAdjoint E j).obj X ⋙ F ≅ (evaluationRightAdjoint A j).obj (F.obj X) :=
    NatIso.ofComponents (fun t => PreservesProduct.iso F (fun _ : t ⟶ j => X)) (fun {s t} a => by
      have h : F.map (Pi.lift fun g : t ⟶ j => Pi.π (fun _ : s ⟶ j => X) (a ≫ g)) ≫
          piComparison F (fun _ : t ⟶ j => X) = piComparison F (fun _ : s ⟶ j => X) ≫
            Pi.lift (fun g : t ⟶ j => Pi.π (fun _ : s ⟶ j => F.obj X) (a ≫ g)) := by
        refine Pi.hom_ext _ _ fun h => ?_
        rw [Category.assoc, Category.assoc, piComparison_comp_π, ← F.map_comp, Pi.lift_comp_π,
          Pi.lift_comp_π, piComparison_comp_π]
      exact h)
  have : Injective (F.obj X) := F.injective_obj X
  exact Injective.of_iso e.symm (induced_injective j (F.obj X))

/-- Applying a functor on all levels preserves injective diagrams. -/
theorem levelwise_preservesInjective [HasProductsOfShape J A]
    [PreservesLimitsOfShape (Discrete J) F] :
    ((Functor.whiskeringRight J E A).obj F).PreservesInjectiveObjects where
  injective_obj {T} hT := by
    have := thin_products (J := J) (E := E)
    have := toHull_mono T
    let L := (Functor.whiskeringRight J E A).obj F
    let r : Retract T (hull T) :=
      { i := toHull T, r := Injective.factorThru (𝟙 T) (toHull T),
        retract := Injective.comp_factorThru _ _ }
    have (j : J) := induced_image F j (Injective.under (T.obj j))
    have : Injective (∏ᶜ fun j => L.obj ((evaluationRightAdjoint E j).obj
      (Injective.under (T.obj j)))) :=
        have (j : J) : Injective (L.obj ((evaluationRightAdjoint E j).obj
          (Injective.under (T.obj j)))) := this j
        inferInstance
    have h : Injective (L.obj (hull T)) := Injective.of_iso (PreservesProduct.iso L _).symm this
    exact (r.map L).injective

end Functor

end Thin

end Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent
