module

public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit_Equivalence
public import Masullo.PartI.Chapter3.EtaleFrames.DiscreteAlgebraLimit_Prism

/-!
# Extension of invertible homotopies

A homotopy with values in a quasicategory which traces out equivalences extends from a simplicial
subset, given its start. The maps with the relative form of this property are closed under the
passage to path objects: a homotopy between cylinders extends with prescribed ends.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial
open Limits

universe u

namespace Masullo.Complete.EInfinity.SectionLimit

open SSet

section Extension

variable {A B C Z T V W : SSet.{u}}

/-- A homotopy which traces out equivalences. -/
@[expose] def Invertible (H : Δ[1] ⊗ Z ⟶ W) : Prop := ∀ v, (Edge.mk' (track H v)).IsEquivalence

theorem Invertible.whisker {H : Δ[1] ⊗ Z ⟶ W} (h : Invertible H) (f : A ⟶ Z) :
    Invertible (Δ[1] ◁ f ≫ H) := fun v ↦ by
  rw [track_whisker]; exact h _

theorem Invertible.comp {H : Δ[1] ⊗ Z ⟶ W} (h : Invertible H) (g : W ⟶ V) :
    Invertible (H ≫ g) := fun v ↦ by
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).2 ((h v).map g)
  exact track_comp H g v

theorem invertible_snd (x : Z ⟶ W) : Invertible (snd Δ[1] Z ≫ x) := track_snd_isEquivalence x

/-- A homotopy in the base whose tracks are images of equivalences. -/
@[expose] def Liftable (p : Z ⟶ T) (b : Δ[1] ⊗ A ⟶ T) : Prop :=
  ∀ v, ∃ e : Z _⦋1⦌, (Edge.mk' e).IsEquivalence ∧ p.app _ e = track b v

theorem Liftable.whisker {p : Z ⟶ T} {b : Δ[1] ⊗ B ⟶ T} (h : Liftable p b) (f : A ⟶ B) :
    Liftable p (Δ[1] ◁ f ≫ b) := fun v ↦ by
  rw [track_whisker]; exact h _

theorem Invertible.liftable {H : Δ[1] ⊗ A ⟶ Z} (h : Invertible H) (p : Z ⟶ T) :
    Liftable p (H ≫ p) := fun v ↦ ⟨track H v, h v, (track_comp H p v).symm⟩

theorem Liftable.invertible_comp {p : Z ⟶ T} {b : Δ[1] ⊗ A ⟶ T} (h : Liftable p b) (g : T ⟶ W) :
    Invertible (b ≫ g) := fun v ↦ by
  obtain ⟨e, he, hv⟩ := h v
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).2 (he.map (p ≫ g))
  exact (track_comp b g v).trans (congrArg (g.app _) hv.symm)

/-- The maps along which homotopies tracing out equivalences extend, given their start and their
restriction to a simplicial subset. -/
@[expose] def Extends (p : Z ⟶ T) : Prop :=
  ∀ ⦃A B : SSet.{u}⦄ (i : A ⟶ B) [Mono i] (b : Δ[1] ⊗ B ⟶ T) (x : B ⟶ Z) (a : Δ[1] ⊗ A ⟶ Z),
    x ≫ p = atEnd 0 B ≫ b → a ≫ p = Δ[1] ◁ i ≫ b → atEnd 0 A ≫ a = i ≫ x →
      Invertible a → Liftable p b →
        ∃ H : Δ[1] ⊗ B ⟶ Z, Δ[1] ◁ i ≫ H = a ∧ H ≫ p = b ∧ atEnd 0 B ≫ H = x ∧ Invertible H

private theorem track_uncurry' (f : Z ⟶ (ihom Δ[1]).obj W) (z : Z _⦋0⦌) :
    track (uncurry f) z = (ihomObj₀Equiv Δ[1] W (f.app _ z)).app _
      (stdSimplex.edge 1 0 1 (Fin.zero_le _)) := by
  have h₂ : stdSimplex.edge.{u} 1 0 1 (Fin.zero_le _) = SSet.yonedaEquiv (𝟙 Δ[1]) := by
    ext i
    fin_cases i <;> rfl
  rw [ihomObj₀Equiv_app, h₂]
  rfl

theorem invertible_iff_range (H : Δ[1] ⊗ Z ⟶ W) :
    Invertible H ↔ Subcomplex.range (curry H) ≤ isom W := by
  rw [SSet.range_le_isom_iff]
  refine forall_congr' fun z ↦ ?_
  rw [← track_uncurry', uncurry_curry]

private theorem curry_evalAt (H : Δ[1] ⊗ Z ⟶ W) (i : Fin 2) :
    curry H ≫ evalAt (stdSimplex.obj₀Equiv.symm i) W = atEnd i Z ≫ H :=
  SSet.curry_evalAt _ _

theorem extends_of_isTerminal [Quasicategory Z] (p : Z ⟶ T) (hT : IsTerminal T) : Extends p := by
  intro A B i _ b x a _ _ hax ha _
  have := isom.rlp_evalAt (C := Z) 0 _ (MorphismProperty.monomorphisms.infer_property i)
  have sq : CommSq (Subcomplex.lift _ ((invertible_iff_range a).1 ha)) i
      ((isom Z).ι ≫ evalAt (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) Z) x :=
    ⟨by rw [Subcomplex.lift_ι_assoc, curry_evalAt, hax]⟩
  have h₁ := sq.fac_left
  have h₂ := sq.fac_right
  refine ⟨uncurry (sq.lift ≫ (isom Z).ι), ?_, hT.hom_ext _ _, ?_, ?_⟩
  · rw [← uncurry_natural_left, reassoc_of% h₁, Subcomplex.lift_ι, uncurry_curry]
  · rw [← curry_evalAt, curry_uncurry, Category.assoc, h₂]
  · rw [invertible_iff_range, curry_uncurry]
    rintro n _ ⟨z, rfl⟩
    exact (sq.lift.app _ z).property

/-- Gluing a family of maps along inclusions. -/
private theorem exists_glue {ι : Type} (U : ι → SSet.{u}) (e : ∀ k, U k ⟶ B) (f : ∀ k, U k ⟶ W)
    (h : ∀ (k l) (n : SimplexCategoryᵒᵖ) (x : (U k).obj n) (y : (U l).obj n),
      (e k).app n x = (e l).app n y → (f k).app n x = (f l).app n y) :
    ∃ (M : SSet.{u}) (i : M ⟶ B) (a : M ⟶ W) (j : ∀ k, U k ⟶ M), Mono i ∧
      (∀ k, j k ≫ i = e k) ∧ (∀ k, j k ≫ a = f k) ∧
      ∀ (n) (x : M.obj n), ∃ (k : ι) (y : (U k).obj n), (j k).app n y = x := by
  let G : (B ⊗ W).Subcomplex := ⨆ k, Subcomplex.range (lift (e k) (f k))
  have hG (n) (x : (G : SSet).obj n) :
      ∃ (k : ι) (y : (U k).obj n), ((e k).app n y, (f k).app n y) = x.val := by
    obtain ⟨x, hx⟩ := x
    rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hx
    obtain ⟨k, y, hy⟩ := hx
    exact ⟨k, y, hy⟩
  refine ⟨G, G.ι ≫ fst _ _, G.ι ≫ snd _ _, fun k ↦ Subcomplex.lift (lift (e k) (f k))
    (le_iSup (fun k ↦ Subcomplex.range (lift (e k) (f k))) k), ?_, fun k ↦ ?_, fun k ↦ ?_,
    fun n x ↦ ?_⟩
  · have (n : SimplexCategoryᵒᵖ) : Mono ((G.ι ≫ fst B W).app n) := by
      refine (mono_iff_injective _).2 fun x y hxy ↦ ?_
      obtain ⟨k, x', hx⟩ := hG n x
      obtain ⟨l, y', hy⟩ := hG n y
      change x.val.1 = y.val.1 at hxy
      rw [← hx, ← hy] at hxy
      apply Subtype.ext
      rw [← hx, ← hy]
      exact Prod.ext hxy (h k l n x' y' hxy)
    exact NatTrans.mono_of_mono_app _
  · rw [Subcomplex.lift_ι_assoc, lift_fst]
  · rw [Subcomplex.lift_ι_assoc, lift_snd]
  · obtain ⟨k, y, hy⟩ := hG n x
    exact ⟨k, y, Subtype.ext hy⟩

theorem atEnd_app (j : Fin 2) (n) (x : Z.obj n) : (atEnd j Z).app n x =
    ((SSet.const (stdSimplex.obj₀Equiv.symm j) : Z ⟶ Δ[1]).app n x, x) := rfl

/-- Extension of a homotopy between cylinders, with prescribed ends. -/
theorem Extends.ends {p : Z ⟶ T} (hp : Extends p) (i : A ⟶ C) [Mono i]
    (b : Δ[1] ⊗ (Δ[1] ⊗ C) ⟶ T) (x : Δ[1] ⊗ C ⟶ Z) (v : Fin 2 → (Δ[1] ⊗ C ⟶ Z))
    (a : Δ[1] ⊗ (Δ[1] ⊗ A) ⟶ Z) (hx : x ≫ p = atEnd 0 _ ≫ b)
    (hv : ∀ j, v j ≫ p = Δ[1] ◁ atEnd j C ≫ b) (hvx : ∀ j, atEnd 0 C ≫ v j = atEnd j C ≫ x)
    (ha : a ≫ p = Δ[1] ◁ (Δ[1] ◁ i) ≫ b) (hax : atEnd 0 _ ≫ a = Δ[1] ◁ i ≫ x)
    (hav : ∀ j, Δ[1] ◁ atEnd j A ≫ a = Δ[1] ◁ i ≫ v j)
    (hv' : ∀ j, Invertible (v j)) (ha' : Invertible a) :
    ∃ H : Δ[1] ⊗ (Δ[1] ⊗ C) ⟶ Z, (∀ j, Δ[1] ◁ atEnd j C ≫ H = v j) ∧
      Δ[1] ◁ (Δ[1] ◁ i) ≫ H = a ∧ H ≫ p = b ∧ atEnd 0 _ ≫ H = x ∧ Invertible H := by
  let U : Option (Fin 2) → SSet.{u} := fun k ↦ k.elim (Δ[1] ⊗ A) fun _ ↦ C
  let e : ∀ k, U k ⟶ Δ[1] ⊗ C := fun k ↦ match k with
    | none => (Δ[1] ◁ i)
    | some j => (atEnd j C)
  let f : ∀ k, (Δ[1] ⊗ U k ⟶ Z) := fun k ↦ match k with
    | none => a
    | some j => (v j)
  have hi (n : SimplexCategoryᵒᵖ) : Function.Injective (i.app n) :=
    (mono_iff_injective _).1 inferInstance
  have hends (j : Fin 2) (n) (c : C.obj n) (y : (Δ[1] ⊗ A : SSet).obj n)
      (h : (atEnd j C).app n c = (Δ[1] ◁ i).app n y) :
      (curry (v j)).app n c = (curry a).app n y := by
    obtain ⟨y₁, y₂⟩ := y
    have h₁ : (SSet.const (stdSimplex.obj₀Equiv.symm j) : C ⟶ Δ[1]).app n c = y₁ :=
      congrArg Prod.fst h
    have h₂ : c = i.app n y₂ := congrArg Prod.snd h
    subst h₁ h₂
    have h₃ := congrArg curry (hav j)
    rw [curry_natural_left, curry_natural_left] at h₃
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₃ n) y₂).symm
  obtain ⟨M, m, g, j, _, h₁, h₂, h₃⟩ := exists_glue U e (fun k ↦ curry (f k)) (by
    rintro (_ | k) (_ | l) n x y h
    · obtain ⟨x₁, x₂⟩ := x
      obtain ⟨y₁, y₂⟩ := y
      have h₁ : x₁ = y₁ := congrArg Prod.fst h
      have h₂ : x₂ = y₂ := hi n (congrArg Prod.snd h)
      rw [h₁, h₂]
    · exact (hends l n y x h.symm).symm
    · exact hends k n x y h
    · have h₂ : x = y := congrArg Prod.snd h
      have h₁ := congrArg Prod.fst h
      have h₃ : k = l := congrArg
        (fun z : (Δ[1] : SSet.{u}).obj n ↦ (stdSimplex.objEquiv z).toOrderHom 0) h₁
      subst h₂ h₃
      rfl)
  have ext {V : SSet.{u}} {s t : M ⟶ V} (h : ∀ k, j k ≫ s = j k ≫ t) : s = t := by
    refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    obtain ⟨k, y, rfl⟩ := h₃ n x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (h k) n) y
  have ext' {V : SSet.{u}} {s t : Δ[1] ⊗ M ⟶ V} (h : ∀ k, Δ[1] ◁ j k ≫ s = Δ[1] ◁ j k ≫ t) :
      s = t := by
    apply curry_injective
    refine ext fun k ↦ ?_
    rw [← curry_natural_left, ← curry_natural_left, h]
  have h₂' (k) : Δ[1] ◁ j k ≫ uncurry g = f k := by
    rw [← uncurry_natural_left, h₂, uncurry_curry]
  obtain ⟨H, hH₁, hH₂, hH₃, hH₄⟩ := hp m b x (uncurry g) hx (ext' fun k ↦ by
      rw [reassoc_of% (h₂' k), ← whiskerLeft_comp_assoc, h₁]
      obtain _ | k := k
      · exact ha
      · exact hv k) (ext fun k ↦ by
      rw [← reassoc_of% (atEnd_natural 0 (j k)), h₂', reassoc_of% (h₁ k)]
      obtain _ | k := k
      · exact hax
      · exact hvx k) (fun w ↦ by
      obtain ⟨k, y, rfl⟩ := h₃ _ w
      rw [← track_whisker, h₂']
      obtain _ | k := k
      · exact ha' y
      · exact hv' k y) (fun w ↦ by
      obtain ⟨t, c⟩ := w
      obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      obtain ⟨e, he, h⟩ := (hv' j).liftable p c
      refine ⟨e, he, h.trans ?_⟩
      rw [hv, track_whisker, atEnd_app]
      rfl)
  have h₄ (k) : Δ[1] ◁ e k ≫ H = f k := by
    rw [← h₁, whiskerLeft_comp_assoc, hH₁, h₂']
  exact ⟨H, fun j ↦ h₄ (some j), h₄ none, hH₂, hH₃, hH₄⟩

end Extension

section Path

variable {A B K L Z T W : SSet.{u}}

/-- Exchange of two factors. -/
@[expose] def exchange (K L B : SSet.{u}) : K ⊗ (L ⊗ B) ⟶ L ⊗ (K ⊗ B) :=
  lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))

@[reassoc (attr := simp)]
theorem exchange_exchange : exchange K L B ≫ exchange L K B = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
    simp [exchange]

@[reassoc]
theorem exchange_natural (f : A ⟶ B) :
    K ◁ (L ◁ f) ≫ exchange K L B = exchange K L A ≫ L ◁ (K ◁ f) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
    simp [exchange]

@[reassoc]
theorem atEnd_exchange (j : Fin 2) :
    atEnd j (K ⊗ B) ≫ exchange Δ[1] K B = K ◁ atEnd j B := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
    simp [exchange, atEnd]

@[reassoc]
theorem whisker_atEnd_exchange (j : Fin 2) :
    K ◁ atEnd j B ≫ exchange K Δ[1] B = atEnd j (K ⊗ B) := by
  rw [← atEnd_exchange, Category.assoc, exchange_exchange, Category.comp_id]

theorem uncurry_evalAt (g : B ⟶ (ihom K).obj W) (t : K _⦋0⦌) :
    lift (SSet.const t) (𝟙 B) ≫ uncurry g = g ≫ evalAt t W := by
  obtain ⟨g, rfl⟩ : ∃ g', g = curry g' := ⟨uncurry g, (curry_uncurry g).symm⟩
  rw [SSet.curry_evalAt, uncurry_curry]

private theorem slice_exchange (g : Δ[1] ⊗ B ⟶ (ihom K).obj W) (t : K _⦋0⦌) :
    Δ[1] ◁ (lift (SSet.const t) (𝟙 B)) ≫ exchange Δ[1] K B ≫ uncurry g = g ≫ evalAt t W := by
  have h : Δ[1] ◁ (lift (SSet.const t) (𝟙 B)) ≫ exchange Δ[1] K B =
      lift (SSet.const t) (𝟙 (Δ[1] ⊗ B)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_
      (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
      simp [exchange]
  rw [← uncurry_evalAt, reassoc_of% h]

theorem Invertible.uncurried {g : Δ[1] ⊗ B ⟶ (ihom K).obj W} (h : Invertible g) :
    Invertible (exchange Δ[1] K B ≫ uncurry g) := by
  intro ⟨t, z⟩
  have h' := h.comp (evalAt t W) z
  rw [← slice_exchange, track_whisker] at h'
  have e : (lift (SSet.const t) (𝟙 B)).app _ z = (t, z) :=
    Prod.ext ((congrArg (fun f ↦ K.map f t) (Quiver.Hom.unop_inj
      (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _)))).trans (K.map_id_apply _ t)) rfl
  rwa [e] at h'

theorem Invertible.curried [Quasicategory W] {H : Δ[1] ⊗ (K ⊗ B) ⟶ W} (h : Invertible H) :
    Invertible (curry (exchange K Δ[1] B ≫ H)) := by
  intro z
  refine (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).2 fun t ↦ ?_
  have h' := h (((lift (SSet.const t) (𝟙 B)).app _ z))
  have key := slice_exchange (curry (exchange K Δ[1] B ≫ H)) t
  rw [uncurry_curry, exchange_exchange_assoc] at key
  rw [← track_whisker, key] at h'
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).1 h'
  exact track_comp _ (evalAt t W) z

variable (p : Z ⟶ T)

/-- The two ends of a path. -/
@[expose] noncomputable def pathEnds (Z : SSet.{u}) : (ihom Δ[1]).obj Z ⟶ Z ⊗ Z :=
  lift (evalAt (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) Z)
    (evalAt (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) Z)

theorem evalAt_natural (t : K _⦋0⦌) : (ihom K).map p ≫ evalAt t T = evalAt t Z ≫ p := by
  rw [← uncurry_evalAt, ← Category.id_comp ((ihom K).map p), uncurry_natural_right,
    ← Category.assoc, uncurry_evalAt, Category.id_comp]

theorem pathEnds_natural : pathEnds Z ≫ (p ⊗ₘ p) = (ihom Δ[1]).map p ≫ pathEnds T := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
    simp [pathEnds, evalAt_natural]

/-- The ends of a path together with its image in the base. -/
@[expose] noncomputable def pathMap : (ihom Δ[1]).obj Z ⟶ pullback (p ⊗ₘ p) (pathEnds T) :=
  pullback.lift (pathEnds Z) ((ihom Δ[1]).map p) (pathEnds_natural p)

private theorem end_uncurry (g : B ⟶ (ihom Δ[1]).obj W) (j : Fin 2) :
    atEnd j B ≫ uncurry g = g ≫ evalAt (stdSimplex.obj₀Equiv.symm j) W := uncurry_evalAt g _

theorem Extends.pathMap [Quasicategory Z] {p : Z ⟶ T} (hp : Extends p) :
    Extends (pathMap p) := by
  intro A B i _ b x a hx ha hax hia hib
  let v : Fin 2 → (Δ[1] ⊗ B ⟶ Z) :=
    ![b ≫ pullback.fst _ _ ≫ fst _ _, b ≫ pullback.fst _ _ ≫ snd _ _]
  have hv₀ (j : Fin 2) : SectionLimit.pathMap p ≫ pullback.fst _ _ ≫ (![fst Z Z, snd Z Z] j) =
      evalAt (stdSimplex.obj₀Equiv.symm j) Z := by
    have h : SectionLimit.pathMap p ≫ pullback.fst _ _ = pathEnds Z := pullback.lift_fst _ _ _
    rw [reassoc_of% h]
    fin_cases j
    · exact lift_fst _ _
    · exact lift_snd _ _
  have hv₁ (j : Fin 2) : v j = b ≫ pullback.fst _ _ ≫ (![fst Z Z, snd Z Z] j) := by
    fin_cases j <;> rfl
  have hv₂ (j : Fin 2) : pullback.fst (p ⊗ₘ p) (pathEnds T) ≫ (![fst Z Z, snd Z Z] j) ≫ p =
      pullback.snd _ _ ≫ evalAt (stdSimplex.obj₀Equiv.symm j) T := by
    have h := pullback.condition (f := p ⊗ₘ p) (g := pathEnds T)
    fin_cases j
    · simpa [pathEnds] using congrArg (· ≫ fst _ _) h
    · simpa [pathEnds] using congrArg (· ≫ snd _ _) h
  have h₂ : SectionLimit.pathMap p ≫ pullback.snd _ _ = (ihom Δ[1]).map p := pullback.lift_snd _ _ _
  have key := hp.ends i (exchange _ _ _ ≫ uncurry (b ≫ pullback.snd _ _))
    (uncurry x) v (exchange _ _ _ ≫ uncurry a)
    (by rw [atEnd_exchange_assoc, ← uncurry_natural_left, ← uncurry_natural_right,
      ← reassoc_of% hx, h₂])
    (fun j ↦ by
      rw [whisker_atEnd_exchange_assoc, end_uncurry, hv₁]
      simp only [Category.assoc, hv₂])
    (fun j ↦ by rw [end_uncurry, hv₁, ← reassoc_of% hx, hv₀])
    (by rw [exchange_natural_assoc, Category.assoc, ← uncurry_natural_right,
      ← uncurry_natural_left, ← reassoc_of% ha, h₂])
    (by rw [atEnd_exchange_assoc, ← uncurry_natural_left, ← uncurry_natural_left, hax])
    (fun j ↦ by rw [whisker_atEnd_exchange_assoc, end_uncurry, hv₁, ← reassoc_of% ha, hv₀])
    (fun j ↦ by rw [hv₁]; exact hib.invertible_comp _) hia.uncurried
  obtain ⟨H, hH₁, hH₂, hH₃, hH₄, hH₅⟩ := key
  refine ⟨curry (exchange _ _ _ ≫ H), ?_, ?_, ?_, hH₅.curried⟩
  · rw [← curry_natural_left, exchange_natural_assoc, hH₂, exchange_exchange_assoc, curry_uncurry]
  · apply pullback.hom_ext
    · have hj (j : Fin 2) : ((curry (exchange _ _ _ ≫ H) ≫ SectionLimit.pathMap p) ≫
          pullback.fst _ _) ≫ (![fst Z Z, snd Z Z] j) =
            (b ≫ pullback.fst _ _) ≫ (![fst Z Z, snd Z Z] j) := by
        rw [Category.assoc, Category.assoc, hv₀, SSet.curry_evalAt, Category.assoc, ← hv₁, ← hH₁,
          ← atEnd_exchange_assoc]
        rfl
      exact CartesianMonoidalCategory.hom_ext _ _ (hj 0) (hj 1)
    · rw [Category.assoc, h₂, ← curry_natural_right, Category.assoc, hH₃,
        exchange_exchange_assoc, curry_uncurry]
  · rw [← curry_natural_left, whisker_atEnd_exchange_assoc, hH₄, curry_uncurry]

end Path

end Masullo.Complete.EInfinity.SectionLimit
