module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCircleIso_Devissage
public import StacksFrontier.CategoryTheory.Sites.Cohomology.CoverDescent.Cohomology
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# The Čech powers of a covering with a simply transitive group of automorphisms

Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 §3 and Theorem 9.3. Let `f : T' ⟶ T` be a covering of a site
and let `s g`, for `g` in a finite set `Γ`, be endomorphisms of `T'` over `T`.

* `GaloisCover`: two morphisms to `T'` with the same image in `T` differ locally by some `s g`, and distinct `s g`
  have no common point.
* `powerMap_bijective`: after sheafification the Čech power `T' ×_T ⋯ ×_T T'` with `n + 1` factors is the disjoint
  union of copies of `T'`, indexed by the `n`-tuples of elements of `Γ`.
* `GaloisCover.resolution`: the free abelian sheaf on `T` has the free Čech resolution of `f`, and the sheaf on
  each Čech power is a finite sum of copies of the free sheaf on `T'`.

The sheafification is needed on every power: as presheaves the powers are not disjoint unions.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticCircleIso
open CategoryTheory CategoryTheory.Limits Opposite Stacks.Sites.CoverDescent
open Stacks.Cohomology.ColimitsOfCohomology
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 §3. A covering `f : T' ⟶ T` with a finite set of endomorphisms
of `T'` over `T` which is locally simply transitive on the morphisms to `T'` over `T`. -/
structure GaloisCover (J : GrothendieckTopology C) {T' T : C} (f : T' ⟶ T) (Γ : Type)
    (s : Γ → (T' ⟶ T')) : Prop where
  over (g : Γ) : s g ≫ f = f
  covers : Sieve.generate (Presieve.singleton f) ∈ J T
  transitive {X : C} (x y : X ⟶ T') (h : x ≫ f = y ≫ f) :
    ∃ R ∈ J X, ∀ ⦃Y : C⦄ (k : Y ⟶ X), R k → ∃ g, k ≫ y = k ≫ x ≫ s g
  free {X : C} (x : X ⟶ T') {g g' : Γ} (hg : g ≠ g') (h : x ≫ s g = x ≫ s g') : ⊥ ∈ J X

/-- A finite family of coverings has a common refinement. -/
theorem exists_common {ι : Type} [Finite ι] {X : C} (R : ι → Sieve X) (h : ∀ i, R i ∈ J X) :
    ∃ S ∈ J X, ∀ i, S ≤ R i := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, ∃ S ∈ J X, ∀ i ∈ s, S ≤ R i := fun s ↦ by
    induction s using Finset.induction with
    | empty => exact ⟨⊤, J.top_mem X, fun i hi ↦ absurd hi (Finset.notMem_empty i)⟩
    | insert i s _ ih =>
      obtain ⟨S, hS, hi⟩ := ih
      refine ⟨S ⊓ R i, J.intersection_covering hS (h i), fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact inf_le_right
      · exact inf_le_left.trans (hi j hj)
  obtain ⟨S, hS, hi⟩ := key Finset.univ
  exact ⟨S, hS, fun i ↦ hi i (Finset.mem_univ i)⟩

section Copies
variable (I : Type) (P : Cᵒᵖ ⥤ Type 1)

/-- The disjoint union of copies of a presheaf of sets. -/
@[expose] def copies : Cᵒᵖ ⥤ Type 1 where
  obj X := I × P.obj X
  map k := ↾fun z ↦ (z.1, P.map k z.2)
  map_id X := by
    ext z
    · rfl
    · exact congrArg (fun k : P.obj X ⟶ P.obj X ↦ k z.2) (P.map_id X)
  map_comp {X _ Z} k l := by
    ext z
    · rfl
    · exact congrArg (fun k : P.obj X ⟶ P.obj Z ↦ k z.2) (P.map_comp k l)

/-- The inclusion of one copy. -/
@[expose] def copy (i : I) : P ⟶ copies I P where
  app _ := ↾fun z ↦ (i, z)

/-- The copies form a coproduct. -/
private def copiesColimit : IsColimit (Cofan.mk (copies I P) (copy I P)) :=
  Cofan.IsColimit.mk _ (fun c ↦
      { app := fun X ↦ ↾fun z ↦ (c.inj z.1).app X z.2
        naturality := fun X Y k ↦ by ext z; exact NatTrans.naturality_apply (c.inj z.1) k z.2 })
    (fun c i ↦ by ext X z; rfl)
    (fun c m h ↦ by ext X z; exact congrArg (fun k : P ⟶ c.pt ↦ k.app X z.2) (h z.1))

/-- A functor which preserves coproducts takes a finite disjoint union of copies to a finite sum. -/
theorem copies_split {𝒜 : Type*} [Category* 𝒜] [Preadditive 𝒜] (L : (Cᵒᵖ ⥤ Type 1) ⥤ 𝒜)
    [PreservesColimits L] [Fintype I] : ∃ π : I → (L.obj (copies I P) ⟶ L.obj P),
      ∑ i, π i ≫ L.map (copy I P i) = 𝟙 (L.obj (copies I P)) := by
  classical
  let h := isColimitCofanMkObjOfIsColimit L _ _ (copiesColimit I P)
  let π (i : I) : L.obj (copies I P) ⟶ L.obj P :=
    Cofan.IsColimit.desc h fun j ↦ if j = i then 𝟙 (L.obj P) else 0
  have hπ (j i : I) : L.map (copy I P j) ≫ π i = if j = i then 𝟙 (L.obj P) else 0 :=
    Cofan.IsColimit.fac h _ j
  refine ⟨π, Cofan.IsColimit.hom_ext h _ _ fun j ↦ ?_⟩
  change L.map (copy I P j) ≫ _ = L.map (copy I P j) ≫ 𝟙 _
  rw [Preadditive.comp_sum, Finset.sum_eq_single j, ← Category.assoc, hπ, ite_eq_left rfl, Category.id_comp,
    Category.comp_id]
  · intro i _ hi
    rw [← Category.assoc, hπ, ite_eq_right (Ne.symm hi), zero_comp]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

end Copies

section Powers
variable {T' T : C} {f : T' ⟶ T} {Γ : Type} {s : Γ → (T' ⟶ T')}

/-- The tuple `(x, x g₁, …, x gₙ)`. -/
@[expose] def powerTuple {X : C} {n : ℕ} (g : Fin n → Γ) (s : Γ → (T' ⟶ T')) (x : X ⟶ T') :
    Fin (n + 1) → (X ⟶ T') := Fin.cons x fun i ↦ x ≫ s (g i)

theorem powerTuple_over (hs : ∀ g, s g ≫ f = f) {X : C} {n : ℕ} (g : Fin n → Γ) (x : X ⟶ T') (i : Fin (n + 1)) :
    powerTuple g s x i ≫ f = x ≫ f := by
  refine Fin.cases rfl (fun i ↦ ?_) i
  exact (Category.assoc _ _ _).trans (congrArg (x ≫ ·) (hs _))

theorem powerTuple_comp {X Y : C} (k : Y ⟶ X) {n : ℕ} (g : Fin n → Γ) (x : X ⟶ T') (i : Fin (n + 1)) :
    powerTuple g s (k ≫ x) i = k ≫ powerTuple g s x i := by
  refine Fin.cases rfl (fun i ↦ ?_) i
  exact Category.assoc _ _ _

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 §3. The map from the disjoint union of copies of `T'` indexed by
`Γⁿ` to the Čech power with `n + 1` factors. -/
@[expose] def powerMap (hs : ∀ g, s g ≫ f = f) (n : ℕ) :
    copies (Fin n → Γ) (uliftYoneda.{1}.obj T') ⟶ tuplePresheaf (uliftYoneda.{1}.map f) n where
  app X := ↾fun z ↦ ⟨fun i ↦ ULift.up (powerTuple z.1 s z.2.down i), fun i ↦
    ULift.ext ((powerTuple_over hs z.1 z.2.down i).trans (powerTuple_over hs z.1 z.2.down 0).symm)⟩
  naturality X Y k := by
    ext z
    exact Subtype.ext (funext fun i ↦ ULift.ext (powerTuple_comp k.unop z.1 z.2.down i))

/-- Every tuple is locally of the form `(x, x g₁, …, x gₙ)`. -/
theorem powerMap_surjective (h : GaloisCover J f Γ s) (n : ℕ) :
    Presheaf.IsLocallySurjective J (powerMap h.over n) where
  imageSieve_mem {X} a := by
    have e (i : Fin n) : (a.val 0).down ≫ f = (a.val i.succ).down ≫ f :=
      (congrArg ULift.down (a.property i.succ)).symm
    choose R hR hl using fun i ↦ h.transitive _ _ (e i)
    obtain ⟨S, hS, hi⟩ := exists_common R hR
    refine J.superset_covering (fun Y k hk ↦ ?_) hS
    choose g hg using fun i ↦ hl i k (hi i _ hk)
    refine ⟨(g, ULift.up (k ≫ (a.val 0).down)), Subtype.ext (funext fun i ↦ ULift.ext ?_)⟩
    refine Fin.cases rfl (fun i ↦ ?_) i
    exact (Category.assoc _ _ _).trans (hg i).symm

/-- The tuple `(x, x g₁, …, x gₙ)` locally determines `x` and the elements `gᵢ`. -/
theorem powerMap_injective (h : GaloisCover J f Γ s) (n : ℕ) :
    Presheaf.IsLocallyInjective J (powerMap h.over n) where
  equalizerSieve_mem {X} := by
    rintro ⟨g, ⟨x⟩⟩ ⟨g', ⟨x'⟩⟩ e
    have e₁ (i : Fin (n + 1)) : powerTuple g s x i = powerTuple g' s x' i :=
      congrArg (fun a : (tuplePresheaf (uliftYoneda.{1}.map f) n).obj X ↦ (a.val i).down) e
    obtain rfl : x = x' := e₁ 0
    by_cases hg : g = g'
    · subst hg
      exact J.superset_covering (fun _ _ _ ↦ rfl) (J.top_mem _)
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hg
      exact J.superset_covering bot_le (h.free x hi (e₁ i.succ))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 §3. **The Čech powers.** After sheafification the Čech power with
`n + 1` factors is the disjoint union of copies of `T'` indexed by `Γⁿ`. -/
theorem powerMap_bijective (h : GaloisCover J f Γ s) (n : ℕ) : J.W (powerMap h.over n) :=
  (GrothendieckTopology.WEqualsLocallyBijective.iff _).mpr ⟨powerMap_injective h n, powerMap_surjective h n⟩

/-- The morphism of representable presheaves of a covering is locally surjective. -/
theorem GaloisCover.local_surjective (h : GaloisCover J f Γ s) :
    Presheaf.IsLocallySurjective J (uliftYoneda.{1}.map f) where
  imageSieve_mem {X} a := by
    refine J.superset_covering ?_ (J.pullback_stable a.down h.covers)
    rintro Y k ⟨_, l, _, ⟨⟩, e⟩
    exact ⟨ULift.up l, ULift.ext e⟩

variable [Fintype Γ] [DecidableEq Γ]

/-- The free abelian sheaf on the disjoint union is the one on the Čech power. -/
private def powerIso (h : GaloisCover J f Γ s) (n : ℕ) :
    (Presheaf.freeAbelianSheaf.{1} J).obj (copies (Fin n → Γ) (uliftYoneda.{1}.obj T')) ≅
      ((SimplicialObject.freeAbelianSheafComplexFunctor.{1} J).obj (Arrow.mk (uliftYoneda.{1}.map f)).cechNerve).X n :=
  @asIso _ _ _ _ ((Presheaf.freeAbelianSheaf.{1} J).map (powerMap h.over n))
      (Presheaf.isIso_freeAbelianSheaf_map_of_W J _ (powerMap_bijective h n)) ≪≫
    (Presheaf.freeAbelianSheaf.{1} J).mapIso (cechNerveObjIsoTuple (uliftYoneda.{1}.map f) n).symm

private theorem opcycles_augmentation {A P : Cᵒᵖ ⥤ Type 1} (t : A ⟶ P) (ht : Presheaf.IsLocallySurjective J t) :
    ((SimplicialObject.freeAbelianSheafComplexFunctor.{1} J).obj (Arrow.mk t).cechNerve).pOpcycles 0 ≫
      (cechOpcyclesZeroIso J t ht).hom = SimplicialObject.Augmented.freeAbelianSheafAugZero J
        (Arrow.mk t).augmentedCechNerve :=
  ((SimplicialObject.freeAbelianSheafComplexFunctor.{1} J).obj
    (Arrow.mk t).augmentedCechNerve.left).p_descOpcycles
      (SimplicialObject.Augmented.freeAbelianSheafAugZero J (Arrow.mk t).augmentedCechNerve) 1 (by simp)
      (SimplicialObject.Augmented.d_comp_freeAbelianSheafAugZero J (Arrow.mk t).augmentedCechNerve 1)

private theorem augmentation_eq {A P : Cᵒᵖ ⥤ Type 1} (t : A ⟶ P) :
    SimplicialObject.Augmented.freeAbelianSheafAugZero J (Arrow.mk t).augmentedCechNerve =
      ((Presheaf.freeAbelianSheaf.{1} J).mapIso (cechNerveObjIsoTuple t 0 ≪≫ tuplePresheafZeroIso t)).hom ≫
        (Presheaf.freeAbelianSheaf.{1} J).map t := by
  refine Eq.trans ?_ ((Presheaf.freeAbelianSheaf.{1} J).map_comp _ _)
  exact (Presheaf.freeAbelianSheaf.{1} J).congr_map (WidePullback.π_arrow (fun _ : Fin 1 ↦ t) 0).symm

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3; Stacks 01GC. **The free Čech resolution.** The
free abelian sheaf on `T` is resolved by the free abelian sheaves on the Čech powers of `f`, and each of them is a
finite sum of copies of the free abelian sheaf on `T'`. -/
def GaloisCover.resolution (h : GaloisCover J f Γ s) :
    Resolution ((Presheaf.freeAbelianSheaf.{1} J).map (uliftYoneda.{1}.map f)) :=
  have : PreservesColimits (Presheaf.freeAbelianSheaf.{1} J) :=
    (Presheaf.freeAbelianSheafAdj.{1} J).leftAdjoint_preservesColimits
  let K := (SimplicialObject.freeAbelianSheafComplexFunctor.{1} J).obj (Arrow.mk (uliftYoneda.{1}.map f)).cechNerve
  let hs (n : ℕ) := copies_split (Fin n → Γ) (uliftYoneda.{1}.obj T') (Presheaf.freeAbelianSheaf.{1} J)
  { seq i := ShortComplex.mk (K.fromOpcycles (i + 1) i) (K.pOpcycles i) (fromOpcycles_comp_pOpcycles K i)
    exact i := shortExact_opcycles_of_exactAt K i
      (exactAt_freeAbelianSheafComplex_cechNerve J _ h.local_surjective i)
    next i := Iso.refl _
    index n := Fin n → Γ
    fin n := inferInstance
    proj n g := (powerIso h n).inv ≫ (hs n).choose g
    incl n g := (Presheaf.freeAbelianSheaf.{1} J).map (copy _ _ g) ≫ (powerIso h n).hom
    total n := by
      have e : ∀ g, ((powerIso h n).inv ≫ (hs n).choose g) ≫
          (Presheaf.freeAbelianSheaf.{1} J).map (copy _ _ g) ≫ (powerIso h n).hom =
          (powerIso h n).inv ≫ ((hs n).choose g ≫ (Presheaf.freeAbelianSheaf.{1} J).map (copy _ _ g)) ≫
            (powerIso h n).hom := fun g ↦ by simp only [Category.assoc]
      refine (Finset.sum_congr rfl fun g _ ↦ e g).trans ((Preadditive.comp_sum _ _ _).symm.trans ?_)
      rw [← Preadditive.sum_comp, (hs n).choose_spec, Category.id_comp, Iso.inv_hom_id]
    zero := (Presheaf.freeAbelianSheaf.{1} J).mapIso
      (cechNerveObjIsoTuple (uliftYoneda.{1}.map f) 0 ≪≫ tuplePresheafZeroIso (uliftYoneda.{1}.map f))
    last := cechOpcyclesZeroIso J _ h.local_surjective
    comm := by
      refine (opcycles_augmentation (J := J) (uliftYoneda.{1}.map f) h.local_surjective).trans ?_
      exact augmentation_eq (uliftYoneda.{1}.map f) }

end Powers
end Masullo.Complete.BettiLattices.FormalGluing.AnalyticCircleIso
