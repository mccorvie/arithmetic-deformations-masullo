module

public import Masullo.PartII.Chapter2.UncompletedSite.Cohomology
public import Masullo.PartI.Chapter3.Relative.FramedComplex

/-! Complete, Part II, §§II.1.6.1–II.1.6.2, p. 155, as used in §II.3.1.1, p. 173.

The affine Čech–Alexander algebras of a smooth algebra over `A₀ = A/I`, functorially in the
algebra: for a fixed finite generating set `V`, and in the filtered colimit over all `V`. -/

public section
noncomputable section
namespace Masullo.PartII.Chapter3.UncompletedHodgeTate

open CategoryTheory Limits Masullo.ADIV
open Masullo.ADII.Scholze (smoothAlgebras)

variable {A : Type} [CommRing A] (G : AllOrders.Prism A)

/-- Paper: Complete §II.3.1.1, p. 173. The category of smooth finitely presented `A₀`-algebras,
with all `A₀`-algebra maps. -/
@[expose] def SmoothAlg : Type 1 := (smoothAlgebras (A ⧸ G.I)).FullSubcategory

instance instCategorySmoothAlg : Category.{0} (SmoothAlg G) :=
  inferInstanceAs (Category (smoothAlgebras (A ⧸ G.I)).FullSubcategory)

variable {G}

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The finite subsets `V ⊂ R` generating `R` as an
`A₀`-algebra, ordered by inclusion. -/
@[expose] def GeneratingSet (R : SmoothAlg G) : Type :=
  {V : Finset R.obj // Algebra.adjoin (A ⧸ G.I) (V : Set R.obj) = ⊤}

instance instPartialOrderGeneratingSet (R : SmoothAlg G) : PartialOrder (GeneratingSet R) :=
  inferInstanceAs (PartialOrder
    {V : Finset R.obj // Algebra.adjoin (A ⧸ G.I) (V : Set R.obj) = ⊤})

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The presentation in cosimplicial degree `a`:
variables `T_{j,v}`, `0 ≤ j ≤ a`, `v ∈ V`, each sent to `v`. -/
@[expose] def presentation (R : SmoothAlg G) (V : GeneratingSet R) (a : ℕ) :
    AllOrders.Presentation G R.obj (Fin (a + 1) × V.val) where
  finite := inferInstance
  gen i := i.2.val
  adjoin := by
    refine top_unique (V.property.symm.trans_le (Algebra.adjoin_mono fun v hv => ?_))
    exact ⟨(0, ⟨v, hv⟩), rfl⟩
  smooth := R.property

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The variable `T_{j,v}` is sent to `v`. -/
theorem presentation_gen (R : SmoothAlg G) (V : GeneratingSet R) (a : ℕ)
    (i : Fin (a + 1) × V.val) : (presentation R V a).gen i = i.2.val := by rfl

/-- Paper: Complete §II.1.6.2, p. 155. A smooth `A₀`-algebra together with a finite generating
set. -/
structure Pair (G : AllOrders.Prism A) where
  alg : SmoothAlg G
  V : GeneratingSet alg

namespace Pair

/-- Paper: Complete §II.1.6.2, p. 155. A map of pairs is a map `f : R → R'` of `A₀`-algebras with
`f(V) ⊆ V'`. -/
@[ext] structure Hom (C D : Pair G) where
  base : C.alg ⟶ D.alg
  labels : ∀ v ∈ C.V.val, base.hom.hom v ∈ D.V.val

instance instCategoryPair : Category.{0} (Pair G) where
  Hom := Hom
  id C := ⟨𝟙 C.alg, fun _ h => h⟩
  comp g h := ⟨g.base ≫ h.base, fun v hv => h.labels _ (g.labels v hv)⟩
  id_comp _ := Hom.ext (Category.id_comp _)
  comp_id _ := Hom.ext (Category.comp_id _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _)

variable (G) in
/-- Paper: Complete §II.1.6.2, p. 155. The underlying algebra of a pair. -/
@[expose] def forget : Pair G ⥤ SmoothAlg G where
  obj := Pair.alg
  map := Hom.base

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The pairs over a fixed algebra. -/
@[expose] def inclusion (R : SmoothAlg G) : GeneratingSet R ⥤ Pair G where
  obj V := ⟨R, V⟩
  map i := ⟨𝟙 R, fun _ h => leOfHom i h⟩
  map_id _ := rfl
  map_comp _ _ := Hom.ext (Category.comp_id _).symm

variable {C D E : Pair G} {a b c : SimplexCategory}

/-- Paper: Complete §II.1.6.2, p. 155. The substitution `T_{j,v} ↦ T_{θ(j),f(v)}`. -/
@[expose] def substitute (g : C ⟶ D) (θ : a ⟶ b) (i : Fin (a.len + 1) × C.V.val) :
    Fin (b.len + 1) × D.V.val :=
  (θ.toOrderHom i.1, ⟨g.base.hom.hom i.2.val, g.labels _ i.2.property⟩)

/-- Paper: Complete §II.1.6.2, p. 155. The substitution lies over the map of algebras. -/
theorem eval_substitute (g : C ⟶ D) (θ : a ⟶ b) (x) :
    (presentation D.alg D.V b.len).eval (MvPolynomial.rename (substitute g θ) x) =
      g.base.hom.hom ((presentation C.alg C.V a.len).eval x) := by
  have h : ((presentation D.alg D.V b.len).eval.comp
      (MvPolynomial.rename (R := A) (substitute g θ)).toRingHom) =
      g.base.hom.hom.toRingHom.comp (presentation C.alg C.V a.len).eval := by
    refine MvPolynomial.ringHom_ext (fun x => ?_) fun i => ?_
    · simp only [AllOrders.Presentation.eval, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.rename_C, MvPolynomial.eval₂Hom_C, AlgHom.commutes]
    · simp only [AllOrders.Presentation.eval, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPolynomial.rename_X, MvPolynomial.eval₂Hom_X']
      rfl
  exact RingHom.congr_fun h x

/-- Paper: Complete §II.1.6.2, p. 155. The substitution preserves the kernels of the
presentations. -/
theorem kernel_substitute (g : C ⟶ D) (θ : a ⟶ b) :
    (presentation C.alg C.V a.len).K ≤
      (presentation D.alg D.V b.len).K.comap (MvPolynomial.rename (R := A) (substitute g θ)) := by
  intro x hx
  change (presentation D.alg D.V b.len).eval _ = 0
  rw [eval_substitute, show (presentation C.alg C.V a.len).eval x = 0 from hx, map_zero]

variable (N : AllOrders.Normalized G) (k : AllOrders.Choice)

/-- Paper: Complete Equation (II.1.6.1.1), p. 155. The ring `B^a_{U,V,r} = F^a_{U,V}/G_r`. -/
@[expose] def Level (C : Pair G) (a : ℕ) (r : ℕ+) : CommAlgCat.{0} A :=
  CommAlgCat.of A (AllOrders.adams N _ k (presentation C.alg C.V a).K ⧸
    N.factorialLevel k (presentation C.alg C.V a).base_le_K r)

/-- Paper: Complete §II.1.6.2, p. 155. The substitution on the quotients, for `s ≤ r`. -/
@[expose] def levelMap (g : C ⟶ D) (θ : a ⟶ b) {r s : ℕ+} (h : s ≤ r) :
    C.Level N k a.len r ⟶ D.Level N k b.len s :=
  CommAlgCat.ofHom (Ideal.quotientMapₐ _
    (N.adamsMap k (substitute g θ) (kernel_substitute g θ))
    (N.adamsMap_level k (presentation C.alg C.V a.len).base_le_K
      (presentation D.alg D.V b.len).base_le_K _ (kernel_substitute g θ) h))

/-- Paper: Complete §II.1.6.2, p. 155. The map of quotients on classes. -/
theorem levelMap_mk (g : C ⟶ D) (θ : a ⟶ b) {r s : ℕ+} (h : s ≤ r)
    (x : AllOrders.adams N _ k (presentation C.alg C.V a.len).K) :
    (levelMap N k g θ h).hom (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (N.adamsMap k (substitute g θ) (kernel_substitute g θ) x) := by rfl

/-- The maps of quotients preserve identities. -/
theorem levelMap_id (C : Pair G) (a : SimplexCategory) (r : ℕ+) :
    levelMap N k (𝟙 C) (𝟙 a) (le_refl r) = 𝟙 _ := by
  apply CommAlgCat.hom_ext
  refine AlgHom.ext fun x => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine (levelMap_mk N k _ _ _ x).trans (congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_))
  exact RingHom.congr_fun (N.renameLocalization_id (σ := Fin (a.len + 1) × C.V.val)) x.val

/-- The maps of quotients compose strictly. -/
theorem levelMap_comp (g : C ⟶ D) (h : D ⟶ E) (θ : a ⟶ b) (η : b ⟶ c) {r s t : ℕ+}
    (hs : s ≤ r) (ht : t ≤ s) :
    levelMap N k (g ≫ h) (θ ≫ η) (ht.trans hs) =
      levelMap N k g θ hs ≫ levelMap N k h η ht := by
  apply CommAlgCat.hom_ext
  refine AlgHom.ext fun x => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine (levelMap_mk N k _ _ _ x).trans (congrArg (Ideal.Quotient.mk _) (Subtype.ext ?_))
  exact RingHom.congr_fun (N.renameLocalization_comp (substitute g θ) (substitute h η)) x.val

/-- Paper: Complete Equation (II.1.6.1.1), p. 155. The diagram `((R, V), a, r) ↦ B^a_{U,V,r}`. -/
@[expose] def levels : (Pair G × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} A where
  obj i := i.1.1.Level N k i.1.2.len (OrderDual.ofDual i.2)
  map g := levelMap N k g.1.1 g.1.2 (leOfHom g.2)
  map_id i := levelMap_id N k i.1.1 i.1.2 _
  map_comp g h := levelMap_comp N k g.1.1 h.1.1 g.1.2 h.1.2 _ _

end Pair

variable (N : AllOrders.Normalized G) (k : AllOrders.Choice)

/-- Paper: Complete Equation (II.1.6.1.1), p. 155. The cosimplicial `A`-algebras
`D^a_{U,V} = lim_r B^a_{U,V,r}`, functorially in the pair `(R, V)`. -/
@[expose] def fixedAlgebra : Pair G ⥤ CosimplicialObject (CommAlgCat.{0} A) :=
  Functor.curry.obj (Functor.curry.obj (Pair.levels N k) ⋙ lim)

end Masullo.PartII.Chapter3.UncompletedHodgeTate
