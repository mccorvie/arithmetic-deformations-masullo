module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedDerivedDoubleLimit_Towers
public import Masullo.PartII.Chapter3.Relative.EtaleMixedSpecialDiagonal_Cofinal
import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Limits.Final
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import StacksFrontier.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusResolution

/-!
# The derived double limit, the diagonal and the successive limits

Complete, Part II, Theorem II.3.5.2.2, proof, p. 189 (TeX 15660–15670). Let `E` be a complex of diagrams
on `K × (ℕ+ × ℕ+)ᵒᵈ`.

* `derivedDiagonal`: the map from the derived limit over both orders to the derived limit over the
  diagonal. It is an isomorphism for every `E` (`derivedDiagonal_isIso`). Besides cofinality this uses
  that restriction to the diagonal preserves injective diagrams.
* `derivedSuccessive`: the map from the derived limit over both orders to the derived limit over `n` of
  the derived limits over `k`. It is an isomorphism for every `E` (`derivedSuccessive_isIso`).
* `derivedToOrders_diagonal`, `derivedToOrders_successive`: the values of these maps on a compatible
  family `M → E(-, n, k)`.
* `derivedToOrders_isIso_of_surjective_double`: if the transition maps are surjective and `M` is the
  ordinary limit, then `M` is the derived limit over both orders.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.DoubleLimit

open CategoryTheory CategoryTheory.Limits DerivedCategory
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite
open SpecialDiagonal (diagonal diagonal_initial)

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance 2000] instHasLimitsModule instGrothendieckDiagram
attribute [local instance] essentiallySmall_orders

/-! ### Restriction along a functor of orders -/

section Restriction

variable (R : Type u) [CommRing R] (K : Type (u + 1)) [Category.{u} K]
variable {P P' : Type} [SmallCategory P] [SmallCategory P'] (v : P' ⥤ P)

/-- Restriction of diagrams along a functor of orders. -/
@[expose] def restrictOrders : (K × P ⥤ ModuleCat.{u} R) ⥤ (K × P' ⥤ ModuleCat.{u} R) :=
  (Functor.whiskeringLeft _ _ _).obj (Functor.prod (𝟭 K) v)

/-- Restriction along a functor of orders is additive. -/
instance instRestrictOrdersAdditive : (restrictOrders R K v).Additive where
  map_add := by intros; rfl

/-- Restriction along a functor of orders preserves finite limits. -/
instance instRestrictOrdersLimits : PreservesFiniteLimits (restrictOrders R K v) := by
  unfold restrictOrders
  infer_instance

/-- Restriction along a functor of orders preserves finite colimits. -/
instance instRestrictOrdersColimits : PreservesFiniteColimits (restrictOrders R K v) := by
  unfold restrictOrders
  infer_instance

variable {R K}

/-- The projections from the limits, as one map of diagrams on `K × P`. -/
@[expose] def orderEvaluation (E : K × P ⥤ ModuleCat.{u} R) :
    (constantOrders R K P).obj ((orderLimit R K P).obj E) ⟶ E where
  app i := limit.π ((Functor.curry.obj E).obj i.1) i.2
  naturality i j s := by
    have h₁ : ((orderLimit R K P).obj E).map s.1 ≫ limit.π ((Functor.curry.obj E).obj j.1) j.2 =
        limit.π ((Functor.curry.obj E).obj i.1) j.2 ≫
          E.map ((s.1, 𝟙 j.2) : (i.1, j.2) ⟶ (j.1, j.2)) := limMap_π _ _
    have h₂ : limit.π ((Functor.curry.obj E).obj i.1) i.2 ≫
        E.map ((𝟙 i.1, s.2) : (i.1, i.2) ⟶ (i.1, j.2)) =
          limit.π ((Functor.curry.obj E).obj i.1) j.2 := limit.w _ s.2
    let a : (i.1, i.2) ⟶ (i.1, j.2) := (𝟙 i.1, s.2)
    let b : (i.1, j.2) ⟶ (j.1, j.2) := (s.1, 𝟙 j.2)
    have h₃ : E.map a ≫ E.map b = E.map s := (E.map_comp _ _).symm.trans
      (congrArg E.map (Prod.ext (Category.id_comp s.1) (Category.comp_id s.2) : a ≫ b = s))
    exact h₁.trans ((congrArg (· ≫ E.map b) h₂.symm).trans ((Category.assoc _ _ _).trans
      (congrArg (limit.π ((Functor.curry.obj E).obj i.1) i.2 ≫ ·) h₃)))

/-- A family of maps is recovered from the map to the limits. -/
theorem toOrderLimit_evaluation {M : K ⥤ ModuleCat.{u} R} {E : K × P ⥤ ModuleCat.{u} R}
    (t : (constantOrders R K P).obj M ⟶ E) :
    (constantOrders R K P).map (toOrderLimit t) ≫ orderEvaluation E = t :=
  NatTrans.ext (funext fun i => limit.lift_π (orderCone t i.1) i.2)

/-- The evaluations are natural in the diagram. -/
theorem orderEvaluation_naturality {E E' : K × P ⥤ ModuleCat.{u} R} (e : E ⟶ E') :
    (constantOrders R K P).map ((orderLimit R K P).map e) ≫ orderEvaluation E' =
      orderEvaluation E ≫ e :=
  NatTrans.ext (funext fun _ => limMap_π _ _)

variable (R K)

/-- The restriction of compatible families along a functor of orders. -/
@[expose] def orderRestriction :
    orderLimit R K P ⟶ restrictOrders R K v ⋙ orderLimit R K P' where
  app E := toOrderLimit ((restrictOrders R K v).map (orderEvaluation E))
  naturality E E' e := by
    have h := toOrderLimit_naturality
      (t := (restrictOrders R K v).map (orderEvaluation E))
      (t' := (restrictOrders R K v).map (orderEvaluation E')) ((orderLimit R K P).map e)
      ((restrictOrders R K v).map e)
      (((restrictOrders R K v).map_comp _ _).symm.trans
        ((congrArg (restrictOrders R K v).map (orderEvaluation_naturality e).symm).trans
          ((restrictOrders R K v).map_comp _ _)))
    exact h.symm

variable {R K}

/-- Restriction along `v` of the map to the limits. -/
theorem toOrderLimit_restriction {M : K ⥤ ModuleCat.{u} R} {E : K × P ⥤ ModuleCat.{u} R}
    (t : (constantOrders R K P).obj M ⟶ E) :
    toOrderLimit t ≫ (orderRestriction R K v).app E =
      toOrderLimit (M := M) ((restrictOrders R K v).map t) := by
  have h := toOrderLimit_naturality (M := M) (E := (restrictOrders R K v).obj E)
    (t := (restrictOrders R K v).map t)
    (t' := (restrictOrders R K v).map (orderEvaluation E)) (toOrderLimit t) (𝟙 _)
    ((Category.comp_id _).trans ((congrArg (restrictOrders R K v).map
      (toOrderLimit_evaluation t)).symm.trans ((restrictOrders R K v).map_comp _ _)))
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact h.symm

/-- On compatible families the restriction along an initial functor of orders is an isomorphism. -/
theorem orderRestriction_isIso (hv : v.Initial) : IsIso (orderRestriction R K v) := by
  have (E : K × P ⥤ ModuleCat.{u} R) : IsIso ((orderRestriction R K v).app E) := by
    have (c : K) : IsIso (((orderRestriction R K v).app E).app c) := by
      have e : ((orderRestriction R K v).app E).app c =
          limit.pre ((Functor.curry.obj E).obj c) v := by
        refine limit.hom_ext fun p => ?_
        exact (limit.lift_π (orderCone (M := (orderLimit R K P).obj E)
          ((restrictOrders R K v).map (orderEvaluation E)) c) p).trans
          (limit.pre_π ((Functor.curry.obj E).obj c) v p).symm
      rw [e]
      exact Functor.Initial.limit_pre_isIso v
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- If a functor of orders has a right adjoint, then restriction along it preserves injective
diagrams. -/
theorem restrictOrders_injectives {w : P ⥤ P'} (a : v ⊣ w) :
    (restrictOrders R K v).PreservesInjectiveObjects := by
  let b : Functor.prod (𝟭 K) v ⊣ Functor.prod (𝟭 K) w :=
    Adjunction.mkOfUnitCounit
      { unit := { app := fun i => ((𝟙 i.1, a.unit.app i.2) : (i.1, i.2) ⟶ (i.1, w.obj (v.obj i.2)))
                  naturality := fun i j s => Prod.ext
                    ((Category.comp_id s.1).trans (Category.id_comp s.1).symm)
                    (a.unit.naturality s.2) }
        counit := { app := fun i =>
                      ((𝟙 i.1, a.counit.app i.2) : (i.1, v.obj (w.obj i.2)) ⟶ (i.1, i.2))
                    naturality := fun i j s => Prod.ext
                      ((Category.comp_id s.1).trans (Category.id_comp s.1).symm)
                      (a.counit.naturality s.2) }
        left_triangle := NatTrans.ext (funext fun i => Prod.ext
          ((Category.id_comp _).trans (Category.id_comp _)) ((congrArg (v.map (a.unit.app i.2) ≫ ·)
            (Category.id_comp _)).trans (a.left_triangle_components i.2)))
        right_triangle := NatTrans.ext (funext fun i => Prod.ext
          ((Category.id_comp _).trans (Category.id_comp _)) ((congrArg (a.unit.app (w.obj i.2) ≫ ·)
            (Category.id_comp _)).trans (a.right_triangle_components i.2))) }
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (b.whiskerLeft (ModuleCat.{u} R))

end Restriction

section DerivedRestriction

variable (R : Type u) [CommRing R] (K : Type (u + 1)) [Category.{u} K] [EssentiallySmall.{u} K]
variable {P P' : Type} [SmallCategory P] [SmallCategory P'] (v : P' ⥤ P)

/-- The restriction of derived limits along a functor of orders. -/
@[expose] def derivedRestriction : Plus.Q ⋙ derivedOrders R K P ⟶
    (restrictOrders R K v).mapCochainComplexPlus ⋙ Plus.Q ⋙ derivedOrders R K P' :=
  transfer (orderLimit R K P) (orderLimit R K P') (restrictOrders R K v) (orderRestriction R K v)

/-- On complexes of limits the derived restriction is the restriction of compatible families. -/
theorem derivedRestriction_unit (E : CochainComplex.Plus (K × P ⥤ ModuleCat.{u} R)) :
    (derivedOrdersUnit R K P).app E ≫ (derivedRestriction R K v).app E =
      Plus.Q.map ((orderRestriction R K v).mapCochainComplexPlus.app E) ≫
        (derivedOrdersUnit R K P').app ((restrictOrders R K v).mapCochainComplexPlus.obj E) :=
  transfer_unit (orderLimit R K P) (orderLimit R K P') (restrictOrders R K v)
    (orderRestriction R K v) E

/-- If `v` is initial and has a right adjoint, then the derived limit over `P` is the derived limit of
the restriction along `v`, for every bounded below complex of diagrams. -/
theorem derivedRestriction_isIso (hv : v.Initial) {w : P ⥤ P'} (a : v ⊣ w)
    (E : CochainComplex.Plus (K × P ⥤ ModuleCat.{u} R)) :
    IsIso ((derivedRestriction R K v).app E) := by
  have := orderRestriction_isIso (R := R) (K := K) v hv
  have := restrictOrders_injectives (R := R) (K := K) v a
  exact transfer_iso (orderLimit R K P) (orderLimit R K P') (restrictOrders R K v)
    (asIso (orderRestriction R K v)) (fun I hI =>
      have : Injective ((restrictOrders R K v).obj I) := Functor.injective_obj_of_injective _ hI
      Functor.rightAcyclic_of_injective _ _) E

variable {R K}
variable {M : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)}
variable {E : CochainComplex.Plus (K × P ⥤ ModuleCat.{u} R)}

/-- Restriction along `v` of a compatible family of maps of complexes. -/
@[expose] def restrictFamily (t : (constantOrders R K P).mapCochainComplexPlus.obj M ⟶ E) :
    (constantOrders R K P').mapCochainComplexPlus.obj M ⟶
      (restrictOrders R K v).mapCochainComplexPlus.obj E :=
  (restrictOrders R K v).mapCochainComplexPlus.map t

private theorem paste_restriction {D : Type*} [Category* D] {a b c d e : D} (f : a ⟶ b) (u : b ⟶ c)
    (r : c ⟶ d) (q : b ⟶ e) (u' : e ⟶ d) (f' : a ⟶ e) (h : u ≫ r = q ≫ u') (h' : f ≫ q = f') :
    (f ≫ u) ≫ r = f' ≫ u' := by
  rw [Category.assoc, h, ← Category.assoc, h']

/-- The derived restriction along `v` carries the map of a compatible family to the map of the
restricted family. -/
theorem derivedToOrders_restriction
    (t : (constantOrders R K P).mapCochainComplexPlus.obj M ⟶ E) :
    derivedToOrders t ≫ (derivedRestriction R K v).app E = derivedToOrders (restrictFamily v t) :=
  paste_restriction _ _ _ _ _ _ (derivedRestriction_unit R K v E)
    ((Plus.Q.map_comp _ _).symm.trans (congrArg Plus.Q.map (ObjectProperty.hom_ext _
      (HomologicalComplex.hom_ext _ _ fun q => toOrderLimit_restriction v (t.hom.f q)))))

end DerivedRestriction

/-! ### The diagonal -/

section Diagonal

/-- The largest of two orders. -/
@[expose] def largestOrder : (ℕ+ × ℕ+)ᵒᵈ ⥤ ℕ+ᵒᵈ :=
  Monotone.functor (f := fun p : (ℕ+ × ℕ+)ᵒᵈ =>
    OrderDual.toDual (max (OrderDual.ofDual p).1 (OrderDual.ofDual p).2))
      fun _ _ h => max_le_max h.1 h.2

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The diagonal is left adjoint to the largest of two
orders, for the order of the inverse systems. -/
@[expose] def diagonalAdjunction : diagonal ⊣ largestOrder :=
  GaloisConnection.adjunction (l := fun k : ℕ+ᵒᵈ =>
      (OrderDual.toDual (OrderDual.ofDual k, OrderDual.ofDual k) : (ℕ+ × ℕ+)ᵒᵈ))
    (u := fun p : (ℕ+ × ℕ+)ᵒᵈ =>
      OrderDual.toDual (max (OrderDual.ofDual p).1 (OrderDual.ofDual p).2))
    fun _ _ => (max_le_iff (α := ℕ+)).symm

variable (R : Type u) [CommRing R] (K : Type (u + 1)) [Category.{u} K] [EssentiallySmall.{u} K]

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The map from the derived limit over the two
orders `n`, `k` to the derived limit over the diagonal `n = k`. -/
@[expose] def derivedDiagonal : Plus.Q ⋙ derivedOrders R K (ℕ+ × ℕ+)ᵒᵈ ⟶
    (restrictOrders R K diagonal).mapCochainComplexPlus ⋙ Plus.Q ⋙ derivedOrders R K ℕ+ᵒᵈ :=
  derivedRestriction R K diagonal

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "In fact the diagonal `n = k` is cofinal", for
derived limits: for every bounded below complex of diagrams the derived limit over both orders is the
derived limit over the diagonal. -/
theorem derivedDiagonal_isIso (E : CochainComplex.Plus (K × (ℕ+ × ℕ+)ᵒᵈ ⥤ ModuleCat.{u} R)) :
    IsIso ((derivedDiagonal R K).app E) :=
  derivedRestriction_isIso R K diagonal diagonal_initial diagonalAdjunction E

variable {R K}
variable {M : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)}
variable {E : CochainComplex.Plus (K × (ℕ+ × ℕ+)ᵒᵈ ⥤ ModuleCat.{u} R)}

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. On a compatible family `M → E(-, n, k)` the map
to the diagonal is the map of the family `M → E(-, k, k)`. -/
theorem derivedToOrders_diagonal
    (t : (constantOrders R K (ℕ+ × ℕ+)ᵒᵈ).mapCochainComplexPlus.obj M ⟶ E) :
    derivedToOrders t ≫ (derivedDiagonal R K).app E = derivedToOrders (restrictFamily diagonal t) :=
  derivedToOrders_restriction diagonal t

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. Let `M → E(-, n, k)` be a compatible family which
presents every term of `M` as the limit over both orders, and let the transition maps of `E` be
surjective. Then `M → Rlim_{n,k} E` is an isomorphism in the derived category of diagrams on the
charts. -/
theorem derivedToOrders_isIso_of_surjective_double
    (t : (constantOrders R K (ℕ+ × ℕ+)ᵒᵈ).mapCochainComplexPlus.obj M ⟶ E)
    (ht : ∀ q, PresentsLimit (t.hom.f q)) (h : ∀ q, SurjectiveOrders (E.obj.X q)) :
    IsIso (derivedToOrders t) := by
  have := orderRestriction_isIso (R := R) (K := K) diagonal diagonal_initial
  have h₁ : IsIso (toOrderLimitPlus (restrictFamily diagonal t)) :=
    toOrderLimitPlus_isIso _ fun q => by
      have := (ht q).isIso
      have e := toOrderLimit_restriction diagonal (t.hom.f q)
      exact e ▸ IsIso.comp_isIso' this inferInstance
  have h₂ := derivedOrdersUnit_isIso_of_surjective
    ((restrictOrders R K diagonal).mapCochainComplexPlus.obj E) fun q c _ _ s =>
      h q c (diagonal.map s)
  have h₃ : IsIso (derivedToOrders (restrictFamily diagonal t)) :=
    IsIso.comp_isIso' (Plus.Q.map_isIso _) h₂
  have h₄ := derivedDiagonal_isIso R K E
  have h₅ : IsIso (derivedToOrders t ≫ (derivedDiagonal R K).app E) :=
    (derivedToOrders_diagonal t).symm ▸ h₃
  exact IsIso.of_isIso_comp_right _ ((derivedDiagonal R K).app E)

end Diagonal

/-! ### Derived functors of a composite -/

section Composite

variable {C D H : Type*} [Category* C] [Category* D] [Category* H] [Abelian C] [Abelian D] [Abelian H]
  [EnoughInjectives C] [EnoughInjectives D]
  (F : C ⥤ D) (G : D ⥤ H) [F.Additive] [G.Additive]

/-- The map from the right derived functor of a composite to the composite of the right derived
functors. -/
@[expose] def derivedComposite :
    (F ⋙ G).rightDerivedFunctorPlus ⟶ F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
  (F ⋙ G).rightDerivedFunctorPlus.rightDerivedDesc (F ⋙ G).rightDerivedFunctorPlusUnit
    (CochainComplex.Plus.quasiIso C) _
    (Functor.whiskerLeft F.mapCochainComplexPlus G.rightDerivedFunctorPlusUnit ≫
      Functor.whiskerRight F.rightDerivedFunctorPlusUnit G.rightDerivedFunctorPlus)

/-- The map `derivedComposite` in terms of the derived units. -/
theorem derivedComposite_unit (L : CochainComplex.Plus C) :
    (F ⋙ G).rightDerivedFunctorPlusUnit.app L ≫ (derivedComposite F G).app (Plus.Q.obj L) =
      G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj L) ≫
        G.rightDerivedFunctorPlus.map (F.rightDerivedFunctorPlusUnit.app L) :=
  (F ⋙ G).rightDerivedFunctorPlus.rightDerived_fac_app (F ⋙ G).rightDerivedFunctorPlusUnit
    (CochainComplex.Plus.quasiIso C) (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus)
    (Functor.whiskerLeft F.mapCochainComplexPlus G.rightDerivedFunctorPlusUnit ≫
      Functor.whiskerRight F.rightDerivedFunctorPlusUnit G.rightDerivedFunctorPlus) L

/-- If `F` preserves injective objects, then `derivedComposite` is an isomorphism. -/
theorem derivedComposite_isIso (hF : F.PreservesInjectiveObjects) (L : CochainComplex.Plus C) :
    IsIso ((derivedComposite F G).app (Plus.Q.obj L)) := by
  obtain ⟨n, hn⟩ := L.property
  have : L.obj.IsStrictlyGE n := hn
  obtain ⟨I, -, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective L n
  let J := (InjectiveObject.ι C).mapCochainComplexPlus.obj I
  have hJ (q : ℤ) : Injective (J.obj.X q) := (I.obj.X q).property
  have h₁ : IsIso ((F ⋙ G).rightDerivedFunctorPlusUnit.app J) :=
    acyclicUnit (F ⋙ G) J fun q => have := hJ q; Functor.rightAcyclic_of_injective _ _
  have h₂ : IsIso (F.rightDerivedFunctorPlusUnit.app J) :=
    acyclicUnit F J fun q => have := hJ q; Functor.rightAcyclic_of_injective _ _
  have hG (X : D) (hX : Injective X) : G.rightAcyclic X := G.rightAcyclic_of_injective X
  have h₃ : IsIso (G.rightDerivedFunctorPlusUnit.app (F.mapCochainComplexPlus.obj J)) :=
    acyclicUnit G _ fun q =>
      hG (F.obj (J.obj.X q)) (F.injective_obj_of_injective (hJ q))
  have h₄ : IsIso ((derivedComposite F G).app (Plus.Q.obj J)) := by
    rw [← isIso_comp_left_iff ((F ⋙ G).rightDerivedFunctorPlusUnit.app J), derivedComposite_unit]
    exact IsIso.comp_isIso' h₃ (G.rightDerivedFunctorPlus.map_isIso _)
  have h₅ : IsIso (Plus.Q.map i) :=
    Localization.inverts Plus.Q (CochainComplex.Plus.quasiIso C) i hi
  exact (NatTrans.isIso_app_iff_of_iso (derivedComposite F G) (asIso (Plus.Q.map i))).mpr h₄

end Composite

/-! ### The successive limits -/

section Successive

variable (R : Type u) [CommRing R] (K : Type (u + 1)) [Category.{u} K]

/-- The pair of orders `(n, k)` read as an order `k` over the chart with order `(c, n)`. -/
@[expose] def splitOrders : (K × ℕ+ᵒᵈ) × ℕ+ᵒᵈ ⥤ K × (ℕ+ × ℕ+)ᵒᵈ where
  obj i := (i.1.1, OrderDual.toDual (OrderDual.ofDual i.1.2, OrderDual.ofDual i.2))
  map s := (s.1.1, homOfLE ⟨leOfHom s.1.2, leOfHom s.2⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A diagram over the two orders `n`, `k`, regarded for each `n` as a tower in `k`. -/
@[expose] def rowDiagram :
    (K × (ℕ+ × ℕ+)ᵒᵈ ⥤ ModuleCat.{u} R) ⥤ ((K × ℕ+ᵒᵈ) × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R) :=
  (Functor.whiskeringLeft _ _ _).obj (splitOrders K)

/-- The functor `rowDiagram` is additive. -/
instance instRowDiagramAdditive : (rowDiagram R K).Additive where
  map_add := by intros; rfl

/-- The functor `rowDiagram` preserves finite limits. -/
instance instRowDiagramLimits : PreservesFiniteLimits (rowDiagram R K) := by
  unfold rowDiagram
  infer_instance

/-- The functor `rowDiagram` preserves finite colimits. -/
instance instRowDiagramColimits : PreservesFiniteColimits (rowDiagram R K) := by
  unfold rowDiagram
  infer_instance

/-- The limit over `n` of the limits over `k`. -/
@[expose] def successiveLimit : ((K × ℕ+ᵒᵈ) × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R) ⥤ (K ⥤ ModuleCat.{u} R) :=
  orderLimit R (K × ℕ+ᵒᵈ) ℕ+ᵒᵈ ⋙ orderLimit R K ℕ+ᵒᵈ

/-- The limit over `n` of the limits over `k` is additive. -/
instance instSuccessiveLimitAdditive : (successiveLimit R K).Additive :=
  inferInstanceAs (orderLimit R (K × ℕ+ᵒᵈ) ℕ+ᵒᵈ ⋙ orderLimit R K ℕ+ᵒᵈ).Additive

variable {R K}

/-- A compatible family `M → E(-, n, k)` as a compatible family in `n` of maps to the limits over `k`. -/
@[expose] def rowFamily {M : K ⥤ ModuleCat.{u} R} {E : K × (ℕ+ × ℕ+)ᵒᵈ ⥤ ModuleCat.{u} R}
    (t : (constantOrders R K (ℕ+ × ℕ+)ᵒᵈ).obj M ⟶ E) :
    (constantOrders R K ℕ+ᵒᵈ).obj M ⟶ (orderLimit R (K × ℕ+ᵒᵈ) ℕ+ᵒᵈ).obj ((rowDiagram R K).obj E) :=
  toOrderLimit (M := (constantOrders R K ℕ+ᵒᵈ).obj M) ((rowDiagram R K).map t)

/-- The map `rowFamily` is natural in the family. -/
theorem rowFamily_naturality {M M' : K ⥤ ModuleCat.{u} R}
    {E E' : K × (ℕ+ × ℕ+)ᵒᵈ ⥤ ModuleCat.{u} R}
    (t : (constantOrders R K (ℕ+ × ℕ+)ᵒᵈ).obj M ⟶ E)
    (t' : (constantOrders R K (ℕ+ × ℕ+)ᵒᵈ).obj M' ⟶ E') (m : M ⟶ M') (e : E ⟶ E')
    (h : t ≫ e = (constantOrders R K _).map m ≫ t') :
    rowFamily t ≫ (orderLimit R (K × ℕ+ᵒᵈ) ℕ+ᵒᵈ).map ((rowDiagram R K).map e) =
      (constantOrders R K ℕ+ᵒᵈ).map m ≫ rowFamily t' :=
  toOrderLimit_naturality (M := (constantOrders R K ℕ+ᵒᵈ).obj M)
    (M' := (constantOrders R K ℕ+ᵒᵈ).obj M') ((rowDiagram R K).map t) ((rowDiagram R K).map t')
    ((constantOrders R K ℕ+ᵒᵈ).map m) ((rowDiagram R K).map e)
    (((rowDiagram R K).map_comp _ _).symm.trans ((congrArg (rowDiagram R K).map h).trans
      ((rowDiagram R K).map_comp _ _)))

variable (R K)

/-- The map from the limit over both orders to the limit over `n` of the limits over `k`. -/
@[expose] def toSuccessive :
    orderLimit R K (ℕ+ × ℕ+)ᵒᵈ ⟶ rowDiagram R K ⋙ successiveLimit R K where
  app E := toOrderLimit (rowFamily (orderEvaluation E))
  naturality E E' e := (toOrderLimit_naturality (rowFamily (orderEvaluation E))
    (rowFamily (orderEvaluation E')) ((orderLimit R K _).map e)
    ((orderLimit R (K × ℕ+ᵒᵈ) ℕ+ᵒᵈ).map ((rowDiagram R K).map e))
    (rowFamily_naturality _ _ _ e (orderEvaluation_naturality e).symm)).symm

variable {R K}

/-- The map `toSuccessive` on a compatible family. -/
theorem toOrderLimit_successive {M : K ⥤ ModuleCat.{u} R} {E : K × (ℕ+ × ℕ+)ᵒᵈ ⥤ ModuleCat.{u} R}
    (t : (constantOrders R K (ℕ+ × ℕ+)ᵒᵈ).obj M ⟶ E) :
    toOrderLimit t ≫ (toSuccessive R K).app E = toOrderLimit (rowFamily t) := by
  have h := toOrderLimit_naturality (rowFamily t) (rowFamily (orderEvaluation E)) (toOrderLimit t)
    (𝟙 _) ((Category.comp_id _).trans (by
      have h := rowFamily_naturality t (orderEvaluation E) (toOrderLimit t) (𝟙 E)
        ((Category.comp_id _).trans (toOrderLimit_evaluation t).symm)
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id] at h
      exact h))
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact h.symm

/-- The limit over both orders is the limit over `n` of the limits over `k`. -/
theorem toSuccessive_isIso : IsIso (toSuccessive R K) := by
  have (E : K × (ℕ+ × ℕ+)ᵒᵈ ⥤ ModuleCat.{u} R) : IsIso ((toSuccessive R K).app E) := by
    refine PresentsLimit.isIso fun c => ?_
    have hπ (n k : ℕ+ᵒᵈ) (x : ((orderLimit R K (ℕ+ × ℕ+)ᵒᵈ).obj E).obj c) :
        (limit.π ((Functor.curry.obj ((rowDiagram R K).obj E)).obj (c, n)) k).hom
          (((rowFamily (orderEvaluation E)).app (c, n)).hom x) =
        (limit.π ((Functor.curry.obj E).obj c)
          (OrderDual.toDual (OrderDual.ofDual n, OrderDual.ofDual k))).hom x :=
      ConcreteCategory.congr_hom (limit.lift_π (orderCone (M := (constantOrders R K ℕ+ᵒᵈ).obj _)
        ((rowDiagram R K).map (orderEvaluation E)) (c, n)) k) x
    refine ⟨fun x y h => ?_, fun z hz => ?_⟩
    · refine Concrete.limit_ext ((Functor.curry.obj E).obj c) _ _ fun p => ?_
      let n : ℕ+ᵒᵈ := OrderDual.toDual (OrderDual.ofDual p).1
      let k : ℕ+ᵒᵈ := OrderDual.toDual (OrderDual.ofDual p).2
      exact (hπ n k x).symm.trans ((congrArg (limit.π
        ((Functor.curry.obj ((rowDiagram R K).obj E)).obj (c, n)) k).hom (h n)).trans (hπ n k y))
    · let F (n : ℕ+ᵒᵈ) := (Functor.curry.obj ((rowDiagram R K).obj E)).obj (c, n)
      let e (p : (ℕ+ × ℕ+)ᵒᵈ) : E.obj (c, p) :=
        (limit.π (F (OrderDual.toDual (OrderDual.ofDual p).1))
          (OrderDual.toDual (OrderDual.ofDual p).2)).hom (z (OrderDual.toDual (OrderDual.ofDual p).1))
      obtain ⟨x, hx⟩ := exists_limit_element ((Functor.curry.obj E).obj c) e fun {p q} s => by
        let n : ℕ+ᵒᵈ := OrderDual.toDual (OrderDual.ofDual p).1
        let n' : ℕ+ᵒᵈ := OrderDual.toDual (OrderDual.ofDual q).1
        let k : ℕ+ᵒᵈ := OrderDual.toDual (OrderDual.ofDual p).2
        let k' : ℕ+ᵒᵈ := OrderDual.toDual (OrderDual.ofDual q).2
        let a : n ⟶ n' := homOfLE (leOfHom s).1
        let b : k ⟶ k' := homOfLE (leOfHom s).2
        have h₁ : (limit.π (F n) k').hom (z n) = ((F n).map b).hom ((limit.π (F n) k).hom (z n)) :=
          (ConcreteCategory.congr_hom (limit.w (F n) b) (z n)).symm
        have h₂ : (limit.π (F n') k').hom
            ((((orderLimit R (K × ℕ+ᵒᵈ) ℕ+ᵒᵈ).obj ((rowDiagram R K).obj E)).map
              ((𝟙 c, a) : (c, n) ⟶ (c, n'))).hom (z n)) =
            (((Functor.curry.obj ((rowDiagram R K).obj E)).map
              ((𝟙 c, a) : (c, n) ⟶ (c, n'))).app k').hom ((limit.π (F n) k').hom (z n)) :=
          ConcreteCategory.congr_hom (limMap_π ((Functor.curry.obj ((rowDiagram R K).obj E)).map
            ((𝟙 c, a) : (c, n) ⟶ (c, n'))) k') (z n)
        have h₃ := (congrArg (limit.π (F n') k').hom (hz a)).symm.trans (h₂.trans
          (congrArg (((Functor.curry.obj ((rowDiagram R K).obj E)).map
            ((𝟙 c, a) : (c, n) ⟶ (c, n'))).app k').hom h₁))
        refine Eq.trans ?_ h₃.symm
        let i : (c, p) ⟶ (c, (OrderDual.toDual (OrderDual.ofDual n, OrderDual.ofDual k') :
          (ℕ+ × ℕ+)ᵒᵈ)) := (𝟙 c, homOfLE ⟨le_rfl, leOfHom b⟩)
        let j : (c, (OrderDual.toDual (OrderDual.ofDual n, OrderDual.ofDual k') :
          (ℕ+ × ℕ+)ᵒᵈ)) ⟶ (c, q) := (𝟙 c, homOfLE ⟨leOfHom a, le_rfl⟩)
        let l : (c, p) ⟶ (c, q) := (𝟙 c, s)
        have hl : l = i ≫ j := Prod.ext (Category.id_comp (𝟙 c)).symm (Subsingleton.elim _ _)
        exact ConcreteCategory.congr_hom ((congrArg E.map hl).trans (E.map_comp i j)) (e p)
      exact ⟨x, fun n => Concrete.limit_ext (F n) _ _ fun k => (hπ n k x).trans (hx _)⟩
  exact NatIso.isIso_of_isIso_app _

variable (R K) [EssentiallySmall.{u} K]

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. "Taking the two derived limits successively": the
map from the derived limit over the two orders to the derived limit over `n` of the derived limits over
`k`, each for a fixed order `n`. -/
@[expose] def derivedSuccessive : Plus.Q ⋙ derivedOrders R K (ℕ+ × ℕ+)ᵒᵈ ⟶
    (rowDiagram R K).mapCochainComplexPlus ⋙ Plus.Q ⋙
      derivedOrders R (K × ℕ+ᵒᵈ) ℕ+ᵒᵈ ⋙ derivedOrders R K ℕ+ᵒᵈ :=
  transfer (orderLimit R K (ℕ+ × ℕ+)ᵒᵈ) (successiveLimit R K) (rowDiagram R K) (toSuccessive R K) ≫
    Functor.whiskerLeft ((rowDiagram R K).mapCochainComplexPlus ⋙ Plus.Q)
      (derivedComposite (orderLimit R (K × ℕ+ᵒᵈ) ℕ+ᵒᵈ) (orderLimit R K ℕ+ᵒᵈ))

/-- The functor `splitOrders` is an equivalence. -/
theorem splitOrders_isEquivalence : (splitOrders K).IsEquivalence := by
  let w : K × (ℕ+ × ℕ+)ᵒᵈ ⥤ (K × ℕ+ᵒᵈ) × ℕ+ᵒᵈ :=
    { obj := fun i => ((i.1, OrderDual.toDual (OrderDual.ofDual i.2).1),
        OrderDual.toDual (OrderDual.ofDual i.2).2)
      map := fun s => ((s.1, homOfLE (leOfHom s.2).1), homOfLE (leOfHom s.2).2)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  exact (CategoryTheory.Equivalence.mk (splitOrders K) w
    (NatIso.ofComponents (fun _ => Iso.refl _)
      fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (NatIso.ofComponents (fun _ => Iso.refl _)
      fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)).isEquivalence_functor

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. The derived limit over both orders is the derived
limit over `n` of the derived limits over `k`, for every bounded below complex of diagrams. -/
theorem derivedSuccessive_isIso (E : CochainComplex.Plus (K × (ℕ+ × ℕ+)ᵒᵈ ⥤ ModuleCat.{u} R)) :
    IsIso ((derivedSuccessive R K).app E) := by
  have := toSuccessive_isIso (R := R) (K := K)
  have := splitOrders_isEquivalence K
  have hr : (rowDiagram R K).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      ((splitOrders K).asEquivalence.toAdjunction.whiskerLeft (ModuleCat.{u} R))
  have h₁ := transfer_iso (orderLimit R K (ℕ+ × ℕ+)ᵒᵈ) (successiveLimit R K) (rowDiagram R K)
    (asIso (toSuccessive R K)) (fun I hI =>
      have : Injective ((rowDiagram R K).obj I) := Functor.injective_obj_of_injective _ hI
      Functor.rightAcyclic_of_injective _ _) E
  have h₂ := derivedComposite_isIso (orderLimit R (K × ℕ+ᵒᵈ) ℕ+ᵒᵈ) (orderLimit R K ℕ+ᵒᵈ)
    orderLimit_injectives ((rowDiagram R K).mapCochainComplexPlus.obj E)
  exact IsIso.comp_isIso' h₁ h₂

variable {R K}
variable {M : CochainComplex.Plus (K ⥤ ModuleCat.{u} R)}
variable {N : CochainComplex.Plus (K × ℕ+ᵒᵈ ⥤ ModuleCat.{u} R)}
variable {E : CochainComplex.Plus (K × (ℕ+ × ℕ+)ᵒᵈ ⥤ ModuleCat.{u} R)}

private theorem paste_successive {D : Type*} [Category* D] {a b c d e m n o p : D} (f : a ⟶ b)
    (u : b ⟶ c) (r : c ⟶ d) (s : d ⟶ e) (l : b ⟶ m) (w : m ⟶ d) (w₁ : m ⟶ n) (w₂ : n ⟶ e)
    (g : a ⟶ o) (x : o ⟶ m) (y : o ⟶ p) (z : p ⟶ n) (h₁ : u ≫ r = l ≫ w) (h₂ : w ≫ s = w₁ ≫ w₂)
    (h₃ : f ≫ l = g ≫ x) (h₄ : x ≫ w₁ = y ≫ z) : (f ≫ u) ≫ r ≫ s = (g ≫ y) ≫ z ≫ w₂ := by
  rw [Category.assoc, ← Category.assoc u, h₁, Category.assoc, h₂, ← Category.assoc, h₃, Category.assoc,
    ← Category.assoc x, h₄, Category.assoc, Category.assoc]

/-- Paper: Complete Theorem II.3.5.2.2, proof, p. 189. Let a compatible family `M → E(-, n, k)` be the
composite of a family `t₁ : M → N(-, n)` and of a family `t₂ : N(-, n) → E(-, n, k)`. Then the map to the
successive derived limits is `M → Rlim_n N`, followed by `Rlim_n` of the map `N → Rlim_k E`. -/
theorem derivedToOrders_successive
    (t : (constantOrders R K (ℕ+ × ℕ+)ᵒᵈ).mapCochainComplexPlus.obj M ⟶ E)
    (t₁ : (constantOrders R K ℕ+ᵒᵈ).mapCochainComplexPlus.obj M ⟶ N)
    (t₂ : (constantOrders R (K × ℕ+ᵒᵈ) ℕ+ᵒᵈ).mapCochainComplexPlus.obj N ⟶
      (rowDiagram R K).mapCochainComplexPlus.obj E)
    (h : ∀ (q : ℤ) (i : (K × ℕ+ᵒᵈ) × ℕ+ᵒᵈ),
      (t.hom.f q).app ((splitOrders K).obj i) = (t₁.hom.f q).app i.1 ≫ (t₂.hom.f q).app i) :
    derivedToOrders t ≫ (derivedSuccessive R K).app E =
      derivedToOrders t₁ ≫ (derivedOrders R K ℕ+ᵒᵈ).map (derivedToOrders t₂) := by
  refine Eq.trans ?_ (congrArg (derivedToOrders t₁ ≫ ·)
    ((derivedOrders R K ℕ+ᵒᵈ).map_comp _ _)).symm
  refine paste_successive (Plus.Q.map (toOrderLimitPlus t)) _ _ _ _ _ _ _
    (Plus.Q.map (toOrderLimitPlus t₁))
    (Plus.Q.map ((orderLimit R K ℕ+ᵒᵈ).mapCochainComplexPlus.map (toOrderLimitPlus t₂))) _ _
    (transfer_unit (orderLimit R K (ℕ+ × ℕ+)ᵒᵈ) (successiveLimit R K) (rowDiagram R K)
      (toSuccessive R K) E)
    (derivedComposite_unit (orderLimit R (K × ℕ+ᵒᵈ) ℕ+ᵒᵈ) (orderLimit R K ℕ+ᵒᵈ)
      ((rowDiagram R K).mapCochainComplexPlus.obj E)) ?_
    ((derivedOrdersUnit R K ℕ+ᵒᵈ).naturality (toOrderLimitPlus t₂))
  refine (Plus.Q.map_comp _ _).symm.trans ((congrArg Plus.Q.map ?_).trans (Plus.Q.map_comp _ _))
  refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun q => ?_)
  refine (toOrderLimit_successive (t.hom.f q)).trans ?_
  have h₁ : rowFamily (t.hom.f q) = t₁.hom.f q ≫ toOrderLimit (t₂.hom.f q) := by
    refine NatTrans.ext (funext fun i => limit.hom_ext fun k => ?_)
    refine (limit.lift_π (orderCone (M := (constantOrders R K ℕ+ᵒᵈ).obj (M.obj.X q))
      ((rowDiagram R K).map (t.hom.f q)) i) k).trans ((h q (i, k)).trans ?_)
    exact ((Category.assoc _ _ _).trans (congrArg ((t₁.hom.f q).app i ≫ ·)
      (limit.lift_π (orderCone (t₂.hom.f q) i) k))).symm
  have h₂ := toOrderLimit_naturality (t₁.hom.f q) (rowFamily (t.hom.f q)) (𝟙 _)
    (toOrderLimit (t₂.hom.f q)) (by
      rw [CategoryTheory.Functor.map_id, Category.id_comp]
      exact h₁.symm)
  exact ((Category.id_comp _).symm.trans h₂.symm)

end Successive

end Masullo.PartII.Chapter3.EtaleMixed.DoubleLimit
