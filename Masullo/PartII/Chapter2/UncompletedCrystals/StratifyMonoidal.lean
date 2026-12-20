module

public import Masullo.PartII.Chapter2.UncompletedCrystals.Stratify

/-! # Stratification as a tensor functor

Complete, Part II, Proposition II.2.2.1.1 and Theorem II.2.2.2.2, pp. 160-162. The functor from
cartesian modules to systems with transport respects tensor products, through the identity on the
modules `N_c ⊗ N'_c`. The finiteness and base change conditions of the text cut out the tensor
subcategories of stratified systems and of systems with connection. -/

public section
noncomputable section

namespace Masullo.PartII.Chapter2

open CategoryTheory MonoidalCategory Opposite ModuleCat Masullo.ADIV
open scoped TensorProduct

universe u v w

variable {K : Type v} [Category.{w} K] {O : ((K × SimplexCategory)ᵒᵖ)ᵒᵖ ⥤ CommRingCat.{u}}

open Cosimplicial

/-- The isomorphism `ε` of the unit module is the identity on the generator. -/
theorem edge_unitModule (c : K) : edge (finiteCartesian_unit O) c =
    unitEdge (posMap O c 1 0) (posMap O c 1 1) := by
  refine pull_hom_ext fun v => position_injective (finiteCartesian_unit O) c 1 0 ?_
  refine (position_edge (finiteCartesian_unit O) c _).trans ?_
  refine (position_gen _ c 1 1 v).trans ?_
  refine Eq.trans ?_ (congrArg (position _ c 1 0)
    (unitEdge_gen (S := degRing O c 0) (posMap O c 1 0) (posMap O c 1 1) v)).symm
  refine Eq.trans ?_ (map_smul (position _ c 1 0).hom _ _).symm
  refine Eq.trans ?_ (congrArg (_ • ·) (position_gen _ c 1 0 _)).symm
  exact (mul_one (posMap O c 1 1 v : degRing O c 1)).symm.trans
    (congrArg (fun z : degRing O c 1 => posMap O c 1 1 v * z) (map_one (posMap O c 1 0)).symm)

/-- The comparison of the units. -/
@[expose] def stratifyUnit :
    𝟙_ (Transport O) ≅ (stratify O).obj (𝟙_ (IsCartesian O).FullSubcategory) :=
  Transport.isoMk (X := 𝟙_ (Transport O))
    (Y := (stratify O).obj (𝟙_ (IsCartesian O).FullSubcategory))
    (Functor.Monoidal.εIso (inZero O)) fun c x => by
      refine (congrArg (fun t => t.hom (pullGen _ _ x)) (edge_unitModule c)).trans ?_
      exact (congrArg (fun t => t.hom (unitEdge (posMap O c 1 0) (posMap O c 1 1)
        (pullGen _ _ x))) ((extendScalars (posMap O c 1 0)).map_id _)).symm

/-- Paper: Complete Proposition II.2.2.1.1, p. 160. The functor from cartesian modules to systems
with transport is a tensor functor; the comparison is the identity on the modules `N_c ⊗ N'_c`
(`stratifyTensor_hom`). -/
instance instMonoidalStratify : (stratify O).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := stratifyUnit
      μIso := stratifyTensor
      μIso_hom_natural_left := fun _ _ => Transport.hom_ext <| PresheafOfModules.hom_ext fun _ =>
        ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl
      μIso_hom_natural_right := fun _ _ => Transport.hom_ext <| PresheafOfModules.hom_ext fun _ =>
        ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl
      associativity := fun _ _ _ => Transport.hom_ext <| PresheafOfModules.hom_ext fun _ =>
        ModuleCat.MonoidalCategory.tensor_ext₃' fun _ _ _ => rfl
      left_unitality := fun _ => Transport.hom_ext <| PresheafOfModules.hom_ext fun _ =>
        ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl
      right_unitality := fun _ => Transport.hom_ext <| PresheafOfModules.hom_ext fun _ =>
        ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl }

/-- The comparison of `stratify` with tensor products is the identity on `N_c ⊗ N'_c`. -/
theorem stratify_μ_apply (M M' : (IsCartesian O).FullSubcategory) (c : K)
    (v : ((stratify O).obj M).system.value c) (w : ((stratify O).obj M').system.value c) :
    DegreeZeroSystem.component (Functor.LaxMonoidal.μ (stratify O) M M').hom c
      (v ⊗ₜ[degRing O c 0] w :
        (((stratify O).obj M).system.value c ⊗ ((stratify O).obj M').system.value c :
          ModuleCat _)) =
      (v ⊗ₜ[degRing O c 0] w :
        (((stratify O).obj M).system.value c ⊗ ((stratify O).obj M').system.value c :
          ModuleCat _)) := by rfl

/-! ### The finiteness and base change conditions -/

section Lift

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

/-- A tensor functor with values in a tensor subcategory is a tensor functor to it. -/
@[reducible, expose] def liftMonoidal (P : ObjectProperty D) [P.IsMonoidal] (F : C ⥤ D) [F.Monoidal]
    (h : ∀ X, P (F.obj X)) : (P.lift F h).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := P.isoMk (Functor.Monoidal.εIso F)
      μIso := fun X Y => P.isoMk (Functor.Monoidal.μIso F X Y)
      μIso_hom_natural_left := fun f X' => P.hom_ext (Functor.LaxMonoidal.μ_natural_left F f X')
      μIso_hom_natural_right := fun X' f => P.hom_ext (Functor.LaxMonoidal.μ_natural_right F X' f)
      associativity := fun X Y Z => P.hom_ext (Functor.LaxMonoidal.associativity F X Y Z)
      left_unitality := fun X => P.hom_ext (Functor.LaxMonoidal.left_unitality F X)
      right_unitality := fun X => P.hom_ext (Functor.LaxMonoidal.right_unitality F X) }

end Lift

variable (O) in
/-- Paper: Complete Proposition II.2.2.1.1, p. 160. The systems of finite projective `N_c` over
`B^0_c`, "with transitive base change isomorphisms" in `c` and compatible isomorphisms
`ε : p₁^*N ≅ p₀^*N` satisfying `s^*ε = 1` and the cocycle condition. Transitivity, compatibility
and the two identities are part of `Transport`. -/
@[expose] def IsStratified : ObjectProperty (Transport O) := fun X =>
  FiniteCartesian ((zeroIndex K).op ⋙ O) X.system ∧ ∀ c, IsIso (X.map c)

variable (O) in
/-- Paper: Complete Definition II.2.2.2.1, p. 161. "A system `N_c` of finite projective
`B^0`-modules, with transitive base change isomorphisms for changes of the chart `(U, V)` and for
reduction from `F/G_r` to `F/G_s` when `s ≤ r`", together with an integrable connection. -/
@[expose] def IsConnectionSystem : ObjectProperty (DiagonalConnection O) := fun X =>
  FiniteCartesian ((zeroIndex K).op ⋙ O) X.system

/-- A tensor product of isomorphisms `ε`, `ε'` is an isomorphism. -/
theorem edgeTensor_isIso {S T : Type u} [CommRing S] [CommRing T] {p₀ p₁ : S →+* T}
    {M N : ModuleCat.{u} S} (ε : Pull p₁ M ⟶ Pull p₀ M) (ε' : Pull p₁ N ⟶ Pull p₀ N)
    (h : IsIso ε) (h' : IsIso ε') : IsIso (edgeTensor ε ε') := by
  refine ⟨edgeTensor (inv ε) (inv ε'), ?_, ?_⟩
  · rw [edgeTensor_comp, IsIso.hom_inv_id, IsIso.hom_inv_id, edgeTensor_id]
  · rw [edgeTensor_comp, IsIso.inv_hom_id, IsIso.inv_hom_id, edgeTensor_id]

/-- Paper: Complete Proposition II.2.2.1.1, p. 160. Stratified systems form a tensor category. -/
instance instIsMonoidalIsStratified : (IsStratified O).IsMonoidal where
  prop_unit := ⟨finiteCartesian_unit _, fun c =>
    ⟨unitEdge (posMap O c 1 1) (posMap O c 1 0), (unitEdge_comp _ _ _).trans (unitEdge_self _),
      (unitEdge_comp _ _ _).trans (unitEdge_self _)⟩⟩
  prop_tensor X Y hX hY := ⟨finiteCartesian_tensor _ hX.1 hY.1,
    fun c => edgeTensor_isIso (X.map c) (Y.map c) (hX.2 c) (hY.2 c)⟩

/-- Paper: Complete Theorem II.2.2.2.2, p. 162. The systems with connection form a tensor
category. -/
instance instIsMonoidalIsConnectionSystem : (IsConnectionSystem O).IsMonoidal where
  prop_unit := finiteCartesian_unit ((zeroIndex K).op ⋙ O)
  prop_tensor _ _ hX hY := finiteCartesian_tensor ((zeroIndex K).op ⋙ O) hX hY

/-- Restriction to degree zero preserves finite projectivity and base change. -/
theorem stratify_isStratified (M : (IsCartesian O).FullSubcategory) :
    IsStratified O ((stratify O).obj M) :=
  ⟨⟨fun c => M.property.1 _, fun g => by
      have h := M.property.2 ((zeroIndex K).op.map g)
      rw [← chartPullback_pushforward₀] at h
      exact h⟩,
    fun c => edge_isIso M.property c⟩

variable (O) in
/-- Paper: Complete Proposition II.2.2.1.1, p. 160. Cartesian modules give stratified systems. -/
@[expose] def stratification :
    (IsCartesian O).FullSubcategory ⥤ (IsStratified O).FullSubcategory :=
  (IsStratified O).lift (stratify O) stratify_isStratified

/-- The functor to stratified systems is a tensor functor. -/
instance instMonoidalStratification : (stratification O).Monoidal :=
  liftMonoidal (IsStratified O) (stratify O) stratify_isStratified

variable (O) in
/-- Paper: Complete Theorem II.2.2.2.2, p. 162. Stratified systems give systems with connection, by
`∇v = ε(1 ⊗_{p₁} v) - 1 ⊗_{p₀} v`. -/
@[expose] def stratifiedToConnection :
    (IsStratified O).FullSubcategory ⥤ (IsConnectionSystem O).FullSubcategory :=
  (IsConnectionSystem O).lift ((IsStratified O).ι ⋙ transportToConnection) fun X => X.property.1

/-- The functor to systems with connection is a tensor functor. -/
instance instMonoidalStratifiedToConnection : (stratifiedToConnection O).Monoidal :=
  liftMonoidal (IsConnectionSystem O) ((IsStratified O).ι ⋙ transportToConnection)
    fun X => X.property.1

/-- The functor from stratified systems to systems with connection is fully faithful: "a
homomorphism commutes with the connections if and only if it respects the isomorphisms `T`". -/
theorem stratifiedToConnection_fullyFaithful :
    (stratifiedToConnection O).Full ∧ (stratifiedToConnection O).Faithful := by
  have : (transportToConnection (O := O)).IsEquivalence :=
    transportEquivConnection.isEquivalence_functor
  exact ⟨⟨fun {X Y} f => by
      obtain ⟨g, hg⟩ := (transportToConnection (O := O)).map_surjective f.hom
      exact ⟨(IsStratified O).homMk g, (IsConnectionSystem O).hom_ext hg⟩⟩,
    ⟨fun {X Y} f g h => (IsStratified O).hom_ext
      ((transportToConnection (O := O)).map_injective
        (congrArg (fun t => t.hom) h))⟩⟩

/-- Paper: Complete Theorem II.2.2.2.2 (proof), p. 162. If every transport is invertible, then
systems with connection are the same as stratified systems. -/
theorem stratifiedToConnection_isEquivalence
    (h : ∀ (X : Transport O) (c : K), IsIso (X.map c)) :
    (stratifiedToConnection O).IsEquivalence where
  full := stratifiedToConnection_fullyFaithful.1
  faithful := stratifiedToConnection_fullyFaithful.2
  essSurj := ⟨fun Y => ⟨⟨Y.obj.toTransport, Y.property, h _⟩,
    ⟨(IsConnectionSystem O).isoMk (connectionCounit Y.obj)⟩⟩⟩

end Masullo.PartII.Chapter2
