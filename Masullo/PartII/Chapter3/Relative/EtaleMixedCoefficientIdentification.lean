module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedCoefficientIdentification_Derived
public import Masullo.PartII.Chapter3.Relative.EtaleMixedCoefficientIdentification_Maps
public import Masullo.PartII.Chapter3.Crystals.CompletedCrystalsUncompleted

/-!
# Relative comparison on the completed and finite coefficients

Complete, Part II, Theorem II.3.5.2.2, p. 188.
The comparisons below are obtained from the perfect tower maps by derived
extension of scalars. The square can be a change of completed coefficients,
a finite projection, a substitution with decreasing orders, or augmentation.
The laws for these maps are independent of the finite-level hypotheses.
The final section checks the induced maps objectwise on the affine étale site.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed.CoefficientIdentification

open AlgebraicGeometry CategoryTheory
open Masullo.PartII.Chapter2 PerfectTower EffectivityUncompleted

universe u

open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
attribute [local instance] HasDerivedCategory.standard

local notation:max "res" σ:max => Functor.mapDerivedCategory (ModuleCat.restrictScalars σ)

section Transfer

variable {R S T U V W : Type u} [CommRing R] [CommRing S] [CommRing T]
  [CommRing U] [CommRing V] [CommRing W]
variable {α : R →+* S} {β : S →+* T} {γ : R →+* T}
  {i : R →+* U} {j : S →+* V} {l : T →+* W}
  {σ : U →+* V} {τ : V →+* W} {ρ : U →+* W}
variable {M : DerivedCategory (ModuleCat.{u} R)} {L : DerivedCategory (ModuleCat.{u} S)}
  {P : DerivedCategory (ModuleCat.{u} T)}

/-- The map on extensions determined by the original semilinear comparison. -/
def transfer (h : σ.comp i = j.comp α) (f : M ⟶ (res α).obj L) :
    (totalDerivedExtensionScalars.{u, u, 0} i).functor.obj M ⟶
      (res σ).obj ((totalDerivedExtensionScalars.{u, u, 0} j).functor.obj L) :=
  ((unit_isBaseChange i M).existsUnique_lift h
    (scalarComp rfl f ((totalDerivedExtensionScalars.{u, u, 0} j).adjunction.unit.app L))).choose

/-- The defining square commutes with the actual extension units. -/
theorem transfer_unit (h : σ.comp i = j.comp α) (f : M ⟶ (res α).obj L) :
    scalarComp h ((totalDerivedExtensionScalars.{u, u, 0} i).adjunction.unit.app M) (transfer h f) =
      scalarComp rfl f ((totalDerivedExtensionScalars.{u, u, 0} j).adjunction.unit.app L) :=
  ((unit_isBaseChange i M).existsUnique_lift h
    (scalarComp rfl f ((totalDerivedExtensionScalars.{u, u, 0} j).adjunction.unit.app L))).choose_spec.1

private theorem transfer_unique (h : σ.comp i = j.comp α) (f : M ⟶ (res α).obj L)
    (b : (totalDerivedExtensionScalars.{u, u, 0} i).functor.obj M ⟶
      (res σ).obj ((totalDerivedExtensionScalars.{u, u, 0} j).functor.obj L))
    (e : scalarComp h ((totalDerivedExtensionScalars.{u, u, 0} i).adjunction.unit.app M) b =
      scalarComp rfl f ((totalDerivedExtensionScalars.{u, u, 0} j).adjunction.unit.app L)) :
    b = transfer h f :=
  ((unit_isBaseChange i M).existsUnique_lift h
    (scalarComp rfl f ((totalDerivedExtensionScalars.{u, u, 0} j).adjunction.unit.app L))).choose_spec.2 b e

/-- Extension along a commuting square preserves cartesian maps. -/
theorem transfer_baseChange (h : σ.comp i = j.comp α) {f : M ⟶ (res α).obj L}
    (hf : IsBaseChange α f) : IsBaseChange σ (transfer h f) := by
  apply ((unit_isBaseChange i M).comp_iff h _).mpr
  change IsBaseChange _ (scalarComp h _ _)
  rw [transfer_unit]
  exact (hf.comp_iff rfl _).mp (unit_isBaseChange j L)

/-- The transferred maps preserve the identity. -/
theorem transfer_id {ε : R →+* R} {δ : U →+* U} (he : ε = RingHom.id R)
    (hd : δ = RingHom.id U) (h : δ.comp i = i.comp ε) (M : DerivedCategory (ModuleCat.{u} R)) :
    transfer h (scalarId ε he M) = scalarId δ hd ((totalDerivedExtensionScalars.{u, u, 0} i).functor.obj M) := by
  subst ε δ
  symm
  apply transfer_unique
  exact (scalarComp_id rfl (show (RingHom.id U).comp i = i from rfl) _).trans
    (id_scalarComp rfl (show i.comp (RingHom.id R) = i from rfl) _).symm

/-- Composition for any two successive changes of coefficients. -/
theorem transfer_comp (h : σ.comp i = j.comp α) (k : τ.comp j = l.comp β)
    (p : β.comp α = γ) (q : τ.comp σ = ρ) (r : ρ.comp i = l.comp γ)
    (f : M ⟶ (res α).obj L) (g : L ⟶ (res β).obj P) :
    scalarComp q (transfer h f) (transfer k g) = transfer r (scalarComp p f g) := by
  have d : τ.comp (j.comp α) = l.comp γ := by rw [← h, ← RingHom.comp_assoc, q, r]
  have e : (l.comp β).comp α = l.comp γ := by rw [RingHom.comp_assoc, p]
  apply transfer_unique
  rw [← scalarComp_assoc h q r d, transfer_unit, scalarComp_assoc rfl k e d, transfer_unit,
    ← scalarComp_assoc p rfl e rfl]

private theorem triple_isIso (k : T →+* U) (e : (k.comp β).comp α = i)
    {f : M ⟶ (res α).obj L} {g : L ⟶ (res β).obj P}
    (hf : IsBaseChange α f) (hg : IsIso (scalarTranspose β g)) :
    IsIso (scalarTranspose i (scalarComp e f (scalarComp rfl g
      ((totalDerivedExtensionScalars.{u, u, 0} k).adjunction.unit.app P)))) :=
  (isBaseChange_iff _).mp ((hf.comp_iff e _).mp
    ((((isBaseChange_iff g).mpr hg).comp_iff rfl _).mp (unit_isBaseChange k P)))

end Transfer

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
variable {g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)
variable (f : X ⟶ Y)
variable {C D H : Chart g} {a b c : SimplexCategory}

section Comparison

variable {U V W : Type u} [CommRing U] [CommRing V] [CommRing W]
variable {i : completedBaseRing N k C a →+* U} {j : completedBaseRing N k D b →+* V}
  {l : completedBaseRing N k H c →+* W} {σ : U →+* V} {τ : V →+* W} {ρ : U →+* W}

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. Comparison after extension
to any coefficients over the completed rings in a commuting square. -/
@[expose] def comparison (t : C ⟶ D) (θ : a ⟶ b) (h : σ.comp i = j.comp (completedBaseMap N k t θ)) :
    (totalDerivedExtensionScalars.{u, u, 0} σ).functor.obj
      ((totalDerivedExtensionScalars.{u, u, 0} i).functor.obj (completedComplex f N k C a)) ⟶
      (totalDerivedExtensionScalars.{u, u, 0} j).functor.obj (completedComplex f N k D b) :=
  scalarTranspose σ (transfer h (completedBaseChange f N k t θ))

/-- On identity squares the comparison is the canonical identity comparison. -/
theorem comparison_id {ε : U →+* U} (he : ε = RingHom.id U)
    (h : ε.comp i = i.comp (completedBaseMap N k (𝟙 C) (𝟙 a))) :
    comparison N k f (𝟙 C) (𝟙 a) h =
      extendId ε he ((totalDerivedExtensionScalars.{u, u, 0} i).functor.obj (completedComplex f N k C a)) := by
  rw [comparison, completedBaseChange_id, transfer_id _ he]
  rfl

/-- For a pair of composable squares the transposed comparisons compose
through the canonical isomorphism for iterated derived extension. -/
theorem comparison_comp (t : C ⟶ D) (v : D ⟶ H) (θ : a ⟶ b) (η : b ⟶ c)
    (h : σ.comp i = j.comp (completedBaseMap N k t θ))
    (d : τ.comp j = l.comp (completedBaseMap N k v η)) (q : τ.comp σ = ρ)
    (r : ρ.comp i = l.comp (completedBaseMap N k (t ≫ v) (θ ≫ η))) :
    extendComp q ((totalDerivedExtensionScalars.{u, u, 0} i).functor.obj (completedComplex f N k C a)) ≫
      (totalDerivedExtensionScalars.{u, u, 0} τ).functor.map (comparison N k f t θ h) ≫ comparison N k f v η d =
        comparison N k f (t ≫ v) (θ ≫ η) r := by
  unfold comparison
  rw [extendComp_transpose, transfer_comp h d (completedBaseMap_comp N k t v θ η) q r,
    completedBaseChange_comp]

variable [Smooth g] [Smooth f]

/-- Perfectness is preserved on extension to all the coefficient rings. -/
theorem extension_perfect (i : completedBaseRing N k C a →+* U)
    (hG : G.IsICrystalline) (hF : FiniteLevels (g := g) f) :
    StacksDraft.Perfect.IsPerfect
      ((totalDerivedExtensionScalars.{u, u, 0} i).functor.obj (completedComplex f N k C a)) :=
  (unit_isBaseChange i _).isPerfect ((relative_crystal_perfect f N k hG hF).1 C a)

/-- The comparison is an isomorphism under the same finite hypotheses as
the original perfect tower result. -/
theorem comparison_isIso (t : C ⟶ D) (θ : a ⟶ b)
    (h : σ.comp i = j.comp (completedBaseMap N k t θ))
    (hG : G.IsICrystalline) (hF : FiniteLevels (g := g) f) :
    IsIso (comparison N k f t θ h) :=
  (isBaseChange_iff _).mp (transfer_baseChange h
    ((isBaseChange_iff (completedBaseChange f N k t θ)).mpr
      ((relative_crystal_perfect f N k hG hF).2.1 t θ)))

end Comparison

section Applications

variable [Smooth g]

/-- The square for the completed limit coefficients. -/
theorem coefficient_square (t : C ⟶ D) (θ : a ⟶ b) :
    (coefficientMap N k t θ).comp (coefficientEquiv N k C a).toRingHom =
      (coefficientEquiv N k D b).toRingHom.comp (completedBaseMap N k t θ) :=
  RingHom.ext (coefficientEquiv_map N k t θ)

/-- The finite comparison can be formed by first changing to the completed
limit coefficients and then projecting to the given finite pair. -/
theorem project_extension (C : Chart g) (a : SimplexCategory) (m r : ℕ+) :
    IsIso (extendComp (show (completedProjection N k C a.len m r).comp
        (coefficientEquiv N k C a).toRingHom = finiteProjection N k C a m r from
          RingHom.ext (coefficientEquiv_projection N k C a m r)) (completedComplex f N k C a)) :=
  extendComp_isIso _ _

/-- Paper: Complete (II.3.5.2.6), p. 188. Derived extension to Γ(U) can be
computed through any finite coefficient and its augmentation. -/
theorem augmentation_extension (C : Chart g) (a : SimplexCategory) (m r : ℕ+) :
    IsIso (extendComp (towerAugmentation_eq N k C a m r) (completedComplex f N k C a)) :=
  extendComp_isIso _ _

variable [Smooth f]

/-- Paper: Complete (II.3.5.2.5), p. 188. Base change for the complex over
the two-index coefficient limits. -/
theorem coefficient_comparison (t : C ⟶ D) (θ : a ⟶ b)
    (hG : G.IsICrystalline) (hF : FiniteLevels (g := g) f) :
    IsIso (comparison N k f t θ (coefficient_square N k t θ)) :=
  comparison_isIso N k f t θ _ hG hF

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The finite chart complexes
are perfect and cartesian for all substitutions and reductions of orders. -/
theorem finite_crystal (hG : G.IsICrystalline) (hF : FiniteLevels (g := g) f) :
    (∀ (C : Chart g) (a : SimplexCategory) (m r : ℕ+),
      StacksDraft.Perfect.IsPerfect
        ((totalDerivedExtensionScalars.{u, u, 0} (finiteProjection N k C a m r)).functor.obj
          (completedComplex f N k C a))) ∧
    ∀ {C D : Chart g} {a b : SimplexCategory} (t : C ⟶ D) (θ : a ⟶ b)
      {m n r s : ℕ+} (hm : n ≤ m) (hr : s ≤ r),
        IsIso (comparison N k f t θ (finiteProjection_map N k t θ hm hr)) :=
  ⟨fun _ _ _ _ => extension_perfect N k f _ hG hF,
    fun {_ _ _ _} t θ {_ _ _ _} hm hr => comparison_isIso N k f t θ (finiteProjection_map N k t θ hm hr) hG hF⟩

/-- Paper: Complete (II.3.5.2.6), p. 188. Base change for the augmented
complexes along the actual homomorphism of chart functions. -/
theorem augmentation_comparison (t : C ⟶ D) (θ : a ⟶ b)
    (hG : G.IsICrystalline) (hF : FiniteLevels (g := g) f) :
    IsIso (comparison N k f t θ (towerAugmentation_map N k t θ)) :=
  comparison_isIso N k f t θ _ hG hF

/-- The first divided power order in the perfect tower is the chart ring. -/
@[expose] def firstResidue (C : Chart g) (a : SimplexCategory) :
    levelRing C a 1 ≃+* C.U.left.unop := chartTruncationOne a.len C

/-- The augmentation square expressed on the rings of the perfect tower. -/
theorem residue_square (C : Chart g) (a : SimplexCategory) :
    ((firstResidue C a).toRingHom.comp (ringProjection f C a 1).hom.toRingHom).comp
        (completedReduction N k f C a) = towerAugmentation N k C a :=
  towerAugmentation_special N k C a f

/-- Paper: Complete (II.3.5.2.6), p. 188. The map from the augmented complex
to the first special row, viewed over Γ(U) by the specified first-order
isomorphism. This uses the given special comparison and row projection. -/
@[expose] def augmentationRow (C : Chart g) (a : SimplexCategory) :
    (totalDerivedExtensionScalars.{u, u, 0} (towerAugmentation N k C a)).functor.obj
      (completedComplex f N k C a) ⟶
        (totalDerivedExtensionScalars.{u, u, 0} (firstResidue C a).toRingHom).functor.obj
          (rowComplex f C a 1).obj :=
  scalarTranspose _ (scalarComp (residue_square N k f C a) (completedSpecial f N k C a)
    (scalarComp rfl (rowReduction f C a 1).hom
      ((totalDerivedExtensionScalars.{u, u, 0} (firstResidue C a).toRingHom).adjunction.unit.app _)))

/-- The augmentation recovers the first special row under the perfect tower
hypotheses. Identifying this row with de Rham cohomology is a separate step. -/
theorem augmentationRow_isIso (C : Chart g) (a : SimplexCategory)
    (hG : G.IsICrystalline) (hF : FiniteLevels (g := g) f) :
    IsIso (augmentationRow N k f C a) := by
  unfold augmentationRow
  exact triple_isIso (M := completedComplex f N k C a) (L := (specialComplex f C a).obj)
    (P := (rowComplex f C a 1).obj) (α := completedReduction N k f C a)
    (i := towerAugmentation N k C a) (f := completedSpecial f N k C a)
    (β := (ringProjection f C a 1).hom.toRingHom)
    (g := (rowReduction f C a 1).hom) (firstResidue C a).toRingHom
    (residue_square N k f C a) (completedSpecial_isBaseChange f N k C a hG)
    (rowReduction_isIso f C a (hF.isPerfect C a) (hF.transition C a) 1)

end Applications

section SiteObjects

open Opposite ADIV.CompletionBridge

local notation "Site" => EtaleChart g N k
local notation "O" => crystalCoefficientRings g N k

/-- Pull the finite coefficients back to an affine étale object of the site. -/
@[expose] def etalePull (Z : Site) (m : ℕ+) :
    truncation N k Z.index.1.1 Z.index.1.2.len m (OrderDual.ofDual Z.index.2) →+*
      (O).obj (op (Z, m)) :=
  Ideal.quotientMap ((G.I ^ m.val).map (EtaleChart.scalars N k Z))
    (Spec.preimage Z.W.hom).hom (by
      exact Ideal.map_le_iff_le_comap.mp
        (Ideal.map_map (algebraMap A ((levelFunctor g N k).obj Z.index))
          (Spec.preimage Z.W.hom).hom).le)

private theorem pull_square {Z Z₁ : Site} (t : Z₁ ⟶ Z) :
    Spec.preimage Z.W.hom ≫ t.pullback =
      CommRingCat.ofHom ((levelFunctor g N k).map t.indices).hom.toRingHom ≫
        Spec.preimage Z₁.W.hom := by
  apply Spec.map_injective
  erw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, Spec.map_preimage]
  exact t.w

/-- The site restriction on coefficients extends the finite substitution,
including simultaneous changes of adic and factorial order. -/
theorem etalePull_map {Z Z₁ : Site} {m n : ℕ+} (t : Z₁ ⟶ Z) (h : n ≤ m) :
    ((O).map (Quiver.Hom.op (X := (Z₁, n)) (Y := (Z, m)) (t, homOfLE h))).hom.comp
        (etalePull N k Z m) =
      (etalePull N k Z₁ n).comp
        (finiteMap N k t.indices.1.1 t.indices.1.2 h (leOfHom t.indices.2)) := by
  refine RingHom.ext fun x => ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective
    (I := (G.I ^ m.val).map (algebraMap A ((levelFunctor g N k).obj Z.index))) x
  exact congrArg (Ideal.Quotient.mk ((G.I ^ n.val).map (EtaleChart.scalars N k Z₁)))
    (ConcreteCategory.congr_hom (pull_square N k t) y)

variable [Smooth g]

/-- The map from the completed chart ring to the actual coefficient of the
site object at precision m. -/
@[expose] def siteProjection (Z : Site) (m : ℕ+) :
    completedBaseRing N k Z.index.1.1 Z.index.1.2 →+* (O).obj (op (Z, m)) :=
  (etalePull N k Z m).comp
    (finiteProjection N k Z.index.1.1 Z.index.1.2 m (OrderDual.ofDual Z.index.2))

/-- The square over any morphism of the site with its change of coefficients. -/
theorem site_square {i j : (Site × ℕ+)ᵒᵖ} (t : i ⟶ j) :
    ((O).map t).hom.comp (siteProjection N k i.unop.1 i.unop.2) =
      (siteProjection N k j.unop.1 j.unop.2).comp
        (completedBaseMap N k t.unop.1.indices.1.1 t.unop.1.indices.1.2) := by
  have e : ((O).map t).hom.comp (etalePull N k i.unop.1 i.unop.2) =
      (etalePull N k j.unop.1 j.unop.2).comp
        (finiteMap N k t.unop.1.indices.1.1 t.unop.1.indices.1.2 (leOfHom t.unop.2)
          (leOfHom t.unop.1.indices.2)) := etalePull_map N k t.unop.1 (leOfHom t.unop.2)
  refine RingHom.ext fun x => ?_
  exact (RingHom.congr_fun e (finiteProjection N k i.unop.1.index.1.1 i.unop.1.index.1.2
    i.unop.2 (OrderDual.ofDual i.unop.1.index.2) x)).trans
      (congrArg (etalePull N k j.unop.1 j.unop.2) (RingHom.congr_fun
        (finiteProjection_map N k t.unop.1.indices.1.1 t.unop.1.indices.1.2 (leOfHom t.unop.2)
          (leOfHom t.unop.1.indices.2)) x))

variable [Smooth f]

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The derived extensions on
affine étale objects are perfect at every precision, and their comparisons
are invertible along every site arrow. This is the objectwise assertion. -/
theorem site_cartesian (hG : G.IsICrystalline) (hF : FiniteLevels (g := g) f) :
    (∀ (Z : Site) (m : ℕ+), StacksDraft.Perfect.IsPerfect
      ((totalDerivedExtensionScalars.{u, u, 0} (siteProjection N k Z m)).functor.obj
        (completedComplex f N k Z.index.1.1 Z.index.1.2))) ∧
    ∀ {i j : (Site × ℕ+)ᵒᵖ} (t : i ⟶ j),
      IsIso (comparison N k f t.unop.1.indices.1.1 t.unop.1.indices.1.2 (site_square N k t)) :=
  ⟨fun _ _ => extension_perfect N k f _ hG hF, fun {_ _} t =>
    comparison_isIso N k f _ _ (site_square N k t) hG hF⟩

end SiteObjects

end Masullo.PartII.Chapter3.EtaleMixed.CoefficientIdentification
