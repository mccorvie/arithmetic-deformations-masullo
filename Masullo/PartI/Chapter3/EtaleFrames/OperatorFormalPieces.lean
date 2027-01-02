module

public import Masullo.PartI.Chapter3.EtaleFrames.OperatorIntersections_Ring
public import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_FormalSections_Principal

/-!
# Formal opens of marked principal pieces

Paper: Complete I.3.5.3.1, pp. 102–103. The affine model has special fibre
inside the spectrum of the uncompleted tensor product. Reduction at a point
makes the completed function and its tensor representative agree there.
Localization identifies each marked chart with its principal formal open.
The resulting Čech intersections and restriction maps allow repeated labels
and empty opens. Only the pieces carry frames.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal

open CategoryTheory Opposite TopologicalSpace FormalLeg Analytification affineGeneric
open scoped NormedField Valued TensorProduct Simplicial

attribute [local instance] Cyclo.fieldC Cyclo.ultra Cyclo.complete Cyclo.closed
  Cyclo.extension Cyclo.nonunit Cyclo.adic

variable {p : Nat.Primes} [Fact p.val.Prime] (c : Cyclo p) [PeriodPair c]
variable {R S T : smoothZ.FullSubcategory}

local notation "O" => 𝒪[Cyclo.C c]
local notation "Raw" A:max => O ⊗[ℤ] CommRingCat.carrier
  (ObjectProperty.FullSubcategory.obj (A : smoothZ.FullSubcategory))
local notation "Space" A:max => formalSpace (Analytification.sp (algebraMap O (Raw A)))

section Completion

local notation "Model" A:max => CommAlgCat.carrier (Functor.obj (qTarget (QBase.period c)) A)

private theorem span_le_point (x : Space R) :
    Ideal.span {(p.val : Raw R)} ≤ x.val.asIdeal := by
  have hx := (formalFibre_iff c _ x.val).mp x.property
  change algebraMap O (Raw R) (p.val : O) ∈ x.val.asIdeal at hx
  rw [map_natCast] at hx
  exact (Ideal.span_singleton_le_iff_mem _).mpr hx

/-- Reduction of the completed model at a point of the special fibre. -/
def modelReduction (x : Space R) : Model R →+* (Raw R) ⧸ x.val.asIdeal :=
  (Ideal.Quotient.factor (span_le_point c x)).comp
    (AdicCompletion.evalOneₐ (Ideal.span {(p.val : Raw R)})).toRingHom

theorem modelReduction_apply (x : Space R) (a : Raw R) :
    modelReduction c x (modelTensor c R a) = Ideal.Quotient.mk x.val.asIdeal a := by rfl

/-- A formal point exists exactly when the period model is nonzero. -/
theorem formal_nonempty_iff (R : smoothZ.FullSubcategory) :
    Nonempty (Space R) ↔ Nontrivial (Model R) := by
  constructor
  · rintro ⟨x⟩
    have : Nontrivial ((Raw R) ⧸ x.val.asIdeal) :=
      Ideal.Quotient.nontrivial_iff.mpr x.val.isPrime.ne_top
    exact (modelReduction c x).domain_nontrivial
  · intro h
    have hp : Ideal.span {(p.val : Raw R)} ≠ ⊤ := by
      intro he
      have hq : Nontrivial (AdicCompletion (Ideal.span {(p.val : Raw R)}) (Raw R)) := h
      rw [he] at hq
      have : Subsingleton (AdicCompletion (⊤ : Ideal (Raw R)) (Raw R)) :=
        IsAdicComplete.subsingleton _ (AdicCompletion.isAdicComplete (Ideal.fg_top (Raw R)))
      exact (not_nontrivial_iff_subsingleton.mpr this) hq
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hp
    refine ⟨⟨⟨P, hP.isPrime⟩, (formalFibre_iff c _ _).mpr ?_⟩⟩
    change algebraMap O (Raw R) (p.val : O) ∈ P
    rw [map_natCast]
    exact hle (Ideal.mem_span_singleton_self _)

end Completion

local notation "pointMap" f:max => specialMapOf (smoothModelMap c f) (smoothModelMap_over c f)
local notation "pullOpen" f:max => formalOpenMap (smoothModelMap c f) (smoothModelMap_over c f)

section Localization

private theorem tensor_away {V A B : Type} [CommRing V] [CommRing A] [CommRing B]
    (a : A) [Algebra A B] [IsLocalization.Away a B]
    (u : V ⊗[ℤ] A →ₐ[V] V ⊗[ℤ] B)
    (hu : ∀ x, u (1 ⊗ₜ[ℤ] x) = 1 ⊗ₜ[ℤ] algebraMap A B x) :
    letI := u.toAlgebra
    IsLocalization.Away ((1 : V) ⊗ₜ[ℤ] a) (V ⊗[ℤ] B) := by
  let _ := u.toAlgebra
  let _ : IsScalarTower V (V ⊗[ℤ] A) (V ⊗[ℤ] B) :=
    .of_algebraMap_eq fun v => (u.commutes v).symm
  have h := IsLocalization.tensorProduct_tensorProduct_right ℤ V (Submonoid.powers a) B
    (RingHom.ext hu)
  rw [Submonoid.map_powers, Algebra.TensorProduct.includeRight_apply] at h
  exact h

private theorem piece_localization (X : Piece R) :
    let _ : Algebra (Raw R) (Raw X.ring) :=
      ((qScalarExtension (QBase.period c)).map X.base).hom.toAlgebra
    IsLocalization.Away ((1 : O) ⊗ₜ[ℤ] X.a) (Raw X.ring) :=
  tensor_away (V := O) (B := Localization.Away X.a) X.a
    ((qScalarExtension (QBase.period c)).map X.base).hom (fun _ => rfl)

end Localization

namespace Piece

/-- The distinguished open of the smooth formal model for a marked chart. -/
@[expose] def formalOpen (X : Piece R) : Opens (Space R) :=
  principalOpen (algebraMap O (Raw R)) ((1 : O) ⊗ₜ[ℤ] X.a)

theorem formalEmbedding (X : Piece R) : Topology.IsEmbedding (pointMap X.base) := by
  let _ : Algebra (Raw R) (Raw X.ring) :=
      ((qScalarExtension (QBase.period c)).map X.base).hom.toAlgebra
  have : IsLocalization.Away ((1 : O) ⊗ₜ[ℤ] X.a) (Raw X.ring) := piece_localization c X
  have he := PrimeSpectrum.localization_away_isOpenEmbedding (Raw X.ring) ((1 : O) ⊗ₜ[ℤ] X.a)
  exact Topology.IsEmbedding.of_comp (pointMap X.base).continuous continuous_subtypeVal
    (he.toIsEmbedding.comp Topology.IsEmbedding.subtypeVal)

theorem formalRange (X : Piece R) :
    Set.range (pointMap X.base) = (X.formalOpen c : Set (Space R)) := by
  let _ : Algebra (Raw R) (Raw X.ring) :=
      ((qScalarExtension (QBase.period c)).map X.base).hom.toAlgebra
  have : IsLocalization.Away ((1 : O) ⊗ₜ[ℤ] X.a) (Raw X.ring) := piece_localization c X
  have hr := PrimeSpectrum.localization_away_comap_range (Raw X.ring) ((1 : O) ⊗ₜ[ℤ] X.a)
  ext x
  change _ ↔ (show PrimeSpectrum (Raw R) from x.val) ∈
    (PrimeSpectrum.basicOpen ((1 : O) ⊗ₜ[ℤ] X.a) : Set (PrimeSpectrum (Raw R)))
  rw [← hr]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.val, rfl⟩
  · rintro ⟨y, hy⟩
    change smoothModelMap c X.base y = x.val at hy
    refine ⟨⟨y, ?_⟩, Subtype.ext hy⟩
    erw [← smoothModelMap_over c X.base, AlgebraicGeometry.Scheme.Hom.comp_apply, hy]
    exact x.property

/-- The source of the restriction identifies with exactly the indicated open. -/
def formalHomeomorph (X : Piece R) : Space X.ring ≃ₜ X.formalOpen c :=
  (X.formalEmbedding c).toHomeomorph.trans (Homeomorph.setCongr (X.formalRange c))

theorem formalHomeomorph_apply (X : Piece R) (x : Space X.ring) :
    (X.formalHomeomorph c x).val = (pointMap X.base) x := by rfl

/-- The completed model function tests membership in the same principal open. -/
theorem mem_formalOpen (X : Piece R) (x : Space R) :
    x ∈ X.formalOpen c ↔ modelReduction c x (modelFunction c R X.a) ≠ 0 := by
  change _ ↔ modelReduction c x (modelTensor c R ((1 : O) ⊗ₜ[ℤ] X.a)) ≠ 0
  rw [modelReduction_apply, Ne, Ideal.Quotient.eq_zero_iff_mem]
  exact Iff.rfl

theorem formalOpen_eq_bot_iff (X : Piece R) :
    X.formalOpen c = ⊥ ↔ ¬Nontrivial ((qTarget (.period c)).obj X.ring) := by
  rw [← formal_nonempty_iff c X.ring]
  constructor
  · rintro h ⟨x⟩
    have hx : (pointMap X.base) x ∈ X.formalOpen c := (X.formalHomeomorph c x).property
    rw [h] at hx
    exact hx
  · intro h
    exact bot_unique fun x hx => (h ⟨(X.formalHomeomorph c).symm ⟨x, hx⟩⟩).elim

/-- The open in the opposite category used to evaluate formal presheaves. -/
@[expose] def formalObj (X : Piece R) : (FormalOpens (Space R))ᵒᵖ :=
  op ⟨X.formalOpen c⟩

theorem formalOpen_preimage (X : Piece R) (U : FormalOpens (Space R)) :
    ((pullOpen X.base).obj U).down =
      (Opens.map (TopCat.ofHom (X.formalHomeomorph c).toContinuousMap)).obj
        ((Opens.map (TopCat.ofHom (show C(X.formalOpen c, Space R) from
          ⟨Subtype.val, continuous_subtypeVal⟩))).obj U.down) := by
  ext x
  exact Iff.rfl

section Maps

private theorem point_comp (f : R ⟶ S) (g : S ⟶ T) (z : Space T) :
    (pointMap (f ≫ g)) z = (pointMap f) ((pointMap g) z) := by
  apply Subtype.ext
  change smoothModelMap c (f ≫ g) z.val = (smoothModelMap c g ≫ smoothModelMap c f) z.val
  have e : smoothModelMap c (f ≫ g) = smoothModelMap c g ≫ smoothModelMap c f := by
    erw [smoothModelMap, Functor.map_comp, smoothModelMap, smoothModelMap, ← sp_comp]
    rfl
  rw [e]

end Maps

/-- Identity on inverse images, on the opposite formal site. -/
theorem pull_id (U : (FormalOpens (Space R))ᵒᵖ) :
    (pullOpen (𝟙 R)).op.obj U = U := by
  apply unop_injective
  apply ULift.ext
  ext x
  have e : smoothModelMap c (𝟙 R) = 𝟙 _ := by
    erw [smoothModelMap, CategoryTheory.Functor.map_id]
    exact AlgebraicGeometry.Spec.map_id _
  have hx : (pointMap (𝟙 R)) x = x := Subtype.ext
    (congrArg (fun t => t x.val) e)
  change (pointMap (𝟙 R)) x ∈ U.unop.down ↔ x ∈ U.unop.down
  rw [hx]

/-- Compatibility of the inverse images with composition. -/
theorem pull_comp (f : R ⟶ S) (g : S ⟶ T) (U : (FormalOpens (Space R))ᵒᵖ) :
    (pullOpen (f ≫ g)).op.obj U = (pullOpen g).op.obj ((pullOpen f).op.obj U) := by
  apply unop_injective
  apply ULift.ext
  ext x
  change (pointMap (f ≫ g)) x ∈ U.unop.down ↔
    (pointMap f) ((pointMap g) x) ∈ U.unop.down
  rw [point_comp]

namespace Over

variable {X : Piece R} {Y : Piece S} {Z : Piece T} {f : R ⟶ S} {g : S ⟶ T}

theorem formalSquare (h : Over f X Y) (y : Space Y.ring) :
    (pointMap X.base) ((pointMap h.map) y) = (pointMap f) ((pointMap Y.base) y) := by
  rw [← point_comp, ← point_comp, h.square]

/-- Pullback of any evaluation object commutes with the localization square. -/
theorem pull_square (h : Over f X Y) (U : (FormalOpens (Space R))ᵒᵖ) :
    (pullOpen h.map).op.obj ((pullOpen X.base).op.obj U) =
      (pullOpen Y.base).op.obj ((pullOpen f).op.obj U) := by
  rw [← pull_comp, ← pull_comp, h.square]

theorem formal_le (h : Over f X Y) :
    Y.formalOpen c ≤ ((pullOpen f).obj ⟨X.formalOpen c⟩).down := by
  intro y hy
  obtain ⟨z, rfl⟩ := (show y ∈ Set.range (pointMap Y.base) by rw [Y.formalRange c]; exact hy)
  change (pointMap f) ((pointMap Y.base) z) ∈ (X.formalOpen c : Set _)
  rw [← X.formalRange c]
  exact ⟨(pointMap h.map) z, h.formalSquare c z⟩

/-- Restriction from the pulled back source open to the target open. -/
@[expose] def formalMap (h : Over f X Y) :
    (pullOpen f).op.obj (X.formalObj c) ⟶ Y.formalObj c :=
  (homOfLE (h.formal_le c) : (Y.formalObj c).unop ⟶
    (pullOpen f).obj (X.formalObj c).unop).op

theorem formalMap_id (X : Piece R) :
    X.ident.formalMap c = eqToHom (pull_id c (X.formalObj c)) :=
  Subsingleton.elim _ _

theorem formalMap_comp (h : Over f X Y) (k : Over g Y Z) :
    (h.comp k).formalMap c = eqToHom (pull_comp c f g (X.formalObj c)) ≫
      (pullOpen g).op.map (h.formalMap c) ≫ k.formalMap c :=
  Subsingleton.elim _ _

end Over

theorem formalOpen_meet (X Y : Piece R) :
    (X.meet Y).formalOpen c = X.formalOpen c ⊓ Y.formalOpen c := by
  have e : (1 : O) ⊗ₜ[ℤ] (X.meet Y).a =
      ((1 : O) ⊗ₜ[ℤ] X.a) * ((1 : O) ⊗ₜ[ℤ] Y.a) :=
    map_mul (Algebra.TensorProduct.includeRight (R := ℤ) (A := O)) X.a Y.a
  exact (congrArg (principalOpen (algebraMap O (Raw R))) e).trans (principalOpen_mul _ _)

/-- The common refinement is the intersection with the inverse image open. -/
theorem formalOpen_change (f : R ⟶ S) (X : Piece R) (Y : Piece S) :
    (change f X Y).formalOpen c =
      Y.formalOpen c ⊓ ((pullOpen f).obj ⟨X.formalOpen c⟩).down := by
  have e : (1 : O) ⊗ₜ[ℤ] (change f X Y).a =
      ((1 : O) ⊗ₜ[ℤ] Y.a) * ((1 : O) ⊗ₜ[ℤ] f.hom.hom X.a) := by
    rw [change_denominator]
    exact map_mul (Algebra.TensorProduct.includeRight (R := ℤ) (A := O)) _ _
  exact (congrArg (principalOpen (algebraMap O (Raw S))) e).trans (principalOpen_mul _ _)

end Piece

namespace Cover
variable (P : Cover R)

theorem formalOpen_inter (n : ℕ) (i : Fin (n + 1) → P.ι) :
    (P.inter n i).formalOpen c = ⨅ j, (P.piece (i j)).formalOpen c := by
  induction n with
  | zero =>
    change (P.piece (i 0)).formalOpen c = _
    exact le_antisymm (le_iInf fun j => by rw [Fin.eq_zero j]) (iInf_le _ 0)
  | succ n ih =>
    change ((P.piece (i 0)).meet (P.inter n (fun j => i j.succ))).formalOpen c = _
    rw [Piece.formalOpen_meet, ih]
    apply eq_of_forall_le_iff
    intro U
    rw [le_inf_iff, le_iInf_iff, le_iInf_iff]
    symm
    rw [Fin.forall_fin_succ]

theorem formalOpen_cover : (⨆ i, (P.piece i).formalOpen c) = ⊤ := by
  apply top_unique
  intro x _
  apply Opens.mem_iSup.mpr
  by_contra hn
  let u : R.obj →+* Raw R := Algebra.TensorProduct.includeRight.toRingHom
  have h : Ideal.span (Set.range fun i => (P.piece i).a) ≤ x.val.asIdeal.comap u := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact of_not_not fun hi => hn ⟨i, hi⟩
  rw [P.spans] at h
  exact (x.val.isPrime.comap u).ne_top (top_unique h)

end Cover

namespace Tuple.Factor

variable {X Y Z : Factor}

/-- The open for a labelled factor in the formal space of its base. -/
@[expose] def formalOpen (X : Factor) : Opens (Space (bases.obj X)) :=
  (openPiece X.label).formalOpen c

/-- Paper: Complete I.3.5.3.1, pp. 102–103. The factors of the Čech diagram
are actual intersections, with no distinctness condition on the labels. -/
theorem formalOpen_eq_iInf (X : Factor) :
    X.formalOpen c = ⨅ j, (X.index.1.cover.piece (X.label j)).formalOpen c :=
  X.index.1.cover.formalOpen_inter c _ X.label

/-- The singleton factors cover, including the empty family over the zero ring. -/
theorem formalOpen_cover (A : Atlas) :
    iSup (α := Opens (Space A.base))
      (fun i : A.cover.ι => formalOpen c ⟨(A, ⦋0⦌), fun _ => i⟩) = ⊤ :=
  A.cover.formalOpen_cover c

/-- The localization in the ring diagram represents the intersection. -/
def formalHomeomorph (X : Factor) : Space (rings.obj X) ≃ₜ X.formalOpen c :=
  (openPiece X.label).formalHomeomorph c

theorem formalHomeomorph_apply (X : Factor) (x : Space (rings.obj X)) :
    (X.formalHomeomorph c x).val = (pointMap (baseMap.app X)) x :=
  (openPiece X.label).formalHomeomorph_apply c x

/-- Empty intersections are retained and detected by the zero completed model. -/
theorem formalOpen_eq_bot_iff (X : Factor) :
    X.formalOpen c = ⊥ ↔ ¬Nontrivial ((qTarget (QBase.period c)).obj (rings.obj X)) :=
  (openPiece X.label).formalOpen_eq_bot_iff c

/-- The map between the localized formal spaces is the map on intersections
induced by the underlying change of cover and simplex. -/
theorem formalSquare (f : X ⟶ Y) (y : Space (rings.obj Y)) :
    (X.formalHomeomorph c ((pointMap (rings.map f)) y)).val =
      (pointMap (bases.map f)) (Y.formalHomeomorph c y).val := by
  rw [formalHomeomorph_apply, formalHomeomorph_apply]
  exact (selected f).formalSquare c y

/-- Comparison of inverse images on formal opens for a change of cover. -/
theorem pull_square (f : X ⟶ Y) (U : (FormalOpens (Space (bases.obj X)))ᵒᵖ) :
    (pullOpen (rings.map f)).op.obj ((pullOpen (baseMap.app X)).op.obj U) =
      (pullOpen (baseMap.app Y)).op.obj ((pullOpen (bases.map f)).op.obj U) :=
  (selected f).pull_square c U

theorem formal_le (f : X ⟶ Y) :
    Y.formalOpen c ≤ ((pullOpen (bases.map f)).obj ⟨X.formalOpen c⟩).down :=
  (selected f).formal_le c

/-- The factor as an evaluation object on the formal site. -/
@[expose] def formalObj (X : Factor) : (FormalOpens (Space (bases.obj X)))ᵒᵖ :=
  (openPiece X.label).formalObj c

/-- A change of labelled factors acts by restriction after inverse image. -/
@[expose] def formalMap (f : X ⟶ Y) :
    (pullOpen (bases.map f)).op.obj (X.formalObj c) ⟶ Y.formalObj c :=
  (selected f).formalMap c

theorem formalMap_id (X : Factor) :
    formalMap c (𝟙 X) = eqToHom (Piece.pull_id c (X.formalObj c)) :=
  Piece.Over.formalMap_id c (openPiece X.label)

theorem formalMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    formalMap c (f ≫ g) =
      eqToHom (Piece.pull_comp c (bases.map f) (bases.map g) (X.formalObj c)) ≫
        (pullOpen (bases.map g)).op.map (formalMap c f) ≫ formalMap c g :=
  (selected f).formalMap_comp c (selected g)

end Tuple.Factor

end Masullo.Foundations.PrismaticSite.AOmega.IntegralQPeriod.Principal
