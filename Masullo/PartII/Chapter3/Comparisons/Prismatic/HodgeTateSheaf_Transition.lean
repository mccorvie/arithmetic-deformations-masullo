module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateSheaf
import StacksFrontier.Topology.Sheaves.Cohomology.ExtensionByZero.DerivedAdjunction
import StacksFrontier.CategoryTheory.Sites.Cohomology.ChaoticSite.DerivedChangeOfCoefficients
import StacksFrontier.CategoryTheory.Localization.NatTransMapDerivedCategory

/-!
# Transitions between reductions of prismatic sections

Complete, Theorem II.3.8.3.1, p. 209 (TeX 17346-17355).
BS, *Prisms and prismatic cohomology*, arXiv:1905.08229v4, Construction 4.9.

For ring maps `R → S → T`, `diagramTransition` is the map `S ⊗ᴸ K → T ⊗ᴸ K` of derived diagrams of
`S`-modules. It is the only map compatible with the reduction maps from `K`, and it becomes an
isomorphism after extension of scalars to `T`. `diagramTransition_eval` shows that its value at
every index is the corresponding map of complexes of modules.

For the prismatic sections of the étale charts this gives the transitions `B / I ^ n → B / I ^ m`
and `B / I ^ n → B / I`, on derived presheaves and on the associated complexes of étale sheaves.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.HodgeTate

open CategoryTheory CategoryTheory.Limits Opposite DerivedCategory DiagramExtension
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)

universe u
attribute [local instance] HasDerivedCategory.standard

section Square
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [HasDerivedCategory D]

private theorem compIso_app_Q (T : A ⥤ B) (R : B ⥤ D)
    [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    (K : CochainComplex A ℤ) :
    (Functor.mapDerivedCategoryCompIso T R).hom.app (DerivedCategory.Q.obj K) =
      R.mapDerivedCategory.map (T.mapDerivedCategoryFactors.hom.app K) ≫
        R.mapDerivedCategoryFactors.hom.app ((T.mapHomologicalComplex (.up ℤ)).obj K) ≫
        (T ⋙ R).mapDerivedCategoryFactors.inv.app K := by
  have hi : (Functor.mapHomologicalComplexCompIso (Iso.refl (T ⋙ R)) (.up ℤ)).hom.app K =
      𝟙 _ := by
    ext n : 1
    rfl
  rw [Functor.mapDerivedCategoryCompIso_hom_app_Q_obj]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ((congrArg (· ≫ _)
    ((congrArg DerivedCategory.Q.map hi).trans (DerivedCategory.Q.map_id _))).trans
      (Category.id_comp _)))

private theorem compIso_inv_app_Q (T : A ⥤ B) (R : B ⥤ D)
    [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    (K : CochainComplex A ℤ) :
    (Functor.mapDerivedCategoryCompIso T R).inv.app (DerivedCategory.Q.obj K) =
      (T ⋙ R).mapDerivedCategoryFactors.hom.app K ≫
        R.mapDerivedCategoryFactors.inv.app ((T.mapHomologicalComplex (.up ℤ)).obj K) ≫
        R.mapDerivedCategory.map (T.mapDerivedCategoryFactors.inv.app K) := by
  rw [← cancel_epi ((Functor.mapDerivedCategoryCompIso T R).hom.app (DerivedCategory.Q.obj K)),
    Iso.hom_inv_id_app, compIso_app_Q]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc]
  erw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
  rfl

private theorem square_app_Q {T : A ⥤ B} {R : B ⥤ D} {L : A ⥤ C} {S : C ⥤ D}
    [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [S.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
    (a : T ⋙ R ⟶ L ⋙ S) (K : CochainComplex A ℤ) :
    (square a).app (DerivedCategory.Q.obj K) =
      R.mapDerivedCategory.map (T.mapDerivedCategoryFactors.hom.app K) ≫
        R.mapDerivedCategoryFactors.hom.app ((T.mapHomologicalComplex (.up ℤ)).obj K) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex a (.up ℤ)).app K) ≫
        S.mapDerivedCategoryFactors.inv.app ((L.mapHomologicalComplex (.up ℤ)).obj K) ≫
        S.mapDerivedCategory.map (L.mapDerivedCategoryFactors.inv.app K) := by
  unfold square
  rw [NatTrans.comp_app, NatTrans.comp_app, compIso_app_Q, compIso_inv_app_Q,
    NatTrans.mapDerivedCategory_app_Q_obj]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]

/-- A square on a map given by a chain map into a termwise value. -/
private theorem square_chain {T : A ⥤ B} {R : B ⥤ D} {L : A ⥤ C} {S : C ⥤ D}
    [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    [S.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]
    (a : T ⋙ R ⟶ L ⋙ S) (K : CochainComplex A ℤ) {N : CochainComplex B ℤ}
    (u : N ⟶ (T.mapHomologicalComplex (.up ℤ)).obj K) :
    R.mapDerivedCategory.map (DerivedCategory.Q.map u ≫ T.mapDerivedCategoryFactors.inv.app K) ≫
        (square a).app (DerivedCategory.Q.obj K) =
      R.mapDerivedCategoryFactors.hom.app N ≫
        DerivedCategory.Q.map ((R.mapHomologicalComplex (.up ℤ)).map u ≫
          (NatTrans.mapHomologicalComplex a (.up ℤ)).app K) ≫
        S.mapDerivedCategoryFactors.inv.app ((L.mapHomologicalComplex (.up ℤ)).obj K) ≫
        S.mapDerivedCategory.map (L.mapDerivedCategoryFactors.inv.app K) := by
  have n := R.mapDerivedCategoryFactors.hom.naturality u
  dsimp only [Functor.comp_obj, Functor.comp_map] at n
  rw [square_app_Q, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    Category.assoc, Category.assoc, ← reassoc_of% n]
  erw [← Functor.map_comp_assoc R.mapDerivedCategory (T.mapDerivedCategoryFactors.inv.app K),
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]

/-- The derived form of an isomorphism between a composite of exact functors and a third one. -/
@[expose] def derivedComp {T : A ⥤ B} {R : B ⥤ D} {U : A ⥤ D}
    [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U] (c : T ⋙ R ≅ U) :
    T.mapDerivedCategory ⋙ R.mapDerivedCategory ≅ U.mapDerivedCategory :=
  Functor.mapDerivedCategoryCompIso T R ≪≫ natIsoMapDerivedCategory c

private theorem derivedComp_inv_Q {T : A ⥤ B} {R : B ⥤ D} {U : A ⥤ D}
    [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U] (c : T ⋙ R ≅ U)
    (K : CochainComplex A ℤ) :
    (derivedComp c).inv.app (DerivedCategory.Q.obj K) =
      U.mapDerivedCategoryFactors.hom.app K ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex c.inv (.up ℤ)).app K) ≫
        R.mapDerivedCategoryFactors.inv.app ((T.mapHomologicalComplex (.up ℤ)).obj K) ≫
        R.mapDerivedCategory.map (T.mapDerivedCategoryFactors.inv.app K) := by
  change (NatTrans.mapDerivedCategory c.inv).app _ ≫
    (Functor.mapDerivedCategoryCompIso T R).inv.app _ = _
  rw [compIso_inv_app_Q, NatTrans.mapDerivedCategory_app_Q_obj]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
end Square

section Assemble
variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D]

private theorem cancel_two (F : C₁ ⥤ D) {X Y : C₁} {Z W : D} (t : X ≅ Y) (f : F.obj Y ≅ Z)
    (z : Z ⟶ W) : f.inv ≫ F.map t.inv ≫ F.map t.hom ≫ f.hom ≫ z = z := by
  rw [← F.map_comp_assoc, t.inv_hom_id, F.map_id, Category.id_comp, f.inv_hom_id_assoc]

private theorem assemble (G : C₁ ⥤ D) (R : C₂ ⥤ D) {X₀ X₁ X₂ X₃ X₄ : C₁} {Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ : C₂}
    {Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ : D} {u₁ : X₀ ⟶ X₁} {u₂ : X₁ ⟶ X₂} {u₃ : X₂ ⟶ X₃} {u₄ : X₃ ⟶ X₄}
    {b : G.obj X₄ ⟶ R.obj Z₃} {b' : G.obj X₃ ⟶ R.obj Z₂} {v : Z₂ ⟶ Z₃} {a : Z₃ ⟶ Z₆}
    {g : G.obj X₁ ⟶ Y₁} {k : Y₁ ⟶ Y₂} {r : Y₂ ⟶ R.obj Z₁} {w : Z₁ ⟶ Z₂}
    {q : Z₁ ⟶ Z₄} {t₁ : Z₄ ⟶ Z₅} {t₂ : Z₅ ⟶ Z₆} {q' : Y₂ ⟶ Y₃} {r' : Y₃ ⟶ R.obj Z₄}
    {e : Y₁ ⟶ Y₄} {f : Y₄ ⟶ Y₅} {m : Y₅ ⟶ Y₆} {c : Y₆ ⟶ R.obj Z₆} {c' : Y₅ ⟶ R.obj Z₅}
    {x : Y₄ ⟶ Y₃} (h₁ : G.map u₄ ≫ b = b' ≫ R.map v)
    (h₂ : G.map (u₂ ≫ u₃) ≫ b' = g ≫ k ≫ r ≫ R.map w) (h₃ : w ≫ v ≫ a = q ≫ t₁ ≫ t₂)
    (h₄ : r ≫ R.map q = q' ≫ r') (h₅ : m ≫ c = c' ≫ R.map t₂)
    (h₆ : f ≫ c' = x ≫ r' ≫ R.map t₁) (h₇ : k ≫ q' = e ≫ x) :
    G.map (u₁ ≫ u₂ ≫ u₃ ≫ u₄) ≫ b ≫ R.map a = (G.map u₁ ≫ g ≫ e ≫ f ≫ m) ≫ c := by
  have e₁ : G.map (u₁ ≫ u₂ ≫ u₃ ≫ u₄) ≫ b ≫ R.map a =
      G.map u₁ ≫ (G.map (u₂ ≫ u₃) ≫ b') ≫ R.map v ≫ R.map a := by
    rw [Category.assoc, ← reassoc_of% h₁]
    simp only [Functor.map_comp, Category.assoc]
  have e₂ : R.map w ≫ R.map v ≫ R.map a = R.map q ≫ R.map t₁ ≫ R.map t₂ := by
    rw [← R.map_comp, ← R.map_comp, h₃, R.map_comp, R.map_comp]
  rw [e₁, h₂]
  simp only [Category.assoc]
  rw [e₂, reassoc_of% h₄, reassoc_of% h₇, h₅, reassoc_of% h₆]
end Assemble

section Cube
variable {A B C A' B' C' : Type*} [Category* A] [Category* B] [Category* C] [Category* A']
  [Category* B'] [Category* C'] [Abelian A] [Abelian B] [Abelian C] [Abelian A'] [Abelian B']
  [Abelian C'] {T : A ⥤ B} {R : B ⥤ C} {U : A ⥤ C} {T' : A' ⥤ B'} {R' : B' ⥤ C'} {U' : A' ⥤ C'}
  {E : A ⥤ A'} {F : B ⥤ B'} {G : C ⥤ C'}
  [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
  [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  [T'.Additive] [PreservesFiniteLimits T'] [PreservesFiniteColimits T']
  [R'.Additive] [PreservesFiniteLimits R'] [PreservesFiniteColimits R']
  [U'.Additive] [PreservesFiniteLimits U'] [PreservesFiniteColimits U']
  [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- Squares of exact functors compose, compatibly with chosen composites. -/
private theorem square_paste (c : T ⋙ R ≅ U) (c' : T' ⋙ R' ≅ U') (a : T ⋙ F ⟶ E ⋙ T')
    (b : R ⋙ G ⟶ F ⋙ R') (e : U ⋙ G ⟶ E ⋙ U')
    (h : ∀ M, G.map (c.inv.app M) ≫ b.app (T.obj M) ≫ R'.map (a.app M) =
      e.app M ≫ c'.inv.app (E.obj M)) (Y : DerivedCategory A) :
    G.mapDerivedCategory.map ((derivedComp c).inv.app Y) ≫
        (square b).app (T.mapDerivedCategory.obj Y) ≫
          R'.mapDerivedCategory.map ((square a).app Y) =
      (square e).app Y ≫ (derivedComp c').inv.app (E.mapDerivedCategory.obj Y) := by
  have key : Functor.whiskerRight (derivedComp c).inv G.mapDerivedCategory ≫
        (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft T.mapDerivedCategory (square b) ≫
        (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (square a) R'.mapDerivedCategory ≫
        (Functor.associator _ _ _).hom =
      square e ≫ Functor.whiskerLeft E.mapDerivedCategory (derivedComp c').inv := by
    refine Localization.natTrans_ext DerivedCategory.Q
      (HomologicalComplex.quasiIso A (.up ℤ)) fun K => ?_
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp, Category.comp_id]
    let TK := (T.mapHomologicalComplex (.up ℤ)).obj K
    let EK := (E.mapHomologicalComplex (.up ℤ)).obj K
    have h₁ := (square b).naturality (T.mapDerivedCategoryFactors.inv.app K)
    have h₂ := square_chain b TK ((NatTrans.mapHomologicalComplex c.inv (.up ℤ)).app K)
    have h₃ := square_app_Q a K
    have h₄ := R'.mapDerivedCategoryFactors.inv.naturality
      ((NatTrans.mapHomologicalComplex a (.up ℤ)).app K)
    have h₅ := (derivedComp c').inv.naturality (E.mapDerivedCategoryFactors.inv.app K)
    have hc : (G.mapHomologicalComplex (.up ℤ)).map
          ((NatTrans.mapHomologicalComplex c.inv (.up ℤ)).app K) ≫
          (NatTrans.mapHomologicalComplex b (.up ℤ)).app TK ≫
          (R'.mapHomologicalComplex (.up ℤ)).map
            ((NatTrans.mapHomologicalComplex a (.up ℤ)).app K) =
        (NatTrans.mapHomologicalComplex e (.up ℤ)).app K ≫
          (NatTrans.mapHomologicalComplex c'.inv (.up ℤ)).app EK := by
      ext n : 1
      exact h (K.X n)
    have h₆ : F.mapDerivedCategoryFactors.inv.app TK ≫
        F.mapDerivedCategory.map (T.mapDerivedCategoryFactors.inv.app K) ≫
          (square a).app (DerivedCategory.Q.obj K) =
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex a (.up ℤ)).app K) ≫
          T'.mapDerivedCategoryFactors.inv.app EK ≫
          T'.mapDerivedCategory.map (E.mapDerivedCategoryFactors.inv.app K) := by
      exact (congrArg (fun z => _ ≫ _ ≫ z) h₃).trans (cancel_two F.mapDerivedCategory
        (T.mapDerivedCategoryFactors.app K) (F.mapDerivedCategoryFactors.app TK) _)
    have h₇ : U'.mapDerivedCategoryFactors.inv.app EK ≫
        (derivedComp c').inv.app (DerivedCategory.Q.obj EK) =
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex c'.inv (.up ℤ)).app EK) ≫
          R'.mapDerivedCategoryFactors.inv.app ((T'.mapHomologicalComplex (.up ℤ)).obj EK) ≫
          R'.mapDerivedCategory.map (T'.mapDerivedCategoryFactors.inv.app EK) :=
      (congrArg (_ ≫ ·) (derivedComp_inv_Q c' EK)).trans (Iso.inv_hom_id_app_assoc _ _ _)
    have h₈ := (DerivedCategory.Q.map_comp _ _).symm.trans ((congrArg DerivedCategory.Q.map
      ((Category.assoc _ _ _).trans hc)).trans (DerivedCategory.Q.map_comp _ _))
    refine (congrArg (fun z => G.mapDerivedCategory.map z ≫ _) (derivedComp_inv_Q c K)).trans ?_
    refine Eq.trans ?_ (congrArg (· ≫ _) (square_app_Q e K)).symm
    exact assemble G.mapDerivedCategory R'.mapDerivedCategory h₁ h₂ h₆ h₄.symm h₅ h₇ h₈
  simpa using NatTrans.congr_app key Y
end Cube

section TransitionFormal
variable {C₀ C₁ C₂ : Type*} [Category* C₀] [Category* C₁] [Category* C₂]
  {L₁ : C₀ ⥤ C₁} {R₁ : C₁ ⥤ C₀} {L₂ : C₁ ⥤ C₂} {R₂ : C₂ ⥤ C₁} {L : C₀ ⥤ C₂} {R : C₂ ⥤ C₀}
  (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂) (a : L ⊣ R) (c : R₂ ⋙ R₁ ≅ R)

/-- The map between two extensions of scalars induced by a factorization of the ring map. It is
the transpose of the unit for the composite. -/
@[expose] def formalTransition (K : C₀) : L₁.obj K ⟶ R₂.obj (L.obj K) :=
  (a₁.homEquiv _ _).symm (a.unit.app K ≫ c.inv.app (L.obj K))

/-- The transition is the only map compatible with the units. -/
theorem formalTransition_unit (K : C₀) :
    a₁.unit.app K ≫ R₁.map (formalTransition a₁ a c K) = a.unit.app K ≫ c.inv.app (L.obj K) :=
  (a₁.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)

theorem formalTransition_unique (K : C₀) (f : L₁.obj K ⟶ R₂.obj (L.obj K))
    (h : a₁.unit.app K ≫ R₁.map f = a.unit.app K ≫ c.inv.app (L.obj K)) :
    f = formalTransition a₁ a c K := by
  apply (a₁.homEquiv _ _).injective
  rw [a₁.homEquiv_unit, h]
  exact (Equiv.apply_symm_apply _ _).symm

theorem formalTransition_natural {K K' : C₀} (f : K ⟶ K') :
    L₁.map f ≫ formalTransition a₁ a c K' = formalTransition a₁ a c K ≫ R₂.map (L.map f) := by
  unfold formalTransition
  rw [← a₁.homEquiv_naturality_left_symm, ← a₁.homEquiv_naturality_right_symm]
  refine congrArg _ ?_
  have h₁ := a.unit.naturality f
  have h₂ := c.inv.naturality (L.map f)
  dsimp only [Functor.id_map, Functor.id_obj, Functor.comp_map, Functor.comp_obj] at h₁ h₂
  rw [reassoc_of% h₁, h₂, Category.assoc]

/-- Extending scalars along the second map turns the transition into an isomorphism. -/
theorem formalTransition_isIso (K : C₀) :
    IsIso ((a₂.homEquiv _ _).symm (formalTransition a₁ a c K)) := by
  let b := (a₁.comp a₂).ofNatIsoRight c
  have h : (a₂.homEquiv _ _).symm (formalTransition a₁ a c K) =
      (Adjunction.leftAdjointUniq b a).hom.app K := by
    apply (b.homEquiv _ _).injective
    rw [Adjunction.homEquiv_leftAdjointUniq_hom_app]
    refine (Adjunction.homEquiv_ofNatIsoRight_apply _ _ _).trans ?_
    rw [Adjunction.comp_homEquiv]
    change a₁.homEquiv _ _ (a₂.homEquiv _ _ ((a₂.homEquiv _ _).symm _)) ≫ c.hom.app _ = _
    rw [Equiv.apply_symm_apply]
    refine (congrArg (· ≫ _) (Equiv.apply_symm_apply _ _)).trans ?_
    rw [Category.assoc, Iso.inv_hom_id_app]
    exact Category.comp_id _
  rw [h]
  infer_instance

variable {D₀ D₁ D₂ : Type*} [Category* D₀] [Category* D₁] [Category* D₂]
  {M₁ : D₀ ⥤ D₁} {S₁ : D₁ ⥤ D₀} {S₂ : D₂ ⥤ D₁} {M : D₀ ⥤ D₂} {S : D₂ ⥤ D₀}
  (b₁ : M₁ ⊣ S₁) (b : M ⊣ S) (d : S₂ ⋙ S₁ ≅ S)
  {G₀ : C₀ ⥤ D₀} {G₁ : C₁ ⥤ D₁} {G₂ : C₂ ⥤ D₂}
  (x₁ : R₁ ⋙ G₀ ⟶ G₁ ⋙ S₁) (x₂ : R₂ ⋙ G₁ ⟶ G₂ ⋙ S₂) (x : R ⋙ G₀ ⟶ G₂ ⋙ S)

/-- Transitions are compatible with evaluation if the squares of right adjoints are. -/
private theorem formalTransition_eval
    (h : ∀ Y, G₀.map (c.inv.app Y) ≫ x₁.app (R₂.obj Y) ≫ S₁.map (x₂.app Y) =
      x.app Y ≫ d.inv.app (G₂.obj Y)) (K : C₀) :
    ((mateEquiv a₁ b₁).symm x₁).app K ≫ G₁.map (formalTransition a₁ a c K) ≫ x₂.app (L.obj K) =
      formalTransition b₁ b d (G₀.obj K) ≫ S₂.map (((mateEquiv a b).symm x).app K) := by
  have h₁ := mate_transpose a₁ b₁ x₁ (a.unit.app K ≫ c.inv.app (L.obj K))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  refine (b₁.homEquiv_naturality_right_symm _ _).symm.trans ?_
  refine Eq.trans ?_ (b₁.homEquiv_naturality_right_symm _ _)
  refine congrArg _ ?_
  have h₂ := unit_mateEquiv_symm a b x K
  have h₃ := d.inv.naturality (((mateEquiv a b).symm x).app K)
  dsimp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] at h₂ h₃
  rw [G₀.map_comp, Category.assoc, Category.assoc, Category.assoc, h (L.obj K), ← h₃,
    reassoc_of% h₂]
end TransitionFormal

section Coefficients
variable {D₀ : Type (u+1)} [SmallCategory D₀] {R S T : Type u} [CommRing R] [CommRing S]
  [CommRing T] (σ : R →+* S) (τ : S →+* T) (ρ : R →+* T)

/-- Restriction of scalars on modules along a composite of ring maps. -/
@[expose] def moduleComp (h : ρ = τ.comp σ) :
    (ModuleCat.restrictScalars.{u+1} τ).mapDerivedCategory ⋙
    (ModuleCat.restrictScalars.{u+1} σ).mapDerivedCategory ≅
      (ModuleCat.restrictScalars.{u+1} ρ).mapDerivedCategory :=
  derivedComp (ModuleCat.restrictScalarsComp' σ τ ρ h).symm

/-- Restriction of scalars on diagrams of modules along a composite of ring maps. -/
@[expose] def diagramComp (h : ρ = τ.comp σ) :
    (resDiagFunctor (D₀ := D₀) τ).mapDerivedCategory ⋙
    (resDiagFunctor (D₀ := D₀) σ).mapDerivedCategory ≅
      (resDiagFunctor (D₀ := D₀) ρ).mapDerivedCategory :=
  derivedComp (T := resDiagFunctor (D₀ := D₀) τ) (R := resDiagFunctor (D₀ := D₀) σ)
    (U := resDiagFunctor (D₀ := D₀) ρ) ((Functor.whiskeringRight D₀ _ _).mapIso
      (ModuleCat.restrictScalarsComp' σ τ ρ h).symm)

/-- The map `S ⊗ᴸ K → T ⊗ᴸ K` for a complex of modules `K` over `R`. -/
@[expose] def moduleTransition (h : ρ = τ.comp σ) (K : DerivedCategory (ModuleCat.{u+1} R)) :
    (totalDerivedExtensionScalars.{u,u,u+1} σ).functor.obj K ⟶
      (ModuleCat.restrictScalars.{u+1} τ).mapDerivedCategory.obj
        ((totalDerivedExtensionScalars.{u,u,u+1} ρ).functor.obj K) :=
  formalTransition (totalDerivedExtensionScalars.{u,u,u+1} σ).adjunction
    (totalDerivedExtensionScalars.{u,u,u+1} ρ).adjunction (moduleComp σ τ ρ h) K

/-- The map `S ⊗ᴸ K → T ⊗ᴸ K` for a derived diagram `K` of modules over `R`. -/
@[expose] def diagramTransition (h : ρ = τ.comp σ) (K : DerivedCategory (D₀ ⥤ ModuleCat.{u+1} R)) :
    (extDiagram D₀ σ).obj K ⟶
      (resDiagFunctor (D₀ := D₀) τ).mapDerivedCategory.obj ((extDiagram D₀ ρ).obj K) :=
  formalTransition (extDiagramAdj D₀ σ) (extDiagramAdj D₀ ρ) (diagramComp σ τ ρ h) K

/-- The values of the transition of diagrams are the transitions of the values. -/
theorem diagramTransition_eval (h : ρ = τ.comp σ)
    (K : DerivedCategory (D₀ ⥤ ModuleCat.{u+1} R)) (i : D₀) :
    (extEval D₀ σ i).app K ≫ (evalDerived i).map (diagramTransition σ τ ρ h K) ≫
        (evalSquare D₀ τ i).app ((extDiagram D₀ ρ).obj K) =
      moduleTransition σ τ ρ h ((evalDerived i).obj K) ≫
        (ModuleCat.restrictScalars.{u+1} τ).mapDerivedCategory.map ((extEval D₀ ρ i).app K) := by
  refine formalTransition_eval (extDiagramAdj D₀ σ) (extDiagramAdj D₀ ρ) (diagramComp σ τ ρ h)
    (totalDerivedExtensionScalars.{u,u,u+1} σ).adjunction
    (totalDerivedExtensionScalars.{u,u,u+1} ρ).adjunction (moduleComp σ τ ρ h)
    (evalSquare D₀ σ i) (evalSquare D₀ τ i) (evalSquare D₀ ρ i) (fun Y => ?_) K
  exact square_paste (T := resDiagFunctor (D₀ := D₀) τ) (R := resDiagFunctor (D₀ := D₀) σ)
    (U := resDiagFunctor (D₀ := D₀) ρ) _ _ (evalResIso τ i).hom (evalResIso σ i).hom
    (evalResIso ρ i).hom (fun M => rfl) Y
end Coefficients

section Targets
variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l} (X : PadicFormalTarget P)
  {S T : Type u} [CommRing S] [CommRing T] (σ : P.obj.carrier →+* S) (τ : S →+* T)
  (ρ : P.obj.carrier →+* T)

/-- Paper: Theorem II.3.8.3.1, p. 209. The transition between two reductions of the prismatic
sections, as a map of derived presheaves over the first quotient. -/
@[expose] def reducedTransition (h : ρ = τ.comp σ) : reducedPresheaf X σ ⟶
    (resDiagFunctor (D₀ := (FormalEt X)ᵒᵖ) τ).mapDerivedCategory.obj (reducedPresheaf X ρ) :=
  diagramTransition σ τ ρ h (chartDiagram X)

/-- The transition is compatible with the two reduction maps. -/
theorem reducedTransition_unit (h : ρ = τ.comp σ) :
    reducedUnit X σ ≫ (resDiagFunctor (D₀ := (FormalEt X)ᵒᵖ) σ).mapDerivedCategory.map
        (reducedTransition X σ τ ρ h) =
      reducedUnit X ρ ≫ (diagramComp σ τ ρ h).inv.app (reducedPresheaf X ρ) :=
  formalTransition_unit _ _ _ _

/-- The transition identifies the second reduction with the derived extension of scalars of the
first one. -/
theorem reducedTransition_isIso (h : ρ = τ.comp σ) :
    IsIso (((extDiagramAdj (FormalEt X)ᵒᵖ τ).homEquiv _ _).symm (reducedTransition X σ τ ρ h)) :=
  formalTransition_isIso _ _ _ _ _

private theorem paste_transition {C C' : Type*} [Category* C] [Category* C'] (R : C' ⥤ C)
    {A B E F : C} {U V W : C'} (x : A ≅ B) (y : U ≅ V) {v : A ⟶ F} (z : U ⟶ W)
    {t : B ⟶ E} {q : E ⟶ R.obj V} {m : A ⟶ R.obj U} {m' : F ⟶ R.obj W}
    (h : x.hom ≫ t ≫ q = m ≫ R.map y.hom) (h' : m ≫ R.map z = v ≫ m') :
    t ≫ q ≫ R.map (y.inv ≫ z) = (x.inv ≫ v) ≫ m' := by
  rw [Category.assoc, ← h', ← cancel_epi x.hom, x.hom_inv_id_assoc, ← Category.assoc t,
    ← Category.assoc x.hom, h, Category.assoc, ← R.map_comp, y.hom_inv_id_assoc]

/-- Paper: Theorem II.3.8.3.1, p. 209. At every étale chart, the transition is the map
`S ⊗ᴸ RGammaDelta P V.obj → T ⊗ᴸ RGammaDelta P V.obj`. -/
theorem reducedTransition_at (h : ρ = τ.comp σ) (V : FormalEt X) :
    (evalDerived (op V)).map (reducedTransition X σ τ ρ h) ≫
        (evalSquare (FormalEt X)ᵒᵖ τ (op V)).app (reducedPresheaf X ρ) ≫
          (ModuleCat.restrictScalars.{u+1} τ).mapDerivedCategory.map (reducedAt X ρ V).hom =
      (reducedAt X σ V).hom ≫ moduleTransition σ τ ρ h (RGammaDelta P V.obj) := by
  have hi := extEval_isIso (FormalEt X)ᵒᵖ σ (op V)
  have hj := extEval_isIso (FormalEt X)ᵒᵖ ρ (op V)
  exact paste_transition (ModuleCat.restrictScalars.{u+1} τ).mapDerivedCategory
    (asIso ((extEval (FormalEt X)ᵒᵖ σ (op V)).app (chartDiagram X)))
    (asIso ((extEval (FormalEt X)ᵒᵖ ρ (op V)).app (chartDiagram X))) _
    (diagramTransition_eval σ τ ρ h (chartDiagram X) (op V))
    (formalTransition_natural (totalDerivedExtensionScalars.{u,u,u+1} σ).adjunction
      (totalDerivedExtensionScalars.{u,u,u+1} ρ).adjunction (moduleComp σ τ ρ h)
      (sectionDiagramAt P (forgetEt X).op (op V)).hom).symm

/-- Paper: Theorem II.3.8.3.1, p. 209. The transition `B / I ^ n → B / I ^ m` for `m ≤ n` on the
reductions of the prismatic sections. -/
@[expose] def thickenedTransition {m n : ℕ} (hmn : m ≤ n) : thickenedPresheaf X n ⟶
    (resDiagFunctor (D₀ := (FormalEt X)ᵒᵖ)
      (Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := P.obj.prism.ideal)
        hmn))).mapDerivedCategory.obj (thickenedPresheaf X m) :=
  reducedTransition X _ _ _ (Ideal.Quotient.factor_comp_mk _).symm

/-- Paper: Theorem II.3.8.3.1, p. 209. The transition `B / I ^ n → B / I` for `n ≠ 0`. For `n = 2`
it is the map from the first-order thickening to the Hodge-Tate presheaf. -/
@[expose] def thickenedToHodgeTate {n : ℕ} (hn : n ≠ 0) : thickenedPresheaf X n ⟶
    (resDiagFunctor (D₀ := (FormalEt X)ᵒᵖ) (Ideal.Quotient.factor
      (Ideal.pow_le_self (I := P.obj.prism.ideal) hn))).mapDerivedCategory.obj
        (hodgeTatePresheaf X) :=
  reducedTransition X _ _ _ (Ideal.Quotient.factor_comp_mk _).symm

/-- The Hodge-Tate presheaf is the derived reduction of each thickening. -/
theorem thickenedToHodgeTate_isIso {n : ℕ} (hn : n ≠ 0) :
    IsIso (((extDiagramAdj (FormalEt X)ᵒᵖ (Ideal.Quotient.factor
      (Ideal.pow_le_self (I := P.obj.prism.ideal) hn))).homEquiv _ _).symm
        (thickenedToHodgeTate X hn)) :=
  reducedTransition_isIso X _ _ _ _
end Targets

section SheafTransition
variable {D : Type (u+1)} [SmallCategory D] (J : GrothendieckTopology D)
  {S T : Type u} [CommRing S] [CommRing T] (τ : S →+* T)

/-- Restriction of scalars on sheaves of modules. -/
@[expose] def sheafRestrict : Sheaf J (ModuleCat.{u+1} T) ⥤ Sheaf J (ModuleCat.{u+1} S) :=
  sheafCompose J (ModuleCat.restrictScalars.{u+1} τ)

instance instSheafRestrictAdditive : (sheafRestrict J τ).Additive where
  map_add := by intros; rfl

instance instSheafRestrictLimits : PreservesFiniteLimits (sheafRestrict J τ) := by
  have : (sheafRestrict J τ).IsRightAdjoint :=
    (Sheaf.adjunction J (ModuleCat.extendRestrictScalarsAdj.{u+1,u,u} τ)).isRightAdjoint
  infer_instance

instance instSheafRestrictColimits : PreservesFiniteColimits (sheafRestrict J τ) := by
  have := (ModuleCat.restrictCoextendScalarsAdj.{u+1,u,u} τ).isRightAdjoint
  let t : Sheaf.composeAndSheafify J (ModuleCat.restrictScalars.{u+1} τ) ≅ sheafRestrict J τ :=
    Functor.isoWhiskerLeft (sheafRestrict J τ)
      (asIso (sheafificationAdjunction J (ModuleCat.{u+1} S)).counit)
  have := ((Sheaf.adjunction J
    (ModuleCat.restrictCoextendScalarsAdj.{u+1,u,u} τ)).ofNatIsoLeft t).isLeftAdjoint
  infer_instance

/-- Sheafification commutes with restriction of scalars. -/
@[expose] def sheafRestrictIso :
    resDiagFunctor (D₀ := Dᵒᵖ) τ ⋙ presheafToSheaf J (ModuleCat.{u+1} S) ≅
    presheafToSheaf J (ModuleCat.{u+1} T) ⋙ sheafRestrict J τ :=
  have := (ModuleCat.restrictCoextendScalarsAdj.{u+1,u,u} τ).isLeftAdjoint
  sheafComposeNatIso J (ModuleCat.restrictScalars.{u+1} τ) (sheafificationAdjunction J _)
    (sheafificationAdjunction J _)

variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l} (X : PadicFormalTarget P)
  (σ : P.obj.carrier →+* S) (ρ : P.obj.carrier →+* T)

/-- Paper: Theorem II.3.8.3.1, p. 209. The transition on the associated complexes of étale sheaves:
the sheafification of `reducedTransition`. -/
@[expose] def reducedSheafTransition (h : ρ = τ.comp σ) : reducedSheaf X σ ⟶
    (sheafRestrict (JEt X) τ).mapDerivedCategory.obj (reducedSheaf X ρ) :=
  (presheafToSheaf (JEt X) (ModuleCat.{u+1} S)).mapDerivedCategory.map
      (reducedTransition X σ τ ρ h) ≫
    (square (T := resDiagFunctor (D₀ := (FormalEt X)ᵒᵖ) τ)
      (R := presheafToSheaf (JEt X) (ModuleCat.{u+1} S))
      (L := presheafToSheaf (JEt X) (ModuleCat.{u+1} T)) (S := sheafRestrict (JEt X) τ)
      (sheafRestrictIso (JEt X) τ).hom).app (reducedPresheaf X ρ)

/-- Paper: Theorem II.3.8.3.1, p. 209. The map from the complex of sheaves over `B / I ^ n` to the
Hodge-Tate complex, for `n ≠ 0`. -/
@[expose] def thickenedSheafToHodgeTate {n : ℕ} (hn : n ≠ 0) : thickenedSheaf X n ⟶
    (sheafRestrict (JEt X) (Ideal.Quotient.factor
      (Ideal.pow_le_self (I := P.obj.prism.ideal) hn))).mapDerivedCategory.obj
        (hodgeTateSheaf X) :=
  reducedSheafTransition _ X _ _ (Ideal.Quotient.factor_comp_mk _).symm
end SheafTransition

end Masullo.Foundations.PrismaticSite.HodgeTate

end
end
