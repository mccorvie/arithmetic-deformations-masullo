module

public import Masullo.PartII.Chapter2.ChangeOfEnvelopeSite_Cohomology
public import Masullo.PartII.Chapter2.ChangeOfEnvelopeSite_Rings

/-!
# Restriction along étale maps under an isomorphism of diagrams of rings

Complete, Part II, Corollary II.1.4.1.3, p. 147: "In either case the identifications are compatible
with substitutions and give the same site, crystals and comparison maps", for the restriction
`C_A^fac(X) → C_A^fac(Y)` along an étale map `Y → X` (`siteRestriction`, Theorem II.3.7.1.4, p.
205).

A presentation of an affine étale `U → Y` is also a presentation of `U → X`, with the same kernel.
The substitution which is the identity on the variables therefore compares the rings of the diagrams
formed with `D` and with `D / D[S-tors]` over `X` and over `Y` (`restrictSubstitution`). The
isomorphisms `tensorRestrict` and `reducedRestrict` are given by these substitutions. The
restriction of cohomology which they induce agrees with `siteRestriction`, by the general statement
`reindexRestriction_change`.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2.ChangeOfEnvelope

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Masullo.Foundations Masullo.PartII.Chapter3.EtaleRestriction
open Masullo.PartII.Chapter3.CompletedFunctoriality
open Masullo.ADIV.PrimewiseComparisonUncompleted
open DerivedCategory.Plus (Q)

attribute [local instance] HasDerivedCategory.standard

universe u

variable {A : Type u} [CommRing A]

/-! ### Restriction along a functor of indices -/

section Reindex

variable {I I' : Type (u + 1)} [Category.{u} I] [Category.{u} I'] [EssentiallySmall.{u} I]
  [EssentiallySmall.{u} I'] {D E : I ⥤ CommAlgCat.{u} A} {D' E' : I' ⥤ CommAlgCat.{u} A}
  (U : I' ⥤ I) (α : U ⋙ D ≅ D') (β : U ⋙ E ≅ E')

attribute [local instance] reindexCharts_isContinuous reindexCharts_isCocontinuous

/-- Restriction of the cohomology of the structure sheaf along a functor `U` of indices and an
isomorphism `D ∘ U ≅ D'` of diagrams of rings. -/
@[expose] def reindexRestriction : ChartSite.siteCohomology D ⟶ ChartSite.siteCohomology D' :=
  derivedRestriction (reindexCharts U α) (ChartSite.EtaleChart.topology D)
    (ChartSite.EtaleChart.topology D') (Q.map (complexReindex U α))

section Paste

variable {M : Type*} [Category* M]

private theorem paste_restriction {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ : M} {r : X₀ ⟶ X₁} {c' : X₁ ⟶ X₂}
    {p' : X₂ ⟶ X₃} {d' : X₁ ⟶ X₄} {m' : X₄ ⟶ X₃} {d : X₀ ⟶ X₅} {l : X₅ ⟶ X₆} {a : X₆ ⟶ X₄}
    {c : X₀ ⟶ X₇} {r₁ : X₇ ⟶ X₂} {p : X₇ ⟶ X₈} {l₁ : X₈ ⟶ X₉} {b : X₉ ⟶ X₃} {m : X₅ ⟶ X₈}
    {n : X₆ ⟶ X₉} (h₁ : d' ≫ m' = c' ≫ p') (h₂ : d ≫ l ≫ a = r ≫ d') (h₃ : d ≫ m = c ≫ p)
    (h₄ : p ≫ l₁ ≫ b = r₁ ≫ p') (h₅ : m ≫ l₁ = l ≫ n) (h₆ : a ≫ m' = n ≫ b) :
    (r ≫ c') ≫ p' = (c ≫ r₁) ≫ p' := by
  rw [Category.assoc, ← h₁, ← reassoc_of% h₂, h₆, Category.assoc, ← h₄, ← reassoc_of% h₃,
    reassoc_of% h₅]

end Paste

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. Restriction of the cohomology along a functor of
indices commutes with isomorphisms of the diagrams of rings. -/
theorem reindexRestriction_change (e : D ≅ E) (e' : D' ≅ E')
    (h : ∀ i, α.hom.app i ≫ e'.hom.app i = e.hom.app (U.obj i) ≫ β.hom.app i) :
    reindexRestriction U α ≫ (cohomologyIso e').hom =
      (cohomologyIso e).hom ≫ reindexRestriction U β := by
  refine (cancel_mono (precisionComparison E').hom).mp ?_
  have h₁ := precisionComparison_change e'
  have h₂ := precisionComparison_reindex U α
  have h₃ := precisionComparison_change e
  have h₄ := precisionComparison_reindex U β
  have h₅ := (limitPullback A U).naturality (zeroMap (𝟭 _) (levelModulesIso e).hom)
  refine paste_restriction h₁ h₂ h₃ h₄ h₅ ?_
  have hs := zeroMap_square (reindex A U) (𝟭 _) (𝟭 _) (reindex A U) (𝟙 (reindex A U))
    (levelsReindex U α) (levelModulesIso e').hom (levelModulesIso e).hom (levelsReindex U β)
    (by
      refine NatTrans.ext (funext fun i => ?_)
      have hi := congrArg (forget₂ (CommAlgCat.{u} A) (AlgCat.{u} A) ⋙
        forget₂ _ (ModuleCat.{u} A)).map (h i)
      refine ((forget₂ (CommAlgCat.{u} A) (AlgCat.{u} A) ⋙
        forget₂ _ (ModuleCat.{u} A)).map_comp _ _).symm.trans (hi.trans ?_)
      exact ((forget₂ (CommAlgCat.{u} A) (AlgCat.{u} A) ⋙
        forget₂ _ (ModuleCat.{u} A)).map_comp _ _).trans (Category.id_comp _).symm)
  have c : ∀ {X Y Z : CochainComplex.Plus (I' ⥤ ModuleCat.{u} A)} (x : X ⟶ Y) (y : Y ⟶ Z),
      (ChartSite.derivedLimit A I').map (Q.map (x ≫ y)) =
        (ChartSite.derivedLimit A I').map (Q.map x) ≫
          (ChartSite.derivedLimit A I').map (Q.map y) :=
    fun x y => (Q ⋙ ChartSite.derivedLimit A I').map_comp x y
  have h₀ : (NatTrans.mapCochainComplexPlus (𝟙 (reindex A U))).app
      (ChartSite.inDegreeZero (ChartSite.levelModules D)) = 𝟙 _ :=
    ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun _ => rfl)
  refine (c _ _).symm.trans (Eq.trans ?_ (c _ _))
  exact congrArg (fun z => (ChartSite.derivedLimit A I').map (Q.map z)) (hs.trans
    ((congrArg (· ≫ _) h₀).trans (Category.id_comp _)))

end Reindex

/-! ### Étale maps -/

section Etale

open ADIV.AllOrders

variable {G : Prism A} {X Y : Scheme.{u}} (π : Y ⟶ X) [Etale π]
  (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I)))

/-- The restriction along an étale map in Chapter 3 is the restriction along the functor of
indices. -/
theorem siteRestriction_eq (N : Normalized G) (k : Choice) :
    siteRestriction π f N k =
      reindexRestriction (restrictIndex π f) (levelFunctorIso N k π f) := by rfl

variable [Smooth f]

/-- The identity of the variables, as a substitution from a presentation of an affine étale
`U → Y → X` to the same presentation of `U → Y`. -/
@[expose] def restrictSubstitution (C : Chart (π ≫ f)) (a : ℕ) :
    Substitution (Basis.chartPresentation f ((restrictChart π f).obj C) a)
      (Basis.chartPresentation (π ≫ f) C a) where
  hom := MvPolynomial.rename id
  psi n hn x := (MvPolynomial.rename_id_apply _).trans
    (congrArg (polyPsi G _ n hn) (MvPolynomial.rename_id_apply x).symm)
  kernel := le_comap_rename_id (restrictChart_kernel π f C a).le

/-- The same identity substitution in the other direction. -/
@[expose] def extendSubstitution (C : Chart (π ≫ f)) (a : ℕ) :
    Substitution (Basis.chartPresentation (π ≫ f) C a)
      (Basis.chartPresentation f ((restrictChart π f).obj C) a) where
  hom := MvPolynomial.rename id
  psi n hn x := (MvPolynomial.rename_id_apply _).trans
    (congrArg (polyPsi G _ n hn) (MvPolynomial.rename_id_apply x).symm)
  kernel := le_comap_rename_id (restrictChart_kernel π f C a).ge

/-- The two identity substitutions are mutually inverse on the tensor products. -/
theorem restrict_extend (N : Normalized G) (C : Chart (π ≫ f)) (a : ℕ)
    (z : (Basis.chartPresentation (π ≫ f) C a).tensor N) :
    (restrictSubstitution π f C a).tensorMap N
      ((extendSubstitution π f C a).tensorMap N z) = z := by
  have h := tensorMap_eq_comp N (extendSubstitution π f C a) (restrictSubstitution π f C a)
    { hom := AlgHom.id A _, psi := fun _ _ _ => rfl, kernel := le_rfl }
    (AlgHom.ext fun x => ((MvPolynomial.rename_id_apply _).trans
      (MvPolynomial.rename_id_apply x)).symm) z
  exact h.symm.trans (tensorMap_eq_id N _ rfl z)

/-- The two identity substitutions are mutually inverse on the tensor products. -/
theorem extend_restrict (N : Normalized G) (C : Chart (π ≫ f)) (a : ℕ)
    (z : (Basis.chartPresentation f ((restrictChart π f).obj C) a).tensor N) :
    (extendSubstitution π f C a).tensorMap N
      ((restrictSubstitution π f C a).tensorMap N z) = z := by
  have h := tensorMap_eq_comp N (restrictSubstitution π f C a) (extendSubstitution π f C a)
    { hom := AlgHom.id A _, psi := fun _ _ _ => rfl, kernel := le_rfl }
    (AlgHom.ext fun x => ((MvPolynomial.rename_id_apply _).trans
      (MvPolynomial.rename_id_apply x)).symm) z
  exact h.symm.trans (tensorMap_eq_id N _ rfl z)

/-- The identity substitutions commute with the substitutions of the diagram. -/
theorem restrict_natural (N : Normalized G) {C C' : Chart (π ≫ f)} {a b : SimplexCategory}
    (g : C ⟶ C') (θ : a ⟶ b)
    (z : (Basis.chartPresentation f ((restrictChart π f).obj C) a.len).tensor N) :
    (restrictSubstitution π f C' b.len).tensorMap N
        ((Basis.chartSubst f ((restrictChart π f).map g) θ).tensorMap N z) =
      (Basis.chartSubst (π ≫ f) g θ).tensorMap N
        ((restrictSubstitution π f C a.len).tensorMap N z) := by
  let s := Basis.chartSubst f ((restrictChart π f).map g) θ
  let t := restrictSubstitution π f C' b.len
  let w : Substitution (Basis.chartPresentation f ((restrictChart π f).obj C) a.len)
      (Basis.chartPresentation (π ≫ f) C' b.len) :=
    { hom := t.hom.comp s.hom
      psi := fun n hn x => (congrArg t.hom (s.psi n hn x)).trans (t.psi n hn _)
      kernel := fun x hx => t.kernel (s.kernel hx) }
  refine (tensorMap_eq_comp N s t w rfl z).symm.trans
    (tensorMap_eq_comp N (restrictSubstitution π f C a.len) (Basis.chartSubst (π ≫ f) g θ) w
      (AlgHom.ext fun x => ?_) z)
  refine (MvPolynomial.rename_id_apply _).trans ?_
  exact congrArg (MvPolynomial.rename (Chart.substitute g θ))
    (MvPolynomial.rename_id_apply x).symm

variable (N : Normalized G)

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The diagram of the rings
`(D / D[S-tors]) / b_r M_r` of `Y` is the restriction of that of `X`, by the identity of the
variables. -/
@[expose] def reducedRestrict :
    restrictIndex π f ⋙ reducedLevels f N ≅ reducedLevels (π ≫ f) N :=
  NatIso.ofComponents (fun i =>
    { hom := reducedLevelMap N (restrictSubstitution π f i.1.1 i.1.2.len) le_rfl
      inv := reducedLevelMap N (extendSubstitution π f i.1.1 i.1.2.len) le_rfl
      hom_inv_id := by
        refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact congrArg (fun t => Ideal.Quotient.mk _ (ADIV.AllOrders.Presentation.reduce _ N t))
          (extend_restrict π f N i.1.1 i.1.2.len x)
      inv_hom_id := by
        refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact congrArg (fun t => Ideal.Quotient.mk _ (ADIV.AllOrders.Presentation.reduce _ N t))
          (restrict_extend π f N i.1.1 i.1.2.len x) })
    (fun {i j} g => by
      refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact congrArg (fun t => Ideal.Quotient.mk _ (ADIV.AllOrders.Presentation.reduce _ N t))
        (restrict_natural π f N g.1.1 g.1.2 x))

/-- Paper: Complete Corollary II.1.4.1.3, p. 147. The diagram of the rings `D / b_r M_r` of `Y` is
the restriction of that of `X`, by the identity of the variables. -/
@[expose] def tensorRestrict :
    restrictIndex π f ⋙ tensorLevels f N ≅ tensorLevels (π ≫ f) N :=
  NatIso.ofComponents (fun i =>
    { hom := tensorLevelMap N (restrictSubstitution π f i.1.1 i.1.2.len) le_rfl
      inv := tensorLevelMap N (extendSubstitution π f i.1.1 i.1.2.len) le_rfl
      hom_inv_id := by
        refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact congrArg (Ideal.Quotient.mk _) (extend_restrict π f N i.1.1 i.1.2.len x)
      inv_hom_id := by
        refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact congrArg (Ideal.Quotient.mk _) (restrict_extend π f N i.1.1 i.1.2.len x) })
    (fun {i j} g => by
      refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact congrArg (Ideal.Quotient.mk _) (restrict_natural π f N g.1.1 g.1.2 x))

/-- The isomorphism `reducedLevelsIso` commutes with the identifications of the diagrams of `X` and
of `Y`. -/
theorem reducedRestrict_levelsIso (i : Index (π ≫ f)) :
    (reducedRestrict π f N).hom.app i ≫ (reducedLevelsIso (π ≫ f) N).hom.app i =
      (reducedLevelsIso f N).hom.app ((restrictIndex π f).obj i) ≫
        (levelFunctorIso N .primePower π f).hom.app i := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact congrArg (Ideal.Quotient.mk _)
    ((restrictSubstitution π f i.1.1 i.1.2.len).tensorMul_map N x)

/-- The isomorphism `tensorLevelsIso` commutes with the identifications of the diagrams of `X` and
of `Y`. -/
theorem tensorRestrict_levelsIso (hs : G.Separated) (i : Index (π ≫ f)) :
    (tensorRestrict π f N).hom.app i ≫ (tensorLevelsIso (π ≫ f) N hs).hom.app i =
      (tensorLevelsIso f N hs).hom.app ((restrictIndex π f).obj i) ≫
        (levelFunctorIso N .primePower π f).hom.app i := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact congrArg (Ideal.Quotient.mk _)
    ((restrictSubstitution π f i.1.1 i.1.2.len).tensorMul_map N x)

end Etale

end Masullo.PartII.Chapter2.ChangeOfEnvelope
