module

public import Masullo.PartI.Chapter2.CrystallineSite.Scalars
import Masullo.PartI.Chapter2.CrystallineSite.Scalars_Imports

/-!
# The diagram of `ℋ`-algebras `B^a_{U,V,r}` on `(Label R × Δ) × ℕ+ᵒᵈ`

Complete §I.2.1.1–I.2.1.2, pp. 54–56. The index `i = (U, V, a, r)` is written as a pair `(U, V)` in
`Label R`, a degree `a` and a precision `r`, with arrows in the direction of the ring maps. This is the
shape of index category used by `Masullo.Foundations.ChartSite`. The transition maps in `r` are
surjective ("The quotient maps are surjective", p. 56).
-/

public section
noncomputable section
namespace Masullo.Complete.Crystals

open CategoryTheory Masullo.ADII Masullo.ADII.Affine Masullo.ADII.Site.ChartLabels Masullo.ADII.Hab
  Masullo.Foundations

local notation "S" => Polynomial ℤ

variable {C : Type} [SmallCategory C] (R : C ⥤ smoothRings.FullSubcategory)

/-- Paper: Complete §I.2.1.2, p. 56. The index `(U, V, a, r)` as a functor of `((U, V), a)` and `r`.
It is `indexFunctor` with `ℕ+ᵒᵈ` in place of `ℕ+ᵒᵖ`. -/
@[expose] def towerIndex : (Label R × SimplexCategory) × ℕ+ᵒᵈ ⥤ (Index R)ᵒᵖ :=
  (𝟭 (Label R × SimplexCategory)).prod (orderDualEquivalence ℕ+).functor ⋙ indexFunctor R

/-- The index `((U, V), a, r)`. -/
theorem towerIndex_obj (i : (Label R × SimplexCategory) × ℕ+ᵒᵈ) :
    (towerIndex R).obj i = Opposite.op ⟨⟨i.1.1, OrderDual.ofDual i.2⟩, i.1.2⟩ := by rfl

variable {R}

/-- The index `(U, V, a, r)` of the site as an object of `(Label R × Δ) × ℕ+ᵒᵈ`. -/
@[expose] def Index.toTower (X : Index R) : (Label R × SimplexCategory) × ℕ+ᵒᵈ :=
  ((X.chart.label, X.a), OrderDual.toDual X.chart.r)

/-- A morphism of indices, in the direction of the ring maps. -/
@[expose] def Index.toTowerMap {X Y : Index R} (f : X ⟶ Y) : Y.toTower ⟶ X.toTower :=
  ((f.chart.arrow, f.θ), homOfLE f.chart.precision)

/-- The morphism of indices underlying an arrow of `(Label R × Δ) × ℕ+ᵒᵈ`. -/
@[expose] def Index.ofTowerMap {X Y : Index R} (g : Y.toTower ⟶ X.toTower) : X ⟶ Y :=
  ⟨⟨g.1.1, leOfHom g.2⟩, g.1.2⟩

theorem Index.ofTowerMap_toTowerMap {X Y : Index R} (f : X ⟶ Y) :
    Index.ofTowerMap (Index.toTowerMap f) = f := by rfl

theorem Index.toTowerMap_ofTowerMap {X Y : Index R} (g : Y.toTower ⟶ X.toTower) :
    Index.toTowerMap (Index.ofTowerMap g) = g := by rfl

theorem Index.toTowerMap_id (X : Index R) : Index.toTowerMap (𝟙 X) = 𝟙 X.toTower := by rfl

theorem Index.toTowerMap_comp {X Y Z : Index R} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Index.toTowerMap (f ≫ g) = Index.toTowerMap g ≫ Index.toTowerMap f := by rfl

variable (R)

/-- Paper: Complete Definition I.2.1.1.1, p. 54, and §I.2.1.2, p. 56. The diagram
`((U, V), a, r) ↦ B^a_{U,V,r} = B^a_V / G_r B^a_V` of `ℋ`-algebras. -/
@[expose] def chartAlgebras : (Label R × SimplexCategory) × ℕ+ᵒᵈ ⥤ CommAlgCat.{0} Habiro :=
  towerIndex R ⋙ indexAlgebras R

variable {R}

/-- The value of the diagram at the index `X = (U, V, a, r)`. -/
theorem chartAlgebras_obj (X : Index R) : (chartAlgebras R).obj X.toTower = X.algebra := by rfl

/-- The map of the diagram at a morphism of indices is the substitution
`X_{b,v} ↦ X_{θ(b), u^*v}`. -/
theorem chartAlgebras_map_apply {X Y : Index R} (f : X ⟶ Y) (x : Y.ring) :
    ((chartAlgebras R).map (Index.toTowerMap f)).hom x = (Index.ringMap f).hom x := by rfl

/-- The structure map `ℋ → S/(a_r) → B^a_{U,V,r}` of the values of the diagram. -/
theorem chartAlgebras_algebraMap (X : Index R) :
    algebraMap Habiro ((chartAlgebras R).obj X.toTower) = X.scalar := by rfl

section Surjective

open ToricPresentation

private theorem qsite_labelMap_id (c : C) (V : generatingSets (R.obj c).obj)
    (h : ∀ x ∈ V.val, (R.map (𝟙 c)).hom.hom x ∈ V.val) (i : Fin V.val.card) :
    labelMap (R.map (𝟙 c)) V V h i = i := by
  have hx : (⟨(R.map (𝟙 c)).hom.hom (V.val.equivFin.symm i).val, h _ (V.val.equivFin.symm i).2⟩ :
      V.val) = V.val.equivFin.symm i := by
    refine Subtype.ext ?_
    change (R.map (𝟙 c)).hom.hom (V.val.equivFin.symm i).val = _
    rw [R.map_id]
    rfl
  exact (congrArg V.val.equivFin hx).trans (V.val.equivFin.apply_symm_apply i)

/-- A map of presentations which is the identity on the polynomial algebra acts as the identity on
the residues modulo `G_r`: it does so modulo every `H_n`, and `H_{3r} ⊂ G_r`. -/
private theorem qsite_fractionalMap_id {e : ℕ} {A : Type} [CommRing A] [Algebra S A]
    (U : ToricPresentation e A) (g : PresentationMap U.toAmbient U.J U.toAmbient U.J)
    (hg : g.toRingHom = RingHom.id _) (x : U.toAmbient.Bf U.J) (r : ℕ) :
    Ideal.Quotient.mk (U.fractional.G r) (fractionalMap g x) = Ideal.Quotient.mk _ x := by
  have he : g = PresentationMap.id U.toAmbient U.J := by
    cases g with
    | mk f h₁ h₂ =>
      have : f = TauCeti.PreLambdaHom.id _ := TauCeti.PreLambdaHom.ext fun y =>
        (RingHom.congr_fun hg y).trans (congrFun TauCeti.PreLambdaHom.coe_id y).symm
      subst this
      rfl
  subst he
  have h := habiroEnvelopeMap_apply (PresentationMap.id U.toAmbient U.J) x
  rw [habiroEnvelopeMap_id] at h
  have h3 : Ideal.Quotient.mk (U.fractional.H (3 * r)) x =
      Ideal.Quotient.mk (U.fractional.H (3 * r)) (fractionalMap _ x) :=
    congrArg (fun t : U.fractional.HSystem.limit => t.val (3 * r)) h
  exact Ideal.Quotient.eq.mpr (U.fractional.H_three_le_G r (Ideal.Quotient.eq.mp h3.symm))

/-- Reduction of the precision, with `(U, V, a)` fixed, is the quotient map `B/G_{r'} → B/G_r`. -/
theorem Index.ringMap_precision (ℓ : Label R) (a : SimplexCategory) {r r' : ℕ+} (hr : r ≤ r')
    (x : (⟨⟨ℓ, r'⟩, a⟩ : Index R).presentation.toAmbient.Bf
      (⟨⟨ℓ, r'⟩, a⟩ : Index R).presentation.J) :
    (Index.ringMap (X := ⟨⟨ℓ, r⟩, a⟩) (Y := ⟨⟨ℓ, r'⟩, a⟩) ⟨⟨𝟙 ℓ, hr⟩, 𝟙 a⟩).hom
        ((⟨⟨ℓ, r'⟩, a⟩ : Index R).res x) =
      (⟨⟨ℓ, r⟩, a⟩ : Index R).res x := by
  let X : Index R := ⟨⟨ℓ, r⟩, a⟩
  let Y : Index R := ⟨⟨ℓ, r'⟩, a⟩
  let f : X ⟶ Y := ⟨⟨𝟙 ℓ, hr⟩, 𝟙 a⟩
  obtain ⟨g, hg, h⟩ := Index.ringMap_spec f
  refine (h x).trans (qsite_fractionalMap_id X.presentation g ?_ x r.val)
  have hl : Index.Hom.labels f = id := by
    funext t
    have ht : ((finProdFinEquiv.symm t).1, labelMap (R.map (𝟙 ℓ.chart)) ℓ.generators ℓ.generators
        f.chart.arrow.labels (finProdFinEquiv.symm t).2) = finProdFinEquiv.symm t :=
      Prod.ext rfl (qsite_labelMap_id ℓ.chart ℓ.generators f.chart.arrow.labels _)
    exact (congrArg finProdFinEquiv ht).trans (finProdFinEquiv.apply_symm_apply t)
  rw [hg, hl, MvPolynomial.rename_id]
  rfl

end Surjective

variable (R)

/-- Paper: Complete Theorem I.2.1.2.1 (proof), p. 56. "The quotient maps are surjective": the
transition maps `B^a_{U,V,r+1} → B^a_{U,V,r}` are the quotient maps for `G_{r+1} ⊂ G_r`. -/
theorem chartAlgebras_surjectivePrecision : ChartSite.SurjectivePrecision (chartAlgebras R) := by
  intro ℓ a r y
  obtain ⟨x, rfl⟩ := Index.res_surjective (⟨⟨ℓ, r⟩, a⟩ : Index R) y
  exact ⟨(⟨⟨ℓ, r + 1⟩, a⟩ : Index R).res x,
    Index.ringMap_precision ℓ a (PNat.lt_add_right r 1).le x⟩

end Masullo.Complete.Crystals
