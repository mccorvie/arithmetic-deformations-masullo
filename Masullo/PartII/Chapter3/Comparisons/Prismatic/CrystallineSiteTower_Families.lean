module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineSiteTower_Limit

/-!
# Towers of functors

Complete, Theorem II.3.8.2.1, pp. 208–209.

A sequence of functors `Lₙ : C ⥤ E` with transformations `s n : Lₙ₊₁ ⟶ Lₙ` gives a functor
`familyTower s` from `C` to towers in `E`. Transformations `a n : L ⟶ Lₙ` which are compatible with
`s` give a map from `L` to the limit of this tower. We state the formal properties of these
constructions, also for complexes.

Scope: general category theory, applied to the sections over the finite crystalline sites.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent

open CategoryTheory CategoryTheory.Limits Opposite

variable {C E : Type*} [Category* C] [Category* E]

section Objects

variable {L : C ⥤ E} {X : ℕ → C ⥤ E} (s : (n : ℕ) → (X (n+1) ⟶ X n)) (a : (n : ℕ) → (L ⟶ X n))

/-- The functor from `C` to towers given by a sequence of functors and transformations. -/
@[expose] def familyTower : C ⥤ ℕᵒᵖ ⥤ E := (Functor.ofOpSequence s).flip

/-- The level `n` is the functor `X n`. -/
theorem familyTower_level (n : ℕ) :
    familyTower s ⋙ (evaluation ℕᵒᵖ E).obj (op n) = X n := rfl

/-- The transitions are the given transformations. -/
theorem familyTower_step (c : C) (n : ℕ) :
    ((familyTower s).obj c).map (stepDown n) = (s n).app c :=
  congrArg (fun t => t.app c) (Functor.ofOpSequence_map_homOfLE_succ s n)

/-- Compatible transformations `a n : L ⟶ X n` as a cone over the tower of an object. -/
@[expose] def familyCone (ha : ∀ n, a (n+1) ≫ s n = a n) (c : C) :
    Cone ((familyTower s).obj c) where
  pt := L.obj c
  π := NatTrans.ofOpSequence (fun n => (a n).app c) fun n => by
    refine (Category.id_comp _).trans ((congrArg (fun t => t.app c) (ha n)).symm.trans ?_)
    exact congrArg ((a (n+1)).app c ≫ ·) (familyTower_step s c n).symm

/-- The legs of the cone. -/
theorem familyCone_app (ha : ∀ n, a (n+1) ≫ s n = a n) (c : C) (n : ℕ) :
    (familyCone s a ha c).π.app (op n) = (a n).app c := rfl

variable [HasLimitsOfShape ℕᵒᵖ E]

/-- The map from `L` to the limit of the tower. -/
@[expose] def familyLimit (ha : ∀ n, a (n+1) ≫ s n = a n) : L ⟶ familyTower s ⋙ lim where
  app c := limit.lift _ (familyCone s a ha c)
  naturality c c' k := limit.hom_ext fun n => by
    have h₁ : (L.map k ≫ limit.lift _ (familyCone s a ha c')) ≫ limit.π _ n =
        L.map k ≫ (a n.unop).app c' :=
      (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (limit.lift_π (familyCone s a ha c') n))
    have h₂ : (limit.lift _ (familyCone s a ha c) ≫ limMap ((familyTower s).map k)) ≫
        limit.π _ n = (a n.unop).app c ≫ (X n.unop).map k :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (limMap_π _ n)).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ _) (limit.lift_π (familyCone s a ha c) n))))
    exact h₁.trans (((a n.unop).naturality k).trans h₂.symm)

/-- The projections of this map are the given transformations. -/
theorem familyLimit_projection (ha : ∀ n, a (n+1) ≫ s n = a n) (c : C) (n : ℕ) :
    (familyLimit s a ha).app c ≫ limit.π _ (op n) = (a n).app c :=
  limit.lift_π (familyCone s a ha c) (op n)

end Objects

section Complexes

variable [Preadditive C] [Abelian E] [HasLimitsOfShape ℕᵒᵖ E]
  {L : C ⥤ E} {X : ℕ → C ⥤ E} (s : (n : ℕ) → (X (n+1) ⟶ X n)) (a : (n : ℕ) → (L ⟶ X n))
  [L.Additive] [∀ n, (X n).Additive]

/-- The functor to towers is additive. -/
instance familyTower_additive : (familyTower s).Additive where
  map_add {_ _ f g} := NatTrans.ext (funext fun n => (X n.unop).map_add (f := f) (g := g))

local notation:max "mc" F:arg => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

/-- The complex of towers given by a complex in `C`. -/
@[expose] def familyComplex (K : CochainComplex C ℤ) : CochainComplex (ℕᵒᵖ ⥤ E) ℤ :=
  (mc (familyTower s)).obj K

/-- The level `n` of this complex of towers is the value of the functor `X n`. -/
@[expose] def familyLevel (K : CochainComplex C ℤ) (n : ℕ) :
    levelComplex (familyComplex s K) n ≅ (mc (X n)).obj K := Iso.refl _

/-- The map to the limit, for a complex. -/
@[expose] def familyLimitMap (ha : ∀ n, a (n+1) ≫ s n = a n) (K : CochainComplex C ℤ) :
    (mc L).obj K ⟶ (mc (lim : (ℕᵒᵖ ⥤ E) ⥤ _)).obj (familyComplex s K) :=
  (NatTrans.mapHomologicalComplex (familyLimit s a ha) (.up ℤ)).app K

/-- Its projections are the given transformations. -/
theorem familyLimitMap_level (ha : ∀ n, a (n+1) ≫ s n = a n) (K : CochainComplex C ℤ) (n : ℕ) :
    familyLimitMap s a ha K ≫ limitLevel (familyComplex s K) n ≫ (familyLevel s K n).hom =
      (NatTrans.mapHomologicalComplex (a n) (.up ℤ)).app K :=
  (congrArg (_ ≫ ·) (Category.comp_id _)).trans
    (HomologicalComplex.hom_ext _ _ fun q => familyLimit_projection s a ha (K.X q) n)

/-- The transitions of the tower of complexes are the given transformations. -/
theorem familyComplex_step (K : CochainComplex C ℤ) (n : ℕ) :
    levelStep (familyComplex s K) n ≫ (familyLevel s K n).hom = (familyLevel s K (n+1)).hom ≫
      (NatTrans.mapHomologicalComplex (s n) (.up ℤ)).app K :=
  (Category.comp_id _).trans ((HomologicalComplex.hom_ext _ _ fun q =>
    familyTower_step s (K.X q) n).trans (Category.id_comp _).symm)

/-- The level identifications are natural in the complex. -/
theorem familyLevel_natural {K K' : CochainComplex C ℤ} (x : K ⟶ K') (n : ℕ) :
    (mc ((evaluation ℕᵒᵖ E).obj (op n))).map ((mc (familyTower s)).map x) ≫
        (familyLevel s K' n).hom = (familyLevel s K n).hom ≫ (mc (X n)).map x :=
  (Category.comp_id _).trans (Category.id_comp _).symm

/-- The map to the limit is natural in the complex. -/
theorem familyLimitMap_natural (ha : ∀ n, a (n+1) ≫ s n = a n) {K K' : CochainComplex C ℤ}
    (x : K ⟶ K') : (mc L).map x ≫ familyLimitMap s a ha K' = familyLimitMap s a ha K ≫
      (mc (lim : (ℕᵒᵖ ⥤ E) ⥤ _)).map ((mc (familyTower s)).map x) :=
  (NatTrans.mapHomologicalComplex (familyLimit s a ha) (.up ℤ)).naturality x

/-- The transitions are surjective if the given transformations are. -/
theorem familyComplex_epi (K : CochainComplex C ℤ) (q : ℤ) (n : ℕ)
    (h : Epi ((s n).app (K.X q))) : Epi (((familyComplex s K).X q).map (stepDown n)) :=
  (congrArg (fun t => Epi t) (familyTower_step s (K.X q) n)).mpr h

/-- If the cones over all terms of a complex are limit cones, then the map to the limit is an
isomorphism of complexes. -/
theorem familyLimitMap_isIso (ha : ∀ n, a (n+1) ≫ s n = a n) (K : CochainComplex C ℤ)
    (h : ∀ q, Nonempty (IsLimit (familyCone s a ha (K.X q)))) :
    IsIso (familyLimitMap s a ha K) := by
  have (q : ℤ) : IsIso ((familyLimitMap s a ha K).f q) :=
    ((h q).some.conePointUniqueUpToIso (limit.isLimit _)).isIso_hom
  exact HomologicalComplex.Hom.isIso_of_components _

end Complexes

end Masullo.ADIV.PrimeComparison.CrystallineTower.Coherent
