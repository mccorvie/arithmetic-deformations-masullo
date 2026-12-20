module

public import Masullo.PartI.Chapter3.HodgeTate.UncompletedCrystalline.PointCochains
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import StacksFrontier.Algebra.Homology.Embedding.ExtendMap

/-! # Derived sections over points of complexes of diagrams (Complete §I.3.1.1, pp. 73–74)

For a functor of points `h` on `T` and a diagram `F` of nonnegative complexes of `ℤ`-modules on `T`,
`pointSections F` is the total complex of the cochains of `PointCochains` with values in the terms of
`F`, as an object of `D(ℤ)`. It is contravariant in `h`. The construction has the following maps.

* `pointSectionsMap`: a map of diagrams `F ⟶ F'` gives a map of sections.
* `pointSectionsRestrict`: restriction along a functor `T' ⥤ T`.
* `pointAugmentation`: a family of maps `K ⟶ F(T)`, one for each point over `T` and compatible with
  the arrows of `T`, gives `K ⟶ pointSections F h`. It produces both the unit of a structure sheaf and
  the map from the value at an affine object to the sections over the scheme it represents.
-/

public section
noncomputable section
namespace Masullo.Complete.UncompletedCrystalline

open CategoryTheory Limits Opposite AlgebraicTopology

attribute [local instance] HasDerivedCategory.standard AffineCris.cochainSigns

local notation "upN" => ComplexShape.up ℕ

/-- The universe lift of `ℤ`-modules used to compare sections over large categories of affine objects
with sections of small diagrams. It is exact and fully faithful. -/
@[expose] def liftModules : ModuleCat.{0} ℤ ⥤ ModuleCat.{1} ℤ := ModuleCat.uliftFunctor.{1, 0} ℤ

/-- Characterizing lemma for `liftModules`. -/
theorem liftModules_def : liftModules = ModuleCat.uliftFunctor.{1, 0} ℤ := by rfl

instance instAdditiveLiftModules : liftModules.Additive :=
  inferInstanceAs (ModuleCat.uliftFunctor.{1, 0} ℤ).Additive

instance instPreservesFiniteLimitsLiftModules : PreservesFiniteLimits liftModules :=
  inferInstanceAs (PreservesFiniteLimits (ModuleCat.uliftFunctor.{1, 0} ℤ))

instance instPreservesFiniteColimitsLiftModules : PreservesFiniteColimits liftModules :=
  inferInstanceAs (PreservesFiniteColimits (ModuleCat.uliftFunctor.{1, 0} ℤ))

/-- The universe lift `D(ℤ) ⥤ D(ℤ)` of complexes of `ℤ`-modules. -/
@[expose] def lift : DerivedCategory (ModuleCat.{0} ℤ) ⥤ DerivedCategory (ModuleCat.{1} ℤ) :=
  liftModules.mapDerivedCategory

/-- Characterizing lemma for `lift`. -/
theorem lift_def : lift = liftModules.mapDerivedCategory := by rfl

variable {T : Type 1} [Category.{0} T]

/-! ### The double complex -/

/-- The terms of a diagram of complexes, as a complex of diagrams of modules. -/
@[expose] def termDiagrams (F : T ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ) :
    CochainComplex (T ⥤ ModuleCat.{0} ℤ) ℕ where
  X q := F ⋙ HomologicalComplex.eval _ _ q
  d p q := Functor.whiskerLeft F (HomologicalComplex.dNatTrans _ _ p q)
  shape p q hpq := NatTrans.ext (funext fun t => (F.obj t).shape p q hpq)
  d_comp_d' p q r _ _ := NatTrans.ext (funext fun t => (F.obj t).d_comp_d p q r)

/-- The map on terms of a map of diagrams of complexes. -/
@[expose] def termDiagramsMap {F F' : T ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ} (t : F ⟶ F') :
    termDiagrams F ⟶ termDiagrams F' where
  f q := Functor.whiskerRight t (HomologicalComplex.eval _ _ q)
  comm' p q _ := NatTrans.ext (funext fun s => (t.app s).comm p q)

/-- Pullback of complexes of cochains along a map of functors of points. -/
@[expose] def pointComplexPullback {h h' : T ⥤ Type} (u : h' ⟶ h) : pointComplex h ⟶ pointComplex h' where
  app F := (alternatingCofaceMapComplex _).map (pointCochainsPullback u F)
  naturality F F' t := by
    change (alternatingCofaceMapComplex _).map (pointCochainsMap h t) ≫
      (alternatingCofaceMapComplex _).map _ = (alternatingCofaceMapComplex _).map _ ≫
        (alternatingCofaceMapComplex _).map (pointCochainsMap h' t)
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl

instance instAdditivePointComplex (h : T ⥤ Type) : (pointComplex h).Additive where
  map_add {_ _ _ _} := HomologicalComplex.Hom.ext (funext fun _ => rfl)

/-- The double complex of cochains with values in a diagram of complexes. The first degree is that
of the coefficients and the second is the length of the chains. -/
@[expose] def pointBicomplex (F : T ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ) :
    (T ⥤ Type)ᵒᵖ ⥤ HomologicalComplex₂ (ModuleCat.{1} ℤ) upN upN where
  obj h := ((pointComplex h.unop).mapHomologicalComplex upN).obj (termDiagrams F)
  map u := (NatTrans.mapHomologicalComplex (pointComplexPullback u.unop) upN).app (termDiagrams F)
  map_id h := by
    refine HomologicalComplex.Hom.ext (funext fun q => ?_)
    exact (alternatingCofaceMapComplex _).map_id (pointCochains h.unop ((termDiagrams F).X q))
  map_comp {h₁ h₂ h₃} u v := by
    refine HomologicalComplex.Hom.ext (funext fun q => ?_)
    exact (alternatingCofaceMapComplex _).map_comp
      (pointCochainsPullback u.unop ((termDiagrams F).X q))
      (pointCochainsPullback v.unop ((termDiagrams F).X q))

/-- The map of double complexes of a map of coefficients. -/
@[expose] def pointBicomplexMap {F F' : T ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ} (t : F ⟶ F') :
    pointBicomplex F ⟶ pointBicomplex F' where
  app h := ((pointComplex h.unop).mapHomologicalComplex upN).map (termDiagramsMap t)
  naturality _ _ u :=
    ((NatTrans.mapHomologicalComplex (pointComplexPullback u.unop) upN).naturality
      (termDiagramsMap t)).symm

/-- The total complexes of cochains with values in a diagram of complexes, extended by zero to all
integral degrees and considered in `D(ℤ)`. -/
@[expose] def totalize :
    HomologicalComplex₂ (ModuleCat.{1} ℤ) upN upN ⥤ DerivedCategory (ModuleCat.{1} ℤ) :=
  HomologicalComplex₂.totalFunctor _ upN upN upN ⋙
    ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q

/-- Paper: Complete §I.3.1.1, pp. 73–74. The derived sections of the diagram `F` over the points of a
functor `h`, contravariant in `h`: the derived maps from `ℤ[h]` to `F`, computed by the bar
resolution. -/
@[expose] def pointSections (F : T ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ) :
    (T ⥤ Type)ᵒᵖ ⥤ DerivedCategory (ModuleCat.{1} ℤ) :=
  pointBicomplex F ⋙ totalize

/-- Characterizing lemma for `pointSections`. -/
theorem pointSections_def (F : T ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ) :
    pointSections F = pointBicomplex F ⋙ totalize := by rfl

/-- The map of derived sections of a map of coefficients. -/
@[expose] def pointSectionsMap {F F' : T ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ} (t : F ⟶ F') :
    pointSections F ⟶ pointSections F' :=
  Functor.whiskerRight (pointBicomplexMap t) totalize

/-! ### Restriction along a functor of affine objects -/

section Restrict

variable {T' : Type 1} [Category.{0} T'] (v : T' ⥤ T)

/-- Restriction of cochains along a functor `v : T' ⥤ T`. -/
@[expose] def pointCochainsRestrict (h : T ⥤ Type) (F : T ⥤ ModuleCat.{0} ℤ) :
    pointCochains h F ⟶ pointCochains (v ⋙ h) (v ⋙ F) where
  app a := ModuleCat.ofHom (AddMonoidHom.toIntLinearMap
    { toFun := fun (x : PointCochain h F a) (σ : ComposableArrows T' a.len) p => x (σ ⋙ v) p
      map_zero' := rfl
      map_add' := fun _ _ => rfl })
  naturality _ _ _ := rfl

/-- Restriction of double complexes of cochains along a functor `v : T' ⥤ T`. -/
@[expose] def pointBicomplexRestrict (F : T ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ) :
    pointBicomplex F ⟶ ((Functor.whiskeringLeft T' T Type).obj v).op ⋙ pointBicomplex (v ⋙ F) where
  app h :=
    { f := fun q => (alternatingCofaceMapComplex _).map
        (pointCochainsRestrict v h.unop ((termDiagrams F).X q))
      comm' := fun p q _ => by
        change (alternatingCofaceMapComplex _).map _ ≫ (alternatingCofaceMapComplex _).map _ =
          (alternatingCofaceMapComplex _).map _ ≫ (alternatingCofaceMapComplex _).map _
        exact ((alternatingCofaceMapComplex _).map_comp _ _).symm.trans
          ((alternatingCofaceMapComplex _).map_comp _ _) }
  naturality h h' u := by
    refine HomologicalComplex.Hom.ext (funext fun q => ?_)
    change (alternatingCofaceMapComplex _).map _ ≫ (alternatingCofaceMapComplex _).map _ =
      (alternatingCofaceMapComplex _).map _ ≫ (alternatingCofaceMapComplex _).map _
    exact ((alternatingCofaceMapComplex _).map_comp _ _).symm.trans
      ((alternatingCofaceMapComplex _).map_comp _ _)

/-- Restriction of derived sections along a functor `v : T' ⥤ T` of affine objects. -/
@[expose] def pointSectionsRestrict (F : T ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ) :
    pointSections F ⟶ ((Functor.whiskeringLeft T' T Type).obj v).op ⋙ pointSections (v ⋙ F) :=
  Functor.whiskerRight (pointBicomplexRestrict v F) totalize

end Restrict

/-! ### Augmentations -/

section Augmentation

variable {J : Type*} [Category* J] (L : J ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ)
  (p : J ⥤ (T ⥤ Type)ᵒᵖ) (F : T ⥤ CochainComplex (ModuleCat.{0} ℤ) ℕ)

/-- A family of maps `L(j) ⟶ F(t)`, one for each point of `p(j)` over `t`, compatible with the arrows
of `T` and of `J`. -/
structure PointFamily where
  map (j : J) (t : T) (x : (p.obj j).unop.obj t) : L.obj j ⟶ F.obj t
  map_arrow (j : J) {t t' : T} (g : t ⟶ t') (x : (p.obj j).unop.obj t) :
    map j t x ≫ F.map g = map j t' ((p.obj j).unop.map g x)
  map_index {j j' : J} (g : j ⟶ j') (t : T) (x : (p.obj j').unop.obj t) :
    L.map g ≫ map j' t x = map j t ((p.map g).unop.app t x)

variable {L p F} (a : PointFamily L p F)

attribute [-instance] AddCommGroup.toIntModule in
/-- The linear map on the universe lift of a `ℤ`-module with a given underlying additive map. -/
@[expose] def liftHom (M : ModuleCat.{0} ℤ) (N : ModuleCat.{1} ℤ) (f : M →+ N) :
    liftModules.obj M ⟶ N :=
  ModuleCat.ofHom (X := ULift.{1} M) (Y := N)
    { toFun := fun x => f x.down
      map_add' := fun x y => map_add f x.down y.down
      map_smul' := fun n x => by simpa using map_intCast_smul f ℤ ℤ n x.down }

/-- The cochain of degree zero attached to an element by a family of maps: its value on a chain with
one term `t` and a point `y` over `t` is the image of the element in `F(t)`. -/
@[expose] def PointFamily.cochain (j : J) (q : ℕ) :
    liftModules.obj ((L.obj j).X q) ⟶
      ((pointComplex (p.obj j).unop).obj ((termDiagrams F).X q)).X 0 :=
  liftHom _ ((pointCochains (p.obj j).unop ((termDiagrams F).X q)).obj (SimplexCategory.mk 0))
    { toFun := fun x (σ : ComposableArrows T 0) y => (a.map j (σ.obj 0) y).f q x
      map_zero' := funext fun _ => funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => funext fun _ => map_add _ _ _ }

/-- The first differential of the complex of a cosimplicial object. -/
theorem cofaceComplex_d_zero {V : Type*} [Category* V] [Preadditive V] (X : CosimplicialObject V) :
    ((alternatingCofaceMapComplex V).obj X).d 0 1 = X.δ 0 - X.δ 1 := by
  have h : ((alternatingCofaceMapComplex V).obj X).d 0 1 =
      AlternatingCofaceMapComplex.objD X 0 :=
    CochainComplex.of_d (fun n => X.obj (SimplexCategory.mk n)) (AlternatingCofaceMapComplex.objD X) 0
  have hs : AlternatingCofaceMapComplex.objD X 0 = X.δ 0 - X.δ 1 := by
    change ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • X.δ i = _
    rw [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul,
      one_smul, sub_eq_add_neg]
  exact h.trans hs

/-- The cochains attached to a family of maps are cocycles. -/
theorem PointFamily.cochain_d (j : J) (q : ℕ) :
    a.cochain j q ≫ ((pointComplex (p.obj j).unop).obj ((termDiagrams F).X q)).d 0 1 = 0 := by
  let X := pointCochains (p.obj j).unop ((termDiagrams F).X q)
  have h : a.cochain j q ≫ X.δ 0 = a.cochain j q ≫ X.δ 1 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun (σ : ComposableArrows T 1) =>
      funext fun y => ?_)
    have e (i : Fin 2) :
        a.map j ((chainMap (SimplexCategory.δ i) σ).obj 0)
            ((p.obj j).unop.map (chainFirst (SimplexCategory.δ i) σ) y) ≫
          F.map (chainLast (SimplexCategory.δ i) σ) =
        a.map j (σ.obj 0) y ≫ F.map (σ.map (homOfLE (Fin.zero_le (Fin.last 1)))) := by
      have hc : chainFirst (SimplexCategory.δ i) σ ≫ chainLast (SimplexCategory.δ i) σ =
          σ.map (homOfLE (Fin.zero_le (Fin.last 1))) := (σ.map_comp (homOfLE _) (homOfLE _)).symm
      exact (congrArg (· ≫ F.map (chainLast (SimplexCategory.δ i) σ))
        (a.map_arrow j (chainFirst (SimplexCategory.δ i) σ) y).symm).trans
          ((Category.assoc _ _ _).trans (congrArg (a.map j (σ.obj 0) y ≫ ·)
            ((F.map_comp _ _).symm.trans (congrArg F.map hc))))
    exact ConcreteCategory.congr_hom
      (HomologicalComplex.congr_hom ((e 0).trans (e 1).symm) q) x.down
  exact (congrArg (a.cochain j q ≫ ·) (cofaceComplex_d_zero X)).trans
    ((Preadditive.comp_sub _ _ _).trans (sub_eq_zero.mpr h))

private theorem i3111_single_ext {V : Type*} [Category* V] [HasZeroMorphisms V] [HasZeroObject V]
    {X : V} {K : CochainComplex V ℕ} {f g : (CochainComplex.single₀ V).obj X ⟶ K}
    (h : f.f 0 = g.f 0) : f = g :=
  (CochainComplex.fromSingle₀Equiv K X).injective (Subtype.ext h)

/-- The augmentation of one row of the double complex of cochains. -/
@[expose] def PointFamily.edge (j : J) (q : ℕ) :
    (CochainComplex.single₀ _).obj (liftModules.obj ((L.obj j).X q)) ⟶
      (pointComplex (p.obj j).unop).obj ((termDiagrams F).X q) :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨a.cochain j q, a.cochain_d j q⟩

theorem PointFamily.edge_f (j : J) (q : ℕ) : (a.edge j q).f 0 = a.cochain j q :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

/-- The augmentation of the double complex of cochains attached to a family of maps. -/
@[expose] def PointFamily.row (j : J) :
    ((CochainComplex.single₀ _).mapHomologicalComplex upN).obj
      ((liftModules.mapHomologicalComplex upN).obj (L.obj j)) ⟶ (pointBicomplex F).obj (p.obj j) where
  f q := a.edge j q
  comm' q r _ := by
    apply i3111_single_ext
    have h : a.cochain j q ≫ (pointCochainsMap (p.obj j).unop ((termDiagrams F).d q r)).app
        (SimplexCategory.mk 0) = liftModules.map ((L.obj j).d q r) ≫ a.cochain j r := by
      refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun (σ : ComposableArrows T 0) =>
        funext fun y => ?_)
      exact ConcreteCategory.congr_hom ((a.map j (σ.obj 0) y).comm q r) x.down
    exact (congrArg (· ≫ _) (a.edge_f j q)).trans (h.trans (congrArg₂ (· ≫ ·)
      (CochainComplex.single₀_map_f_zero _).symm (a.edge_f j r).symm))

/-- The augmentations of the double complexes of cochains, naturally in the index. -/
@[expose] def PointFamily.rows :
    (L ⋙ liftModules.mapHomologicalComplex upN) ⋙
      (CochainComplex.single₀ _).mapHomologicalComplex upN ⟶ p ⋙ pointBicomplex F where
  app j := a.row j
  naturality j j' g := by
    refine HomologicalComplex.Hom.ext (funext fun q => ?_)
    apply i3111_single_ext
    have h : liftModules.map ((L.map g).f q) ≫ a.cochain j' q = a.cochain j q ≫
        (pointCochainsPullback (p.map g).unop ((termDiagrams F).X q)).app (SimplexCategory.mk 0) := by
      refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun (σ : ComposableArrows T 0) =>
        funext fun y => ?_)
      exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
        (a.map_index g (σ.obj 0) y) q) x.down
    exact (congrArg₂ (· ≫ ·) (CochainComplex.single₀_map_f_zero _) (a.edge_f j' q)).trans
      (h.trans (congrArg (· ≫ _) (a.edge_f j q).symm))

/-- The universe lift commutes with extension by zero. -/
@[expose] def liftExtendIso :
    ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} ℤ) ⋙
        liftModules.mapHomologicalComplex (.up ℤ) ≅
      liftModules.mapHomologicalComplex upN ⋙
        ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{1} ℤ) :=
  NatIso.ofComponents (fun K => (HomologicalComplex.mapHomologicalComplexExtendIso liftModules K
      ComplexShape.embeddingUpNat).symm)
    (fun {K _} f => HomologicalComplex.mapHomologicalComplexExtendIso_inv_naturality liftModules K f
      ComplexShape.embeddingUpNat)

/-- The universe lift commutes with extension by zero and passage to the derived category. -/
@[expose] def liftIso :
    ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} ℤ) ⋙ DerivedCategory.Q ⋙ lift ≅
      liftModules.mapHomologicalComplex upN ⋙
        ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{1} ℤ) ⋙ DerivedCategory.Q :=
  Functor.isoWhiskerLeft (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} ℤ))
      liftModules.mapDerivedCategoryFactors ≪≫
    Functor.isoWhiskerRight liftExtendIso DerivedCategory.Q

/-- Paper: Complete §I.3.1.1, pp. 73–74. The map to derived sections attached to a family of maps
`L(j) ⟶ F(t)`, one for each point of `p(j)` over `t`: an element goes to the cocycle of degree zero
of its images. It is natural in `j`. -/
@[expose] def pointAugmentation :
    L ⋙ ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q ⋙ lift ⟶
      p ⋙ pointSections F :=
  Functor.whiskerLeft L liftIso.hom ≫
    Functor.whiskerRight (Masullo.ADII.Affine.ClassicalCech.fromRow a.rows)
      (ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q)

end Augmentation

end Masullo.Complete.UncompletedCrystalline
