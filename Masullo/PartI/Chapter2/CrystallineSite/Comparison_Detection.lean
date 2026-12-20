module

public import Masullo.PartI.Chapter3.EtaleDescent.Affine.AffineBar
public import Masullo.PartI.Chapter3.QDeRham.CompletedSiteSections.PrecisionLimit.Milnor
public import Masullo.PartI.Chapter2.CrystallineSite.Comparison_Precision
import Masullo.PartI.Chapter2.CrystallineSite.Comparison_Detection_Imports

/-!
# Detecting coherent limits of chain algebras (Complete I.2.1.2.1, p. 56)

The total of the cosimplicial replacement computes the limit of an injective
resolution. Evaluation at the singleton preserves the products in this
construction, so the same additive calculation detects the algebra limit.

In degree `n`, an element of the total over a chart is determined by its
coordinates for strings ending over that chart. To extend a map from a
subdiagram, extend the coordinates at the identity end maps and pull back.
-/

public section
noncomputable section
namespace Masullo.Complete.CrystallineSite.Comparison.Replacement

open CategoryTheory Limits Opposite Masullo.ADII Masullo.ADII.Higher Weighted
  Descent.AffineBar IAlgebra.Precision
open scoped Simplicial
open Masullo.ADII.Scholze IAlgebra

variable {R : Type} [CommRing R]
local notation "Mod" => (ModuleCat R : Type 1)
local notation "Cx" => (CochainComplex (ModuleCat R) ℤ : Type 1)
local notation "Δ" => SimplexCategory
local notation "Tot" => total (simplexChains R)
variable {J : Type} [SmallCategory J] {D : Type 1} [Category.{0} D] (U : J ⥤ D)
  (G : Jᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℤ)

/-- Small products of cochains exist degreewise. -/
theorem complexProducts : HasProducts.{0} (CochainComplex (ModuleCat.{0} R) ℤ) :=
  ⟨fun _ => inferInstance⟩

attribute [local instance] complexProducts

section
variable (a : Δ) (q : ℤ) (Z : D)

private def prodLimit :
    IsLimit (Fan.mk ((((bar U G).obj (op Z)).obj a).X q)
      (fun s : Index U Z a => (π G s).f q) :
      Fan (fun s : Index U Z a => (coeff G s).X q)) :=
  isLimitOfHasProductOfPreservesLimit (HomologicalComplex.eval _ _ q) (coeff G)

end

/-- The resolution at the representables. -/
private def expanded := U.op ⋙ bar U G ⋙ Tot

section
variable (n : ℤ)
local notation "T" => (expanded U G ⋙ HomologicalComplex.eval _ _ n)

private def component (j : Jᵒᵖ) (p : ℕ) (q : ℤ) (h : -(p : ℤ) + n = q) :
    (T).obj j ⟶ (((bar U G).obj (op (U.obj j.unop))).obj ⦋p⦌).X q :=
  ModuleCat.ofHom (singletonComponent _ n p q h)

private def coord (j : Jᵒᵖ) (p : ℕ) (s : Index U (U.obj j.unop) ⦋p⦌) :
    (T).obj j ⟶ (G.obj (op (s.chain.obj 0))).X (n - p) :=
  component U G n j p _ (by omega) ≫ (π G s).f (n - p)

private theorem coord_map {i j : Jᵒᵖ} (f : i ⟶ j) (p : ℕ)
    (s : Index U (U.obj j.unop) ⦋p⦌) :
    (T).map f ≫ coord U G n j p s = coord U G n i p (s.post (U.map f.unop)) := by
  let g := (bar U G).map (U.map f.unop).op
  have h : (T).map f ≫ component U G n j p (n - p) (by omega) =
      component U G n i p (n - p) (by omega) ≫ (g.app ⦋p⦌).f (n - p) :=
    ModuleCat.hom_ext (LinearMap.ext (singletonComponent_map g n p (n - p) (by omega)))
  unfold coord
  rw [← Category.assoc, h, Category.assoc, ← HomologicalComplex.comp_f, pullback_π]
  rfl

private theorem coord_ext (j : Jᵒᵖ) {M : Mod} {f g : M ⟶ (T).obj j}
    (h : ∀ (p : ℕ) (s : Index U (U.obj j.unop) ⦋p⦌),
      f ≫ coord U G n j p s = g ≫ coord U G n j p s) : f = g := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => singleton_ext _ fun p => ?_)
  have he : f ≫ component U G n j p (n - p) (by omega) =
      g ≫ component U G n j p (n - p) (by omega) := by
    apply Fan.IsLimit.hom_ext (prodLimit U G ⦋p⦌ (n - p) _)
    intro s
    erw [Category.assoc, Category.assoc]
    exact h p s
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) x

private theorem coord_lift (j : Jᵒᵖ) {M : Mod}
    (u : ∀ (p : ℕ) (s : Index U (U.obj j.unop) ⦋p⦌),
      M ⟶ (G.obj (op (s.chain.obj 0))).X (n - p)) :
    ∃ f : M ⟶ (T).obj j, ∀ p s, f ≫ coord U G n j p s = u p s := by
  let v (p : ℕ) := Fan.IsLimit.lift (prodLimit U G ⦋p⦌ (n - p) _) (u p)
  let f : M ⟶ (T).obj j := ModuleCat.ofHom
    ((singletonFamilyEquiv ((bar U G).obj (op (U.obj j.unop))) n).symm.toLinearMap.comp
      (LinearMap.pi fun p => (v p).hom))
  have he (p : ℕ) : f ≫ component U G n j p (n - p) (by omega) = v p :=
    ModuleCat.hom_ext (LinearMap.ext fun x => singletonComponent_family_symm _ n
      (fun r => v r x) p)
  refine ⟨f, fun p s => ?_⟩
  rw [coord, ← Category.assoc, he]
  exact Fan.IsLimit.fac (prodLimit U G ⦋p⦌ (n - p) _) (u p) s

variable [U.Full] [U.Faithful]

/-- A term of the replacement is a product of co-representable diagrams. -/
private theorem injective (hG : ∀ q, Injective (G ⋙ HomologicalComplex.eval _ _ q)) :
    Injective T where
  factors {A B} g f hf := by
    have hfa := (NatTrans.mono_iff_mono_app f).mp hf
    let k (p : ℕ) (σ : Fin (p + 1) ⥤ J) := op (σ.obj (Fin.last p))
    let base (p : ℕ) (σ : Fin (p + 1) ⥤ J) : Index U (U.obj (k p σ).unop) ⦋p⦌ :=
      ⟨σ, 𝟙 _⟩
    let v (p : ℕ) (σ : Fin (p + 1) ⥤ J) :=
      g.app (k p σ) ≫ coord U G n _ p (base p σ)
    have hi (p : ℕ) (σ : Fin (p + 1) ⥤ J) : Injective ((G.obj (op (σ.obj 0))).X (n - p)) :=
      Masullo.Roos.injective_obj_of_injective (G ⋙ HomologicalComplex.eval _ _ (n - p)) _
    let e (p : ℕ) (σ : Fin (p + 1) ⥤ J) := Injective.factorThru (v p σ) (f.app (k p σ))
    choose l hl using fun j : Jᵒᵖ => coord_lift U G n j (M := B.obj j)
      (fun p s => B.map (U.preimage s.t).op ≫ e p s.chain)
    refine ⟨{ app := l, naturality := fun i j a => ?_ }, ?_⟩
    · apply coord_ext U G n j
      intro p s
      erw [Category.assoc, hl, Category.assoc, coord_map, hl, ← Category.assoc, ← B.map_comp]
      dsimp only [Index.post]
      erw [Functor.preimage_comp, Functor.preimage_map, op_comp]
      rfl
    · refine NatTrans.ext (funext fun j => coord_ext U G n j fun p s => ?_)
      let a := (U.preimage s.t).op
      have he : f.app (k p s.chain) ≫ e p s.chain = v p s.chain := Injective.comp_factorThru _ _
      erw [NatTrans.comp_app, Category.assoc, hl, ← Category.assoc, ← f.naturality a,
        Category.assoc, he]
      dsimp only [v]
      erw [← Category.assoc, g.naturality, Category.assoc, coord_map]
      dsimp only [a, Index.post, base]
      erw [U.map_preimage, Category.id_comp]

private theorem bounded (b : ℤ) (hG : ∀ q < b, ∀ j, IsZero ((G.obj j).X q))
    (hn : n < b) (j : Jᵒᵖ) : IsZero (((expanded U G).obj j).X n) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply coord_ext U G n j
  intro p s
  exact (hG _ (by omega) _).eq_of_tgt _ _

end

section
variable {Y : D} (t : IsTerminal Y)

private def fullCone : Cone (U.op ⋙ bar U G) where
  pt := (bar U G).obj (op Y)
  π := {
    app j := (bar U G).map (t.from (U.obj j.unop)).op
    naturality i j f := by
      erw [Functor.const_obj_map, Category.id_comp, Functor.comp_map, Functor.op_map,
        ← Functor.map_comp, ← op_comp, t.hom_ext (U.map f.unop ≫ _) _] }

section

variable {A : Type*} [Category* A] (L : CochainComplex (ModuleCat.{0} R) ℤ ⥤ A)
  [∀ I : Type, PreservesLimitsOfShape (Discrete I) L] (a : Δ)

private def projections (Z : D) :
    IsLimit (Fan.mk (L.obj (((bar U G).obj (op Z)).obj a))
      (fun s : Index U Z a => L.map (π G s)) :
      Fan (fun s : Index U Z a => L.obj (coeff G s))) :=
  isLimitOfHasProductOfPreservesLimit L (coeff G)

private lemma pull_proj {Z W : D} (f : Z ⟶ W) (s : Index U Z a) :
    L.map (((bar U G).map f.op).app a) ≫ L.map (π G s) = L.map (π G (s.post f)) := by
  rw [← L.map_comp, pullback_π]
  rfl

variable [U.Full] [U.Faithful]

/-- On each simplex degree, the full product is the limit of its restrictions.
A chain already occurs at the stage given by its last vertex. -/
private def fullLimit :
    IsLimit ((((evaluation Δ Cx).obj a) ⋙ L).mapCone (fullCone U G t)) := by
  let u (s : Index U Y a) := s.chain.obj (Fin.last a.len)
  let base (s : Index U Y a) : Index U (U.obj (u s)) a := ⟨s.chain, 𝟙 _⟩
  let leg (c : Cone ((U.op ⋙ bar U G) ⋙ ((evaluation Δ Cx).obj a) ⋙ L)) (s : Index U Y a) :=
    c.π.app (op (u s)) ≫ L.map (π G (base s))
  refine { lift := fun c => Fan.IsLimit.lift (projections U G L a Y) (leg c)
           fac := ?_, uniq := ?_ }
  · intro c j
    apply Fan.IsLimit.hom_ext (projections U G L a (U.obj j.unop))
    intro s
    let f := t.from (U.obj j.unop)
    let k := U.preimage s.t
    have h := c.w k.op
    change c.π.app j ≫ L.map (((bar U G).map (U.map k).op).app a) =
      c.π.app (op (u (s.post f))) at h
    change (_ ≫ L.map (((bar U G).map f.op).app a)) ≫ L.map (π G s) =
      c.π.app j ≫ L.map (π G s)
    rw [Category.assoc, pull_proj]
    refine (Fan.IsLimit.fac (projections U G L a Y) (leg c) (s.post f)).trans ?_
    dsimp only [leg]
    erw [← h, Category.assoc, pull_proj, show U.map k = s.t from U.map_preimage _]
    dsimp only [base, Index.post]
    rw [Category.id_comp]
  · intro c m hm
    apply Fan.IsLimit.hom_ext (projections U G L a Y)
    intro s
    refine Eq.trans ?_ (Fan.IsLimit.fac (projections U G L a Y) (leg c) s).symm
    have h : (base s).post (t.from (U.obj (u s))) = s := by
      dsimp only [base, Index.post]
      rw [t.hom_ext (𝟙 _ ≫ _) s.t]
    change m ≫ L.map (π G s) = c.π.app (op (u s)) ≫ L.map (π G (base s))
    rw [← hm, Category.assoc]
    erw [pull_proj]
    have e := Pi.π_comp_eqToHom (coeff G) h
    erw [eqToHom_refl, Category.comp_id] at e
    rw [show π G ((base s).post (t.from _)) = π G s from e]
    rfl

end

/-- The total over a terminal base is the limit of all the totals over representables. -/
private def totalConeLimit [U.Full] [U.Faithful] :
    IsLimit ((Tot).mapCone (fullCone U G t)) :=
  totalLimit _ (fun a => fullLimit U G t (𝟭 _) a)

end

section
variable {J' : Type*} [Category.{0} J']

/-- Reorder a diagram of cochains so that injectivity is tested on diagrams. -/
@[expose] def asComplex :
    (J' ⥤ Cx) ⥤ CochainComplex (J' ⥤ Mod) ℤ where
  obj F := {
    X := fun n => F ⋙ HomologicalComplex.eval _ _ n
    d := fun i j => Functor.whiskerLeft F (HomologicalComplex.dNatTrans _ _ i j)
    shape := fun i j h => NatTrans.ext (funext fun U => (F.obj U).shape i j h)
    d_comp_d' := fun i j k _ _ => NatTrans.ext (funext fun U => (F.obj U).d_comp_d i j k) }
  map f := {
    f := fun i => Functor.whiskerRight f (HomologicalComplex.eval _ _ i)
    comm' := fun i j _ => NatTrans.ext (funext fun U => (f.app U).comm i j) }
  map_id _ := by rfl
  map_comp _ _ := by rfl

/-- The bounded below complex of injective diagrams is K-injective. -/
theorem kInjective (F : J' ⥤ Cx) (b : ℤ)
    (hF : ∀ n < b, ∀ j, IsZero ((F.obj j).X n))
    (hi : ∀ n, Injective (F ⋙ HomologicalComplex.eval _ _ n)) :
    (asComplex.obj F).IsKInjective := by
  have hb : (asComplex.obj F).IsStrictlyGE b := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro n hn
    rw [IsZero.iff_id_eq_zero]
    exact NatTrans.ext (funext fun j => (IsZero.iff_id_eq_zero _).mp (hF n hn j))
  have (n : ℤ) : Injective ((asComplex.obj F).X n) := hi n
  exact CochainComplex.isKInjective_of_injective _ b

end

section
variable {G} {H : Jᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℤ}

private theorem lim_quasiIso (a : G ⟶ H) (ha : ∀ i, QuasiIso (a.app i))
    (hi : (asComplex.obj G).IsKInjective) (hi' : (asComplex.obj H).IsKInjective) :
    QuasiIso ((lim.mapHomologicalComplex (.up ℤ)).map (asComplex.map a)) := by
  let L : (Jᵒᵖ ⥤ Mod) ⥤ Mod := lim
  have : L.Additive := by
    constructor
    intro F G s t
    refine limit.hom_ext fun j => ?_
    simp only [L, lim_map, limMap_π, Preadditive.add_comp, Preadditive.comp_add, NatTrans.app_add]
  have h : QuasiIso (asComplex.map a) := (HomologicalComplex.quasiIso_iff_evaluation _).mpr ha
  obtain ⟨e, he⟩ := (CochainComplex.IsKInjective.quasiIso_iff _).mp h
  rw [← he]
  exact (L.mapHomotopyEquiv e).quasiIso_hom

/-- A pointwise quasi-isomorphism between K-injective diagrams induces
a quasi-isomorphism of any two specified limits. -/
private theorem on_limits (a : G ⟶ H) (ha : ∀ i, QuasiIso (a.app i))
    (hi : (asComplex.obj G).IsKInjective) (hi' : (asComplex.obj H).IsKInjective)
    {s : Cone G} {t : Cone H} (hs : IsLimit s) (ht : IsLimit t)
    (f : s.pt ⟶ t.pt) (hf : ∀ i, f ≫ t.π.app i = s.π.app i ≫ a.app i) : QuasiIso f := by
  let A := HomologicalComplex.isLimitConeOfHasLimitEval G
  let B := HomologicalComplex.isLimitConeOfHasLimitEval H
  let u := hs.conePointUniqueUpToIso A
  let v := ht.conePointUniqueUpToIso B
  let l : (HomologicalComplex.coneOfHasLimitEval G).pt ⟶
      (HomologicalComplex.coneOfHasLimitEval H).pt :=
    (lim.mapHomologicalComplex (.up ℤ)).map (asComplex.map a)
  have hl : QuasiIso l := lim_quasiIso a ha hi hi'
  have e : f ≫ v.hom = u.hom ≫ l := by
    apply B.hom_ext
    intro j
    have he : l ≫ (HomologicalComplex.coneOfHasLimitEval H).π.app j =
        (HomologicalComplex.coneOfHasLimitEval G).π.app j ≫ a.app j := by
      refine HomologicalComplex.Hom.ext (funext fun i => ?_)
      exact limMap_π ((asComplex.map a).f i) j
    rw [Category.assoc, IsLimit.conePointUniqueUpToIso_hom_comp, hf, Category.assoc, he,
      ← Category.assoc, IsLimit.conePointUniqueUpToIso_hom_comp]
  rw [← quasiIso_iff_comp_right f v.hom, e]
  exact quasiIso_comp _ _

end

/-! ## Evaluating products of chain algebras -/

local notation "CA" => ChainAlgebra (CommRingCat.of R)
local notation "Wb" => RelativeAlgebra.weakEquivalences R
local notation "Ev" => ChainAlgebra.evaluation (CommRingCat.of R)
local notation "η" => constComparison (simplexChainsAugmentation R)

section
variable {E : Type 1} [Category.{1} E] [HasProducts.{0} E]
  {L : E ⥤ CochainComplex (ModuleCat.{0} R) ℤ} {G} {F : Jᵒᵖ ⥤ E} (z : F ⋙ L ⟶ G)

/-- Change the coefficients after applying the functor to products. -/
@[expose] def changeCoeff (Y : D) :
    (Bar.bar U F).obj (op Y) ⋙ L ⟶ (bar U G).obj (op Y) where
  app a := piComparison L (Bar.coeff F : Index U Y a → E) ≫
    Limits.Pi.map (fun s : Index U Y a => z.app (op (s.chain.obj 0)))
  naturality := by
    intro a b θ
    apply Descent.AffineBar.hom_ext
    intro s
    erw [Category.assoc, Category.assoc, Pi.map_π, piComparison_comp_π_assoc,
      ← L.map_comp_assoc, Bar.map_π, L.map_comp, Category.assoc, z.naturality,
      Category.assoc, map_π, Category.assoc (piComparison _ _), Pi.map_π_assoc,
      piComparison_comp_π_assoc]
    rfl

private theorem changeCoeff_π {Y : D} {a : Δ} (s : Index U Y a) :
    (changeCoeff U z Y).app a ≫ π G s =
      L.map (Bar.π F s) ≫ z.app (op (s.chain.obj 0)) := by
  unfold changeCoeff
  erw [Category.assoc, Pi.map_π, piComparison_comp_π_assoc]
  rfl

/-- Exactness of products gives invariance for pointwise quasi-isomorphisms. -/
theorem changeCoeff_weak [∀ I : Type, PreservesLimitsOfShape (Discrete I) L]
    (hz : ∀ i, QuasiIso (z.app i)) (Y : D) :
    QuasiIso ((Tot).map (changeCoeff U z Y)) := by
  apply Weighted.quasiIso_total_map
  intro a
  have := Stacks.DerivedProducts.quasiIso_isStableUnderProductsOfShape
    (A := ModuleCat.{0} R) (I := Index U Y a)
  let f (s : Index U Y a) := z.app (op (s.chain.obj 0))
  have hf : QuasiIso (Limits.Pi.map f) :=
    MorphismProperty.limMap (W := HomologicalComplex.quasiIso _ _)
      (Discrete.natTrans (F := Discrete.functor (coeff (F ⋙ L)))
        (G := Discrete.functor (coeff G)) (fun j => f j.as)) (fun j => hz _)
  exact quasiIso_comp (piComparison L (Bar.coeff F : Index U Y a → E)) _ (hφ' := hf)

/-- Change of coefficients commutes with pullback along a base map. -/
theorem changeCoeff_natural {Y Z : D} (f : Y ⟶ Z) :
    Functor.whiskerRight ((Bar.bar U F).map f.op) L ≫ changeCoeff U z Y =
      changeCoeff U z Z ≫ (bar U G).map f.op := by
  refine NatTrans.ext (funext fun a => Descent.AffineBar.hom_ext fun s => ?_)
  erw [NatTrans.comp_app, Category.assoc, changeCoeff_π, ← Category.assoc, Functor.whiskerRight_app,
    ← L.map_comp, Bar.pullback_π, NatTrans.comp_app, Category.assoc, pullback_π, changeCoeff_π]
  rfl

variable [U.Full] [U.Faithful]

private theorem local_square (j : J) :
    (Functor.constComp Δ (F.obj (op j)) L).inv ≫
      Functor.whiskerRight ((Bar.augmentation U F).app (op j)) L ≫
        changeCoeff U z (U.obj j) =
      (Functor.const Δ).map (z.app (op j)) ≫ (augmentation U G).app (op j) := by
  refine NatTrans.ext (funext fun a => Descent.AffineBar.hom_ext fun s => ?_)
  erw [NatTrans.comp_app, Functor.constComp_inv_app, Category.id_comp, NatTrans.comp_app,
    Category.assoc, changeCoeff_π, ← Category.assoc, ← L.map_comp, Bar.augmentation_π,
    NatTrans.comp_app, Category.assoc, augmentation_π]
  exact z.naturality (U.preimage s.base).op

private def expandMap (G : Jᵒᵖ ⥤ Cx) : G ⟶ expanded U G :=
  Functor.whiskerLeft G η ≫ Functor.whiskerRight (augmentation U G) Tot

private theorem augmentation_of_map [∀ I : Type, PreservesLimitsOfShape (Discrete I) L]
    (hz : ∀ i, QuasiIso (z.app i)) (j : Jᵒᵖ) :
    QuasiIso ((Tot).map ((augmentation U G).app j)) := by
  have h := Weighted.quasiIso_total_map (simplexChains R)
    ((Functor.const Δ).map (z.app j)) (fun _ => hz j)
  rw [← quasiIso_iff_comp_left _ _ (hφ := h), ← Functor.map_comp]
  erw [← local_square U z j.unop, Functor.map_comp, Functor.map_comp]
  exact quasiIso_comp _ _ (hφ' := quasiIso_comp _ _ (hφ := quasiIso_prefix U F j.unop L)
    (hφ' := changeCoeff_weak U z hz _))

end

variable [U.Full] [U.Faithful]
variable {G} {F : Jᵒᵖ ⥤ ChainAlgebra (CommRingCat.of R)}
  (z : F ⋙ ChainAlgebra.evaluation (CommRingCat.of R) ⟶ G)

/-- Raise only the hom universe to use the contraction for large-hom coefficients. -/
private theorem augmentation_weak (j : J) :
    QuasiIso ((Tot).map ((augmentation U G).app (op j))) := by
  let e : Cx ≌ ULiftHom.{1} Cx := ULiftHom.equiv
  have : HasProducts.{0} (ULiftHom.{1} Cx) :=
    ⟨fun I => hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape e.inverse⟩
  let z : (G ⋙ e.functor) ⋙ e.inverse ⟶ G := Functor.whiskerLeft G e.unitIso.inv
  exact augmentation_of_map U z (fun i => quasiIso_of_isIso _) (op j)

private theorem expandMap_weak (G : Jᵒᵖ ⥤ Cx) (j : Jᵒᵖ) :
    QuasiIso ((expandMap U G).app j) :=
  quasiIso_comp _ _ (hφ := quasiIso_constComparison_simplexChains (G.obj j))
    (hφ' := augmentation_weak U j.unop)

section
variable {A : ChainAlgebra (CommRingCat.of R)} (c : (Functor.const Jᵒᵖ).obj A ⟶ F)
  {Y : D} (t : IsTerminal Y)

private def overBase (Y : D) := Functor.whiskerRight
  ((constantChains U Y).app A ≫ (allChains U Y).map c) (Ev) ≫ changeCoeff U z Y

private theorem overBase_π {a : Δ} (s : Index U Y a) :
    (overBase U z c Y).app a ≫ π G s =
      (Ev).map (c.app (op (s.chain.obj 0))) ≫ z.app (op (s.chain.obj 0)) := by
  have h : ((constantChains U Y).app A ≫ (allChains U Y).map c).app a ≫ Bar.π F s =
      c.app (op (s.chain.obj 0)) := by
    erw [NatTrans.comp_app, Category.assoc, Bar.barMap_π, Pi.lift_comp_π_assoc, Category.id_comp]
  unfold overBase
  erw [NatTrans.comp_app, Category.assoc, changeCoeff_π, ← Category.assoc,
    Functor.whiskerRight_app, ← (Ev).map_comp, h]

/-- Replicate the legs of a cone over every string, taking the first vertex. -/
@[expose] def replicate (Y : D) {B : Cx} (g : (Functor.const Jᵒᵖ).obj B ⟶ G) :
    (Functor.const Δ).obj B ⟶ (bar U G).obj (op Y) where
  app a := Pi.lift (f := coeff G) (fun s : Index U Y a => g.app (op (s.chain.obj 0)))
  naturality := by
    intro a b θ
    apply Descent.AffineBar.hom_ext
    intro s
    erw [Category.assoc, Pi.lift_comp_π, Category.assoc, map_π, Pi.lift_comp_π_assoc]
    exact g.naturality (s.first θ).op

/-- Change of coefficients from an algebra cone to an additive cone commutes
with the two product replacements. -/
private theorem replicate_iff (Y : D) {B : Cx} (g : (Functor.const Jᵒᵖ).obj B ⟶ G)
    (f : (Ev).obj A ⟶ B) (hf : QuasiIso f) (hz : ∀ i, QuasiIso (z.app i))
    (he : ∀ i, (Ev).map (c.app i) ≫ z.app i = f ≫ g.app i) :
    QuasiIso ((Tot).map (Functor.whiskerRight
      ((constantChains U Y).app A ≫ (allChains U Y).map c) (Ev))) ↔
      QuasiIso ((Tot).map (replicate U Y g)) := by
  have h : overBase U z c Y = (Functor.const Δ).map f ≫ replicate U Y g := by
    refine NatTrans.ext (funext fun a => Descent.AffineBar.hom_ext fun s => ?_)
    erw [overBase_π, NatTrans.comp_app, Category.assoc, Pi.lift_comp_π]
    exact he _
  unfold overBase at h
  have hc := changeCoeff_weak U z hz Y
  have hu := Weighted.quasiIso_total_map (simplexChains R) ((Functor.const Δ).map f) (fun _ => hf)
  erw [← quasiIso_iff_comp_right _ _ (hφ' := hc), ← Functor.map_comp, h, Functor.map_comp,
    quasiIso_iff_comp_left _ _ (hφ := hu)]

private theorem restrict_overBase (i : Jᵒᵖ) :
    overBase U z c Y ≫ (fullCone U G t).π.app i =
      (Functor.const Δ).map ((Ev).map (c.app i) ≫ z.app i) ≫ (augmentation U G).app i := by
  refine NatTrans.ext (funext fun a => Descent.AffineBar.hom_ext fun s => ?_)
  erw [NatTrans.comp_app, Category.assoc, pullback_π, overBase_π,
    NatTrans.comp_app, Category.assoc, augmentation_π, Category.assoc ((Ev).map (c.app i)),
    ← z.naturality, ← Category.assoc, ← (Ev).map_comp, ← c.naturality,
    Functor.const_obj_map, Category.id_comp]
  rfl

private theorem comparison_fac (i : Jᵒᵖ) :
    ((η).app ((Ev).obj A) ≫ (Tot).map (overBase U z c Y)) ≫
        ((Tot).mapCone (fullCone U G t)).π.app i =
      ((Ev).map (c.app i) ≫ z.app i) ≫ (expandMap U G).app i := by
  erw [Category.assoc, ← (Tot).map_comp, restrict_overBase, (Tot).map_comp,
    ← Category.assoc, ← (η).naturality]
  rfl

include U t in
/-- It suffices to test the limit on bounded below injective coefficients.
Here the full resolution at the terminal presheaf computes that limit. -/
private theorem small_iff (hz : ∀ i, QuasiIso (z.app i))
    (b : ℤ) (hb : ∀ n < b, ∀ i, IsZero ((G.obj i).X n))
    (hi : ∀ n, Injective (G ⋙ HomologicalComplex.eval _ _ n))
    (s : Cone G) (hs : IsLimit s) (d : (Ev).obj A ⟶ s.pt)
    (he : ∀ i, d ≫ s.π.app i = (Ev).map (c.app i) ≫ z.app i) :
    QuasiIso ((Tot).map (Functor.whiskerRight
      ((constantChains U Y).app A ≫ (allChains U Y).map c) (Ev))) ↔ QuasiIso d := by
  let a := expandMap U G
  let l := totalConeLimit U G t
  let r : Cone (expanded U G) := ⟨s.pt, s.π ≫ a⟩
  let g := l.lift r
  have hg : QuasiIso g :=
    on_limits a (expandMap_weak U G) (kInjective G b hb hi)
      (kInjective _ b (fun n => bounded U G n b hb) (fun n => injective U G n hi))
      hs l g (fun i => l.fac r i)
  have eq : (η).app ((Ev).obj A) ≫ (Tot).map (overBase U z c Y) = d ≫ g := by
    apply l.hom_ext
    intro i
    erw [comparison_fac U z c t, Category.assoc d, l.fac r i, NatTrans.comp_app, ← Category.assoc d, he]
    rfl
  have hu := quasiIso_constComparison_simplexChains ((Ev).obj A)
  have hc := changeCoeff_weak U z hz Y
  erw [← quasiIso_iff_comp_right _ _ (hφ' := hc), ← Functor.map_comp,
    ← quasiIso_iff_comp_left _ _ (hφ := hu)]
  erw [eq]
  exact quasiIso_iff_comp_right d g (hφ' := hg)

end

section

open Descent.Coherent
variable {C K : Type*} [Category* C] [Category* K] (P : MorphismProperty C)

private theorem reflect_limit (e : Jᵒᵖ ≌ K) {B : C} {H : K ⥤ C}
    (b : (Functor.const K).obj B ⟶ H)
    (h : IsHomotopyLimitCone P (Functor.whiskerLeft e.functor b)) :
    IsHomotopyLimitCone P b := by
  apply (cone_iff P b).mpr
  intro A
  let V₁ := diagramEquivalences P Jᵒᵖ
  let V₂ := diagramEquivalences P K
  let r : V₂ ≤ V₁.inverseImage e.congrLeft.inverse := fun _ _ _ h i => h (e.functor.obj i)
  let l : V₁ ≤ V₂.inverseImage e.congrLeft.functor := fun _ _ _ h i => h (e.inverse.obj i)
  have hb := push_equivalence e.congrLeft l r ((Functor.const K).obj A) H
  apply (Function.Bijective.of_comp_iff' hb _).mp
  rw [Function.comp_def]
  have he (f : P.Q.obj A ⟶ P.Q.obj B) :
      push e.congrLeft.inverse r
          (push (Functor.const K) (W := P) (V := V₂) (fun _ _ _ h _ => h) f ≫ V₂.Q.map b) =
        push (Functor.const Jᵒᵖ) (W := P) (V := V₁) (fun _ _ _ h _ => h) f ≫
          V₁.Q.map (Functor.whiskerLeft e.functor b) := by
    erw [push_comp, push_map, push_push]
    rfl
  erw [funext he]
  exact (cone_iff P _).mp h A

end

/-- A cone of complexes on an essentially small category gives an explicit
map on simplex totals. We use the terminal presheaf so that the indexing
strings have no extra endpoint data. -/
@[expose] def test {K : Type*} [Category.{0} K] (e : Jᵒᵖ ≌ K) {B : Cx} {N : K ⥤ Cx}
    (g : (Functor.const K).obj B ⟶ N) :=
  (Tot).map (replicate (yoneda : J ⥤ Jᵒᵖ ⥤ Type) (⊤_ (Jᵒᵖ ⥤ Type))
    (G := e.functor ⋙ N) (Functor.whiskerLeft e.functor g))

private theorem terminal_test {B : Cx} (g : (Functor.const Jᵒᵖ).obj B ⟶ G)
    {Y : D} (t : IsTerminal Y) (j : J) (ht : IsTerminal (U.obj j)) (hg : IsIso (g.app (op j))) :
    QuasiIso ((Tot).map (replicate U Y g)) := by
  let e := ht.uniqueUpToIso t
  have h : replicate U Y g ≫ (bar U G).map e.hom.op =
      (Functor.const Δ).map (g.app (op j)) ≫ (augmentation U G).app (op j) := by
    refine NatTrans.ext (funext fun a => Descent.AffineBar.hom_ext fun s => ?_)
    erw [NatTrans.comp_app, Category.assoc, pullback_π, Pi.lift_comp_π, NatTrans.comp_app,
      Category.assoc, augmentation_π, ← g.naturality (U.preimage s.base).op,
      Functor.const_obj_map, Category.id_comp]
    rfl
  rw [← quasiIso_iff_comp_right _ ((Tot).map ((bar U G).map e.hom.op)), ← Functor.map_comp,
    h, Functor.map_comp]
  exact quasiIso_comp _ _ (hφ' := augmentation_weak U j)

/-- If the indexing category has an initial object, it is enough to test
the leg there. This argument works for any additive coefficients. -/
theorem test_of_initial {K : Type*} [Category.{0} K] (e : Jᵒᵖ ≌ K) {B : Cx} {N : K ⥤ Cx}
    (g : (Functor.const K).obj B ⟶ N) {i : K} (hi : IsInitial i) (hg : IsIso (g.app i)) :
    QuasiIso (test e g) := by
  let j := e.inverse.obj i
  have hj := terminalUnopOfInitial (hi.isInitialObj e.inverse i)
  have h : IsIso (g.app (e.functor.obj j)) := by
    have w := g.naturality (e.counitIso.inv.app i)
    erw [Functor.const_obj_map, Category.id_comp] at w
    change IsIso (g.app ((e.inverse ⋙ e.functor).obj i))
    erw [w]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hg (N.map_isIso _)
  exact terminal_test (G := e.functor ⋙ N) yoneda (Functor.whiskerLeft e.functor g)
    terminalIsTerminal j.unop (hj.isTerminalObj yoneda _) h

section
variable {K : Type*} [Category.{0} K] (e : Jᵒᵖ ≌ K) {A : ChainAlgebra (CommRingCat.of R)}
  {H : K ⥤ ChainAlgebra (CommRingCat.of R)} (c : (Functor.const K).obj A ⟶ H)

/-- The simplex test for a strict algebra cone, using a small model. -/
@[expose] def algebraTest :=
  let U₀ : J ⥤ Jᵒᵖ ⥤ Type := yoneda
  let Y := ⊤_ (Jᵒᵖ ⥤ Type)
  (Tot).map (Functor.whiskerRight ((constantChains U₀ Y).app A ≫
    (allChains U₀ Y).map (Functor.whiskerLeft e.functor c)) (Ev))

/-- Detect the limit using any objectwise equivalent cone of complexes. -/
theorem test_iff {B : Cx} {N : K ⥤ Cx} (g : (Functor.const K).obj B ⟶ N)
    (f : (Ev).obj A ⟶ B) (hf : QuasiIso f) (u : H ⋙ Ev ⟶ N) (hu : ∀ i, QuasiIso (u.app i))
    (he : ∀ i, (Ev).map (c.app i) ≫ u.app i = f ≫ g.app i) :
    QuasiIso (algebraTest e c) ↔ QuasiIso (test e g) :=
  replicate_iff (G := e.functor ⋙ N) (F := e.functor ⋙ H) yoneda
    (Functor.whiskerLeft e.functor u) (Functor.whiskerLeft e.functor c) (⊤_ (Jᵒᵖ ⥤ Type))
    (Functor.whiskerLeft e.functor g) f hf (fun i => hu (e.functor.obj i))
    (fun i => he (e.functor.obj i))

/-- This gives coherent representability in the localization of algebra diagrams. -/
theorem of_test (h : QuasiIso (algebraTest e c)) : IsHomotopyLimitCone (Wb) c :=
  reflect_limit (Wb) e c
    (of_bar (yoneda : J ⥤ Jᵒᵖ ⥤ Type) terminalIsTerminal (Functor.whiskerLeft e.functor c) h)

/-- The test computes the map to the limit of any bounded below injective
model of the underlying diagram. -/
theorem injective_iff {N : K ⥤ Cx} (u : H ⋙ Ev ⟶ N) (hu : ∀ i, QuasiIso (u.app i))
    (b : ℤ) (hb : ∀ n < b, ∀ i, IsZero ((N.obj i).X n))
    (hi : ∀ n, Injective (N ⋙ HomologicalComplex.eval _ _ n))
    (s : Cone N) (hs : IsLimit s) (d : (Ev).obj A ⟶ s.pt)
    (he : ∀ i, d ≫ s.π.app i = (Ev).map (c.app i) ≫ u.app i) :
    QuasiIso (algebraTest e c) ↔ QuasiIso d := by
  let U₀ : J ⥤ Jᵒᵖ ⥤ Type := yoneda
  have h := (Functor.Initial.isLimitWhiskerEquiv e.functor s).symm hs
  exact small_iff (F := e.functor ⋙ H) (G := e.functor ⋙ N) U₀
    (Functor.whiskerLeft e.functor u) (Functor.whiskerLeft e.functor c)
    terminalIsTerminal (fun i => hu (e.functor.obj i)) b (fun n hn i => hb n hn (e.functor.obj i))
    (fun n => e.congrLeft.inverse.injective_obj_of_injective (hi n))
    _ h d (fun i => he (e.functor.obj i))

end

end Masullo.Complete.CrystallineSite.Comparison.Replacement
