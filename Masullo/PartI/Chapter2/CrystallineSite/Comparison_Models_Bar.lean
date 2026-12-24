module

public import Masullo.PartI.Chapter2.CrystallineSite.Comparison_Detection
public import Masullo.PartI.Chapter2.CrystallineSite.Comparison_Models_Points
import Masullo.PartI.Chapter2.CrystallineSite.Comparison_Models_Bar_Imports

/-!
# The additive bar comparison for a presentation by local cones

We adapt the product calculations of `Comparison_Detection` to limits
over the category of all charts mapping to an arbitrary base. Restriction
of a homotopy equivalence of complexes of diagrams commutes with taking
these limits. The local cone hypothesis then replaces the indexing category
by the presentation, both for sections and for injective resolutions.
-/

noncomputable section
namespace Masullo.Complete.CrystallineSite.Comparison.Presentation
open Replacement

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
private theorem expanded_injective (hG : ∀ q, Injective (G ⋙ HomologicalComplex.eval _ _ q)) :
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
variable (Y : D)

private def fullCone : Cone ((CostructuredArrow.proj U Y).op ⋙ U.op ⋙ bar U G) where
  pt := (bar U G).obj (op Y)
  π := {
    app j := (bar U G).map j.unop.hom.op
    naturality i j f := by
      erw [Functor.const_obj_map, Category.id_comp, Functor.comp_map, Functor.comp_map,
        ← Functor.map_comp, ← op_comp, CostructuredArrow.w] }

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
    IsLimit ((((evaluation Δ Cx).obj a) ⋙ L).mapCone (fullCone U G Y)) := by
  let u (s : Index U Y a) := CostructuredArrow.mk (S := U) s.t
  let base (s : Index U Y a) : Index U (U.obj (u s).left) a := ⟨s.chain, 𝟙 _⟩
  let leg (c : Cone (((CostructuredArrow.proj U Y).op ⋙ U.op ⋙ bar U G) ⋙
      ((evaluation Δ Cx).obj a) ⋙ L)) (s : Index U Y a) :=
    c.π.app (op (u s)) ≫ L.map (π G (base s))
  refine { lift := fun c => Fan.IsLimit.lift (projections U G L a Y) (leg c)
           fac := ?_, uniq := ?_ }
  · intro c j
    apply Fan.IsLimit.hom_ext (projections U G L a (U.obj j.unop.left))
    intro s
    let f := j.unop.hom
    let k := U.preimage s.t
    let v : u (s.post f) ⟶ j.unop := CostructuredArrow.homMk k
      (congrArg (· ≫ f) (U.map_preimage s.t))
    have h := c.w v.op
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
    have h : (base s).post ((u s).hom) = s := by
      dsimp only [base, Index.post]
      rw [Category.id_comp]
      rfl
    change m ≫ L.map (π G s) = c.π.app (op (u s)) ≫ L.map (π G (base s))
    rw [← hm, Category.assoc]
    erw [pull_proj]
    have e := Pi.π_comp_eqToHom (coeff G) h
    erw [eqToHom_refl, Category.comp_id] at e
    rw [show π G ((base s).post (u s).hom) = π G s from e]
    rfl

end

/-- The total over the base is the limit of all the totals over representables. -/
private def totalConeLimit [U.Full] [U.Faithful] :
    IsLimit ((Tot).mapCone (fullCone U G Y)) :=
  totalLimit _ (fun a => fullLimit U G Y (𝟭 _) a)

end

section
variable {K : Type} [SmallCategory K] (T : K ⥤ Jᵒᵖ)
variable {G} {H : Jᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℤ}

private theorem lim_quasiIso (a : G ⟶ H) (ha : ∀ i, QuasiIso (a.app i))
    (hi : (asComplex.obj G).IsKInjective) (hi' : (asComplex.obj H).IsKInjective) :
    QuasiIso ((lim.mapHomologicalComplex (.up ℤ)).map (asComplex.map (Functor.whiskerLeft T a))) := by
  let L : (Jᵒᵖ ⥤ Mod) ⥤ Mod := (Functor.whiskeringLeft _ _ Mod).obj T ⋙ lim
  have : L.Additive := by
    constructor
    intro F G s t
    refine limit.hom_ext fun j => ?_
    dsimp only [L, Functor.comp_map]
    erw [limMap_π, Preadditive.add_comp, limMap_π, limMap_π, ← Preadditive.comp_add]
    rfl
  have h : QuasiIso (asComplex.map a) := (HomologicalComplex.quasiIso_iff_evaluation _).mpr ha
  obtain ⟨e, he⟩ := (CochainComplex.IsKInjective.quasiIso_iff _).mp h
  change QuasiIso ((L.mapHomologicalComplex (.up ℤ)).map (asComplex.map a))
  rw [← he]
  exact (L.mapHomotopyEquiv e).quasiIso_hom

/-- A pointwise quasi-isomorphism between K-injective diagrams induces
a quasi-isomorphism of any two specified limits. -/
private theorem on_limits (a : G ⟶ H) (ha : ∀ i, QuasiIso (a.app i))
    (hi : (asComplex.obj G).IsKInjective) (hi' : (asComplex.obj H).IsKInjective)
    {s : Cone (T ⋙ G)} {t : Cone (T ⋙ H)} (hs : IsLimit s) (ht : IsLimit t)
    (f : s.pt ⟶ t.pt) (hf : ∀ i, f ≫ t.π.app i = s.π.app i ≫ a.app (T.obj i)) : QuasiIso f := by
  let A := HomologicalComplex.isLimitConeOfHasLimitEval (T ⋙ G)
  let B := HomologicalComplex.isLimitConeOfHasLimitEval (T ⋙ H)
  let u := hs.conePointUniqueUpToIso A
  let v := ht.conePointUniqueUpToIso B
  let l : (HomologicalComplex.coneOfHasLimitEval (T ⋙ G)).pt ⟶
      (HomologicalComplex.coneOfHasLimitEval (T ⋙ H)).pt :=
    (lim.mapHomologicalComplex (.up ℤ)).map (asComplex.map (Functor.whiskerLeft T a))
  have hl : QuasiIso l := lim_quasiIso T a ha hi hi'
  have e : f ≫ v.hom = u.hom ≫ l := by
    apply B.hom_ext
    intro j
    have he : l ≫ (HomologicalComplex.coneOfHasLimitEval (T ⋙ H)).π.app j =
        (HomologicalComplex.coneOfHasLimitEval (T ⋙ G)).π.app j ≫ a.app (T.obj j) := by
      refine HomologicalComplex.Hom.ext (funext fun i => ?_)
      exact limMap_π ((asComplex.map (Functor.whiskerLeft T a)).f i) j
    rw [Category.assoc, IsLimit.conePointUniqueUpToIso_hom_comp, hf, Category.assoc, he,
      ← Category.assoc, IsLimit.conePointUniqueUpToIso_hom_comp]
  rw [← quasiIso_iff_comp_right f v.hom, e]
  exact quasiIso_comp _ _

end

local notation "η" => constComparison (simplexChainsAugmentation R)

section
variable {E : Type 1} [Category.{1} E] [HasProducts.{0} E]
  {L : E ⥤ CochainComplex (ModuleCat.{0} R) ℤ} {G} {F : Jᵒᵖ ⥤ E} (z : F ⋙ L ⟶ G)

private theorem changeCoeff_π {Y : D} {a : Δ} (s : Index U Y a) :
    (changeCoeff U z Y).app a ≫ π G s =
      L.map (Bar.π F s) ≫ z.app (op (s.chain.obj 0)) := by
  unfold changeCoeff
  erw [Category.assoc, Pi.map_π, piComparison_comp_π_assoc]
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
variable {G}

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

section Terminal
variable {Y : D} (t : IsTerminal Y)

private def terminalArrows : (𝟭 J) ⋙ U ⟶ (Functor.const J).obj Y where
  app _ := t.from _
  naturality _ _ _ := t.hom_ext _ _

private theorem terminalLocal : Local ⊥ U (𝟭 J) (terminalArrows U t) where
  cover f := ⟨⊤, GrothendieckTopology.top_mem _ _, fun B _ _ => ⟨B, 𝟙 _, t.hom_ext _ _⟩⟩
  pair f g _ := by
    refine ⟨⊤, GrothendieckTopology.top_mem _ _, fun B b _ =>
      ⟨B, b ≫ f, b ≫ g, 𝟙 _, Category.id_comp _, Category.id_comp _⟩⟩
  parallel u v f e := by
    refine ⟨⊤, GrothendieckTopology.top_mem _ _, fun B b _ =>
      ⟨B, b ≫ f, 𝟙 _, ?_, Category.id_comp _⟩⟩
    exact (Category.assoc _ _ _).trans ((congrArg (b ≫ ·) e).trans (Category.assoc _ _ _).symm)

variable {B : CochainComplex (ModuleCat.{0} R) ℤ} (z : (Functor.const Jᵒᵖ).obj B ⟶ G)

private theorem restrict_replicate (i : Jᵒᵖ) :
    replicate U Y z ≫ (bar U G).map (t.from (U.obj i.unop)).op =
      (Functor.const Δ).map (z.app i) ≫ (augmentation U G).app i := by
  refine NatTrans.ext (funext fun a => Descent.AffineBar.hom_ext fun s => ?_)
  erw [NatTrans.comp_app, Category.assoc, pullback_π,
    NatTrans.comp_app, Category.assoc, augmentation_π]
  dsimp only [replicate, Descent.AffineBar.π, Functor.const_map_app]
  erw [Pi.lift_comp_π]
  exact ((Category.id_comp _).symm.trans (z.naturality (U.preimage s.base).op))

private theorem comparison_fac (i : Jᵒᵖ) :
    ((η).app B ≫ (Tot).map (replicate U Y z)) ≫
        (Tot).map ((bar U G).map (t.from (U.obj i.unop)).op) =
      z.app i ≫ (expandMap U G).app i := by
  erw [Category.assoc, ← (Tot).map_comp, restrict_replicate, (Tot).map_comp,
    ← Category.assoc, ← (η).naturality]
  rfl

-- For a terminal base, the identity presentation satisfies the local
-- conditions for the bottom topology. This computes the test on a limit
-- cone without assuming that any of its legs is invertible.
include U t in
private theorem terminal_test (b : ℤ) (hb : ∀ n < b, ∀ i, IsZero ((G.obj i).X n))
    (hi : ∀ n, Injective (G ⋙ HomologicalComplex.eval _ _ n))
    (s : Cone G) (hs : IsLimit s) :
    QuasiIso ((Tot).map (replicate U Y s.π)) := by
  let c : Cone ((CostructuredArrow.proj U Y).op ⋙ expanded U G) :=
    (Tot).mapCone (fullCone U G Y)
  let l := inducedLimit c (terminalLocal U t) (Presheaf.isSheaf_bot (expanded U G))
    (totalConeLimit U G Y)
  have hu := quasiIso_constComparison_simplexChains s.pt
  rw [← quasiIso_iff_comp_left _ _ (hφ := hu)]
  exact on_limits (𝟭 Jᵒᵖ) (expandMap U G) (expandMap_weak U G) (kInjective G b hb hi)
    (kInjective _ b (fun n => bounded U G n b hb) (fun n => expanded_injective U G n hi))
    hs l _ (comparison_fac U t s.π)

end Terminal

section
variable {K : Type} [SmallCategory K] {q : K ⥤ J}
  {Y : D} {p : q ⋙ U ⟶ (Functor.const K).obj Y} {H : GrothendieckTopology J}

private theorem sheaf (G : Jᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℤ)
    (hs : ∀ n, Presheaf.IsSheaf H (G ⋙ HomologicalComplex.eval _ _ n)) :
    Presheaf.IsSheaf H G := by
  rw [Presheaf.isSheaf_iff_isLimit]
  intro X S hS
  exact ⟨HomologicalComplex.isLimitOfEval _ _ (fun n =>
    ((Presheaf.isSheaf_iff_isLimit _ _).mp (hs n) S hS).some)⟩

/-- Paper: Complete I.2.1.2.1, p. 56.
Reconstruction: the ordinary limit cone on the presentation computes its
bar total and maps by quasi-isomorphisms to the cone on the extended bar. -/
public theorem comparison (h : Local H U q p)
    (hc : (⊤ : ObjectProperty (GrothendieckTopology.Point.{0} H)).IsConservativeFamilyOfPoints)
    (G : Jᵒᵖ ⥤ CochainComplex (ModuleCat.{0} R) ℤ)
    (hs : ∀ n, Presheaf.IsSheaf H (G ⋙ HomologicalComplex.eval _ _ n))
    (hi : ∀ n, Injective (⟨_, hs n⟩ : Sheaf H Mod))
    (hb : ∃ b : ℤ, ∀ n < b, ∀ c, IsZero ((G.obj c).X n)) :
    ∃ (s : Cone (q.op ⋙ G)) (a : G ⟶ U.op ⋙ bar U G ⋙ Tot)
      (d : s.pt ⟶ (bar U G ⋙ Tot).obj (op Y)),
      QuasiIso ((Tot).map (replicate (yoneda : K ⥤ Kᵒᵖ ⥤ Type) (⊤_ (Kᵒᵖ ⥤ Type)) s.π)) ∧
      (∀ j, QuasiIso (a.app j)) ∧ QuasiIso d ∧
      ∀ k, s.π.app k ≫ a.app (q.op.obj k) = d ≫ (bar U G ⋙ Tot).map (p.app k.unop).op := by
  obtain ⟨b, hb⟩ := hb
  let T := (CostructuredArrow.proj U Y).op
  let c := limit.cone (T ⋙ G)
  let s := induced c p
  have hG (n : ℤ) : Injective (G ⋙ HomologicalComplex.eval _ _ n) :=
    (sheafificationAdjunction H Mod).map_injective _ (hi n)
  let a := expandMap U G
  let l := totalConeLimit U G Y
  let r : Cone (T ⋙ expanded U G) := ⟨c.pt, c.π ≫ Functor.whiskerLeft T a⟩
  let d := l.lift r
  refine ⟨s, a, d, ?_, expandMap_weak U G, ?_, ?_⟩
  · exact terminal_test yoneda terminalIsTerminal b (fun n hn i => hb n hn (q.op.obj i))
      (fun n => injective R h hc _ (hi n)) s
      (inducedLimit c h (sheaf G hs) (limit.isLimit _))
  · exact on_limits T a (expandMap_weak U G) (kInjective G b hb hG)
      (kInjective _ b (fun n => bounded U G n b hb) (fun n => expanded_injective U G n hG))
      (limit.isLimit _) l d (fun i => l.fac r i)
  · intro k
    exact (l.fac r (op (CostructuredArrow.mk (S := U) (p.app k.unop)))).symm

end

end Masullo.Complete.CrystallineSite.Comparison.Presentation
