module

public import Masullo.PartII.Chapter3.Comparisons.CompletedSiteAlgebrasEtaleNorm_Change

/-!
# Restriction of the comparison with cochains on strings

Paper: Complete Theorem II.3.7.1.4, pp. 205–206 (setup). Let `v : T ⥤ C` be a functor of index
categories, `F` and `F'` diagrams of cosimplicial modules on `C` and on `T`, and `a : v ⋙ F ⟶ F'` a
map. The comparison of the derived limit of normalized cochains with cochains on strings commutes
with restriction along `v` followed by `a` (`stringComparison_reindex`).
-/

public section
noncomputable section

namespace Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm

open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open Masullo.Foundations Masullo.PartII.Chapter2 Masullo.PartII.Chapter3.CompletedFunctoriality
open StringCobar PrimewiseComparisonUncompleted
open DerivedCategory.Plus (Q)
open scoped Simplicial

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] ChartSite.instHasLimitsModule ChartSite.instGrothendieckDiagram
  ChartSite.instLimAdditive

local notation "R(" F ")" => Functor.rightDerivedFunctorPlus F
local notation "η(" F ")" => Functor.rightDerivedFunctorPlusUnit F
local notation "Alt" => alternatingCofaceMapComplex _

variable {A : Type u} [CommRing A] {C T : Type (u + 1)} [Category.{u} C] [Category.{u} T]
  (v : T ⥤ C)

local notation "v₁" => Functor.prod v (𝟭 SimplexCategory)

/-! ### Strings under an object -/

section Under
variable {G : C × SimplexCategory ⥤ ModuleCat.{u + 1} A}
  {G' : T × SimplexCategory ⥤ ModuleCat.{u + 1} A} (b : v.prod (𝟭 SimplexCategory) ⋙ G ⟶ G')

/-- Restriction of the cochains on strings under the objects, along `v`. -/
@[expose] def underPull : underCosimp G ⋙ pullDiagrams A v ⟶ underCosimp G' where
  app n :=
    { app := fun c => ModuleCat.ofHom (X := (underObj G n.len).obj (v.obj c))
        (Y := (underObj G' n.len).obj c)
        { toFun := fun x σ g => (b.app _).hom (x (σ ⋙ v₁) (v.map g))
          map_add' := fun _ _ => funext fun _ => funext fun _ => map_add _ _ _
          map_smul' := fun _ _ => funext fun _ => funext fun _ => map_smul _ _ _ }
      naturality := fun c c' h => by
        refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun σ => funext fun g => ?_)
        exact congrArg (fun t => (b.app _).hom (x (σ ⋙ v₁) t)) (v.map_comp h g).symm }
  naturality i j θ := by
    refine NatTrans.ext (funext fun c => ModuleCat.hom_ext (LinearMap.ext fun x =>
      funext fun σ => funext fun g => ?_))
    refine (ConcreteCategory.congr_hom (b.naturality
      (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last i.len)))))) _).trans ?_
    refine congrArg (fun t => (G'.map (σ.map (homOfLE (Fin.le_last
      (θ.toOrderHom (Fin.last i.len)))))).hom ((b.app _).hom
        (x ((θ.toOrderHom.monotone.functor ⋙ σ) ⋙ v₁) t))) ?_
    exact (v.map_comp g _).symm

/-- Restriction of diagrams on `C × Δ`, in each simplicial degree. -/
@[expose] def flipPull : (Functor.curry.obj G).flip ⋙ pullDiagrams A v ⟶
    (Functor.curry.obj G').flip where
  app a :=
    { app := fun c => b.app (c, a)
      naturality := fun c c' h => b.naturality (X := (c, a)) (Y := (c', a)) (h, 𝟙 a) }
  naturality a a' θ := by
    refine NatTrans.ext (funext fun c => ?_)
    have h := b.naturality (X := (c, a)) (Y := (c, a')) (𝟙 c, θ)
    have e : G.map (X := (v.obj c, a)) (Y := (v.obj c, a')) (𝟙 _, θ) =
        G.map (X := (v.obj c, a)) (Y := (v.obj c, a')) (v.map (𝟙 c), θ) :=
      congrArg (fun t => G.map (X := (v.obj c, a)) (Y := (v.obj c, a')) (t, θ))
        (v.map_id c).symm
    exact (congrArg (· ≫ b.app (c, a')) e).trans h

/-- The comparison with cochains on strings under the objects commutes with restriction. -/
theorem toUnder_pull : Functor.whiskerRight (toUnder G) (pullDiagrams A v) ≫ underPull v b =
    flipPull v b ≫ toUnder G' := by
  refine NatTrans.ext (funext fun a => NatTrans.ext (funext fun c => ModuleCat.hom_ext
    (LinearMap.ext fun x => underObj_ext fun σ g => ?_)))
  have h := ConcreteCategory.congr_hom (b.naturality (X := (c, a)) (Y := σ.obj (Fin.last a.len))
    (g ≫ (σ.map (homOfLE (Fin.zero_le (Fin.last a.len)))).1, lastVertices σ)) x
  refine Eq.trans ?_ h
  refine congrArg (b.app (σ.obj (Fin.last a.len))).hom ?_
  exact congrArg (fun t => (G.map (X := (v.obj c, a)) (Y := (v₁).obj (σ.obj (Fin.last a.len)))
    (t, lastVertices σ)).hom x) (v.map_comp _ _).symm

private theorem alt_pull {B E : Type*} [Category* B] [Category* E] [Preadditive B] [Preadditive E]
    (F : B ⥤ E) [F.Additive] {X : CosimplicialObject E} {Y : CosimplicialObject B}
    (φ : Y ⋙ F ⟶ X) (n : ℕ) :
    φ.app ⦋n⦌ ≫ (AlternatingCofaceMapComplex.obj X).d n (n+1) =
      F.map ((AlternatingCofaceMapComplex.obj Y).d n (n+1)) ≫ φ.app ⦋n+1⦌ := by
  simp only [AlternatingCofaceMapComplex.obj, CochainComplex.of_d,
    AlternatingCofaceMapComplex.objD, Functor.map_sum, Functor.map_zsmul,
    Preadditive.comp_sum, Preadditive.sum_comp, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp]
  exact Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (φ.naturality (SimplexCategory.δ i)).symm

/-- Restriction of the complex of cochains on strings under the objects. -/
@[expose] def underComplexPull :
    ((pullDiagrams A v).mapHomologicalComplex (.up ℕ)).obj (underComplex G) ⟶ underComplex G' where
  f n := (underPull v b).app ⦋n⦌
  comm' := by
    rintro n _ rfl
    exact alt_pull (pullDiagrams A v) (underPull v b) n

/-- The bounded below form of `underComplexPull`. -/
@[expose] def underPullPlus :
    (pullDiagrams A v).mapCochainComplexPlus.obj (natPlus.obj (underComplex G)) ⟶
      natPlus.obj (underComplex G') :=
  (natPlusIso (pullDiagrams A v) (underComplex G)).hom ≫ natPlus.map (underComplexPull v b)

private theorem conj {D : Type*} [Category* D] {S S' X Y : D} (s : S ≅ X) (f : X ⟶ Y) (s' : S' ≅ Y)
    (q : S ⟶ S') (h : s.hom ≫ f = q ≫ s'.hom) : f ≫ s'.inv = s.inv ≫ q := by
  rw [Iso.comp_inv_eq, Category.assoc, ← h, Iso.inv_hom_id_assoc]

private theorem legs {D : Type*} [Category* D] {S S' X Y Y' K K' : D} (s : S ⟶ X) (l : X ⟶ Y)
    (p : Y ⟶ Y') (q : S ⟶ S') (s' : S' ⟶ Y') (π₁ : X ⟶ K) (π₂ : Y ⟶ K) (π₃ : Y' ⟶ K') (m : K ⟶ K')
    (g : S ⟶ K) (g' : S' ⟶ K') (h₁ : s ≫ π₁ = g) (h₂ : s' ≫ π₃ = g') (h₃ : l ≫ π₂ = π₁)
    (h₄ : p ≫ π₃ = π₂ ≫ m) (h₅ : g ≫ m = q ≫ g') : (s ≫ l ≫ p) ≫ π₃ = (q ≫ s') ≫ π₃ := by
  rw [Category.assoc, Category.assoc, h₄, reassoc_of% h₃, reassoc_of% h₁, h₅, Category.assoc, h₂]

private theorem underLimit_pull :
    ((NatTrans.mapHomologicalComplex (limitPull (A := A) v) (.up ℕ)).app (underComplex G) ≫
      (lim.mapHomologicalComplex (.up ℕ)).map (underComplexPull v b)) ≫ (underLimit G').inv =
        (underLimit G).inv ≫ (Alt).map (stringPull v₁ b) := by
  refine conj (underLimit G) _ (underLimit G') _ ?_
  refine HomologicalComplex.hom_ext _ _ fun n => limit.hom_ext fun c => ?_
  have h₁ := underLimit_π G n (v.obj c)
  have h₂ := underLimit_π G' n c
  have h₃ : (limitPull v).app (underObj G n) ≫ limit.π (v ⋙ underObj G n) c =
    limit.π (underObj G n) (v.obj c) := limit.pre_π _ _ _
  have h₄ : lim.map ((underComplexPull v b).f n) ≫ limit.π (underObj G' n) c =
    limit.π (v ⋙ underObj G n) c ≫ ((underComplexPull v b).f n).app c := limit.map_π _ _
  have h₅ : (underLeg G (v.obj c)).app ⦋n⦌ ≫ ((underComplexPull v b).f n).app c =
      (stringPull v₁ b).app ⦋n⦌ ≫ (underLeg G' c).app ⦋n⦌ :=
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  exact legs _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅

private theorem underLimitPlus_pull :
    (limitPull (A := A) v).mapCochainComplexPlus.app (natPlus.obj (underComplex G)) ≫
        (lim : (T ⥤ ModuleCat.{u + 1} A) ⥤ _).mapCochainComplexPlus.map (underPullPlus v b) ≫
          (underLimitPlus G').hom =
      (underLimitPlus G).hom ≫ stringPullPlus v₁ b := by
  have h := natPlusIso_change lim (pullDiagrams A v) lim (limitPull (A := A) v) (underComplex G)
    (underComplexPull v b)
  have h' := (natPlus.map_comp _ _).symm.trans
    ((congrArg natPlus.map (underLimit_pull v b)).trans (natPlus.map_comp _ _))
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ _) h).trans ((Category.assoc _ _ _).trans ?_)
  exact (congrArg (_ ≫ ·) h').trans (Category.assoc _ _ _).symm

private theorem paste_unit {D : Type*} [Category* D] {X₀ X₁ X₂ X₃ Y₀ Y₁ Y₂ Y₃ : D} (η₀ : X₀ ⟶ X₁)
    (d : X₁ ⟶ X₂) (m : X₂ ⟶ X₃) (w : X₃ ⟶ Y₃) (a : X₀ ⟶ Y₀) (η₁ : Y₀ ⟶ X₂) (a' : Y₀ ⟶ Y₁)
    (η₂ : Y₁ ⟶ X₃) (l : Y₁ ⟶ Y₃) (w' : X₁ ⟶ Y₂) (p : Y₂ ⟶ Y₃) (l' : X₀ ⟶ Y₂)
    (h₁ : η₀ ≫ d = a ≫ η₁) (h₂ : η₁ ≫ m = a' ≫ η₂) (h₃ : η₂ ≫ w = l) (h₄ : η₀ ≫ w' = l')
    (h₅ : a ≫ a' ≫ l = l' ≫ p) : η₀ ≫ (d ≫ m) ≫ w = η₀ ≫ w' ≫ p := by
  rw [Category.assoc, reassoc_of% h₁, reassoc_of% h₂, h₃, h₅, reassoc_of% h₄]

/-- The derived limit of cochains on strings under the objects commutes with restriction. -/
theorem underArrow_pull :
    ((derivedPull v).app (natPlus.obj (underComplex G)) ≫
        R((lim : (T ⥤ ModuleCat.{u + 1} A) ⥤ _)).map (Q.map (underPullPlus v b))) ≫
          underArrow G' = underArrow G ≫ Q.map (stringPullPlus v₁ b) := by
  have := under_unit_isIso G
  refine (cancel_epi (η((lim : (C ⥤ ModuleCat.{u + 1} A) ⥤ _)).app
    (natPlus.obj (underComplex G)))).mp ?_
  have h₁ := derivedChange_fac lim lim (pullDiagrams A v) (limitPull v)
    (natPlus.obj (underComplex G))
  have h₂ := (η((lim : (T ⥤ ModuleCat.{u + 1} A) ⥤ _)).naturality (underPullPlus v b)).symm
  refine paste_unit _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ (underArrow_unit G') (underArrow_unit G) ?_
  refine (congrArg (_ ≫ ·) (Q.map_comp _ _).symm).trans ((Q.map_comp _ _).symm.trans ?_)
  exact (congrArg Q.map (underLimitPlus_pull v b)).trans (Q.map_comp _ _)

end Under

/-! ### The next universe -/

section Raise
variable [EssentiallySmall.{u} C] [EssentiallySmall.{u} T]

private theorem liftLimit_pull (Z : C ⥤ ModuleCat.{u} A) :
    (ModuleCat.uliftFunctor.{u + 1, u} A).map (limit.pre Z v) ≫ (liftLimit A T).app (v ⋙ Z) =
      (liftLimit A C).app Z ≫ (limitPull v).app ((liftDiagrams A C).obj Z) := by
  refine limit.hom_ext fun c => ?_
  have h₁ : (liftLimit A T).app (v ⋙ Z) ≫
      limit.π ((v ⋙ Z) ⋙ ModuleCat.uliftFunctor.{u + 1, u} A) c =
      (ModuleCat.uliftFunctor.{u + 1, u} A).map (limit.π (v ⋙ Z) c) :=
    limit.post_π (v ⋙ Z) (ModuleCat.uliftFunctor.{u + 1, u} A) c
  have h₂ : (liftLimit A C).app Z ≫ limit.π (Z ⋙ ModuleCat.uliftFunctor.{u + 1, u} A) (v.obj c) =
      (ModuleCat.uliftFunctor.{u + 1, u} A).map (limit.π Z (v.obj c)) :=
    limit.post_π Z (ModuleCat.uliftFunctor.{u + 1, u} A) (v.obj c)
  have h₃ : (limitPull v).app ((liftDiagrams A C).obj Z) ≫
      limit.π (v ⋙ Z ⋙ ModuleCat.uliftFunctor.{u + 1, u} A) c =
        limit.π (Z ⋙ ModuleCat.uliftFunctor.{u + 1, u} A) (v.obj c) := limit.pre_π _ _ _
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
  refine Eq.trans ?_ ((congrArg (_ ≫ ·) h₃).symm.trans (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ h₂.symm
  exact ((ModuleCat.uliftFunctor.{u + 1, u} A).map_comp _ _).symm.trans
    (congrArg (ModuleCat.uliftFunctor.{u + 1, u} A).map (limit.pre_π Z v c))

/-- The passage to the next universe commutes with restriction along `v`. -/
theorem raiseLimit_pull (K : CochainComplex.Plus (C ⥤ ModuleCat.{u} A)) :
    (raisePlus A).map ((limitPullback A v).app K) ≫
        raiseLimit ((reindex A v).mapCochainComplexPlus.obj K) =
      raiseLimit K ≫ (derivedPull v).app ((liftDiagrams A C).mapCochainComplexPlus.obj K) := by
  have h := exactChange_change lim (ModuleCat.uliftFunctor.{u + 1, u} A) (liftDiagrams A C) lim
    (liftLimit A C) lim (liftDiagrams A T) lim (liftLimit A T) (reindex A v) (pullDiagrams A v)
    (limitRestriction (V := ModuleCat.{u} A) v) (limitPull v)
    (𝟙 (liftDiagrams A C ⋙ pullDiagrams A v)) (fun Z => (liftLimit_pull v Z).trans
      (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (lim.map_id _)).trans (Category.comp_id _)).symm))
    (limitPullback A v) (NatTrans.congr_app (limitPullback_fac A v)) K
  refine h.trans (congrArg (raiseLimit K ≫ ·) ?_)
  have e : (NatTrans.mapCochainComplexPlus (𝟙 (liftDiagrams A C ⋙ pullDiagrams A v))).app K = 𝟙 _ :=
    ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun _ => rfl)
  have e' := (congrArg (Q ⋙ R((lim : (T ⥤ ModuleCat.{u + 1} A) ⥤ ModuleCat.{u + 1} A))).map e).trans
    ((Q ⋙ R((lim : (T ⥤ ModuleCat.{u + 1} A) ⥤ ModuleCat.{u + 1} A))).map_id _)
  exact (congrArg
    ((derivedPull v).app ((liftDiagrams A C).mapCochainComplexPlus.obj K) ≫ ·) e').trans
    (Category.comp_id _)

end Raise

/-! ### Normalized cochains -/

section Normalized
variable {F : C ⥤ CosimplicialObject (ModuleCat.{u} A)}
  {F' : T ⥤ CosimplicialObject (ModuleCat.{u} A)} (a : v ⋙ F ⟶ F')

private theorem restrict_d (F : C ⥤ CosimplicialObject (ModuleCat.{u} A)) (n : ℕ) :
    (normalizedCochains (v ⋙ F)).d n (n + 1) =
      (reindex A v).map ((normalizedCochains F).d n (n + 1)) := by
  refine NatTrans.ext (funext fun c => ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext ?_))
  exact (normalizedCochains_d (v ⋙ F) c n x).trans (normalizedCochains_d F (v.obj c) n x).symm

/-- Restriction of normalized cochains along `v`. -/
@[expose] def normalizedPull :
    ((reindex A v).mapHomologicalComplex (.up ℕ)).obj (normalizedCochains F) ⟶
      normalizedCochains F' where
  f n := (normalizedMap a).f n
  comm' n m h := by
    obtain rfl : n + 1 = m := h
    refine ((normalizedMap a).comm n (n + 1)).trans (congrArg (· ≫ (normalizedMap a).f (n + 1)) ?_)
    exact restrict_d v F n

/-- The bounded below form of `normalizedPull`. -/
@[expose] def normalizedPullPlus :
    (reindex A v).mapCochainComplexPlus.obj (natPlus.obj (normalizedCochains F)) ⟶
      natPlus.obj (normalizedCochains F') :=
  (natPlusIso (reindex A v) (normalizedCochains F)).hom ≫ natPlus.map (normalizedPull v a)

/-- Restriction of the diagram on `C × Δ` along `v`. -/
@[expose] def flattenPull : v.prod (𝟭 SimplexCategory) ⋙ flatten F ⟶ flatten F' :=
  Functor.whiskerRight (Functor.uncurry.map a) (projectionLift A)

theorem flattenPull_apply (i : T × SimplexCategory) (x : (flatten F).obj (v.obj i.1, i.2)) :
    ((flattenPull v a).app i).hom x = ULift.up (((a.app i.1).app i.2).hom x.down) := by rfl

private theorem normalizedUnder_pull :
    ((pullDiagrams A v).mapHomologicalComplex (.up ℕ)).map (normalizedUnder F) ≫
        underComplexPull v (flattenPull v a) =
      ((liftDiagrams A T).mapHomologicalComplex (.up ℕ)).map (normalizedPull v a) ≫
        normalizedUnder F' := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  have h := NatTrans.congr_app (toUnder_pull v (flattenPull v a)) ⦋n⦌
  have h' : (pullDiagrams A v).map ((normalizedInclusion F).f n) ≫
      (flipPull v (flattenPull v a)).app ⦋n⦌ =
        (liftDiagrams A T).map ((normalizedPull v a).f n) ≫ (normalizedInclusion F').f n :=
    NatTrans.ext (funext fun c => ModuleCat.hom_ext (LinearMap.ext fun x => rfl))
  refine (congrArg (· ≫ _) ((pullDiagrams A v).map_comp _ _)).trans
    ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) h).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact (congrArg (· ≫ _) h').trans (Category.assoc _ _ _)

private theorem normalizedUnderPlus_pull :
    (pullDiagrams A v).mapCochainComplexPlus.map (normalizedUnderPlus F) ≫
        underPullPlus v (flattenPull v a) =
      (liftDiagrams A T).mapCochainComplexPlus.map (normalizedPullPlus v a) ≫
        normalizedUnderPlus F' := by
  have h₁ := natPlusIso_comp_map (liftDiagrams A C) (pullDiagrams A v) (normalizedCochains F)
    (normalizedUnder F)
  have h₂ := natPlusIso_comp_map (reindex A v) (liftDiagrams A T) (normalizedCochains F)
    (normalizedPull v a)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  refine Eq.trans ?_ ((congrArg (· ≫ _) h₂).symm.trans (Category.assoc _ _ _))
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) ?_
  exact (natPlus.map_comp _ _).symm.trans ((congrArg natPlus.map (normalizedUnder_pull v a)).trans
    (natPlus.map_comp _ _))

variable [EssentiallySmall.{u} C] [EssentiallySmall.{u} T]

private theorem paste_reindex {D : Type*} [Category* D] {X₀ X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Z₁ Z₂ Z₃ : D}
    (l : X₀ ⟶ X₁) (m : X₁ ⟶ X₂) (r : X₂ ⟶ X₃) (w : X₃ ⟶ X₄) (y : X₄ ⟶ Z₃) (r₀ : X₀ ⟶ Y₁)
    (r₁ : X₁ ⟶ Z₁) (d : Y₁ ⟶ Z₁) (m' : Z₁ ⟶ X₃) (w₀ : Y₁ ⟶ Y₂) (d' : Y₂ ⟶ Z₂) (p : Z₁ ⟶ Z₂)
    (p' : Z₂ ⟶ X₄) (y₀ : Y₂ ⟶ Y₃) (q : Y₃ ⟶ Z₃) (h₁ : l ≫ r₁ = r₀ ≫ d) (h₂ : m ≫ r = r₁ ≫ m')
    (h₃ : w₀ ≫ d' = d ≫ p) (h₄ : p ≫ p' = m' ≫ w) (h₅ : (d' ≫ p') ≫ y = y₀ ≫ q) :
    (l ≫ m) ≫ r ≫ w ≫ y = (r₀ ≫ w₀ ≫ y₀) ≫ q := by
  simp only [Category.assoc] at h₅ ⊢
  rw [reassoc_of% h₂, reassoc_of% h₁, ← h₅, reassoc_of% h₃, reassoc_of% h₄]

/-- Paper: Complete Theorem II.3.7.1.4, pp. 205–206 (setup). The comparison of the derived limit of
normalized cochains with cochains on strings commutes with restriction along a functor of index
categories. -/
theorem stringComparison_reindex :
    (raisePlus A).map ((limitPullback A v).app (natPlus.obj (normalizedCochains F)) ≫
        R((lim : (T ⥤ ModuleCat.{u} A) ⥤ ModuleCat.{u} A)).map (Q.map (normalizedPullPlus v a))) ≫
          stringComparison F' =
      stringComparison F ≫ Q.map (stringPullPlus v₁ (flattenPull v a)) := by
  have h₁ := raiseLimit_pull v (natPlus.obj (normalizedCochains F))
  have h₂ := raiseLimit_natural (normalizedPullPlus v a)
  have h₃ : R((lim : (C ⥤ ModuleCat.{u + 1} A) ⥤ ModuleCat.{u + 1} A)).map
      (Q.map (normalizedUnderPlus F)) ≫
        (derivedPull v).app (natPlus.obj (underComplex (flatten F))) =
        (derivedPull v).app _ ≫ R((lim : (T ⥤ ModuleCat.{u + 1} A) ⥤ ModuleCat.{u + 1} A)).map
          (Q.map ((pullDiagrams A v).mapCochainComplexPlus.map (normalizedUnderPlus F))) :=
    (derivedPull v).naturality (normalizedUnderPlus F)
  have h₄ := congrArg (fun t => R((lim : (T ⥤ ModuleCat.{u + 1} A) ⥤ ModuleCat.{u + 1} A)).map
    (Q.map t)) (normalizedUnderPlus_pull v a)
  have h₄ := ((Q ⋙
    R((lim : (T ⥤ ModuleCat.{u + 1} A) ⥤ ModuleCat.{u + 1} A))).map_comp _ _).symm.trans
    (h₄.trans ((Q ⋙ R((lim : (T ⥤ ModuleCat.{u + 1} A) ⥤ ModuleCat.{u + 1} A))).map_comp _ _))
  refine (congrArg (· ≫ _) ((raisePlus A).map_comp _ _)).trans ?_
  exact paste_reindex _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄
    (underArrow_pull v (flattenPull v a))

end Normalized

end Masullo.ADIV.CompletedSiteAlgebras.EtaleNorm
