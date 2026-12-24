module

public import Masullo.PartI.Chapter3.Periods.EtaleComparison.EtaleToClassicalSite
import Masullo.PartI.Chapter3.Periods.EtaleComparison.ClassicalSiteComparisonClosure_Torsion_Imports

/-!
# Evaluation and dimension shifting for bounded torsion

Paper: Complete Theorem I.3.5.3.2, p. 103. The relative comparison is only
needed for proper structure morphisms with torsion coefficients.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.EtaleComparison
open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace
open Masullo.ADI.Scholze EtaleToClassicalSite Stacks.EtaleCohomology

local notation "pt" => Spec (CommRingCat.of ℂ)
local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "J(" T ")" => Opens.grothendieckTopology T
local notation "C(" s ")" => complexPointSpace s
local notation "Z₁" => AddCommGrpCat.of (ULift ℤ : Type 1)

attribute [local instance] HasDerivedCategory.standard HasExt.standard
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal

section Proper

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The proper structure morphism
case of SGA 4, Exposé XVI, Theorem 4.1, pp. 232–233, for abelian torsion sheaves. -/
@[expose] public def ProperStructureComparison : Prop :=
  ∀ {X : Scheme.{0}} (s : X ⟶ pt) [IsProper s] (F : Sheaf X.smallEtaleTopology Ab₁),
    Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology F → ∀ n : ℕ,
      IsIso ((relativeComparison s (t := 𝟙 pt) (s := s) (Category.comp_id s) n).app F)

/-- The relative assertion specializes to the proper structure morphism case. -/
public theorem properStructureComparison_of_relative (h : ClassicalSiteComparisonIso) :
    ProperStructureComparison := fun s _ F hF n ↦ relativeComparison_proper h s F hF n

/-- Transfer invertibility along the identification of the two arrows. -/
public theorem absoluteComparisonIso_of_proper (he : AbsoluteEvaluation)
    (h : ProperStructureComparison) : AbsoluteComparisonIso := by
  intro X s hs F hF n
  rw [← relativeComparison_eq_higherComparison he]
  exact h s F hF n

end Proper

section Evaluation

variable {X : Scheme.{0}} (s : X ⟶ pt)
local notation "Et(" X ")" => Sheaf (Scheme.smallEtaleTopology X) Ab₁

/-- The actual relative mate on sections, transported to the two Ext groups. -/
@[expose] public def evaluatedMate (n : ℕ) :
    Sheaf.functorH.{2,1} X.smallEtaleTopology n ⟶
      inverseImage s ⋙ Sheaf.functorH.{2,1} J(C(s)) n :=
  (higherSourceIso s n).inv ≫
    Functor.whiskerRight (relativeComparison s (t := 𝟙 pt) (s := s) (Category.comp_id s) n)
      evaluate ≫ (higherTargetIso s n).hom

private theorem map_delta {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasExt.{2} A] [HasExt.{2} B] (L : A ⥤ B) [L.Additive]
    [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    {Z : A} {W : B} (u : W ⟶ L.obj Z) {S : ShortComplex A} (h : S.ShortExact)
    (n : ℕ) (x : Ext.{2} Z S.X₃ n) :
    (Ext.mk₀.{2} u).comp (Ext.mapExactFunctor.{2,2} L (x.comp h.extClass rfl)) (zero_add (n+1)) =
      ((Ext.mk₀.{2} u).comp (Ext.mapExactFunctor.{2,2} L x) (zero_add n)).comp
        (h.map_of_exact L).extClass rfl := by
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
    Ext.comp_assoc _ _ _ (zero_add n) rfl (by omega)]

/-- The exact comparison preserves the connecting maps for all abelian sheaves. -/
public theorem imageClass_delta {S : ShortComplex Et(X)} (h : S.ShortExact)
    (n : ℕ) (x : Sheaf.H.{2} S.X₃ n) :
    imageClass s S.X₁ (n + 1) (Sheaf.H.δ.{2} h n (n + 1) rfl x) =
      Sheaf.H.δ.{2} (h.map_of_exact (inverseImage s)) n (n + 1) rfl
        (imageClass s S.X₃ n x) :=
  map_delta (inverseImage s) ((constantIso s).inv.app Z₁) h n x

/-- For dimension shifting one needs only the value on the universal
degree-zero class and compatibility with boundaries with injective middle term. -/
public theorem absoluteEvaluation_of_delta
    (unit : ∀ {X : Scheme.{0}} (s : X ⟶ pt) [IsProper s],
      (evaluatedMate s 0).app ((constantSheaf X.smallEtaleTopology Ab₁).obj Z₁)
        (Ext.mk₀.{2} (𝟙 _)) = Ext.mk₀.{2} ((constantIso s).inv.app Z₁))
    (delta : ∀ {X : Scheme.{0}} (s : X ⟶ pt) [IsProper s]
      {S : ShortComplex Et(X)} (h : S.ShortExact) [Injective S.X₂]
      (n : ℕ) (x : Sheaf.H.{2} S.X₃ n),
      (evaluatedMate s (n + 1)).app S.X₁ (Sheaf.H.δ.{2} h n (n + 1) rfl x) =
        Sheaf.H.δ.{2} (h.map_of_exact (inverseImage s)) n (n + 1) rfl
          ((evaluatedMate s n).app S.X₃ x)) : AbsoluteEvaluation := by
  intro X s hs n F
  change (evaluatedMate s n).app F = (imageTransformation s n).app F
  apply AddCommGrpCat.ext
  change ∀ x : Sheaf.H.{2} F n, (evaluatedMate s n).app F x = imageClass s F n x
  induction n generalizing F with
  | zero =>
    intro x
    let Z := (constantSheaf X.smallEtaleTopology Ab₁).obj Z₁
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective.{2} Z F).2 x
    have e := ConcreteCategory.congr_hom ((evaluatedMate s 0).naturality f)
      (Ext.mk₀.{2} (𝟙 Z))
    change (evaluatedMate s 0).app F ((Ext.mk₀.{2} (𝟙 Z)).comp (Ext.mk₀.{2} f) rfl) =
      ((evaluatedMate s 0).app Z (Ext.mk₀.{2} (𝟙 Z))).comp
        (Ext.mk₀.{2} ((inverseImage s).map f)) rfl at e
    rw [Ext.mk₀_comp_mk₀, Category.id_comp, unit s] at e
    exact e.trans (by
      change _ = (Ext.mk₀.{2} _).comp (Ext.mapExactFunctor.{2,2} _ (Ext.mk₀.{2} f)) rfl
      rw [Ext.mapExactFunctor_mk₀])
  | succ n ih =>
    intro x
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι F))
    have h : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ _ h x (Ext.eq_zero_of_injective _) rfl
    change Sheaf.H.δ.{2} h n (n + 1) rfl y = x at hy
    subst x
    exact (delta s h n y).trans ((congrArg
      (Sheaf.H.δ.{2} (h.map_of_exact (inverseImage s)) n (n + 1) rfl) (ih S.X₃ y)).trans
        (imageClass_delta s h n y).symm)

end Evaluation

section Scalars

open MonoidalCategory CategoryTheory.Enriched.FunctorCategory
open scoped CategoryTheory.MonoidalClosed

private theorem scalar_extension {D : Type*} [Category* D] [MonoidalCategory D]
    (a : 𝟙_ D ⟶ 𝟙_ D) : ∃ σ : 𝟭 D ⟶ 𝟭 D, σ.app (𝟙_ D) = a := by
  refine ⟨{ app := fun X ↦ (λ_ X).inv ≫ a ▷ X ≫ (λ_ X).hom
            naturality := ?_ }, ?_⟩
  · intro X Y f
    dsimp
    rw [← cancel_epi (λ_ X).hom, ← Category.assoc, ← leftUnitor_naturality,
      Category.assoc, Iso.hom_inv_id_assoc, whisker_exchange_assoc, leftUnitor_naturality,
      Category.assoc (λ_ X).inv, Iso.hom_inv_id_assoc, Category.assoc]
  · dsimp
    rw [unitors_equal, rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]

attribute [local instance] AddCommGrpCat.monoidalCategory

private instance braiding : BraidedCategory Ab₁ := by
  change BraidedCategory (Monoidal.Transported AddCommGrpCat.uliftIntEquivalence.{1})
  infer_instance

private instance closedAb : MonoidalClosed Ab₁ :=
  letI : AddCommGrpCat.uliftIntEquivalence.{1}.inverse.Monoidal := by
    change (Monoidal.equivalenceTransported AddCommGrpCat.uliftIntEquivalence.{1}).inverse.Monoidal
    infer_instance
  MonoidalClosed.ofEquiv AddCommGrpCat.uliftIntEquivalence.{1}.inverse
    AddCommGrpCat.uliftIntEquivalence.{1}.symm.toAdjunction

attribute [local instance] MonoidalClosed.enrichedOrdinaryCategorySelf Sheaf.monoidalCategory

/-- An endomorphism of the constant integer sheaf acts naturally on every
classical abelian sheaf, since the integer sheaf is the tensor unit. -/
public theorem classicalScalar {T : TopCat.{0}}
    (a : (constantSheaf J(T) Ab₁).obj Z₁ ⟶ (constantSheaf J(T) Ab₁).obj Z₁) :
    ∃ σ : 𝟭 (Sheaf J(T) Ab₁) ⟶ 𝟭 (Sheaf J(T) Ab₁),
      σ.app ((constantSheaf J(T) Ab₁).obj Z₁) = a :=
  scalar_extension (D := Sheaf J(T) Ab₁) a

end Scalars

section Torsion

variable {X : Scheme.{0}} (s : X ⟶ pt)
local notation "Et(" X ")" => Sheaf (Scheme.smallEtaleTopology X) Ab₁

private theorem killed_torsion {m : ℕ} (hm : 0 < m) (F : Et(X)) (hF : m • 𝟙 F = 0) :
    Stacks.Torsion.torsionSheafProperty X.smallEtaleTopology F := by
  intro V x
  refine ⟨⊤, X.smallEtaleTopology.top_mem V, fun W f _ ↦ ⟨m, hm, ?_⟩⟩
  have e : (m • 𝟙 F).hom.app (Opposite.op W) (F.obj.map f.op x) = m • F.obj.map f.op x := by
    change (m • 𝟙 F.obj).app _ _ = _
    rw [NatTrans.app_nsmul]
    rfl
  rw [hF] at e
  exact e.symm

private theorem torsion_embedding (m : ℕ) (F : Et(X)) (hF : m • 𝟙 F = 0) :
    ∃ (I : Et(X)) (i : F ⟶ I), Mono i ∧ m • 𝟙 I = 0 ∧
      ∀ n : ℕ, Subsingleton (Sheaf.H.{2} I (n + 1)) := by
  obtain ⟨M, hM, i, hi⟩ := exists_mono_toSheaf_injective m F hF
  refine ⟨_, i, hi, nsmul_id_toSheaf_eq_zero.{0,0} m M, fun n ↦ ?_⟩
  let I := (SheafOfModules.toSheaf _).obj M
  have hv : Subsingleton (Sheaf.H.{1} I (n + 1)) := by
    refine subsingleton_of_forall_eq 0 fun e ↦ ?_
    exact ModuleSheafCohomology.Univ.ext_eq_zero_of_isTorsionFree.{0} X.smallEtaleTopology _ M _
      (ModuleSheafCohomology.isTorsionFree_sheafify X.smallEtaleTopology
        ((Functor.const X.Etaleᵒᵖ).obj Z₁) (fun _ ↦ by
          change Module.IsTorsionFree ℤ (ULift.{1} ℤ)
          exact Module.Flat.isTorsionFree)) n e
  exact (Stacks.Cohomology.SimplicialComponent.extChgUnivAddEquiv.{1,2} :
    Sheaf.H.{1} I (n + 1) ≃+ Sheaf.H.{2} I (n + 1)).surjective.subsingleton

end Torsion

section DegreeZero

@[reassoc]
private theorem scalar_nat {B : Type*} [Category* B] (σ : 𝟭 B ⟶ 𝟭 B)
    {X Y : B} (f : X ⟶ Y) : f ≫ σ.app Y = σ.app X ≫ f := σ.naturality f

private theorem hom_mk {B : Type*} [Category* B] [Abelian B] [HasExt.{2} B]
    {X Y : B} (f : X ⟶ Y) : Ext.homEquiv₀ (Ext.mk₀.{2} f) = f :=
  Ext.homEquiv₀.{2}.right_inv f

private theorem killed_desc {A : Type*} [Category* A] [Abelian A] {Z F : A} {m : ℕ}
    (hF : m • 𝟙 F = 0) (f : Z ⟶ F) :
    ∃ b : cokernel (m • 𝟙 Z) ⟶ F, cokernel.π (m • 𝟙 Z) ≫ b = f := by
  have h : (m • 𝟙 Z) ≫ f = 0 := by
    rw [Preadditive.nsmul_comp, Category.id_comp, ← Category.comp_id f,
      ← Preadditive.comp_nsmul, hF, comp_zero]
  exact ⟨cokernel.desc _ f h, cokernel.π_desc _ _ _⟩

-- If a scalar times the map on sections is bijective on every m-torsion
-- object, the same holds for the map itself. Test the scalar on ℤ/m first.
private theorem remove_scalar {A B : Type*} [Category* A] [Category* B]
    [Abelian A] [Abelian B] (L : A ⥤ B) [PreservesFiniteColimits L]
    {Z : A} {W : B} (e : W ≅ L.obj Z) (σ : 𝟭 B ⟶ 𝟭 B) (m : ℕ)
    (h : ∀ F : A, m • 𝟙 F = 0 →
      Function.Bijective (fun f : Z ⟶ F ↦ σ.app W ≫ e.hom ≫ L.map f))
    (F : A) (hF : m • 𝟙 F = 0) :
    Function.Bijective (fun f : Z ⟶ F ↦ e.hom ≫ L.map f) := by
  let Q := cokernel (m • 𝟙 Z)
  let p := cokernel.π (m • 𝟙 Z)
  let q := e.hom ≫ L.map p
  have hQ : m • 𝟙 Q = 0 := by
    rw [← cancel_epi p, Preadditive.comp_nsmul, Category.comp_id, comp_zero]
    simpa only [Preadditive.nsmul_comp, Category.id_comp] using cokernel.condition (m • 𝟙 Z)
  obtain ⟨a, ha⟩ := (h Q hQ).surjective q
  obtain ⟨c, rfl'⟩ := killed_desc hQ a
  have hc : σ.app (L.obj Q) ≫ L.map c = 𝟙 (L.obj Q) := by
    rw [← cancel_epi q, Category.comp_id, scalar_nat_assoc]
    change σ.app W ≫ q ≫ L.map c = q
    simpa only [q, p, Category.assoc, ← L.map_comp, rfl'] using ha
  have he : Epi (σ.app (L.obj Q)) :=
    epi_of_epi_fac (show L.map c ≫ σ.app (L.obj Q) = 𝟙 _ from (σ.naturality _).trans hc)
  have fac (y : W ⟶ L.obj F) : ∃ b : L.obj Q ⟶ L.obj F, q ≫ b = y := by
    obtain ⟨f, rfl⟩ := (h F hF).surjective y
    obtain ⟨b, hb⟩ := killed_desc hF f
    refine ⟨L.map b ≫ σ.app _, ?_⟩
    rw [← Category.assoc, scalar_nat]
    simp only [q, p, Category.assoc, ← L.map_comp, hb]
  refine ⟨fun a b hab ↦ (h F hF).injective (congrArg (σ.app W ≫ ·) hab), fun y ↦ ?_⟩
  obtain ⟨x, hx⟩ := (h F hF).surjective (σ.app W ≫ y)
  refine ⟨x, ?_⟩
  obtain ⟨b, hb⟩ := fac (e.hom ≫ L.map x)
  obtain ⟨d, hd⟩ := fac y
  change σ.app W ≫ e.hom ≫ L.map x = σ.app W ≫ y at hx
  change e.hom ≫ L.map x = y
  rw [← hb, ← hd, ← scalar_nat_assoc σ q, ← scalar_nat_assoc σ q] at hx
  rw [← hb, ← hd, (cancel_epi (σ.app (L.obj Q))).mp ((cancel_epi q).mp hx)]

variable {X : Scheme.{0}} (s : X ⟶ pt)
local notation "Et(" X ")" => Sheaf (Scheme.smallEtaleTopology X) Ab₁
local notation "ZE(" X ")" => Functor.obj (constantSheaf (Scheme.smallEtaleTopology X) Ab₁) Z₁

private theorem mate_bijective (h : ProperStructureComparison) [IsProper s] {m : ℕ} (hm : 0 < m)
    (F : Et(X)) (hF : m • 𝟙 F = 0) (n : ℕ) :
    Function.Bijective ((evaluatedMate s n).app F) := by
  let f : (higherSource s n).obj F ⟶ (higherTarget s n).obj F :=
    (relativeComparison s (t := 𝟙 pt) (s := s) (Category.comp_id s) n).app F
  have : IsIso f := h s F (killed_torsion hm F hF) n
  let e := ((higherSourceIso s n).app F).symm ≪≫ evaluate.mapIso (asIso f) ≪≫
    (higherTargetIso s n).app F
  exact (ConcreteCategory.isIso_iff_bijective e.hom).mp inferInstance

private theorem mate_zero (F : Et(X)) (f : ZE(X) ⟶ F) :
    Ext.homEquiv₀ ((evaluatedMate s 0).app F (Ext.mk₀.{2} f)) =
      Ext.homEquiv₀ ((evaluatedMate s 0).app ZE(X) (Ext.mk₀.{2} (𝟙 _))) ≫
        (inverseImage s).map f := by
  have u := ConcreteCategory.congr_hom ((evaluatedMate s 0).naturality f)
    (Ext.mk₀.{2} (𝟙 ZE(X)))
  change (evaluatedMate s 0).app F ((Ext.mk₀.{2} (𝟙 _)).comp (Ext.mk₀.{2} f) rfl) =
    ((evaluatedMate s 0).app ZE(X) (Ext.mk₀.{2} (𝟙 _))).comp
      (Ext.mk₀.{2} ((inverseImage s).map f)) rfl at u
  rw [Ext.mk₀_comp_mk₀, Category.id_comp] at u
  rw [u]
  obtain ⟨g, hg⟩ := (Ext.mk₀_bijective.{2} _ _).2
    ((evaluatedMate s 0).app ZE(X) (Ext.mk₀.{2} (𝟙 _)))
  rw [← hg, Ext.mk₀_comp_mk₀, hom_mk, hom_mk]

private theorem image_zero_bijective (h : ProperStructureComparison) [IsProper s] {m : ℕ}
    (hm : 0 < m) (F : Et(X)) (hF : m • 𝟙 F = 0) :
    Function.Bijective (imageClass s F 0) := by
  let e := ((constantIso s).app Z₁).symm
  let a := Ext.homEquiv₀ ((evaluatedMate s 0).app ZE(X) (Ext.mk₀.{2} (𝟙 _)))
  obtain ⟨σ, hσ⟩ := classicalScalar (a ≫ e.inv)
  have hb := remove_scalar (inverseImage s) e σ m (fun G hG ↦ by
    have k := (Ext.homEquiv₀.{2} (X := _) (Y := _)).bijective.comp
      ((mate_bijective s h hm G hG 0).comp (Ext.mk₀_bijective.{2} ZE(X) G))
    convert k using 1
    funext f
    rw [hσ, Category.assoc, Iso.inv_hom_id_assoc]
    exact (mate_zero s G f).symm) F hF
  have b := (Ext.mk₀_bijective.{2} _ _).comp (hb.comp
    (Ext.homEquiv₀.{2} (X := ZE(X)) (Y := F)).bijective)
  convert b using 1
  funext x
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective.{2} ZE(X) F).2 x
  change (Ext.mk₀.{2} e.hom).comp
    (Ext.mapExactFunctor.{2,2} (inverseImage s) (Ext.mk₀.{2} f)) rfl =
      Ext.mk₀.{2} (e.hom ≫ (inverseImage s).map (Ext.homEquiv₀ (Ext.mk₀.{2} f)))
  rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, hom_mk]

end DegreeZero

section Positive

variable {X : Scheme.{0}} (s : X ⟶ pt)
local notation "Et(" X ")" => Sheaf (Scheme.smallEtaleTopology X) Ab₁

private theorem delta_zero {A : Type*} [Category* A] [Abelian A] [HasExt.{2} A]
    {S : ShortComplex A} (h : S.ShortExact) (n : ℕ) {Z : A} (w : Ext.{2} Z S.X₂ n) :
    (Ext.comp w (Ext.mk₀.{2} S.g) (add_zero n)).comp h.extClass rfl = 0 := by
  rw [Ext.comp_assoc_of_second_deg_zero, h.comp_extClass, Ext.comp_zero]

private theorem quotient_bijective {A B C D E F : Type*} [AddCommGroup C] [AddCommGroup F]
    (a : A → D) (b : B → E) (c : C →+ F) (g : A → B) (g' : D → E) (d : B → C) (d' : E → F)
    (ha : Function.Surjective a) (hb : Function.Bijective b) (hd : Function.Surjective d)
    (hd' : Function.Surjective d') (h₁ : ∀ x, d (g x) = 0)
    (h₂ : ∀ y, d' y = 0 → ∃ z, g' z = y) (h₃ : ∀ x, b (g x) = g' (a x))
    (h₄ : ∀ y, c (d y) = d' (b y)) : Function.Bijective c := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y, rfl⟩ := hd x
    obtain ⟨z, hz⟩ := h₂ _ ((h₄ _).symm.trans hx)
    obtain ⟨w, rfl⟩ := ha z
    rw [← hb.injective ((h₃ w).trans hz), h₁]
  · intro x
    obtain ⟨y, hy⟩ := hd' x
    obtain ⟨z, rfl⟩ := hb.surjective y
    exact ⟨_, (h₄ z).trans hy⟩

private theorem image_succ {S : ShortComplex Et(X)} (h : S.ShortExact) (n : ℕ)
    (hs : Subsingleton (Sheaf.H.{2} S.X₂ (n + 1)))
    (ht : Subsingleton (Sheaf.H.{2} ((inverseImage s).obj S.X₂) (n + 1)))
    (hi : Function.Surjective (imageClass s S.X₂ n))
    (hc : Function.Bijective (imageClass s S.X₃ n)) :
    Function.Bijective (imageClass s S.X₁ (n + 1)) := by
  let t := h.map_of_exact (inverseImage s)
  exact quotient_bijective _ _ _ (Sheaf.H.map.{2} S.g n)
    (Sheaf.H.map.{2} ((inverseImage s).map S.g) n) (Sheaf.H.δ.{2} h n (n+1) rfl)
    (Sheaf.H.δ.{2} t n (n+1) rfl) hi hc
    (fun x ↦ Sheaf.H.longSequence_exact₁.{2} h x (hs.elim _ _) rfl)
    (fun x ↦ Sheaf.H.longSequence_exact₁.{2} t x (ht.elim _ _) rfl)
    (delta_zero h n) (fun x ↦ Sheaf.H.longSequence_exact₃.{2} t x rfl)
    (imageClass_map s S.g n) (imageClass_delta s h n)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The proper structure morphism
assertion implies bijectivity of the exact inverse-image map on bounded torsion
coefficients. The evaluated mate transfers acyclicity of the underlying abelian
sheaves of injective ℤ/m-modules, so only the exact map needs to preserve boundaries. -/
public theorem imageClass_bijective_of_proper (h : ProperStructureComparison)
    [IsProper s] {m : ℕ} (hm : 0 < m) (F : Et(X)) (hF : m • 𝟙 F = 0) (n : ℕ) :
    Function.Bijective (imageClass s F n) := by
  induction n generalizing F with
  | zero => exact image_zero_bijective s h hm F hF
  | succ n ih =>
    obtain ⟨I, i, hi, hI, hvan⟩ := torsion_embedding m F hF
    let S := ShortComplex.mk i _ (cokernel.condition i)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel i) }
    have hC : m • 𝟙 (cokernel i) = 0 := by
      rw [← cancel_epi (cokernel.π i), Preadditive.comp_nsmul, Category.comp_id, comp_zero,
        ← Category.id_comp (cokernel.π i), ← Preadditive.nsmul_comp, hI, zero_comp]
    have : Subsingleton (((Sheaf.functorH.{2,1} X.smallEtaleTopology (n+1)).obj I) : Type 2) := hvan n
    exact image_succ s hS n (hvan n)
      (mate_bijective s h hm I hI (n+1)).surjective.subsingleton
      (ih I hI).surjective (ih _ hC)

end Positive

end Masullo.Complete.BettiLattices.EtaleComparison
