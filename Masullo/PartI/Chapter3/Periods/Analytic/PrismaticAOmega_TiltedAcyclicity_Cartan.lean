module

public import Masullo.PartI.Chapter3.Periods.Analytic.TiltedAcyclicityConsequences_Finite
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Cech.DegreeZeroAndSheafCondition
import Masullo.PartI.Chapter3.Periods.Analytic.PrismaticAOmega_TiltedAcyclicity_Cartan_Imports

/-!
# Almost Cartan criterion

A Čech criterion for the annihilation of the higher cohomology of an abelian
sheaf with operators.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite.AOmega.AlmostCech

open CategoryTheory CategoryTheory.Limits Opposite Stacks.CechSite

local instance almostCechAbGrothendieck {D : Type*} [Category* D] [EssentiallySmall.{1} D]
    (J : GrothendieckTopology D) [HasSheafify J AddCommGrpCat.{1}] :
    IsGrothendieckAbelian.{1} (Sheaf J AddCommGrpCat.{1}) :=
  Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J AddCommGrpCat.{1}

section Embedding

open scoped ZeroObject

variable (C : Type 2) [Category.{1} C] [Abelian C] [IsGrothendieckAbelian.{1} C]

private theorem functorial_embedding :
    ∃ (Φ : C ⥤ C) (ι : 𝟭 C ⟶ Φ), (∀ X, Mono (ι.app X)) ∧ ∀ X, Injective (Φ.obj X) := by
  let data := (MorphismProperty.monomorphisms C).functorialFactorizationData
    (MorphismProperty.monomorphisms C).rlp
  let Z : C := 0
  let T : C ⥤ Arrow C :=
    { obj := fun X => Arrow.mk (0 : X ⟶ Z)
      map := fun f => Arrow.homMk f (𝟙 Z) (by simp) }
  refine ⟨T ⋙ data.Z, { app := fun X => data.i.app (T.obj X)
                        naturality := fun X Y f => data.i.naturality (T.map f) }, ?_, ?_⟩
  · exact fun X => data.hi (T.obj X)
  · intro X
    rw [injective_iff_rlp_monomorphisms_zero]
    have := data.hp (T.obj X)
    have h : data.p.app (T.obj X) = (0 : data.Z.obj (T.obj X) ⟶ Z) :=
      (isZero_zero C).eq_of_tgt _ _
    rw [h] at this
    exact this

end Embedding

section Shift

attribute [local instance] HasDerivedCategory.standard

variable {C : Type 2} [Category.{1} C] [Abelian C] [EnoughInjectives C]
  (G : C ⥤ AddCommGrpCat.{1}) [G.Additive]

private theorem shift_succ {S : ShortComplex C} (hS : S.ShortExact) [Injective S.X₂]
    (φ : S ⟶ S) (i : ℕ) (h : (G.rightDerived i).map φ.τ₃ = 0) :
    (G.rightDerived (i + 1)).map φ.τ₁ = 0 := by
  let T := Stacks.Cohomology.CechDelta.rightDerivedDeltaFunctor G
  have e : Epi (T.δ hS i) := T.epi_δ_of_map_f_eq_zero hS i
    ((G.isZero_rightDerived_obj_injective_succ i S.X₂).eq_of_tgt _ _)
  have hn : (G.rightDerived i).map φ.τ₃ ≫ T.δ hS i =
    T.δ hS i ≫ (G.rightDerived (i+1)).map φ.τ₁ := T.δ_naturality hS hS φ i
  refine (cancel_epi (T.δ hS i)).mp ?_
  exact hn.symm.trans ((congrArg (· ≫ T.δ hS i) h).trans (zero_comp.trans comp_zero.symm))

private theorem shift_zero [PreservesFiniteLimits G]
    {S : ShortComplex C} (hS : S.ShortExact) [Injective S.X₂]
    (φ : S ⟶ S) (h : ∀ x : G.obj S.X₃, ∃ y : G.obj S.X₂, G.map S.g y = G.map φ.τ₃ x) :
    (G.rightDerived 1).map φ.τ₁ = 0 := by
  let T := Stacks.Cohomology.CechDelta.rightDerivedDeltaFunctor G
  have e : Epi (T.δ hS 0) := T.epi_δ_of_map_f_eq_zero hS 0
    ((G.isZero_rightDerived_obj_injective_succ 0 S.X₂).eq_of_tgt _ _)
  have hn : (G.rightDerived 0).map φ.τ₃ ≫ T.δ hS 0 =
    T.δ hS 0 ≫ (G.rightDerived 1).map φ.τ₁ := T.δ_naturality hS hS φ 0
  have hz : (G.rightDerived 0).map S.g ≫ T.δ hS 0 = 0 := T.map_g_δ hS 0
  refine (cancel_epi (T.δ hS 0)).mp (hn.symm.trans (Eq.trans ?_ comp_zero.symm))
  let u := G.rightDerivedZeroIsoSelf
  refine (cancel_epi (u.inv.app S.X₃)).mp (Eq.trans ?_ comp_zero.symm)
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨y, hy⟩ := h x
  have hq := ConcreteCategory.congr_hom hz (u.inv.app S.X₂ y)
  have hm := ConcreteCategory.congr_hom (u.inv.naturality S.g) y
  have hf := ConcreteCategory.congr_hom (u.inv.naturality φ.τ₃) x
  refine (congrArg (T.δ hS 0) hf.symm).trans ?_
  refine (congrArg (fun t => T.δ hS 0 (u.inv.app S.X₃ t)) hy.symm).trans ?_
  exact (congrArg (T.δ hS 0) hm).trans hq

end Shift

section Cochains

variable {D : Type 1} [Category.{0} D] {U : D} (E : PreZeroHypercover.{1} U)
  [∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), HasProduct (fun j ↦ Over.mk (E.f (i j)))]

/-- The map induced on Čech cochains by a map of presheaves. -/
@[expose] def cochainMap {P Q : Dᵒᵖ ⥤ AddCommGrpCat.{1}} (φ : P ⟶ Q) (n : ℕ) :
    (cechComplex E P).X n ⟶ (cechComplex E Q).X n :=
  ((Stacks.CechSite.cechComplexFunctor E).map φ).f n

/-- An endomorphism of a presheaf kills the positive Čech cohomology of a family:
the image of every cocycle of positive degree is a coboundary. -/
@[expose] def CechKills {P : Dᵒᵖ ⥤ AddCommGrpCat.{1}} (φ : P ⟶ P) : Prop :=
  ∀ (n : ℕ) (x : (cechComplex E P).X (n + 1)),
    (cechComplex E P).d (n + 1) (n + 2) x = 0 →
      ∃ y : (cechComplex E P).X n, (cechComplex E P).d n (n + 1) y = cochainMap E φ (n + 1) x

theorem cochain_ext {P : Dᵒᵖ ⥤ AddCommGrpCat.{1}} {n : ℕ} {x y : (cechComplex E P).X n}
    (h : ∀ k, Pi.π (cochainFactor E P n) k x = Pi.π (cochainFactor E P n) k y) : x = y :=
  (productAddEquiv (cochainFactor E P n)).injective (funext h)

theorem cochain_exists (P : Dᵒᵖ ⥤ AddCommGrpCat.{1}) (n : ℕ) (s : ∀ k, cochainFactor E P n k) :
    ∃ x : (cechComplex E P).X n, ∀ k, Pi.π (cochainFactor E P n) k x = s k :=
  ⟨(productAddEquiv (cochainFactor E P n)).symm s, fun k =>
    congrFun ((productAddEquiv (cochainFactor E P n)).apply_symm_apply s) k⟩

theorem cochainMap_apply {P Q : Dᵒᵖ ⥤ AddCommGrpCat.{1}} (φ : P ⟶ Q) (n : ℕ)
    (k : Fin (n + 1) → E.I₀) (x : (cechComplex E P).X n) :
    Pi.π (cochainFactor E Q n) k (cochainMap E φ n x) =
      φ.app _ (Pi.π (cochainFactor E P n) k x) :=
  cechComplexFunctor_map_f_π_apply E φ n k x

theorem cochainMap_comp {P Q R : Dᵒᵖ ⥤ AddCommGrpCat.{1}} (φ : P ⟶ Q) (ψ : Q ⟶ R) (n : ℕ)
    (x : (cechComplex E P).X n) :
    cochainMap E (φ ≫ ψ) n x = cochainMap E ψ n (cochainMap E φ n x) := by
  apply cochain_ext
  intro k
  rw [cochainMap_apply, cochainMap_apply, cochainMap_apply]
  rfl

theorem cochainMap_d {P Q : Dᵒᵖ ⥤ AddCommGrpCat.{1}} (φ : P ⟶ Q) (n m : ℕ)
    (x : (cechComplex E P).X n) :
    (cechComplex E Q).d n m (cochainMap E φ n x) =
      cochainMap E φ m ((cechComplex E P).d n m x) :=
  ConcreteCategory.congr_hom (((Stacks.CechSite.cechComplexFunctor E).map φ).comm n m) x

theorem cochain_d_d {P : Dᵒᵖ ⥤ AddCommGrpCat.{1}} (l m n : ℕ) (x : (cechComplex E P).X l) :
    (cechComplex E P).d m n ((cechComplex E P).d l m x) = 0 :=
  ConcreteCategory.congr_hom ((cechComplex E P).d_comp_d l m n) x

theorem cochain_zero_apply (P : Dᵒᵖ ⥤ AddCommGrpCat.{1}) (n : ℕ) (k : Fin (n + 1) → E.I₀) :
    Pi.π (cochainFactor E P n) k (0 : (cechComplex E P).X n) = 0 :=
  (Pi.π (cochainFactor E P n) k).hom.map_zero

/-- The degree-zero cochain of restrictions of a section. -/
@[expose] def restrictCochain (P : Dᵒᵖ ⥤ AddCommGrpCat.{1}) (x : P.obj (op U)) :
    (cechComplex E P).X 0 :=
  familyToCochain E P fun i => P.map (E.f i).op x

theorem familyToCochain_natural {P Q : Dᵒᵖ ⥤ AddCommGrpCat.{1}} (φ : P ⟶ Q)
    (s : ∀ i, P.obj (op (E.X i))) :
    cochainMap E φ 0 (familyToCochain E P s) = familyToCochain E Q fun i => φ.app _ (s i) := by
  apply cochain_ext
  intro k
  rw [cochainMap_apply, familyToCochain_π, familyToCochain_π]
  exact ConcreteCategory.congr_hom (φ.naturality _) _

theorem restrictCochain_natural {P Q : Dᵒᵖ ⥤ AddCommGrpCat.{1}} (φ : P ⟶ Q)
    (x : P.obj (op U)) :
    cochainMap E φ 0 (restrictCochain E P x) = restrictCochain E Q (φ.app _ x) := by
  refine (familyToCochain_natural E φ _).trans (congrArg (familyToCochain E Q) ?_)
  funext i
  exact ConcreteCategory.congr_hom (φ.naturality _) _

theorem restrictCochain_d (P : Dᵒᵖ ⥤ AddCommGrpCat.{1}) (x : P.obj (op U)) :
    (cechComplex E P).d 0 1 (restrictCochain E P x) = 0 :=
  (differential_eq_zero_iff E P _).mpr (cechRestriction E P x).property

theorem restrictCochain_injective {J : GrothendieckTopology D} (hE : E.sieve₀ ∈ J U)
    (P : Sheaf J AddCommGrpCat.{1}) : Function.Injective (restrictCochain E P.obj) := by
  intro x y h
  apply (cechRestriction_bijective_of_isSheaf J P.obj P.property E hE).1
  apply Subtype.ext
  have := congrArg (cochainToFamily E P.obj) h
  exact ((cochainToFamily_familyToCochain E P.obj _).symm.trans this).trans
    (cochainToFamily_familyToCochain E P.obj _)

theorem restrictCochain_exists {J : GrothendieckTopology D} (hE : E.sieve₀ ∈ J U)
    (P : Sheaf J AddCommGrpCat.{1}) (c : (cechComplex E P.obj).X 0)
    (hc : (cechComplex E P.obj).d 0 1 c = 0) : ∃ x, restrictCochain E P.obj x = c := by
  let m := cyclesEquivMatching E P.obj ⟨c, hc⟩
  obtain ⟨x, hx⟩ := (cechRestriction_bijective_of_isSheaf J P.obj P.property E hE).2 m
  refine ⟨x, ?_⟩
  exact (congrArg (familyToCochain E P.obj) (congrArg Subtype.val hx)).trans
    (familyToCochain_cochainToFamily E P.obj c)

/-- Pointwise liftable cochains lift. -/
theorem cochain_lift {P Q : Dᵒᵖ ⥤ AddCommGrpCat.{1}} (φ : P ⟶ Q) (n : ℕ)
    (y : (cechComplex E Q).X n)
    (h : ∀ k, ∃ x, φ.app _ x = Pi.π (cochainFactor E Q n) k y) :
    ∃ x : (cechComplex E P).X n, cochainMap E φ n x = y := by
  choose s hs using h
  obtain ⟨x, hx⟩ := cochain_exists E P n s
  exact ⟨x, cochain_ext E fun k => by rw [cochainMap_apply, hx, hs]⟩

theorem cochainMap_injective {P Q : Dᵒᵖ ⥤ AddCommGrpCat.{1}} (φ : P ⟶ Q)
    (h : ∀ V, Function.Injective (φ.app V)) (n : ℕ) :
    Function.Injective (cochainMap E φ n) := by
  intro x y e
  apply cochain_ext
  intro k
  apply h
  rw [← cochainMap_apply, ← cochainMap_apply, e]

/-- Positive Čech cohomology of an injective sheaf vanishes, on elements. -/
theorem injective_cochain {J : GrothendieckTopology D} (I : Sheaf J AddCommGrpCat.{1})
    [Injective I] (n : ℕ) (x : (cechComplex E I.obj).X (n + 1))
    (hx : (cechComplex E I.obj).d (n + 1) (n + 2) x = 0) :
    ∃ y, (cechComplex E I.obj).d n (n + 1) y = x := by
  have h := injective_sheaf_cechCohomology_isZero.{0} E I (n + 1) n.succ_pos
  have h' := (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr h
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp)] at h'
  exact (ShortComplex.ab_exact_iff _).mp h' x hx

end Cochains

section Sections

variable {D : Type 1} [Category.{0} D] {J : GrothendieckTopology D}
  {S : ShortComplex (Sheaf J AddCommGrpCat.{1})}

private theorem sections_exact (hS : S.ShortExact) (V : Dᵒᵖ) :
    ((S.map (sheafToPresheaf J AddCommGrpCat.{1} ⋙ (evaluation _ _).obj V))).Exact ∧
      Mono ((sheafToPresheaf J AddCommGrpCat.{1} ⋙ (evaluation _ _).obj V).map S.f) := by
  have := hS.mono_f
  exact ⟨hS.exact.map_of_mono_of_preservesKernel _ inferInstance inferInstance, inferInstance⟩

private theorem sections_injective (hS : S.ShortExact) (V : Dᵒᵖ) :
    Function.Injective (S.f.hom.app V) :=
  (AddCommGrpCat.mono_iff_injective _).mp (sections_exact hS V).2

private theorem sections_kernel (hS : S.ShortExact) (V : Dᵒᵖ) (x : S.X₂.obj.obj V)
    (hx : S.g.hom.app V x = 0) : ∃ y, S.f.hom.app V y = x :=
  (ShortComplex.ab_exact_iff _).mp (sections_exact hS V).1 x hx

private theorem sections_local (hS : S.ShortExact) {V : D} (x : S.X₃.obj.obj (op V)) :
    ∃ R ∈ J V, ∀ ⦃W⦄ (f : W ⟶ V), R f → ∃ y, S.g.hom.app (op W) y = S.X₃.obj.map f.op x := by
  have := hS.epi_g
  have h := (Sheaf.isLocallySurjective_iff_epi' _ S.g).mpr this
  exact ⟨_, h.imageSieve_mem x, fun W f hf => hf⟩

variable {U : D} (E : PreZeroHypercover.{1} U)
  [∀ (n : ℕ) (i : Fin (n + 1) → E.I₀), HasProduct (fun j ↦ Over.mk (E.f (i j)))]

private theorem cochain_kernel (hS : S.ShortExact) (n : ℕ) (x : (cechComplex E S.X₂.obj).X n)
    (hx : cochainMap E S.g.hom n x = 0) : ∃ y, cochainMap E S.f.hom n y = x := by
  apply cochain_lift
  intro k
  apply sections_kernel hS
  rw [← cochainMap_apply, hx, cochain_zero_apply]

private theorem cochain_zero (n : ℕ) (x : (cechComplex E S.X₁.obj).X n) :
    cochainMap E S.g.hom n (cochainMap E S.f.hom n x) = 0 := by
  rw [← cochainMap_comp]
  apply cochain_ext
  intro k
  rw [cochainMap_apply, cochain_zero_apply]
  exact ConcreteCategory.congr_hom (congrArg (fun t => t.hom.app _) S.zero) _

/-- A square of endomorphisms, on cochains. -/
private theorem cochain_square {P Q : Sheaf J AddCommGrpCat.{1}} (f : P ⟶ Q) (a : P ⟶ P)
    (b : Q ⟶ Q) (h : a ≫ f = f ≫ b) (n : ℕ) (x : (cechComplex E P.obj).X n) :
    cochainMap E f.hom n (cochainMap E a.hom n x) =
      cochainMap E b.hom n (cochainMap E f.hom n x) := by
  rw [← cochainMap_comp, ← cochainMap_comp]
  exact congrArg (fun t => cochainMap E t n x) (congrArg (fun t => t.hom) h)

/-- The Čech differential of a lift comes from the kernel. -/
private theorem snake (hS : S.ShortExact) (φ : S ⟶ S) (hk : CechKills E φ.τ₁.hom) (n : ℕ)
    (w : (cechComplex E S.X₂.obj).X n)
    (hw : (cechComplex E S.X₃.obj).d n (n + 1) (cochainMap E S.g.hom n w) = 0) :
    ∃ f : (cechComplex E S.X₁.obj).X n, (cechComplex E S.X₂.obj).d n (n + 1)
      (cochainMap E φ.τ₂.hom n w - cochainMap E S.f.hom n f) = 0 := by
  obtain ⟨c, hc⟩ := cochain_kernel E hS (n + 1) ((cechComplex E S.X₂.obj).d n (n + 1) w)
    (by rw [← cochainMap_d, hw])
  have hd : (cechComplex E S.X₁.obj).d (n + 1) (n + 2) c = 0 := by
    apply cochainMap_injective E S.f.hom (sections_injective hS)
    rw [← cochainMap_d, hc, cochain_d_d, map_zero]
  obtain ⟨f, hf⟩ := hk n c hd
  refine ⟨f, ?_⟩
  rw [map_sub, cochainMap_d, cochainMap_d, hf, cochain_square E S.f φ.τ₁ φ.τ₂ φ.comm₁₂, hc,
    sub_self]

/-- Sections of the quotient lift after applying an operator which kills
the first Čech cohomology of the kernel. -/
private theorem section_lift (hS : S.ShortExact) (φ : S ⟶ S)
    (hE : E.sieve₀ ∈ J U) (hk : CechKills E φ.τ₁.hom) (x : S.X₃.obj.obj (op U))
    (hx : ∀ i, ∃ y, S.g.hom.app _ y = S.X₃.obj.map (E.f i).op x) :
    ∃ y, S.g.hom.app (op U) y = φ.τ₃.hom.app (op U) x := by
  choose y hy using hx
  let w := familyToCochain E S.X₂.obj y
  have hw : cochainMap E S.g.hom 0 w = restrictCochain E S.X₃.obj x :=
    (familyToCochain_natural E S.g.hom y).trans (congrArg _ (funext hy))
  obtain ⟨f, hf⟩ := snake E hS φ hk 0 w (by rw [hw, restrictCochain_d])
  obtain ⟨s, hs⟩ := restrictCochain_exists E hE S.X₂ _ hf
  refine ⟨s, restrictCochain_injective E hE S.X₃ ?_⟩
  rw [← restrictCochain_natural, hs, map_sub, cochain_zero E, sub_zero,
    cochain_square E S.g φ.τ₂ φ.τ₃ φ.comm₂₃, hw, restrictCochain_natural]

private theorem cech_step (hS : S.ShortExact) [Injective S.X₂] (φ ψ : S ⟶ S)
    (hk : CechKills E ψ.τ₁.hom)
    (hl : ∀ (n : ℕ) (k : Fin (n + 1) → E.I₀)
      (x : S.X₃.obj.obj (op (∏ᶜ (fun j ↦ Over.mk (E.f (k j))) : Over U).left)),
      ∃ y, S.g.hom.app _ y = φ.τ₃.hom.app _ x) :
    CechKills E (φ ≫ ψ).τ₃.hom := by
  intro n z hz
  obtain ⟨w, hw⟩ := cochain_lift E S.g.hom (n + 1) (cochainMap E φ.τ₃.hom (n + 1) z) (by
    intro k
    rw [cochainMap_apply]
    exact hl _ k _)
  obtain ⟨f, hf⟩ := snake E hS ψ hk (n + 1) w (by rw [hw, cochainMap_d, hz, map_zero])
  obtain ⟨v, hv⟩ := injective_cochain E S.X₂ n _ hf
  refine ⟨cochainMap E S.g.hom n v, ?_⟩
  rw [cochainMap_d, hv, map_sub, cochain_zero E, sub_zero,
    cochain_square E S.g ψ.τ₂ ψ.τ₃ ψ.comm₂₃, hw]
  exact (cochainMap_comp E φ.τ₃.hom ψ.τ₃.hom (n + 1) z).symm

end Sections

section Criterion

variable {D : Type 1} [Category.{0} D] (J : GrothendieckTopology D)

/-- A covering family of `U` all of whose nonempty finite products over `U`
exist and lie in a fixed collection of objects. -/
structure CartanCover (B : Set D) (U : D) where
  /-- The underlying family. -/
  family : PreZeroHypercover.{1} U
  /-- The finite products over the target exist. -/
  products : ∀ (n : ℕ) (k : Fin (n + 1) → family.I₀),
    HasProduct (fun j ↦ Over.mk (family.f (k j)))
  /-- The family is a covering. -/
  covers : family.sieve₀ ∈ J U
  /-- The members lie in the collection. -/
  member : ∀ i, family.X i ∈ B
  /-- The products lie in the collection. -/
  mem : ∀ (n : ℕ) (k : Fin (n + 1) → family.I₀),
    (∏ᶜ (fun j ↦ Over.mk (family.f (k j))) : Over U).left ∈ B

attribute [instance] CartanCover.products

variable {J}

/-- The sieves which can be reached from the identity by finitely many
successive coverings of a prescribed kind. -/
inductive Reached {B : Set D} (P : ∀ U, Set (CartanCover J B U)) : ∀ U : D, Sieve U → Prop
  | top (U : D) : Reached P U ⊤
  | step {U : D} {R : Sieve U} (E : CartanCover J B U) (hE : E ∈ P U)
      (h : ∀ i, Reached P (E.family.X i) (R.pullback (E.family.f i))) : Reached P U R

section Step

variable {M : Type*} [Mul M] {K : Set M} {B : Set D} {P : ∀ U, Set (CartanCover J B U)}
  {S : ShortComplex (Sheaf J AddCommGrpCat.{1})}

private theorem step_reached (hK : ∀ a ∈ K, ∃ b ∈ K, ∃ c ∈ K, a = b * c)
    (hS : S.ShortExact) (φ : M → (S ⟶ S)) (hφ : ∀ a b, φ (a * b) = φ b ≫ φ a)
    (h : ∀ U ∈ B, ∀ E ∈ P U, ∀ a ∈ K, CechKills E.family (φ a).τ₁.hom)
    {U : D} {R : Sieve U} (hR : Reached P U R) (hU : U ∈ B) {a : M} (ha : a ∈ K)
    (x : S.X₃.obj.obj (op U))
    (hx : ∀ ⦃W⦄ (f : W ⟶ U), R f → ∃ y, S.g.hom.app (op W) y = S.X₃.obj.map f.op x) :
    ∃ y, S.g.hom.app (op U) y = (φ a).τ₃.hom.app (op U) x := by
  induction hR generalizing a with
  | top U =>
    obtain ⟨y, hy⟩ := hx (𝟙 U) trivial
    refine ⟨(φ a).τ₂.hom.app _ y, ?_⟩
    have e := ConcreteCategory.congr_hom
      (congrArg (fun t => t.hom.app (op U)) (φ a).comm₂₃) y
    refine e.trans (congrArg ((φ a).τ₃.hom.app (op U)) (hy.trans ?_))
    exact ConcreteCategory.congr_hom (S.X₃.obj.map_id (op U)) x
  | @step U R E hE hr ih =>
    obtain ⟨b, hb, c, hc, rfl⟩ := hK a ha
    rw [hφ]
    refine section_lift E.family hS (φ b) E.covers (h U hU E hE b hb)
      ((φ c).τ₃.hom.app (op U) x) fun i => ?_
    obtain ⟨y, hy⟩ := ih i (E.member i) hc (S.X₃.obj.map (E.family.f i).op x) (by
      intro W f hf
      obtain ⟨y, hy⟩ := hx (f ≫ E.family.f i) hf
      exact ⟨y, hy.trans (ConcreteCategory.congr_hom (S.X₃.obj.map_comp _ _) x)⟩)
    exact ⟨y, hy.trans (ConcreteCategory.congr_hom ((φ c).τ₃.hom.naturality _) x)⟩

private theorem step_lift (hK : ∀ a ∈ K, ∃ b ∈ K, ∃ c ∈ K, a = b * c)
    (hP : ∀ U ∈ B, ∀ R ∈ J U, Reached P U R)
    (hS : S.ShortExact) (φ : M → (S ⟶ S)) (hφ : ∀ a b, φ (a * b) = φ b ≫ φ a)
    (h : ∀ U ∈ B, ∀ E ∈ P U, ∀ a ∈ K, CechKills E.family (φ a).τ₁.hom)
    {U : D} (hU : U ∈ B) {a : M} (ha : a ∈ K) (x : S.X₃.obj.obj (op U)) :
    ∃ y, S.g.hom.app (op U) y = (φ a).τ₃.hom.app (op U) x := by
  obtain ⟨R, hR, hx⟩ := sections_local hS x
  exact step_reached hK hS φ hφ h (hP U hU R hR) hU ha x hx

private theorem step_cech (hK : ∀ a ∈ K, ∃ b ∈ K, ∃ c ∈ K, a = b * c)
    (hP : ∀ U ∈ B, ∀ R ∈ J U, Reached P U R)
    (hS : S.ShortExact) [Injective S.X₂] (φ : M → (S ⟶ S)) (hφ : ∀ a b, φ (a * b) = φ b ≫ φ a)
    (h : ∀ U ∈ B, ∀ E ∈ P U, ∀ a ∈ K, CechKills E.family (φ a).τ₁.hom) :
    ∀ U ∈ B, ∀ E ∈ P U, ∀ a ∈ K, CechKills E.family (φ a).τ₃.hom := by
  intro U hU E hE a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := hK a ha
  rw [hφ]
  exact cech_step E.family hS (φ c) (φ b) (h U hU E hE b hb)
    fun n k x => step_lift hK hP hS φ hφ h (E.mem n k) hc x

end Step

section Quotient

variable {C : Type 2} [Category.{1} C] [Abelian C] (Φ : C ⥤ C) (ι : 𝟭 C ⟶ Φ)

/-- The cokernel sequence of a functorial map. -/
private def quotientSequence (F : C) : ShortComplex C :=
  ShortComplex.mk (ι.app F) (cokernel.π (ι.app F)) (cokernel.condition _)

private def quotientMap {F : C} (r : F ⟶ F) : quotientSequence Φ ι F ⟶ quotientSequence Φ ι F where
  τ₁ := r
  τ₂ := Φ.map r
  τ₃ := cokernel.map _ _ r (Φ.map r) (ι.naturality r)
  comm₁₂ := ι.naturality r
  comm₂₃ := (cokernel.π_desc _ _ _).symm

private theorem square_comp {A Q : C} (π : A ⟶ Q) (a b : A ⟶ A) (c d : Q ⟶ Q)
    (h : π ≫ c = a ≫ π) (h' : π ≫ d = b ≫ π) : (a ≫ b) ≫ π = π ≫ c ≫ d := by
  rw [← Category.assoc, h, Category.assoc, Category.assoc, h']

private theorem quotientMap_comp {F : C} (r s : F ⟶ F) :
    quotientMap Φ ι (r ≫ s) = quotientMap Φ ι r ≫ quotientMap Φ ι s := by
  ext
  · rfl
  · exact Φ.map_comp r s
  · refine (cancel_epi (cokernel.π (ι.app F))).mp ?_
    have h (t : F ⟶ F) : cokernel.π (ι.app F) ≫ (quotientMap Φ ι t).τ₃ =
      Φ.map t ≫ cokernel.π (ι.app F) := (quotientMap Φ ι t).comm₂₃.symm
    exact (h _).trans ((congrArg (· ≫ cokernel.π (ι.app F)) (Φ.map_comp r s)).trans
      (square_comp _ _ _ _ _ (h r) (h s)))

private theorem quotient_exact (hι : ∀ X, Mono (ι.app X)) (F : C) :
    (quotientSequence Φ ι F).ShortExact :=
  { exact := ShortComplex.exact_cokernel (ι.app F)
    mono_f := hι F
    epi_g := inferInstanceAs (Epi (cokernel.π (ι.app F))) }

end Quotient

/-- An almost form of Cartan's criterion. Let a set `M` with a multiplication
act on an abelian sheaf and let `K` be a set of elements each of which is a
product of two elements of `K`. If the elements of `K` kill the positive Čech
cohomology for a system of coverings with products in `B`, and every covering
sieve is reached by finitely many of these coverings, then they kill the positive cohomology over
    all objects of `B`. -/
theorem almost_cartan {M : Type*} [Mul M] (K : Set M)
    (hK : ∀ a ∈ K, ∃ b ∈ K, ∃ c ∈ K, a = b * c) (B : Set D)
    (P : ∀ U, Set (CartanCover J B U))
    (hP : ∀ U ∈ B, ∀ R ∈ J U, Reached P U R) (i : ℕ) :
    ∀ (F : Sheaf J AddCommGrpCat.{1}) (ρ : M → (F ⟶ F)) (_ : ∀ a b, ρ (a * b) = ρ b ≫ ρ a)
      (_ : ∀ U ∈ B, ∀ E ∈ P U, ∀ a ∈ K, CechKills E.family (ρ a).hom)
      (U : D) (_ : U ∈ B) (a : M) (_ : a ∈ K),
      (objectCohomology J U (i + 1)).map (ρ a) = 0 := by
  obtain ⟨Φ, ι, hι, hΦ⟩ := functorial_embedding (Sheaf J AddCommGrpCat.{1})
  induction i with
  | zero =>
    intro F ρ hρ h U hU a ha
    have hS := quotient_exact Φ ι hι F
    have : Injective (quotientSequence Φ ι F).X₂ := hΦ F
    have hφ : ∀ a b, quotientMap Φ ι (ρ (a * b)) =
        quotientMap Φ ι (ρ b) ≫ quotientMap Φ ι (ρ a) := fun a b => by
      rw [hρ, quotientMap_comp]
    exact shift_zero _ hS (quotientMap Φ ι (ρ a)) fun x =>
      step_lift hK hP hS (fun a => quotientMap Φ ι (ρ a)) hφ h hU ha x
  | succ i ih =>
    intro F ρ hρ h U hU a ha
    have hS := quotient_exact Φ ι hι F
    have : Injective (quotientSequence Φ ι F).X₂ := hΦ F
    have hφ : ∀ a b, quotientMap Φ ι (ρ (a * b)) =
        quotientMap Φ ι (ρ b) ≫ quotientMap Φ ι (ρ a) := fun a b => by
      rw [hρ, quotientMap_comp]
    exact shift_succ _ hS (quotientMap Φ ι (ρ a)) (i + 1)
      (ih _ (fun a => (quotientMap Φ ι (ρ a)).τ₃) (fun a b => by rw [hφ]; rfl)
        (step_cech hK hP hS (fun a => quotientMap Φ ι (ρ a)) hφ h) U hU a ha)

end Criterion

end Masullo.Foundations.PrismaticSite.AOmega.AlmostCech
