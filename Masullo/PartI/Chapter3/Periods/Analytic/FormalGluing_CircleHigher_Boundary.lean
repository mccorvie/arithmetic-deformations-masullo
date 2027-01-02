module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_Circle_Compare
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Torsors.FirstCohomology

/-!
# First cohomology classes as boundaries

Paper: Complete Theorem I.3.5.3.2, p. 103. A class in the first cohomology of an abelian sheaf `F`
on a site with a terminal object is the boundary of a global section of the cokernel of an
embedding of `F` in an injective sheaf. The class is killed by an object if the section lifts over
it. We record the behaviour under restriction along a functor of sites.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open Stacks.ConstantSheaf Stacks.Cohomology.Torsors
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "ℤ₁" => (AddCommGrpCat.of (ULift ℤ) : (AddCommGrpCat : Type 2))

section Site
variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C)

/-- Abelian sheaves on these sites have enough injectives. -/
theorem sheaf_enoughInjectives : EnoughInjectives (Sheaf J Ab₁) := by
  have : IsGrothendieckAbelian.{1} (Sheaf J Ab₁) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J AddCommGrpCat.{1}
  infer_instance

variable {J}

/-- The value on an object of the section given by a morphism from the constant sheaf. -/
def valueAt {F : Sheaf J Ab₁} (q : (constantSheaf J Ab₁).obj ℤ₁ ⟶ F) (z : C) :
    F.obj.obj (op z) :=
  (constantSheafSection J _ ℤ₁ z ≫ q.hom.app (op z)) (ULift.up 1)

theorem valueAt_def {F : Sheaf J Ab₁} (q : (constantSheaf J Ab₁).obj ℤ₁ ⟶ F) (z : C) :
    valueAt q z = q.hom.app (op z) (constantSheafSection J _ ℤ₁ z (ULift.up 1)) := by
  rfl

theorem valueAt_map {F : Sheaf J Ab₁} (q : (constantSheaf J Ab₁).obj ℤ₁ ⟶ F) {z w : C}
    (f : z ⟶ w) : F.obj.map f.op (valueAt q w) = valueAt q z := by
  have h : (constantSheafSection J _ ℤ₁ w ≫ q.hom.app (op w)) ≫ F.obj.map f.op =
      constantSheafSection J _ ℤ₁ z ≫ q.hom.app (op z) := by
    rw [Category.assoc, ← q.hom.naturality, ← Category.assoc, constantSheafSection_restrict]
  exact ConcreteCategory.congr_hom h (ULift.up 1)

theorem valueAt_comp {F G : Sheaf J Ab₁} (q : (constantSheaf J Ab₁).obj ℤ₁ ⟶ F) (g : F ⟶ G)
    (z : C) : valueAt (q ≫ g) z = g.hom.app (op z) (valueAt q z) := by
  rfl

theorem valueAt_sub {F : Sheaf J Ab₁} (q q' : (constantSheaf J Ab₁).obj ℤ₁ ⟶ F) (z : C) :
    valueAt (q - q') z = valueAt q z - valueAt q' z := by
  rfl

/-- A section over a terminal object is the value of a unique morphism. -/
theorem valueAt_bijective {t : C} (ht : IsTerminal t) (F : Sheaf J Ab₁) :
    Function.Bijective fun q : (constantSheaf J Ab₁).obj ℤ₁ ⟶ F ↦ valueAt q t := by
  let e := (constantSheafAdj J Ab₁ ht).homEquiv ℤ₁ F
  have h (q) : valueAt q t = (e q) (ULift.up 1) :=
    (ConcreteCategory.congr_hom (constantSheafAdj_homEquiv_apply_eq J _ ht _ _ q) _).symm
  constructor
  · intro q q' hq
    apply e.injective
    apply AddCommGrpCat.ext
    rintro ⟨n⟩
    have hn : (ULift.up n : ULift.{1} ℤ) = n • ULift.up 1 :=
      ULift.ext (by rw [ULift.smul_down, smul_eq_mul, mul_one])
    have h' : (e q) (ULift.up 1) = (e q') (ULift.up 1) := (h q).symm.trans (hq.trans (h q'))
    rw [hn]
    erw [map_zsmul, map_zsmul, h']
  · intro x
    let f : ULift.{1} ℤ →+ F.obj.obj (op t) :=
      (zmultiplesHom _ x).comp AddEquiv.ulift.toAddMonoidHom
    refine ⟨e.symm (AddCommGrpCat.ofHom f), (h _).trans ?_⟩
    rw [Equiv.apply_symm_apply]
    exact one_zsmul x

/-- The embedding of a sheaf in an injective sheaf, with its cokernel. -/
@[expose] def embedding (F : Sheaf J Ab₁) : ShortComplex (Sheaf J Ab₁) :=
  have := sheaf_enoughInjectives J
  ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition _)

theorem embedding_exact (F : Sheaf J Ab₁) : (embedding F).ShortExact :=
  have := sheaf_enoughInjectives J
  { exact := ShortComplex.exact_cokernel _
    mono_f := inferInstanceAs (Mono (Injective.ι F))
    epi_g := inferInstanceAs (Epi (cokernel.π (Injective.ι F))) }

theorem embedding_injective (F : Sheaf J Ab₁) : Injective (embedding F).X₂ :=
  have := sheaf_enoughInjectives J
  inferInstanceAs (Injective (Injective.under F))

/-- The boundary in the first cohomology of a section of the quotient. -/
def boundary {S : ShortComplex (Sheaf J Ab₁)} (hS : S.ShortExact)
    (q : (constantSheaf J Ab₁).obj ℤ₁ ⟶ S.X₃) : Sheaf.H.{2} S.X₁ 1 :=
  (Ext.mk₀ q).comp hS.extClass (zero_add 1)

variable {S : ShortComplex (Sheaf J Ab₁)}

theorem boundary_def (hS : S.ShortExact)
    (q : (constantSheaf J Ab₁).obj ℤ₁ ⟶ S.X₃) :
    boundary hS q = (Ext.mk₀ q).comp hS.extClass (zero_add 1) := by
  rfl

theorem boundary_sub (hS : S.ShortExact)
    (q q' : (constantSheaf J Ab₁).obj ℤ₁ ⟶ S.X₃) :
    boundary hS (q - q') = boundary hS q - boundary hS q' := by
  have h := congrArg (fun k ↦ Ext.comp k hS.extClass (zero_add 1)) (Ext.mk₀_add (q - q') q')
  rw [sub_add_cancel, Ext.add_comp] at h
  exact eq_sub_of_add_eq h.symm

/-- The boundary vanishes exactly when the section lifts. -/
theorem boundary_eq_zero (hS : S.ShortExact)
    {t : C} (ht : IsTerminal t)
    (q : (constantSheaf J Ab₁).obj ℤ₁ ⟶ S.X₃) :
    boundary hS q = 0 ↔ ∃ s : S.X₂.obj.obj (op t), S.g.hom.app (op t) s = valueAt q t := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ _ hS _ (zero_add 1) h
    obtain ⟨l, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    rw [Ext.mk₀_comp_mk₀] at hx
    have hl : l ≫ S.g = q := (Ext.mk₀_bijective _ _).1 hx
    exact ⟨valueAt l t, by rw [← valueAt_comp, hl]⟩
  · rintro ⟨s, hs⟩
    obtain ⟨l, rfl⟩ := (valueAt_bijective ht S.X₂).2 s
    have hl : l ≫ S.g = q := (valueAt_bijective ht S.X₃).1 ((valueAt_comp l S.g t).trans hs)
    rw [boundary, ← hl, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass,
      Ext.comp_zero]

/-- Every class is a boundary if the middle sheaf is injective. -/
theorem boundary_surjective (hS : S.ShortExact)
    (hi : Injective S.X₂) : Function.Surjective (boundary hS) := by
  intro x
  have h : x.comp (Ext.mk₀ S.f) (add_zero 1) = 0 := Ext.eq_zero_of_injective _
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ _ hS x h (zero_add 1)
  obtain ⟨q, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
  exact ⟨q, hy⟩

/-- A class in the first cohomology is killed by an object if it is the boundary of a section
which lifts over the object. -/
def KilledAt {F : Sheaf J Ab₁} (x : Sheaf.H.{2} F 1) (z : C) : Prop :=
  ∃ q : (constantSheaf J Ab₁).obj ℤ₁ ⟶ (embedding F).X₃, boundary (embedding_exact F) q = x ∧
    ∃ s : (embedding F).X₂.obj.obj (op z), (embedding F).g.hom.app (op z) s = valueAt q z

theorem killedAt_def {F : Sheaf J Ab₁} (x : Sheaf.H.{2} F 1) (z : C) :
    KilledAt x z ↔ ∃ q : (constantSheaf J Ab₁).obj ℤ₁ ⟶ (embedding F).X₃,
      boundary (embedding_exact F) q = x ∧
        ∃ s : (embedding F).X₂.obj.obj (op z), (embedding F).g.hom.app (op z) s = valueAt q z :=
  Iff.rfl

/-- An object which kills a class also kills it through any map to it. -/
theorem KilledAt.map {F : Sheaf J Ab₁} {x : Sheaf.H.{2} F 1} {z w : C} (h : KilledAt x w)
    (f : z ⟶ w) : KilledAt x z := by
  obtain ⟨q, hq, s, hs⟩ := h
  refine ⟨q, hq, (embedding F).X₂.obj.map f.op s, ?_⟩
  rw [NatTrans.naturality_apply, hs, valueAt_map]

end Site

section Restriction
variable {C D : Type 1} [Category.{0} C] [Category.{0} D] (J : GrothendieckTopology C)
  (K : GrothendieckTopology D) (G : C ⥤ D) [G.IsContinuous J K] [G.IsCocontinuous J K]

/-- The restriction of a morphism from the constant sheaf. -/
def restrictValue {F : Sheaf K Ab₁} (q : (constantSheaf K Ab₁).obj ℤ₁ ⟶ F) :
    (constantSheaf J Ab₁).obj ℤ₁ ⟶ (siteRestrict J K G).obj F :=
  (constantRestrict J K G).hom.app ℤ₁ ≫ (siteRestrict J K G).map q

theorem valueAt_restrict {F : Sheaf K Ab₁} (q : (constantSheaf K Ab₁).obj ℤ₁ ⟶ F) (z : C) :
    valueAt (restrictValue J K G q) z = valueAt q (G.obj z) := by
  have h : constantSheafSection J _ ℤ₁ z ≫ (restrictValue J K G q).hom.app (op z) =
      constantSheafSection K _ ℤ₁ (G.obj z) ≫ q.hom.app (op (G.obj z)) := by
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg (· ≫ _) (constantRestrict_section J K G ℤ₁ z)
  exact ConcreteCategory.congr_hom h (ULift.up 1)

/-- Restriction of a boundary with constant coefficients, computed in another exact sequence of
sheaves on the smaller site. -/
theorem restrictH_boundary {A : Ab₁} {M N : Sheaf K Ab₁} {f : (constantSheaf K Ab₁).obj A ⟶ M}
    {g : M ⟶ N} {w : f ≫ g = 0} (hS : (ShortComplex.mk f g w).ShortExact)
    {M' N' : Sheaf J Ab₁} {f' : (constantSheaf J Ab₁).obj A ⟶ M'} {g' : M' ⟶ N'}
    {w' : f' ≫ g' = 0} (hT : (ShortComplex.mk f' g' w').ShortExact)
    (φ : (siteRestrict J K G).obj M ⟶ M') (ψ : (siteRestrict J K G).obj N ⟶ N')
    (hφ : (siteRestrict J K G).map f ≫ φ = (constantRestrict J K G).inv.app A ≫ f')
    (hψ : (siteRestrict J K G).map g ≫ ψ = φ ≫ g')
    (q : (constantSheaf K Ab₁).obj ℤ₁ ⟶ N) :
    restrictH.{2} J K G 1 A (boundary hS q) = boundary hT (restrictValue J K G q ≫ ψ) := by
  let Φ : (ShortComplex.mk f g w).map (siteRestrict J K G) ⟶ ShortComplex.mk f' g' w' :=
    { τ₁ := (constantRestrict J K G).inv.app A
      τ₂ := φ
      τ₃ := ψ
      comm₁₂ := hφ.symm
      comm₂₃ := hψ.symm }
  have hn : (hS.map_of_exact (siteRestrict J K G)).extClass.comp
      (Ext.mk₀ ((constantRestrict J K G).inv.app A)) (add_zero 1) =
        (Ext.mk₀ ψ).comp hT.extClass (zero_add 1) :=
    (hS.map_of_exact (siteRestrict J K G)).extClass_naturality hT Φ
  refine (congrArg (fun k ↦ Ext.comp k _ (add_zero 1))
    (Stacks.Cohomology.ExtComparison.extMapAlong_apply.{2, 2} _ _ _)).trans ?_
  rw [boundary, boundary, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_extClass, Ext.mk₀_comp_mk₀_assoc, Ext.comp_assoc_of_third_deg_zero]
  refine (congrArg (fun k ↦ Ext.comp _ k (zero_add 1)) hn).trans ?_
  rw [Ext.mk₀_comp_mk₀_assoc]
  rfl

end Restriction

end Masullo.Complete.BettiLattices.FormalGluing
