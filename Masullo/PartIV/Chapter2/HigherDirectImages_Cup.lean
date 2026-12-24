module

public import Masullo.PartIV.Chapter2.FixedVectorRank
import Masullo.PartIV.Chapter2.HigherDirectImages_Cup_Imports

/-! Complete IV.2.5.4.5, p. 430. Multiplicative roofs and normalized maps. -/

noncomputable section

namespace Masullo.PartIV.Shtukas.DirectImage.Cup

open CategoryTheory NumberField IsDedekindDomain Masullo.ADIII Limits
open CochainComplex.DerivedExtensionScalars
open StacksDraft.DerivedExtensionScalarsComp
open DerivedCategory (Q)
open scoped TensorProduct Simplicial
attribute [local instance] HasDerivedCategory.standard
local notation "bc" => derivedBaseChangeFunctor
open AlgebraicGeometry Opposite Masullo.ADII.Scholze Masullo.ADII.Higher

section
variable {R B : Type} [CommRing R] [CommRing B]
variable {X : SimplexCategory ⥤ CommAlgCat.{0} R} {Y : SimplexCategory ⥤ CommAlgCat.{0} B}
variable {f : R →+* B}
variable {u : ∀ a, X.obj a →+* Y.obj a}
open Reduction (readTerm readTerm_inj readTerm_map)
open HomologicalComplex

/-- Restriction of scalars on a cosimplicial commutative algebra. -/
@[expose] public def restrict (f : R →+* B) (Y : SimplexCategory ⥤ CommAlgCat.{0} B) :
    SimplexCategory ⥤ CommAlgCat.{0} R where
  obj a := @CommAlgCat.of R _ (Y.obj a) _ ((algebraMap B (Y.obj a)).comp f).toAlgebra
  map g := ConcreteCategory.ofHom (C := CommAlgCat R)
    { toRingHom := (Y.map g).hom.toRingHom, commutes' := fun z => (Y.map g).hom.commutes (f z) }
  map_id a := by ext z; exact (ConcreteCategory.congr_hom (Y.map_id a) z)
  map_comp g h := by ext z; exact (ConcreteCategory.congr_hom (Y.map_comp g h) z)

def along {u : ∀ a, X.obj a →+* Y.obj a}
    (base : ∀ a d, u a (algebraMap R _ d) = algebraMap B _ (f d))
    (nat : ∀ {a b} (g : a ⟶ b) z, Y.map g (u a z) = u b (X.map g z)) :
    X ⟶ restrict f Y where
  app a := ConcreteCategory.ofHom (C := CommAlgCat R) { toRingHom := u a, commutes' := base a }
  naturality _ _ g := CommAlgCat.hom_ext (AlgHom.ext fun z => (nat g z).symm)

def chain {Z : SimplexCategory ⥤ CommAlgCat.{0} R} (w : X ⟶ Z) :
    prismCochains X ⟶ prismCochains Z :=
  extendMap ((RelativeAlgebra.cochains R).map w) ComplexShape.embeddingUpNat

private theorem readTerm_chain {Z : SimplexCategory ⥤ CommAlgCat.{0} R} (w : X ⟶ Z) (n : ℕ)
    (z : (prismCochains X).X (n : ℤ)) :
    readTerm Z n ((chain w).f n z) = w.app ⦋n⦌ (readTerm X n z) := by
  let e := ((RelativeAlgebra.cochains R).obj X).extendXIso
    ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)
  let d := ((RelativeAlgebra.cochains R).obj Z).extendXIso
    ComplexShape.embeddingUpNat (ComplexShape.embeddingUpNat_f n)
  have he : (chain w).f (n : ℤ) = e.hom ≫ ((RelativeAlgebra.cochains R).map w).f n ≫ d.inv :=
    extendMap_f _ _ (ComplexShape.embeddingUpNat_f n)
  rw [he]
  let j := (RelativeTotal.inclusion R).app ((RelativeAlgebra.modules R).obj Z)
  change j.f n (d.hom (d.inv _)) = _
  rw [ModuleCat.hom_inv_apply]
  exact ConcreteCategory.congr_hom
    (congrArg (fun a => a.f n)
      ((RelativeTotal.inclusion R).naturality ((RelativeAlgebra.modules R).map w)))
    (e.hom z)

/-- Identity of the rings over the scalar restriction. -/
@[expose] public def same (f : R →+* B) (Y : SimplexCategory ⥤ CommAlgCat.{0} B) (a) :
    (restrict f Y).obj a →+* Y.obj a := RingHom.id _

private theorem through (U : NormalizedMap f X Y u)
    (W : NormalizedMap f (restrict f Y) Y (same f Y))
    (base : ∀ a d, u a (algebraMap R _ d) = algebraMap B _ (f d))
    (nat : ∀ {a b} (g : a ⟶ b) z, Y.map g (u a z) = u b (X.map g z)) :
    U.chain = chain (along (u := u) base nat) ≫ W.chain := by
  apply HomologicalComplex.hom_ext
  intro a
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  by_cases ha : 0 ≤ a
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le ha
    apply readTerm_inj (X := Y) n
    exact (readTerm_map U n z).trans
      ((readTerm_chain (along (u := u) base nat) n z).symm.trans (readTerm_map W _ _).symm)
  · have hz : IsZero ((prismCochains Y).X a) :=
      HomologicalComplex.isZero_extend_X _ _ _ (fun n => by
        rw [ComplexShape.embeddingUpNat_f]; omega)
    exact (ModuleCat.isZero_iff_subsingleton.mp hz).elim _ _

local notation "oneI" => FintypeCat.of (Fin 1)

/-- Comparison of the two weighted totalizations of the same diagram of rings,
with the prescribed identity on normalized cochains. -/
public structure Change (f : R →+* B) (Y : SimplexCategory ⥤ CommAlgCat.{0} B)
    (W : NormalizedMap f (restrict f Y) Y (same f Y)) where
  right (I : FintypeCat.{0}) : ((RelativeAlgebra.functor R).obj (restrict f Y)).level I ⟶
    ((ModuleCat.restrictScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((RelativeAlgebra.functor B).obj Y).level I)
  rename {I J : FintypeCat.{0}} (u : I ↪ J) :
    ((RelativeAlgebra.functor R).obj (restrict f Y)).rename u ≫ right J = right I ≫
      ((ModuleCat.restrictScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (((RelativeAlgebra.functor B).obj Y).rename u)
  unit : (right (FintypeCat.of (Fin 0))).f 0 ((RelativeAlgebra.functor R).obj (restrict f Y)).unit =
    ((RelativeAlgebra.functor B).obj Y).unit
  cup (I J : FintypeCat.{0}) (p q : ℤ)
      (z : (((RelativeAlgebra.functor R).obj (restrict f Y)).level I).X p)
      (w : (((RelativeAlgebra.functor R).obj (restrict f Y)).level J).X q) :
    (right (FintypeCat.of (I ⊕ J))).f (p+q) (((RelativeAlgebra.functor R).obj (restrict f Y)).mul I J p q z w) =
      ((RelativeAlgebra.functor B).obj Y).mul I J p q ((right I).f p z) ((right J).f q w)
  square :
    (RelativeAlgebra.κ R).app (restrict f Y) ≫ W.chain =
      right oneI ≫ ((ModuleCat.restrictScalars f).mapHomologicalComplex (.up ℤ)).map
        ((RelativeAlgebra.κ B).app Y)

/-! The homotopy inverses used to evaluate singleton weights are chosen separately
for each base. First construct a natural operation on a single factor which
agrees strictly after normalization. Then expand its matrix on simplex chains
in every coordinate, using the same orders for both cell diagrams. -/

section
open AlgebraicTopology Masullo.ADII.Higher.Weighted RelativeAlgebra

/-- The same orders present the algebra and its singleton comparison over
every base ring, with the actual cell pairings at all finite sets. -/
private theorem cellPresentation :
    ∃ o : Cell.Orders, ∀ (B : Type) [CommRing B] (X : SimplexCategory ⥤ CommAlgCat.{0} B)
      (T : ∀ A : ChainAlgebra (CommRingCat.of B), (A.level oneI ⟶
        (((alternatingCofaceMapComplex _).obj ((modules B).obj X)).extend
          ComplexShape.embeddingUpNat)) → Prop),
      (∀ O : (Cell.diagram (CommRingCat.of B) o).toSimplexWeights.Operations,
        O.unit = (Cell.diagram (CommRingCat.of B) o).unit →
        O.mul = (Cell.products (CommRingCat.of B) o).mul →
        T (((Cell.diagram (CommRingCat.of B) o).toSimplexWeights.functor O).obj
          (X ⋙ (discrete B).embed)) (weightEvaluation B X oneI
            ((Cell.diagram (CommRingCat.of B) o).simplexEquiv oneI ⟨0⟩).inv)) →
      T ((functor B).obj X) ((toAlternating B).app X) := by
  obtain ⟨o, ho⟩ := cellPresentation_def
  refine ⟨o, ?_⟩
  intro B _ X T h
  let R := CommRingCat.of B
  let P := Cell.products R o
  let D := Cell.diagram R o
  have hn : P.Compatible :=
    P.compatible_iff.mpr (fun {_ _ _ _} => Cell.products_compatible_apply R o)
  have hu : P.Unital := P.unital_iff.mpr (Cell.products_unital_explicit R o)
  have hc : P.Symmetric := P.symmetric_iff.mpr (Cell.products_symmetric R o)
  have ha : P.Associative := P.associative_iff.mpr (Cell.products_associative R o)
  let O := P.operations hn hu hc ha
  let U := underlying B ⋙ HomologicalComplex.single (ModuleCat B) (ComplexShape.up ℤ) 0
  have e : ((Functor.whiskeringRight SimplexCategory _ _).obj (discrete B).embed ⋙
      D.toSimplexWeights.functor O) ⋙ ChainAlgebra.evaluation R =
      (Functor.whiskeringRight SimplexCategory _ _).obj U ⋙ D.toSimplexWeights.total oneI := by
    rw [Functor.assoc, SimplexWeights.evaluation_functor]
    unfold U
    rw [← discrete_evaluation]
    rfl
  apply (ho B X T hn hu hc ha e).mpr
  rw [NatTrans.comp_app, eqToHom_app]
  have he := P.operations_values hn hu hc ha
  have ht := h O he.1 he.2
  unfold weightEvaluation at ht
  rw [eqToHom_map, eqToHom_map] at ht
  exact ht

local notation "emptyI" => FintypeCat.of (Fin 0)
local notation "Δ" => SimplexCategory
local notation "WD" A:max => WeightDiagram (CommRingCat.of A)
local notation "SC" A:max => simplexChains A

section
variable {X : CosimplicialObject (ModuleCat.{0} B)}

/-- Any natural operation lowering the degree by one kills normalized inputs.
Indeed every simplex in the smaller target factors through a codegeneracy. -/
private theorem lower_zero (n : ℕ)
    (g : (SC B).X (-(n : ℤ)) ⟶ (SC B).X (-((n+1 : ℕ) : ℤ)))
    (v : (SC B).X (-((n+1 : ℕ) : ℤ)) ⟶ X)
    (hv : simplexChainsHomEquiv (n+1) X v ∈ RelativeTotal.term X (n+1)) :
    g ≫ v = 0 := by
  have hz : v.app ⦋n⦌ = 0 := by
    apply (cancel_epi ((simplexChainsXIso B (n+1)).inv.app ⦋n⦌)).mp
    rw [Limits.comp_zero]
    apply ModuleCat.free_hom_ext (X := ⦋n+1⦌ ⟶ ⦋n⦌)
    intro f
    change v.app ⦋n⦌ (simplexChainGen B f) = 0
    rw [simplexChainGen_app]
    obtain ⟨i, f', rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective f (by
      rw [← SimplexCategory.mono_iff_injective]
      intro hm
      exact Nat.not_succ_le_self n (SimplexCategory.len_le_of_mono f))
    rw [X.map_comp, ModuleCat.comp_apply]
    exact (congrArg (X.map f') ((RelativeTotal.mem_term X n _).mp hv i)).trans (map_zero _)
  apply (simplexChainsHomEquiv n X).injective
  rw [simplexChainsHomEquiv_comp, hz, map_zero]
  rfl

private theorem boundary_mem (n : ℕ) (v : (SC B).X (-(n : ℤ)) ⟶ X)
    (hv : simplexChainsHomEquiv n X v ∈ RelativeTotal.term X n) :
    simplexChainsHomEquiv (n+1) X ((SC B).d (-((n+1 : ℕ) : ℤ)) (-n) ≫ v) ∈
      RelativeTotal.term X (n+1) := by
  rw [simplexChainsHomEquiv_d]
  exact (RelativeTotal.step_val X n ⟨_, hv⟩) ▸ (RelativeTotal.step X n ⟨_, hv⟩).property

/-- On the joint kernels the homotopy inverse identity is strict. Both the
input and its alternating coboundary are killed by the homotopy. -/
private theorem normalized_fixed (n : ℕ) (v : (SC B).X (-(n : ℤ)) ⟶ X)
    (hv : simplexChainsHomEquiv n X v ∈ RelativeTotal.term X n)
    {g : SC B ⟶ SC B} (H : Homotopy g (𝟙 _)) :
    g.f (-(n : ℤ)) ≫ v = v := by
  have hd : dNext (-(n : ℤ)) H.hom ≫ v = 0 := by
    cases n with
    | zero =>
      rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (-(↑(0 : ℕ))) 1 from rfl)]
      rw [((SC B).isZero_of_isStrictlyLE 0 1).eq_of_tgt ((SC B).d _ _) 0,
        Limits.zero_comp, Limits.zero_comp]
    | succ n =>
      rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel (-((n+1 : ℕ) : ℤ)) (-n) from
        show _ + 1 = _ by omega), Category.assoc, lower_zero n _ v hv, Limits.comp_zero]
  rw [H.comm, Preadditive.add_comp, Preadditive.add_comp, hd, zero_add,
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (-((n+1 : ℕ) : ℤ)) (-n) from
      show _ + 1 = _ by omega), Category.assoc, lower_zero n _ _ (boundary_mem n v hv),
    zero_add, HomologicalComplex.id_f, Category.id_comp]

end

local notation "↓ₘ" f:max => ModuleCat.restrictScalars f
local notation "atD" K:max n:max => HomologicalComplex.X K (-(n : ℤ))
local notation "bd" K:max n:max => HomologicalComplex.d K (-((n+1 : ℕ) : ℤ)) (-(n : ℤ))

/-- A map of weights, specified by its action on discrete coefficients.
Yoneda makes this equivalent to a map into the scalar extension of the source. -/
private structure Action (f : R →+* B) (K : CochainComplex (Δ ⥤ ModuleCat.{0} R) ℤ)
    (L : CochainComplex (Δ ⥤ ModuleCat.{0} B) ℤ) where
  act (X : Δ ⥤ ModuleCat.{0} B) (n : ℕ) :
    (atD K n ⟶ X ⋙ ↓ₘ f) →ₛₗ[f] (atD L n ⟶ X)
  natural {X Y : Δ ⥤ ModuleCat.{0} B} (g : X ⟶ Y) (n : ℕ) (v : atD K n ⟶ X ⋙ ↓ₘ f) :
    act Y n (v ≫ Functor.whiskerRight g (↓ₘ f)) = act X n v ≫ g
  boundary (X : Δ ⥤ ModuleCat.{0} B) (n : ℕ) (v : atD K n ⟶ X ⋙ ↓ₘ f) :
    act X (n+1) (bd K n ≫ v) = bd L n ≫ act X n v

section
variable (f : R →+* B) (D : WD R) (E : WD B)
local notation "s" => HomotopyEquiv.inv (WeightDiagram.simplexEquiv D oneI ⟨0⟩)
local notation "t" => HomotopyEquiv.hom (WeightDiagram.simplexEquiv E oneI ⟨0⟩)
local notation "K₁" => D.K oneI
local notation "L₁" => E.K oneI

private def proj (X : Δ ⥤ ModuleCat.{0} R) (n : ℕ) :
    X.obj ⦋n⦌ →ₗ[R] RelativeTotal.term X n :=
  (((RelativeTotal.projection R).app X).f n).hom

private def norm (X : Δ ⥤ ModuleCat.{0} R) (n : ℕ) :
    (atD K₁ n ⟶ X) →ₗ[R] RelativeTotal.term X n :=
  (proj X n).comp ((simplexChainsHomEquiv n X).toLinearMap.comp
    (Linear.leftComp R X ((s).f (-n))))

private theorem norm_eq (X : Δ ⥤ ModuleCat.{0} R) (n : ℕ) (v : atD K₁ n ⟶ X) :
    norm D X n v = proj X n (simplexChainsHomEquiv n X ((s).f (-n) ≫ v)) := rfl

private theorem alt_formula (X : Δ ⥤ ModuleCat.{0} R) (n : ℕ) (x : X.obj ⦋n⦌) :
    (AlternatingCofaceMapComplex.objD X n).hom x =
      ∑ i : Fin (n+2), (-1:ℤ)^i.val • X.map (SimplexCategory.δ i) x := by
  simp only [AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
    LinearMap.sum_apply, LinearMap.smul_apply]
  rfl

private theorem norm_boundary (X : Δ ⥤ ModuleCat.{0} R) (n : ℕ) (v : atD K₁ n ⟶ X) :
    norm D X (n+1) (bd K₁ n ≫ v) = RelativeTotal.step X n (norm D X n v) := by
  have h := ((RelativeTotal.projection R).app X).comm n (n+1)
  erw [show ((alternatingCofaceMapComplex _).obj X).d n (n+1) =
    AlternatingCofaceMapComplex.objD X n from CochainComplex.of_d (fun j => X.obj ⦋j⦌) (AlternatingCofaceMapComplex.objD X) n,
    RelativeTotal.normalized_d] at h
  rw [norm_eq, norm_eq, ← Category.assoc, (s).comm, Category.assoc, simplexChainsHomEquiv_d]
  have he := ConcreteCategory.congr_hom h (simplexChainsHomEquiv n X ((s).f (-n) ≫ v))
  rw [← alt_formula X]
  exact he.symm

private theorem norm_natural {X Y : Δ ⥤ ModuleCat.{0} R} (g : X ⟶ Y)
    (n : ℕ) (v : atD K₁ n ⟶ X) :
    (norm D Y n (v ≫ g)).val = g.app ⦋n⦌ (norm D X n v).val := by
  have h := HomologicalComplex.congr_hom ((RelativeTotal.projection R).naturality g) n
  rw [norm_eq, norm_eq, ← Category.assoc, simplexChainsHomEquiv_comp]
  exact (congrArg Subtype.val (ConcreteCategory.congr_hom h
    (simplexChainsHomEquiv n X ((s).f (-n) ≫ v)))).trans
      (RelativeTotal.normalization_map_val g n _)

private def seed (X : Δ ⥤ ModuleCat.{0} B) (n : ℕ)
    (v : atD K₁ n ⟶ X ⋙ ↓ₘ f) : atD (SC B) n ⟶ X :=
  (simplexChainsHomEquiv n X).symm (norm D (X ⋙ ↓ₘ f) n v).val

private theorem seed_val (X : Δ ⥤ ModuleCat.{0} B) (n : ℕ) (v : atD K₁ n ⟶ X ⋙ ↓ₘ f) :
    simplexChainsHomEquiv n X (seed f D X n v) = (norm D (X ⋙ ↓ₘ f) n v).val :=
  LinearEquiv.apply_symm_apply _ _

private theorem seed_boundary (X : Δ ⥤ ModuleCat.{0} B) (n : ℕ)
    (v : atD K₁ n ⟶ X ⋙ ↓ₘ f) :
    seed f D X (n+1) (bd K₁ n ≫ v) = bd (SC B) n ≫ seed f D X n v := by
  apply (simplexChainsHomEquiv (n+1) X).injective
  rw [simplexChainsHomEquiv_d, seed_val, seed_val, norm_boundary, RelativeTotal.step_val]
  rfl

private def seedAction : Action f K₁ L₁ where
  act X n := {
    toFun v := (t).f (-n) ≫ seed f D X n v
    map_add' v w := by
      rw [← Preadditive.comp_add]
      apply congrArg
      apply (simplexChainsHomEquiv n X).injective
      rw [map_add, seed_val, seed_val, seed_val, map_add]
      rfl
    map_smul' c v := by
      rw [← Linear.comp_smul]
      apply congrArg
      apply (simplexChainsHomEquiv n X).injective
      rw [map_smul, seed_val, seed_val, map_smul]
      rfl }
  natural {X Y} g n v := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Category.assoc]
    apply congrArg
    apply (simplexChainsHomEquiv n Y).injective
    rw [simplexChainsHomEquiv_comp, seed_val, seed_val]
    exact norm_natural D (Functor.whiskerRight g (↓ₘ f)) n v
  boundary X n v := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [seed_boundary, ← Category.assoc, (t).comm, Category.assoc]

private theorem seed_mem (X : Δ ⥤ ModuleCat.{0} B) (n : ℕ) (v : atD K₁ n ⟶ X ⋙ ↓ₘ f) :
    simplexChainsHomEquiv n X (seed f D X n v) ∈ RelativeTotal.term X n := by
  rw [seed_val]
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    apply (RelativeTotal.mem_term X n _).mpr
    exact (RelativeTotal.mem_term (X ⋙ ↓ₘ f) n _).mp (norm D _ (n+1) v).property

private theorem project_term {X : Δ ⥤ ModuleCat.{0} B} (n : ℕ)
    (x : X.obj ⦋n⦌) (hx : x ∈ RelativeTotal.term X n) :
    (proj X n x).val = x := by
  have h := HomologicalComplex.congr_hom
    (NatTrans.congr_app (RelativeTotal.inclusion_projection B) X) n
  have i := RelativeTotal.inclusion_val X n ⟨x, hx⟩
  exact (congrArg (fun z => (((RelativeTotal.projection B).app X).f n z).val) i.symm).trans
    (congrArg Subtype.val (ConcreteCategory.congr_hom h ⟨x, hx⟩))

private theorem seed_fixed (X : Δ ⥤ ModuleCat.{0} B) (n : ℕ) (v : atD K₁ n ⟶ X ⋙ ↓ₘ f) :
    (norm E X n ((seedAction f D E).act X n v)).val = (norm D (X ⋙ ↓ₘ f) n v).val := by
  have h := seed_mem f D X n v
  have he := normalized_fixed n _ h (E.simplexEquiv oneI ⟨0⟩).homotopyInvHomId
  rw [HomologicalComplex.comp_f, Category.assoc] at he
  rw [norm_eq]
  change (proj X n (simplexChainsHomEquiv n X
    ((E.simplexEquiv oneI ⟨0⟩).inv.f (-n) ≫ (t).f (-n) ≫ seed f D X n v))).val = _
  rw [he, project_term n _ h, seed_val]

private def scalars : simplexUnit R ⟶ simplexUnit B ⋙ ↓ₘ f where
  app _ := ModuleCat.ofHom (X := ModuleCat.of R R) (Y := (↓ₘ f).obj (ModuleCat.of B B))
    (LinearMap.toSpanSingleton R _ (1 : B))
  naturality _ _ _ := rfl

private def aug (D : WD R) (I : FintypeCat.{0}) : atD (D.K I) 0 ⟶ simplexUnit R :=
  (D.ε I).f 0

private theorem seed_aug :
    (seedAction f D E).act (simplexUnit B) 0 (aug D oneI ≫ scalars f) = aug E oneI := by
  have h : (s).f (-(↑(0 : ℕ) : ℤ)) ≫ aug D oneI = (simplexChainsAugmentation R).f (-(↑(0 : ℕ) : ℤ)) :=
    HomologicalComplex.congr_hom (D.simplexEquiv_inv_ε oneI ⟨0⟩) 0
  have hs : seed f D (simplexUnit B) 0 (aug D oneI ≫ scalars f) =
      (simplexChainsAugmentation B).f 0 := by
    apply (simplexChainsHomEquiv 0 (simplexUnit B)).injective
    rw [seed_val, norm_eq, project_term 0 _ (by exact Submodule.mem_top),
      ← Category.assoc, h, simplexChainsHomEquiv_comp, simplexChainsHomEquiv_apply,
      simplexChainsHomEquiv_apply]
    erw [simplexChainsAugmentation_gen, simplexChainsAugmentation_gen]
    exact one_smul R (show (↓ₘ f).obj (ModuleCat.of B B) from (1 : B))
  change (t).f 0 ≫ seed f D (simplexUnit B) 0 _ = _
  rw [hs]
  exact HomologicalComplex.congr_hom (E.simplexEquiv_hom_ε oneI ⟨0⟩) 0

end

section
variable (X : Δ ⥤ CommAlgCat.{0} R) (D : WD R) (I : FintypeCat.{0})
local notation "DX" => X ⋙ DiscreteAlgebras.embed (discrete R)
local notation "MX" => Functor.obj (modules R) X
local notation "coeff" => SimplexWeights.coefficients
local notation "Lev" => Functor.obj (SimplexWeights.level D.toSimplexWeights I) (DX)
local notation "S₀" => single (ModuleCat R) (ComplexShape.up ℤ) 0

private def coeffMap :
    (DX) ⋙ coeff I ≅ (MX) ⋙ S₀ :=
  ((Functor.whiskeringLeft _ _ _).obj X).mapIso (eqToIso (discrete_level R I))

private def evalHom (n : ℤ) : (Lev).X n ≃ₗ[R] ((D.K I).X (-n) ⟶ MX) :=
  let e := (HomologicalComplex.eval _ _ n).mapIso
    ((total (D.K I)).mapIso (coeffMap X I))
  e.toLinearEquiv.trans (singletonComponentEquiv (MX) (D.K I) n)

private theorem evalHom_apply (n : ℤ) (x : (Lev).X n)
    (a : Δ) (w : ((D.K I).X (-n)).obj a) :
    (evalHom X D I n x).app a w = ((discrete R).value (X.obj a) I).hom
      (projection (D.K I) ((DX) ⋙ coeff I) n (-n) 0 (neg_add_cancel n) a x w) := by
  change projection (D.K I) ((MX) ⋙ S₀) n (-n) 0 (neg_add_cancel n) a
    (((total (D.K I)).map (coeffMap X I).hom).f n x) w = _
  erw [projection_total_map, ModuleCat.comp_apply]
  change ((eqToHom (discrete_level R I)).app (X.obj a)).f 0 _ = _
  rw [discrete_level_zero]
  rfl

private theorem evalHom_d (n m : ℤ) (h : n + 1 = m) (x : (Lev).X n) :
    evalHom X D I m ((Lev).d n m x) =
      m.negOnePow • ((D.K I).d (-m) (-n) ≫ evalHom X D I n x) := by
  let c := (total (D.K I)).map (coeffMap X I).hom
  change singletonComponentEquiv (MX) (D.K I) m (c.f m (_)) = _
  erw [← ModuleCat.comp_apply, ← c.comm, ModuleCat.comp_apply, singletonComponentEquiv_d _ _ _ _ h]
  rfl

private theorem evalHom_rename {I J : FintypeCat.{0}} (u : I ↪ J) (n : ℕ)
    (x : ((D.toSimplexWeights.level I).obj (DX)).X n) :
    evalHom X D J n (((D.toSimplexWeights.rename u).app (DX)).f n x) =
      (D.pull u).f (-n) ≫ evalHom X D I n x := by
  refine NatTrans.ext (funext fun a => ModuleCat.hom_ext (LinearMap.ext fun w => ?_))
  change (evalHom X D J _ _).app a w = (evalHom X D I n x).app a _
  rw [evalHom_apply, evalHom_apply]
  erw [WeightDiagram.Products.projection_rename]
  exact ConcreteCategory.congr_hom ((discrete R).injection (X.obj a) u) _

private def scalarUnit : simplexUnit R ⟶ MX where
  app a := ModuleCat.ofHom (LinearMap.toSpanSingleton R _ (1 : X.obj a))
  naturality a b g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change (show R from r) • (1 : X.obj b) = (X.map g).hom ((show R from r) • (1 : X.obj a))
    rw [map_smul, map_one]

private theorem evalHom_unit :
    evalHom X D emptyI 0 (D.unit (DX)) = aug D emptyI ≫ scalarUnit X := by
  refine NatTrans.ext (funext fun a => ModuleCat.hom_ext (LinearMap.ext fun w => ?_))
  change (evalHom X D emptyI _ _).app a w =
    (show R from ((D.ε emptyI).f 0).app a w) • (1 : X.obj a)
  erw [evalHom_apply]
  erw [D.projection_unit, map_smul]
  exact congrArg (fun v => (show R from ((D.ε emptyI).f 0).app a w) • v)
    ((discrete R).unit_value (X.obj a))

local notation "emb" => ComplexShape.embeddingUpNat
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat R)
local notation "s" => HomotopyEquiv.inv (WeightDiagram.simplexEquiv D oneI ⟨0⟩)
local notation "wt" => weightEvaluation R X oneI (s)

private theorem read_eval (n : ℕ) (x : ((D.toSimplexWeights.level oneI).obj (DX)).X n) :
    (((Alt).obj (MX)).extendXIso emb (ComplexShape.embeddingUpNat_f n)).hom
      ((wt).f n x) =
        (-1 : ℤ) ^ (n*(n+1)/2) •
          simplexChainsHomEquiv n (MX) ((s).f (-n) ≫ evalHom X D oneI n x) := by
  let z := ((total (D.K oneI)).map (coeffMap X oneI).hom).f n x
  change (((Alt).obj (MX)).extendXIso emb (ComplexShape.embeddingUpNat_f n)).hom
    (((singletonDiscreteIso R).inv.app (MX)).f n (((precomp (s)).app _).f n z)) = _
  erw [singletonDiscreteIso_inv_f_apply, projection_precomp]
  rfl

private def normalizeMap :
    ((Alt).obj (MX)).extend emb ⟶ ((cochains R).obj X).extend emb :=
  extendMap ((RelativeTotal.projection R).app (MX)) emb

private theorem read_norm (n : ℕ) (x : ((D.toSimplexWeights.level oneI).obj (DX)).X n) :
    (((cochains R).obj X).extendXIso emb (ComplexShape.embeddingUpNat_f n)).hom
      (((wt) ≫ normalizeMap X).f n x) =
        (-1 : ℤ) ^ (n*(n+1)/2) • norm D (MX) n (evalHom X D oneI n x) := by
  let e := ((cochains R).obj X).extendXIso emb (ComplexShape.embeddingUpNat_f n)
  let d := ((Alt).obj (MX)).extendXIso emb (ComplexShape.embeddingUpNat_f n)
  have h : (normalizeMap X).f n = d.hom ≫ ((RelativeTotal.projection R).app (MX)).f n ≫ e.inv :=
    extendMap_f _ _ (ComplexShape.embeddingUpNat_f n)
  rw [HomologicalComplex.comp_f, h]
  change e.hom (e.inv (proj (MX) n (d.hom ((wt).f n x)))) = _
  erw [ModuleCat.hom_inv_apply]
  unfold d
  erw [read_eval, map_zsmul]
  rfl
end

local notation "sumI(" I "," J ")" => FintypeCat.of (Sum I J)
local notation "lvl" X:max D:max I:max =>
  Functor.obj (SimplexWeights.level (WeightDiagram.toSimplexWeights D) I)
    (X ⋙ DiscreteAlgebras.embed (discrete _))
local notation "modX" X:max => Functor.obj (modules _) X
local notation "dg" X:max => X ⋙ DiscreteAlgebras.embed (discrete _)
local notation "coeff" => SimplexWeights.coefficients

section
variable (X : Δ ⥤ CommAlgCat.{0} R) {D : WD R} (P : D.Products)
    (I J : FintypeCat.{0}) (n m : ℕ)
local notation "pair" => P.pair I J

/-- A product of two homogeneous functionals. Only one bidegree contributes
since the coefficients are discrete. -/
private structure Paired (x : atD (D.K I) n ⟶ modX X) (y : atD (D.K J) m ⟶ modX X)
    (z : atD (D.K sumI(I,J)) (n+m) ⟶ modX X) : Prop where
  center (a : Δ) (u : (atD (D.K I) n).obj a) (v : (atD (D.K J) m).obj a) :
    z.app a ((pair).mulAt a (-n) (-m) (-((n+m : ℕ) : ℤ)) (by omega) u v) =
      ((m : ℤ) * -(n : ℤ)).negOnePow •
        ((show X.obj a from x.app a u) * (show X.obj a from y.app a v))
  off (a : Δ) (i j : ℤ) (e : i + j = -((n+m : ℕ) : ℤ)) (hi : i ≠ -(n : ℤ))
      (u : ((D.K I).X i).obj a) (v : ((D.K J).X j).obj a) :
    z.app a ((pair).mulAt a i j _ e u v) = 0

private theorem Paired.unique {x : atD (D.K I) n ⟶ modX X} {y : atD (D.K J) m ⟶ modX X}
    {z z' : atD (D.K sumI(I,J)) (n+m) ⟶ modX X}
    (h : Paired X P I J n m x y z) (h' : Paired X P I J n m x y z') : z = z' := by
  refine NatTrans.ext (funext fun a => (P.rep I J).hom_ext ?_)
  intro i j e u v
  by_cases hi : i = -(n : ℤ)
  · obtain rfl : j = -(m : ℤ) := by omega
    subst i
    exact (h.center a u v).trans (h'.center a u v).symm
  exact (h.off a i j e hi u v).trans (h'.off a i j e hi u v).symm

local notation "prodC" x:max y:max =>
  Iso.hom (HomologicalComplex.XIsoOfEq (lvl X D sumI(I,J)) (Eq.symm (Nat.cast_add n m)))
    (P.mul (dg X) I J n m x y)

private theorem evalHom_paired (x : (lvl X D I).X n) (y : (lvl X D J).X m) :
    Paired X P I J n m (evalHom X D I n x) (evalHom X D J m y)
      (evalHom X D sumI(I,J) (n+m : ℕ) (prodC x y)) := by
  constructor
  · intro a u v
    rw [evalHom_apply, evalHom_apply, evalHom_apply]
    unfold WeightDiagram.Products.mul
    erw [projection_XIsoOfEq, projection_totalMul_at (r := 0) (s := 0)
      (hr := neg_add_cancel _) (hs := neg_add_cancel _), Pairing.mulAt_rfl, Units.smul_def, map_zsmul]
    exact congrArg (fun z => (((m : ℤ) * -(n : ℤ)).negOnePow : ℤ) • z)
      ((discrete R).mul_value (X.obj a) I J _ _)
  · intro a i j e hi u v
    rw [evalHom_apply]
    unfold WeightDiagram.Products.mul
    erw [projection_XIsoOfEq, projection_totalMul_at (r := i+n) (s := j+m)
      (hr := rfl) (hs := rfl)]
    have hz (w : (((dg X).obj a).level I).X (i+n)) : w = 0 :=
      (ModuleCat.isZero_iff_subsingleton.mp
        ((discrete R).zero_off (X.obj a) I (i+n) (by omega))).elim _ _
    erw [hz (projection (D.K I) ((dg X) ⋙ coeff I) _ _ _ _ _ x _),
      map_zero, LinearMap.zero_apply, smul_zero, map_zero]
    rfl
end

section
variable (f : R →+* B) (Y : Δ ⥤ CommAlgCat.{0} B)
local notation "Xr" => restrict f Y

private def onModules : modX (Xr) ⟶ (modX Y) ⋙ ↓ₘ f where
  app a := ModuleCat.ofHom (X := (modX (Xr)).obj a)
    (Y := (↓ₘ f).obj ((modX Y).obj a)) {
      toFun z := z
      map_add' _ _ := rfl
      map_smul' r z := by
        change r • (show (Xr).obj a from z) = f r • (show Y.obj a from z)
        rw [Algebra.smul_def, Algebra.smul_def]
        rfl }
  naturality _ _ _ := rfl

private theorem scalarUnit_res :
    scalarUnit (Xr) ≫ onModules f Y = scalars f ≫ Functor.whiskerRight (scalarUnit Y) (↓ₘ f) := by
  refine NatTrans.ext (funext fun a => ModuleCat.hom_ext (LinearMap.ext fun r => ?_))
  change (show R from r) • (1 : (Xr).obj a) =
    (f r • (1 : B)) • (1 : Y.obj a)
  rw [smul_eq_mul, mul_one, Algebra.smul_def, Algebra.smul_def]
  rfl

variable {D : WD R} {E : WD B} {I : FintypeCat.{0}}
private def pushed (A : Action f (D.K I) (E.K I)) (n : ℕ) :
    (atD (D.K I) n ⟶ modX (Xr)) →ₛₗ[f] (atD (E.K I) n ⟶ modX Y) :=
  (A.act (modX Y) n).comp (Linear.rightComp R _ (onModules f Y))

private theorem pushed_eq (A : Action f (D.K I) (E.K I)) (n : ℕ)
    (v : atD (D.K I) n ⟶ modX (Xr)) :
    pushed f Y A n v = A.act (modX Y) n (v ≫ onModules f Y) := rfl

private theorem pushed_d (A : Action f (D.K I) (E.K I)) (n : ℕ)
    (v : atD (D.K I) n ⟶ modX (Xr)) :
    pushed f Y A (n+1) (bd (D.K I) n ≫ v) = bd (E.K I) n ≫ pushed f Y A n v := by
  rw [pushed_eq, Category.assoc, A.boundary, pushed_eq]

private theorem pushed_norm (n : ℕ) (v : atD (D.K oneI) n ⟶ modX (Xr)) :
    (norm E (modX Y) n (pushed f Y (seedAction f D E) n v)).val =
      (norm D (modX (Xr)) n v).val := by
  rw [pushed_eq, seed_fixed]
  exact norm_natural D (onModules f Y) n v
end

/-- The tensor powers of an action intertwine restriction, the empty
augmentation, and evaluation on paired weights. -/
private structure Powers (f : R →+* B) {D : WD R} {E : WD B}
    (P : D.Products) (Q : E.Products) (S : Action f (D.K oneI) (E.K oneI)) where
  bounded (I : FintypeCat.{0}) : (D.K I).IsStrictlyLE 0
  op (I : FintypeCat.{0}) : Action f (D.K I) (E.K I)
  one : op oneI = S
  unit : (op emptyI).act (simplexUnit B) 0 (aug D emptyI ≫ scalars f) = aug E emptyI
  pull {I J : FintypeCat.{0}} (u : I ↪ J) (X : Δ ⥤ ModuleCat.{0} B) (n : ℕ)
      (x : atD (D.K I) n ⟶ X ⋙ ↓ₘ f) :
    (op J).act X n ((D.pull u).f (-n) ≫ x) = (E.pull u).f (-n) ≫ (op I).act X n x
  pair (Y : Δ ⥤ CommAlgCat.{0} B) (I J : FintypeCat.{0}) (n m : ℕ)
      (x : atD (D.K I) n ⟶ modX (restrict f Y))
      (y : atD (D.K J) m ⟶ modX (restrict f Y))
      (z : atD (D.K sumI(I,J)) (n+m) ⟶ modX (restrict f Y)) :
    Paired (restrict f Y) P I J n m x y z →
    Paired Y Q I J n m (pushed f Y (op I) n x) (pushed f Y (op J) m y)
      (pushed f Y (op sumI(I,J)) (n+m) z)

section
variable (f : R →+* B) (Y : Δ ⥤ CommAlgCat.{0} B) {D : WD R} {E : WD B}
    {I : FintypeCat.{0}} (A : Action f (D.K I) (E.K I))
local notation "Xr" => restrict f Y
local notation "resC" => Functor.mapHomologicalComplex (↓ₘ f) (ComplexShape.up ℤ)

private theorem neg_level (X : Δ ⥤ CommAlgCat.{0} R) (D : WD R)
    (hD : (D.K I).IsStrictlyLE 0) (i : ℤ) (hi : i < 0) : Subsingleton ((lvl X D I).X i) :=
  ⟨fun x y => (evalHom X D I i).injective
    (((D.K I).isZero_of_isStrictlyLE 0 (-i) (by omega)).eq_of_src _ _)⟩

private def levelMap (i : ℤ) : (lvl (Xr) D I).X i ⟶ (↓ₘ f).obj ((lvl Y E I).X i) :=
  Int.casesOn (motive := fun a => (lvl (Xr) D I).X a ⟶ (↓ₘ f).obj ((lvl Y E I).X a)) i
    (fun n => ModuleCat.semilinearMapAddEquiv f ((lvl (Xr) D I).X n) ((lvl Y E I).X n)
      ((evalHom Y E I n).symm.toLinearMap.comp
        ((pushed f Y A n).comp (evalHom (Xr) D I n).toLinearMap)))
    (fun _ => 0)

private theorem levelMap_eval (n : ℕ) (x : (lvl (Xr) D I).X n) :
    evalHom Y E I n (levelMap f Y A n x) = pushed f Y A n (evalHom (Xr) D I n x) :=
  LinearEquiv.apply_symm_apply (evalHom Y E I n) _

private def rightMap (hD : (D.K I).IsStrictlyLE 0) :
    lvl (Xr) D I ⟶ (resC).obj (lvl Y E I) where
  f := levelMap f Y A
  comm' i j h := by
    rcases lt_or_ge i 0 with hi | hi
    · exact (ModuleCat.isZero_iff_subsingleton.mpr (neg_level _ D hD i hi)).eq_of_src _ _
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hi
    obtain rfl : j = ((n+1 : ℕ) : ℤ) := by rw [Int.natCast_succ]; exact Eq.symm h
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    change (lvl Y E I).d _ _ (levelMap f Y A n x) =
      levelMap f Y A (n+1 : ℕ) ((lvl (Xr) D I).d _ _ x)
    apply (evalHom Y E I (n+1 : ℕ)).injective
    erw [levelMap_eval, evalHom_d _ _ _ _ _ (Int.natCast_succ n).symm,
      evalHom_d _ _ _ _ _ (Int.natCast_succ n).symm, levelMap_eval, Units.smul_def,
      map_zsmul, pushed_d]
end

section
variable {f : R →+* B} (Y : Δ ⥤ CommAlgCat.{0} B) {D : WD R} {E : WD B}
    {P : D.Products} {Q : E.Products}
    (T : Powers f P Q (seedAction f D E))
local notation "Xr" => restrict f Y
local notation "resC" => Functor.mapHomologicalComplex (↓ₘ f) (ComplexShape.up ℤ)
local notation "right" I:max => rightMap f Y (T.op I) (T.bounded I)

private theorem right_rename {I J : FintypeCat.{0}} (u : I ↪ J) :
    (D.toSimplexWeights.rename u).app (dg (Xr)) ≫ right J =
      right I ≫ (resC).map ((E.toSimplexWeights.rename u).app (dg Y)) := by
  apply HomologicalComplex.hom_ext
  intro i
  rcases lt_or_ge i 0 with hi | hi
  · exact (ModuleCat.isZero_iff_subsingleton.mpr (neg_level (Xr) D (T.bounded I) i hi)).eq_of_src _ _
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hi
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  change levelMap f Y (T.op J) n (((D.toSimplexWeights.rename u).app (dg (Xr))).f n x) =
    ((E.toSimplexWeights.rename u).app (dg Y)).f n (levelMap f Y (T.op I) n x)
  apply (evalHom Y E J n).injective
  erw [levelMap_eval, evalHom_rename, evalHom_rename, levelMap_eval,
    pushed_eq, pushed_eq, Category.assoc, T.pull]
  rfl

private theorem right_unit :
    (right emptyI).f 0 (D.unit (dg (Xr))) = E.unit (dg Y) := by
  apply (evalHom Y E emptyI 0).injective
  erw [levelMap_eval f Y (T.op emptyI) 0, evalHom_unit, evalHom_unit,
    pushed_eq, Category.assoc, scalarUnit_res, ← Category.assoc,
    (T.op emptyI).natural, T.unit]

private theorem right_cast {I : FintypeCat.{0}} {p q : ℤ} (e : p = q) (x : (lvl (Xr) D I).X p) :
    (right I).f q (((lvl (Xr) D I).XIsoOfEq e).hom x) =
      ((lvl Y E I).XIsoOfEq e).hom ((right I).f p x) := by
  subst q
  rfl

private theorem right_pair (I J : FintypeCat.{0}) (n m : ℕ)
    (x : (lvl (Xr) D I).X n) (y : (lvl (Xr) D J).X m) :
    (right sumI(I,J)).f (n+m : ℤ) (P.mul (dg (Xr)) I J n m x y) =
      Q.mul (dg Y) I J n m ((right I).f n x) ((right J).f m y) := by
  let e : (n : ℤ) + m = ((n+m : ℕ) : ℤ) := (Nat.cast_add n m).symm
  apply ((lvl Y E sumI(I,J)).XIsoOfEq e).toLinearEquiv.injective
  refine (right_cast Y T e _).symm.trans ?_
  apply (evalHom Y E sumI(I,J) (n+m : ℕ)).injective
  have hs := T.pair Y I J n m _ _ _ (evalHom_paired (Xr) P I J n m x y)
  have ht := evalHom_paired Y Q I J n m (levelMap f Y (T.op I) n x)
    (levelMap f Y (T.op J) m y)
  erw [levelMap_eval, levelMap_eval] at ht
  erw [levelMap_eval f Y (T.op sumI(I,J)) (n+m)]
  exact Paired.unique Y Q I J n m hs ht

private theorem right_mul (I J : FintypeCat.{0}) (p q : ℤ)
    (x : (lvl (Xr) D I).X p) (y : (lvl (Xr) D J).X q) :
    (right sumI(I,J)).f (p+q) (P.mul (dg (Xr)) I J p q x y) =
      Q.mul (dg Y) I J p q ((right I).f p x) ((right J).f q y) := by
  rcases lt_or_ge p 0 with hp | hp
  · erw [(neg_level (Xr) D (T.bounded I) p hp).elim x 0, map_zero, LinearMap.zero_apply, map_zero,
      map_zero, map_zero, LinearMap.zero_apply]
    rfl
  rcases lt_or_ge q 0 with hq | hq
  · erw [(neg_level (Xr) D (T.bounded J) q hq).elim y 0, map_zero, map_zero, map_zero, map_zero]
    rfl
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hp
  obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le hq
  exact right_pair Y T I J n m x y

private theorem right_norm (n : ℕ) (x : (lvl (Xr) D oneI).X n) :
    (norm E (modX Y) n (evalHom Y E oneI n ((right oneI).f n x))).val =
      (norm D (modX (Xr)) n (evalHom (Xr) D oneI n x)).val := by
  erw [levelMap_eval f Y (T.op oneI), T.one]
  exact pushed_norm _ _ _ _
end

local notation "cells" R:max o:max => Cell.diagram (CommRingCat.of R) o
local notation "pairs" R:max o:max => Cell.products (CommRingCat.of R) o

section
attribute [local instance] FintypeCat.fintype
local notation "EndΔ" n:max => (⦋n⦌ ⟶ ⦋n⦌)
variable (f : R →+* B) (o : Cell.Orders) (t : (n : ℕ) → EndΔ n → B)

private def tensorAction
    (hd : ∀ (V : Type) [AddCommGroup V] [Module B V], Tensor.ChainRule (V := V) t)
    (I : FintypeCat.{0}) : Action f ((cells R o).K I) ((cells B o).K I) where
  act := Tensor.applyCells t f (o I)
  natural g _ v := Tensor.applyCells_natural t g v
  boundary X _ v := Tensor.applyCells_boundary t (fun a => hd (X.obj a)) v

private theorem tensor_paired
    (hd : ∀ (V : Type) [AddCommGroup V] [Module B V], Tensor.ChainRule (V := V) t)
    (ht : ∀ u, t 0 u = 1) (Y : Δ ⥤ CommAlgCat.{0} B) (I J : FintypeCat.{0}) (n m : ℕ)
    (x : atD ((cells R o).K I) n ⟶ modX (restrict f Y))
    (y : atD ((cells R o).K J) m ⟶ modX (restrict f Y))
    (z : atD ((cells R o).K sumI(I,J)) (n+m) ⟶ modX (restrict f Y))
    (h : Paired (restrict f Y) (pairs R o) I J n m x y z) :
    Paired Y (pairs B o) I J n m
      (pushed f Y (tensorAction f o t hd I) n x)
      (pushed f Y (tensorAction f o t hd J) m y)
      (pushed f Y (tensorAction f o t hd sumI(I,J)) (n+m) z) := by
  constructor
  · intro a u v
    let μ : (modX Y).obj a →ₗ[B] (modX Y).obj a →ₗ[B] (modX Y).obj a :=
      (((m : ℤ) * -(n : ℤ)).negOnePow : ℤ) • LinearMap.mul B (Y.obj a)
    exact Tensor.applyCells_pair t f o I J (X := modX Y) (b := a) ht (n := n) (m := m) rfl
      (x ≫ onModules f Y) (y ≫ onModules f Y) (z ≫ onModules f Y) μ (h.center a) u v
  · intro a i j e hi u v
    rcases lt_or_ge 0 i with ei | ei
    · have := Cell.diagram_bounded (CommRingCat.of B) o I
      have hz := ((cells B o).K I).isZero_of_isStrictlyLE 0 i ei
      have hu := (ModuleCat.isZero_iff_subsingleton.mp ((Functor.isZero_iff _).mp hz a)).elim u 0
      rw [hu, map_zero, LinearMap.zero_apply, map_zero]
    rcases lt_or_ge 0 j with ej | ej
    · have := Cell.diagram_bounded (CommRingCat.of B) o J
      have hz := ((cells B o).K J).isZero_of_isStrictlyLE 0 j ej
      have hv := (ModuleCat.isZero_iff_subsingleton.mp ((Functor.isZero_iff _).mp hz a)).elim v 0
      rw [hv, map_zero, map_zero]
    obtain ⟨p,rfl⟩ := Int.exists_eq_neg_ofNat ei
    obtain ⟨q,rfl⟩ := Int.exists_eq_neg_ofNat ej
    exact Tensor.applyCells_pair t f o I J (X := modX Y) (b := a) ht
      (show p + q = n + m by omega) 0 0 (z ≫ onModules f Y) 0 (h.off a _ _ e hi) u v

private theorem action_ext {K : CochainComplex (Δ ⥤ ModuleCat.{0} R) ℤ}
    {L : CochainComplex (Δ ⥤ ModuleCat.{0} B) ℤ} {U V : Action f K L}
    (h : ∀ X n, U.act X n = V.act X n) : U = V := by
  have he : U.act = V.act := funext fun X => funext (h X)
  cases U
  cases V
  congr
end

/-- Paper: Complete Theorem I.1.6.4.3, p. 46. Extension from one factor
to tensor powers of the ordered cell weight. On a dimension vector, tensor
the singleton map in each coordinate. The augmentation condition handles
coordinates outside an injection, and the block decomposition gives pairing
compatibility. This assertion involves no normalization or totalization. -/
private theorem cell_powers (f : R →+* B) (o : Cell.Orders)
    (S : Action f ((cells R o).K oneI) ((cells B o).K oneI))
    (h : S.act (simplexUnit B) 0 (aug (cells R o) oneI ≫ scalars f) = aug (cells B o) oneI) :
    Nonempty (Powers f (pairs R o) (pairs B o) S) := by
  let _ : Fintype (Fin 1) := @FintypeCat.fintype oneI
  let _ : Fintype (Fin 0) := @FintypeCat.fintype emptyI
  let r := o oneI
  obtain ⟨t, ht⟩ := Tensor.tensor_coefficients r f S.act (fun {_ _} g => S.natural g)
  have hd (V : Type) [AddCommGroup V] [Module B V] : Tensor.ChainRule (V := V) t := by
    apply Tensor.rule_of_boundary t r f
    intro X n v
    rw [ht, ht]
    exact S.boundary X n v
  have hp (a : Δ) : (scalars f).app a (1 : R) = (1 : B) :=
    one_smul R (show (↓ₘ f).obj (ModuleCat.of B B) from (1:B))
  have hz : ∀ u, t 0 u = 1 := by
    apply Tensor.vertex_of_aug t r f (scalars f) hp
    rw [ht]
    exact h
  refine ⟨⟨Cell.diagram_bounded _ o, tensorAction f o t hd, action_ext f ht, ?_, ?_, tensor_paired f o t hd hz⟩⟩
  · exact Tensor.applyCells_empty t f (o emptyI) (scalars f) hp
  · intro I J u X n v
    let _ : Fintype I := FintypeCat.fintype
    let _ : Fintype J := FintypeCat.fintype
    exact Tensor.applyCells_pull t (r := o I) hz (o J) u v

section
variable {f : R →+* B} {Y : Δ ⥤ CommAlgCat.{0} B}
local notation "Xr" => restrict f Y
local notation "resC" => Functor.mapHomologicalComplex (↓ₘ f) (ComplexShape.up ℤ)
local notation "wat" X:max D:max => weightEvaluation _ X oneI
  (HomotopyEquiv.inv (WeightDiagram.simplexEquiv D oneI ⟨0⟩))

private theorem read_weight_norm (X : Δ ⥤ CommAlgCat.{0} R) (D : WD R)
    (n : ℕ) (x : (lvl X D oneI).X n) :
    readTerm X n (((wat X D) ≫ normalizeMap X).f n x) =
      (-1 : ℤ) ^ (n*(n+1)/2) •
        (show X.obj ⦋n⦌ from (norm D (modX X) n (evalHom X D oneI n x)).val) := by
  unfold readTerm
  dsimp only
  erw [read_norm, RelativeTotal.inclusion_val]
  rfl

private theorem right_square (W : NormalizedMap f (Xr) Y (same f Y))
    {D : WD R} {E : WD B} {P : D.Products} {Q : E.Products}
    (T : Powers f P Q (seedAction f D E)) :
    (wat (Xr) D ≫ normalizeMap (Xr)) ≫ W.chain =
      rightMap f Y (T.op oneI) (T.bounded oneI) ≫
        (resC).map (wat Y E ≫ normalizeMap Y) := by
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : 0 ≤ i
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hi
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    apply readTerm_inj (X := Y) n
    let c := rightMap f Y (T.op oneI) (T.bounded oneI)
    change readTerm Y n (W.chain.f n (((wat (Xr) D) ≫ normalizeMap (Xr)).f n x)) =
      readTerm Y n (((wat Y E) ≫ normalizeMap Y).f n (c.f n x))
    erw [readTerm_map, read_weight_norm, read_weight_norm]
    exact congrArg (fun v : Y.obj ⦋n⦌ => (-1 : ℤ) ^ (n*(n+1)/2) • v)
      (right_norm Y T n x).symm
  · have hz : IsZero ((prismCochains Y).X i) :=
      HomologicalComplex.isZero_extend_X _ _ _ (fun n => by
        rw [ComplexShape.embeddingUpNat_f]; omega)
    exact ModuleCat.hom_ext (LinearMap.ext fun _ =>
      (ModuleCat.isZero_iff_subsingleton.mp hz).elim _ _)

local notation "altZ" X:max =>
  HomologicalComplex.extend (Functor.obj (alternatingCofaceMapComplex _) (modX X))
    ComplexShape.embeddingUpNat

/-- Vary the algebra together with its singleton comparison, so the two
presentations can be substituted without transporting individual elements. -/
private structure Comparison (W : NormalizedMap f (Xr) Y (same f Y))
    (A : ChainAlgebra (CommRingCat.of R)) (k : A.level oneI ⟶ altZ (Xr))
    (C : ChainAlgebra (CommRingCat.of B)) (l : C.level oneI ⟶ altZ Y) where
  right (I : FintypeCat.{0}) : A.level I ⟶ (resC).obj (C.level I)
  rename {I J : FintypeCat.{0}} (u : I ↪ J) :
    A.rename u ≫ right J = right I ≫ (resC).map (C.rename u)
  unit : (right emptyI).f 0 A.unit = C.unit
  cup (I J : FintypeCat.{0}) (p q : ℤ) (x : (A.level I).X p) (y : (A.level J).X q) :
    (right sumI(I,J)).f (p+q) (A.mul I J p q x y) =
      C.mul I J p q ((right I).f p x) ((right J).f q y)
  square : (k ≫ normalizeMap (Xr)) ≫ W.chain =
    right oneI ≫ (resC).map (l ≫ normalizeMap Y)

private theorem compare_weights (W : NormalizedMap f (Xr) Y (same f Y))
    {D : WD R} {E : WD B} {P : D.Products} {Q : E.Products}
    (T : Powers f P Q (seedAction f D E))
    (O : D.toSimplexWeights.Operations) (hu : O.unit = D.unit) (hm : O.mul = P.mul)
    (U : E.toSimplexWeights.Operations) (hv : U.unit = E.unit) (hn : U.mul = Q.mul) :
    Nonempty (Comparison W ((D.toSimplexWeights.functor O).obj (dg (Xr))) (wat (Xr) D)
      ((E.toSimplexWeights.functor U).obj (dg Y)) (wat Y E)) := by
  refine ⟨⟨fun I => rightMap f Y (T.op I) (T.bounded I), fun u => right_rename Y T u, ?_, ?_,
    right_square W T⟩⟩
  · change (rightMap f Y (T.op emptyI) (T.bounded emptyI)).f 0 (O.unit (dg (Xr))) = U.unit (dg Y)
    rw [hu, hv]
    exact right_unit Y T
  · intro I J p q x y
    change (rightMap f Y (T.op sumI(I,J)) (T.bounded sumI(I,J))).f (p+q)
      (O.mul (dg (Xr)) I J p q x y) = U.mul (dg Y) I J p q _ _
    rw [hm, hn]
    exact right_mul Y T I J p q x y

private theorem comparison_exists (W : NormalizedMap f (Xr) Y (same f Y)) :
    Nonempty (Comparison W ((RelativeAlgebra.functor R).obj (Xr)) ((toAlternating R).app (Xr))
      ((RelativeAlgebra.functor B).obj Y) ((toAlternating B).app Y)) := by
  obtain ⟨o, ho⟩ := cellPresentation
  obtain ⟨T⟩ := cell_powers f o _ (seed_aug f (cells R o) (cells B o))
  refine ho R (Xr) (fun A k => Nonempty (Comparison W A k
    ((RelativeAlgebra.functor B).obj Y) ((toAlternating B).app Y))) ?_
  intro O hu hm
  exact ho B Y (fun C l => Nonempty (Comparison W
      (((cells R o).toSimplexWeights.functor O).obj (dg (Xr))) (wat (Xr) (cells R o)) C l))
    (compare_weights W T O hu hm)
end
end

/-- Paper: Complete I.3.5.5.1, p. 107 and IV.2.5.4.5, p. 430. Restriction of
scalars for the simplex weights. Precompose the cochains of each weight by
the map on cells induced by f. At the singleton this commutes with evaluation
on the identity simplex and projection to normalized cochains. -/
public theorem change_exists (W : NormalizedMap f (restrict f Y) Y (same f Y)) :
    Nonempty (Change f Y W) := by
  obtain ⟨C⟩ := comparison_exists W
  exact ⟨⟨C.right, C.rename, C.unit, C.cup, C.square⟩⟩

/-- A span of chain algebras over just the source ring. The right leg
lands in the totalization of a diagram of restricted algebras. -/
public structure Roof (f : R →+* B) (A : ChainAlgebra (CommRingCat.of R))
    (Y : SimplexCategory ⥤ CommAlgCat.{0} B)
    (k : (bc f).obj (Q.obj (A.level oneI)) ⟶ Q.obj (prismCochains Y)) where
  W : NormalizedMap f (restrict f Y) Y (same f Y)
  common : ChainAlgebra (CommRingCat.of R)
  left : common ⟶ A
  qi : RelativeAlgebra.weakEquivalences R left
  right : common ⟶ (RelativeAlgebra.functor R).obj (restrict f Y)
  realizes :
    let adj := (derivedExtensionScalarsGeneral.{0,0,0} f).adjunction
    Q.map (left.app oneI) ≫ adj.homEquiv _ _ k ≫
      (ModuleCat.restrictScalars f).mapDerivedCategoryFactors.hom.app _ =
      Q.map (right.app oneI ≫ (RelativeAlgebra.κ R).app (restrict f Y) ≫ W.chain)

private theorem of_normalized (U : NormalizedMap f X Y u)
    (base : ∀ a d, u a (algebraMap R _ d) = algebraMap B _ (f d))
    (nat : ∀ {a b} (g : a ⟶ b) z, Y.map g (u a z) = u b (X.map g z)) :
    Nonempty (Roof f ((RelativeAlgebra.functor R).obj X) Y
      ((bc f).map (Q.map ((RelativeAlgebra.κ R).app X)) ≫ U.derived)) := by
  let a := along (f := f) (u := u) base nat
  let t := (RelativeAlgebra.functor R).map a
  have hx : t.app oneI ≫ (RelativeAlgebra.κ R).app (restrict f Y) =
      (RelativeAlgebra.κ R).app X ≫ chain a :=
    (RelativeAlgebra.κ R).naturality a
  obtain ⟨W⟩ := Reduction.prism_map_exists _ _ (same f Y) (f := f)
    (fun _ _ => rfl) (fun _ _ => rfl)
  refine ⟨⟨W, _, 𝟙 _, (show QuasiIso (𝟙 _) from inferInstance), t, ?_⟩⟩
  intro adj
  have hu := U.adjoint
  change Q.map (𝟙 _) ≫ _ = _
  rw [Q.map_id, Category.id_comp]
  erw [Adjunction.homEquiv_naturality_left, Category.assoc, hu, ← Q.map_comp]
  rw [through U W base nat]
  apply congrArg Q.map
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun v => v ≫ W.chain) hx.symm).trans (Category.assoc _ _ _))
end

section
variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (G : IntegralModel c)
local notation "S" => PowerSeries (𝓞 H)
local notation "D[" x "]" => PowerSeries (HeightOneSpectrum.adicCompletionIntegers H (PlaceIndex.w x))
local notation "φ[" x "]" => IntegralModel.localFrobenius G (canonicalLocalGround g (PlaceIndex.liesOver x))

/-- The Frobenius roof comes from the actual cosimplicial map on the given resolution. -/
public theorem frobenius {X : ObjectProperty.FullSubcategory (smoothBSchemes H)} {x : PlaceIndex F H}
    {K : DerivedCategory (ModuleCat.{0} S)} (L : PrismaticComparison G X x K) :
    let R := L.resolution.rings
    Nonempty (Roof φ[x] ((RelativeAlgebra.functor D[x]).obj R) R
      ((bc φ[x]).map (Q.map ((RelativeAlgebra.κ D[x]).app R)) ≫ L.chainAction.derived)) :=
  of_normalized L.chainAction L.resolution.overBase L.resolution.natural
end
end Masullo.PartIV.Shtukas.DirectImage.Cup
