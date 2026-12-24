module

public import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesHopfSoundness_Simplex
public import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesHopfSoundness_Square
public import Masullo.PartI.Chapter3.EtaleFrames.BarrattEcclesHopfSoundness_Strict
public import Masullo.PartI.Chapter3.EtaleFrames.RealizationBEAlgebra_Simplices
public import Masullo.PartI.Chapter3.Relative.FramedComplex.RelativeAlgebra
public import Mathlib.Algebra.Algebra.Pi
import Masullo.PartI.Chapter3.EtaleFrames.HopfTensorAndRealizationInterval_Imports

/-!
# The realized interval and the obstruction to the strict tensor braiding

Paper: Complete I.1.6.4.3, p. 46. The realized interval uses the same
algebra functor as the affine construction. Minimum on the interval
contracts the alternating cochains, and the two comparisons at the
singleton transfer the quasi-isomorphism to the realization. The strict
unit map is a quasi-isomorphism for this interval. The endpoint lifts
to the discrete ground ring assume an augmentation with a specified
singleton value. The cell weights leave nonzero positive terms in the
constant realization over every nontrivial ring.

A separate calculation tests strict symmetry of the proposed
Alexander–Whitney tensor. The middle cut of the binary word
`(1, τ, 1)` on two repeated degree-zero inputs detects the failure of
the Koszul swap. This concerns an additional chain-level requirement.
The paper's statement is in the derived category.
-/

public section
noncomputable section
namespace Masullo.Complete.EInfinity.HopfPath

open CategoryTheory HomologicalComplex Masullo.ADII.Higher Masullo.ADII.Scholze AlgebraicTopology
open scoped Simplicial

section Interval
variable (R : CommRingCat.{0})

local notation "C" => (CommAlgCat R : Type 1)
local notation "Δ" => SimplexCategory
local notation "pt" => FintypeCat.of (Fin 1)
local notation "K" => Functor.obj (Functor.const Δ) (CommAlgCat.of R R)
local notation "RF" => RelativeAlgebra.functor R
local notation "V" => realizationBEFunctor R
local notation "U" => RelativeAlgebra.modules R
local notation "Alt" => alternatingCofaceMapComplex (ModuleCat R : Type 1)

/-- Functions on the simplices of the standard interval. -/
@[expose] def cosimpInterval : CosimplicialObject C where
  obj n := CommAlgCat.of R ((n ⟶ ⦋1⦌) → R)
  map {m n} f := CommAlgCat.ofHom (AlgHom.pi fun t : n ⟶ ⦋1⦌ ↦
    Pi.evalAlgHom R (fun _ : m ⟶ ⦋1⦌ ↦ R) (f ≫ t))
  map_id m := by
    apply CommAlgCat.hom_ext
    exact AlgHom.ext (fun x ↦ funext fun t ↦ congrArg x (Category.id_comp t))
  map_comp _ _ := by rfl

/-- Pullback of functions to a specified vertex. -/
@[expose] def vertexMap (i : Fin 2) : cosimpInterval R ⟶ K where
  app n := CommAlgCat.ofHom (Pi.evalAlgHom R (fun _ : n ⟶ ⦋1⦌ ↦ R)
    (SimplexCategory.const n ⦋1⦌ i))
  naturality _ _ _ := by rfl

/-- The inclusion of constant functions. -/
@[expose] def constantMap : K ⟶ cosimpInterval R where
  app n := CommAlgCat.ofHom (Pi.constAlgHom R (n ⟶ ⦋1⦌) R)
  naturality _ _ _ := by rfl

theorem constant_vertex (i : Fin 2) : constantMap R ≫ vertexMap R i = 𝟙 _ := by
  apply NatTrans.ext
  funext n
  rfl

/-- Endpoint values lift simultaneously in every cosimplicial degree. -/
theorem vertex_surjective (n : Δ) :
    Function.Surjective (fun x : (cosimpInterval R).obj n ↦
      (((vertexMap R 0).app n).hom x, ((vertexMap R 1).app n).hom x)) := by
  rintro ⟨a,b⟩
  exact ⟨fun t : n ⟶ ⦋1⦌ ↦ if t.toOrderHom 0 = 0 then a else b, rfl⟩

/-- Realization of the constant cosimplicial base algebra. -/
@[expose] def constRealization : BEAlgebra R := (RF ⋙ V).obj K

/-- The interval obtained by applying both algebra-valued functors. -/
@[expose] def realizedInterval : BEAlgebra R := (RF ⋙ V).obj (cosimpInterval R)

/-- Strict maps on the realization of the two cosimplicial vertices. -/
@[expose] def vertex (i : Fin 2) : realizedInterval R ⟶ constRealization R :=
  (RF ⋙ V).map (vertexMap R i)

/-- Constant functions induce a section common to the two realized vertices. -/
@[expose] def constants : constRealization R ⟶ realizedInterval R :=
  (RF ⋙ V).map (constantMap R)

theorem constants_vertex (i : Fin 2) : constants R ≫ vertex R i = 𝟙 _ := by
  erw [constants, vertex, ← Functor.map_comp, constant_vertex, CategoryTheory.Functor.map_id]
  rfl

/-- Joint evaluation, still with values in the constant realization. -/
@[expose] def vertexPair : realizedInterval R ⟶ (constRealization R).square :=
  BEAlgebra.pair fun t ↦ vertex R (if t then 1 else 0)

theorem constants_vertexPair : constants R ≫ vertexPair R = (constRealization R).diagonal :=
  BEAlgebra.factor_diagonal _ _ (fun _ ↦ constants_vertex R _)

section
private def meet {n : Δ} (s t : n ⟶ ⦋1⦌) : n ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk (s.toOrderHom ⊓ t.toOrderHom)

/-- The simplicial contraction acts by precomposition with pointwise minimum. -/
private def shrink {n : Δ} (s : n ⟶ ⦋1⦌) :
    (cosimpInterval R).obj n ⟶ (cosimpInterval R).obj n :=
  CommAlgCat.ofHom (AlgHom.pi fun t : n ⟶ ⦋1⦌ ↦
    Pi.evalAlgHom R (fun _ : n ⟶ ⦋1⦌ ↦ R) (meet s t))

private theorem shrink_zero (n : Δ) :
    shrink R (SimplexCategory.const n ⦋1⦌ 0) = (vertexMap R 0 ≫ constantMap R).app n := by
  apply CommAlgCat.hom_ext
  refine AlgHom.ext (fun x ↦ funext fun t ↦ congrArg (x : (n ⟶ ⦋1⦌) → R)
    (show meet (SimplexCategory.const n ⦋1⦌ 0) t = SimplexCategory.const n ⦋1⦌ 0 from ?_))
  ext i
  exact inf_eq_left.mpr (Fin.zero_le _)

private theorem shrink_one (n : Δ) :
    shrink R (SimplexCategory.const n ⦋1⦌ 1) = 𝟙 _ := by
  apply CommAlgCat.hom_ext
  refine AlgHom.ext (fun x ↦ funext fun t ↦ congrArg (x : (n ⟶ ⦋1⦌) → R)
    (show meet (SimplexCategory.const n ⦋1⦌ 1) t = t from ?_))
  ext i
  exact inf_eq_right.mpr (Fin.le_last _)

local notation "W" => RelativeAlgebra.underlying R

private theorem shrink_natural {n m : Δ} (k : n ⟶ m) (s : m ⟶ ⦋1⦌) :
    (cosimpInterval R).map k ≫ shrink R s = shrink R (k ≫ s) ≫ (cosimpInterval R).map k := by
  rfl

/-- Pointwise minimum contracts the identity to the zero endpoint on alternating cochains. -/
theorem alternating_contraction :
    Nonempty (Homotopy ((U ⋙ Alt).map (vertexMap R 0) ≫ (U ⋙ Alt).map (constantMap R)) (𝟙 _)) := by
  erw [← Functor.map_comp, Functor.comp_map, ← (Alt).map_id ((U).obj (cosimpInterval R))]
  apply homotopic_alternatingCofaceMapComplex_map
  refine Relation.EqvGen.rel _ _ ⟨fun _ t ↦ (W).map (shrink R (SSet.stdSimplex.objEquiv t)),
    ?_, ?_, ?_⟩
  · intro n m k t
    simpa only [Functor.map_comp] using!
      congrArg (W).map (shrink_natural R k (SSet.stdSimplex.objEquiv t))
  · intro n
    exact congrArg (W).map (shrink_zero R n)
  · intro n
    exact (congrArg (W).map (shrink_one R n)).trans ((W).map_id _)

end

/-- On alternating cochains the constant map is a homotopy equivalence
with inverse evaluation at zero. -/
@[expose] def alternatingEquiv :
    HomotopyEquiv ((U ⋙ Alt).obj K) ((U ⋙ Alt).obj (cosimpInterval R)) where
  hom := (U ⋙ Alt).map (constantMap R)
  inv := (U ⋙ Alt).map (vertexMap R 0)
  homotopyHomInvId := Homotopy.ofEq (by rw [← Functor.map_comp, constant_vertex, CategoryTheory.Functor.map_id])
  homotopyInvHomId := (alternating_contraction R).some

section
private theorem weak_at_singleton :
    QuasiIso (((RF).map (constantMap R)).app pt) := by
  let c := RelativeAlgebra.toAlternating R
  have hc := RelativeAlgebra.quasiIso_toAlternating_app R (cosimpInterval R)
  have h := (quasiIso_iff_comp_right (hφ' := hc)
    ((RF ⋙ ChainAlgebra.evaluation R).map (constantMap R)) _).mp
  apply h
  erw [c.naturality (constantMap R)]
  exact quasiIso_comp _ _ (hφ := RelativeAlgebra.quasiIso_toAlternating_app R K)
    (hφ' := (quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mpr
      (alternatingEquiv R).quasiIso_hom)

end

/-- The strict section is a quasi-isomorphism on the realized complexes. -/
theorem constants_weak : BEQuasiIso R (constants R) :=
  (realizationBEFunctor_weak_iff ((RF).map (constantMap R))).mpr (weak_at_singleton R)

/-- Both strict vertex maps are quasi-isomorphisms. -/
theorem vertex_weak (i : Fin 2) : BEQuasiIso R (vertex R i) := by
  have e : (constants R).map ≫ (vertex R i).map = 𝟙 _ :=
    congrArg (fun f : constRealization R ⟶ constRealization R ↦ f.map) (constants_vertex R i)
  apply (quasiIso_iff_comp_left (constants R).map (vertex R i).map
    (hφ := constants_weak R)).mp
  rw [e]
  exact quasiIso_of_isIso _

section Singleton
open Masullo.ADII.Higher.Weighted
local notation "L" => simplexChains R
local notation "ε" => simplexChainsAugmentation R
local notation "S" => single (ModuleCat R) (ComplexShape.up ℤ) 0
local notation "E" => ComplexShape.embeddingUpNat

private theorem terminal_injective :
    Function.Injective (((ε).f 0).app ⦋0⦌) := by
  let f : ModuleCat.of R R ⟶ ((L).X 0).obj ⦋0⦌ :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton R _ (simplexChainGen R (𝟙 ⦋0⦌)))
  have hf : ((ε).f 0).app ⦋0⦌ ≫ f = 𝟙 _ := by
    apply (cancel_epi ((simplexChainsXIso R 0).inv.app ⦋0⦌)).mp
    apply ModuleCat.free_hom_ext
    intro a
    change f (((ε).f 0).app ⦋0⦌ (simplexChainGen R a)) = simplexChainGen R a
    rw [simplexChainsAugmentation_gen, Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) a (𝟙 ⦋0⦌)]
    exact one_smul R _
  exact Function.LeftInverse.injective (show Function.LeftInverse f _ from
    fun x ↦ ConcreteCategory.congr_hom hf x)

private theorem simplex_zero (g : L ⟶ L) (hg : g ≫ ε = ε) : g.f 0 = 𝟙 _ := by
  apply (simplexChainsHomEquiv 0 ((L).X 0)).injective
  apply terminal_injective R
  have e := NatTrans.congr_app (congrArg (fun u ↦ Hom.f u 0) hg) ⦋0⦌
  exact ConcreteCategory.congr_hom e (simplexChainGen R (𝟙 ⦋0⦌))

private theorem back_zero (Y : CosimplicialObject (ModuleCat.{0} R))
    (g : L ⟶ L) (hg : g ≫ ε = ε) :
    ((precomp g).app (Y ⋙ S)).f 0 = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (singletonComponentEquiv Y L 0).injective
  erw [singletonComponentEquiv_apply, precomp_app_f_v, show g.f (-0) = 𝟙 _ from simplex_zero R g hg, Category.id_comp]
  rfl

private theorem onto_simplex (D : WeightDiagram R) (Y : CosimplicialObject (ModuleCat.{0} R)) :
    Function.Surjective (((precomp (D.simplexEquiv pt ⟨0⟩).inv).app (Y ⋙ S)).f 0) := by
  let e := D.simplexEquiv pt ⟨0⟩
  have h : (e.inv ≫ e.hom) ≫ ε = ε := by
    rw [Category.assoc, D.simplexEquiv_hom_ε, D.simplexEquiv_inv_ε]
  have he := back_zero R Y _ h
  rw [precomp_comp, NatTrans.comp_app, comp_f] at he
  exact fun z ↦ ⟨_, ConcreteCategory.congr_hom he z⟩

private theorem onto_iso {X Y : ModuleCat.{0} R} (f : X ⟶ Y) [IsIso f] :
    Function.Surjective f :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

private theorem onto_iso_f {X Y : CochainComplex (ModuleCat.{0} R) ℤ} (f : X ⟶ Y) [IsIso f] :
    Function.Surjective (f.f 0) := by
  intro x
  exact ⟨(inv f).f 0 x, ConcreteCategory.congr_hom
    (show (inv f).f 0 ≫ f.f 0 = 𝟙 _ by rw [← comp_f, IsIso.inv_hom_id, id_f]) x⟩

private theorem onto_comp {X Y Z : ModuleCat.{0} R} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Function.Surjective (f ≫ g) := hg.comp hf

/-- Every degree-zero value has a lift through the comparison with the
ordinary simplex resolution. This uses the augmentation at the terminal simplex. -/
theorem toAlternating_zero_surjective (B : CosimplicialObject C) :
    Function.Surjective (((RelativeAlgebra.toAlternating R).app B).f 0) := by
  refine RelativeAlgebra.of_weightPresentation R B (fun _ f ↦ Function.Surjective (f.f 0)) ?_
  intro D W O _ _
  unfold RelativeAlgebra.weightEvaluation
  erw [comp_f, comp_f]
  refine onto_comp R _ _ ?_ (onto_comp R _ _ ?_ ?_)
  · exact onto_iso_f R ((total (D.K pt)).map (((Functor.whiskeringLeft _ _ _).obj B).map
      (eqToHom (RelativeAlgebra.discrete_level R pt))))
  · exact onto_simplex R D ((U).obj B)
  · exact onto_iso_f R ((singletonDiscreteIso R).inv.app ((U).obj B))

/-- Extract the value on the identity zero-simplex at the singleton level. -/
@[expose] def evalZero (B : CosimplicialObject C) :
    (((RF).obj B).level pt).X 0 ⟶ ((U).obj B).obj ⦋0⦌ :=
  ((RelativeAlgebra.toAlternating R).app B).f 0 ≫
    (((Alt).obj ((U).obj B)).extendXIso E (ComplexShape.embeddingUpNat_f 0)).hom

theorem evalZero_surjective (B : CosimplicialObject C) :
    Function.Surjective (evalZero R B) :=
  onto_comp R _ _ (toAlternating_zero_surjective R B) (onto_iso R
    (((Alt).obj ((U).obj B)).extendXIso E (ComplexShape.embeddingUpNat_f 0)).hom)

theorem evalZero_natural {B D : CosimplicialObject C} (f : B ⟶ D) :
    (((RF).map f).app pt).f 0 ≫ evalZero R D =
      evalZero R B ≫ ((U).map f).app ⦋0⦌ := by
  have h := congrArg (fun t ↦ Hom.f t 0) ((RelativeAlgebra.toAlternating R).naturality f)
  erw [comp_f, comp_f, Functor.comp_map, Functor.comp_map, Functor.comp_map] at h
  erw [evalZero, evalZero, ← Category.assoc, h, Category.assoc,
    extendMap_f _ E (ComplexShape.embeddingUpNat_f 0), Category.assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc]
  rfl

local notation "I" => Functor.obj RF (cosimpInterval R)

/-- Prescribe both endpoint coefficients independently on the singleton flag. -/
theorem lift_vertices (a b : R) :
    ∃ x : ((I).level pt).X 0,
      evalZero R K ((((RF).map (vertexMap R 0)).app pt).f 0 x) = a ∧
      evalZero R K ((((RF).map (vertexMap R 1)).app pt).f 0 x) = b := by
  obtain ⟨z,hz⟩ := vertex_surjective R ⦋0⦌ (a,b)
  obtain ⟨x,hx⟩ := evalZero_surjective R (cosimpInterval R) z
  refine ⟨x, ?_, ?_⟩
  · erw [← ModuleCat.comp_apply, evalZero_natural, ModuleCat.comp_apply, hx]
    exact congrArg Prod.fst hz
  · erw [← ModuleCat.comp_apply, evalZero_natural, ModuleCat.comp_apply, hx]
    exact congrArg Prod.snd hz

open CategoryTheory.MonoidalCategory
open scoped Mixed
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

/-- The ground ring in degree zero with its action through the operad augmentation. -/
@[expose] def discreteBE : BEAlgebra R :=
  StrictBE.algebra (CommMon.trivial (CochainComplex (ModuleCat.{0} R) ℤ))

/-- Coefficient condition on an augmentation of the constant bar. -/
@[expose] def ReadsSingleton (p : constRealization R ⟶ discreteBE R) : Prop :=
  (RealizationBE.singleton ((RF).obj K)).f 0 ≫ p.map.f 0 = evalZero R K

/-- A strict endpoint associated to an augmentation of the constant realization. -/
@[expose] def endpoint (p : constRealization R ⟶ discreteBE R) (i : Fin 2) :
    realizedInterval R ⟶ discreteBE R := vertex R i ≫ p

/-- Postcompose the two strict endpoints with an augmentation of the constant bar. -/
@[expose] def endpoints (p : constRealization R ⟶ discreteBE R) :
    realizedInterval R ⟶ (discreteBE R).square :=
  BEAlgebra.pair fun t ↦ endpoint R p (if t then 1 else 0)

private theorem read_vertex (p : constRealization R ⟶ discreteBE R) (hp : ReadsSingleton R p)
    (i : Fin 2) (x : ((I).level pt).X 0) :
    (vertex R i ≫ p).map.f 0 ((RealizationBE.singleton I).f 0 x) =
      evalZero R K ((((RF).map (vertexMap R i)).app pt).f 0 x) := by
  let f := (RF).map (vertexMap R i)
  have h := congrArg (fun u ↦ Hom.f u 0) (RealizationBE.singleton_natural I f)
  rw [comp_f, comp_f] at h
  unfold ReadsSingleton at hp
  have e := congrArg (fun u ↦ u ≫ p.map.f 0) h
  erw [Category.assoc ((f.app pt).f 0), hp] at e
  exact ConcreteCategory.congr_hom e x

private theorem lift_endpoints (p : constRealization R ⟶ discreteBE R)
    (hp : ReadsSingleton R p) (a b : R) :
    ∃ z : (realizedInterval R).X.X 0, (endpoint R p 0).map.f 0 z = a ∧ (endpoint R p 1).map.f 0 z = b := by
  obtain ⟨x,hx,hy⟩ := lift_vertices R a b
  exact ⟨(RealizationBE.singleton _).f 0 x, (read_vertex R p hp 0 x).trans hx,
    (read_vertex R p hp 1 x).trans hy⟩

/-- Joint surjectivity needs only the augmentation formula on the singleton
flag. No claim that the singleton inclusion preserves units is required. -/
theorem endpoints_surjective (p : constRealization R ⟶ discreteBE R)
    (hp : ReadsSingleton R p) (n : ℤ) :
    Function.Surjective ((endpoints R p).map.f n) := by
  apply BEAlgebra.pair_surjective
  rintro ⟨a,b⟩
  by_cases h : n = 0
  · subst n
    obtain ⟨x,hx,hy⟩ := lift_endpoints R p hp a b
    exact ⟨x, Prod.ext hx hy⟩
  · have : Subsingleton ((discreteBE R).X.X n) :=
      ModuleCat.isZero_iff_subsingleton.mp
        (isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of R R) n h)
    exact ⟨0, Subsingleton.elim _ _⟩

end Singleton

/-! ## Strict unit maps and their effect on homology -/

section GroundRing
open CategoryTheory.MonoidalCategory CategoryTheory.Limits BarrattEccles
open scoped Mixed
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R} {A B : BEAlgebra R}
local notation "Z" => discreteBE R
local notation "H" n:max => Homogeneous (DGOperad.obj (BE R) n)

private theorem arityZero_succ (R : CommRingCat.{0}) (n : ℕ) :
    IsZero (((BE R).obj 0).X (n + 1)) := by
  rw [IsZero.iff_id_eq_zero]
  apply SSet.normalizedChainComplex_hom_ext (X := «EΣ» 0) (R := ModuleCat.of R R)
  intro x hx
  exfalso
  apply ((«EΣ» 0).mem_nonDegenerate_iff_notMem_degenerate x).mp hx
  rw [SSet.degenerate_eq_iUnion_range_σ]
  exact Set.mem_iUnion.mpr ⟨0, (word _ _).symm (fun _ ↦ 1),
    (word _ _).injective (Subsingleton.elim _ _)⟩

private theorem arityZero_span (R : CommRingCat.{0}) (v : ((BE R).obj 0).X 0) :
    ∃ a : R, v = a • (BEOperations.identityVertex R 0).val := by
  let f := BarrattEccles.vertex R (1 : Equiv.Perm (Fin 0))
  have he : Epi f := by
    constructor
    intro Y g h gh
    apply SSet.normalizedChainComplex_hom_ext (X := «EΣ» 0) (R := ModuleCat.of R R)
    intro x _
    have hx : x = (word _ _).symm (fun _ ↦ (1 : Equiv.Perm (Fin 0))) :=
      (word _ _).injective (Subsingleton.elim _ _)
    rw [hx]
    exact gh
  obtain ⟨a,ha⟩ := (ModuleCat.epi_iff_surjective f).mp he v
  exact ⟨a,ha.symm.trans ((congrArg f (mul_one (a : R)).symm).trans
    (map_smul f.hom (a : R) (1 : R)))⟩

private def onEl (f : A.X ⟶ B.X) (x : (Σ i : ℤ, ↥(A.X.X i))) :
    (Σ i : ℤ, ↥(B.X.X i)) := ⟨x.1, f.f _ x.2⟩

private theorem pass_empty (f : A.X ⟶ B.X) (hf : f.f 0 A.one = B.one) (a : H 0) :
    onEl (A := A) (B := B) f (A.run a Fin.elim0) = B.run a Fin.elim0 := by
  obtain ⟨_ | n,v⟩ := a
  · obtain ⟨c,rfl⟩ := arityZero_span R v
    have he : onEl (A := A) (B := B) f (A.run (BEOperations.identityVertex R 0) Fin.elim0) =
        B.run (BEOperations.identityVertex R 0) Fin.elim0 := by
      rw [A.laws.nullary, B.laws.nullary]
      exact congrArg (Sigma.mk (β := fun i ↦ ↥(B.X.X i)) 0) hf
    unfold onEl BEOperations.run at he ⊢
    dsimp only [BEOperations.identityVertex] at he ⊢
    erw [map_smul, _root_.smul_apply, map_smul, map_smul, _root_.smul_apply]
    exact congrArg (Sigma.mk (β := fun i ↦ ↥(B.X.X i)) _)
      (congrArg (c • ·) (eq_of_heq (Sigma.mk.inj he).2))
  · have hz := ModuleCat.isZero_iff_subsingleton.mp (arityZero_succ R n)
    rw [Subsingleton.elim v 0]
    simp only [onEl, BEOperations.run, map_zero, _root_.zero_apply]
    erw [map_zero]
    rfl

private def close {r : ℕ} (a : H r) : H 0 :=
  let b : (Σ _ : Fin r, Fin 0) ≃ Fin 0 := Equiv.equivOfIsEmpty _ _
  Homogeneous.map ((BE R).sub (k := fun _ ↦ 0) b)
    (a.pair (Homogeneous.pack (fun _ ↦ BEOperations.identityVertex R 0)))

private theorem on_ones (A : BEAlgebra R) {r : ℕ} (a : H r) :
    A.run (close a) Fin.elim0 = A.run a (fun _ ↦ ⟨0,A.one⟩) := by
  let b : (Σ _ : Fin r, Fin 0) ≃ Fin 0 := Equiv.equivOfIsEmpty _ _
  have h := A.laws.substitute (k := fun _ ↦ 0) b a
    (fun _ ↦ BEOperations.identityVertex R 0) Fin.elim0
  have hem (i : Fin r) :
      A.run (BEOperations.identityVertex R 0) (fun j ↦ Fin.elim0 (b ⟨i,j⟩)) = ⟨0,A.one⟩ := by
    rw [show (fun j ↦ Fin.elim0 (b ⟨i,j⟩) : Fin 0 → (Σ i : ℤ, ↥(A.X.X i))) = Fin.elim0 from
      funext fun j ↦ Fin.elim0 j]
    exact A.laws.nullary
  dsimp only at h
  erw [funext hem] at h
  simp only [crossings, Fin.sum_univ_zero, Finset.sum_const_zero,
    add_zero, pow_zero, one_smul] at h
  exact h

private theorem act_ones (f : A.X ⟶ B.X) (hf : f.f 0 A.one = B.one)
    {r n : ℕ} (a : ((BE R).obj r).X n) :
    f.f _ (A.act (fun _ ↦ 0) a (fun _ ↦ A.one)) =
      B.act (fun _ ↦ 0) a (fun _ ↦ B.one) := by
  have h := pass_empty (A := A) (B := B) f hf (close (r := r) ⟨n,a⟩)
  rw [on_ones, on_ones] at h
  exact eq_of_heq (Sigma.mk.inj h).2

/-- The ground ring unit is the scalar one. -/
theorem discrete_one (R : CommRingCat.{0}) : (discreteBE R).one = (1 : R) :=
  StrictBE.algebra_one (R := R) (CommMon.trivial _)

private def unitChain (B : BEAlgebra R) : (Z).X ⟶ B.X :=
  mkHomFromSingle (ModuleCat.ofHom (LinearMap.toSpanSingleton R _ B.one)) (by
    rintro _ rfl
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change B.X.d 0 1 (x • B.one) = 0
    rw [map_smul, B.laws.closed, smul_zero])

private theorem unitChain_one (B : BEAlgebra R) : (unitChain B).f 0 (Z).one = B.one := by
  rw [discrete_one, unitChain, mkHomFromSingle_f]
  exact one_smul R B.one

private theorem unitChain_act (B : BEAlgebra R) {r n : ℕ} (p : Fin r → ℤ)
    (a : ((BE R).obj r).X n) (x : ∀ i, (Z).X.X (p i)) :
    (unitChain B).f _ ((Z).act p a x) = B.act p a (fun i ↦ (unitChain B).f _ (x i)) := by
  by_cases h : ∀ i, p i = 0
  · obtain rfl : p = (fun _ ↦ 0) := funext h
    let c : Fin r → R := x
    have hx : x = fun i ↦ c i • (Z).one := by
      funext i
      rw [discrete_one]
      exact (mul_one (c i)).symm
    rw [hx, MultilinearMap.map_smul_univ, map_smul,
      act_ones (A := Z) (B := B) _ (unitChain_one B)]
    simp only [map_smul, unitChain_one, MultilinearMap.map_smul_univ]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    have hz : x i = 0 :=
      (ModuleCat.isZero_iff_subsingleton.mp
        (isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of R R) (p i) hi)).elim _ _
    rw [((Z).act p a).map_coord_zero i hz, map_zero]
    exact ((B.act p a).map_coord_zero i (by rw [hz, map_zero])).symm

/-- The nullary operation determines a strict map from the discrete ground
ring, including all higher arities by substitution into the empty operation. -/
def unitMap (B : BEAlgebra R) : discreteBE R ⟶ B where
  map := unitChain B
  action := unitChain_act B

/-- Every strict morphism out of the discrete ground ring is the unit map. -/
theorem unit_unique (f g : discreteBE R ⟶ B) : f = g := by
  apply BEAlgebra.Hom.ext
  apply from_single_hom_ext
  have h : f.map.f 0 (1 : R) = g.map.f 0 (1 : R) := by
    rw [← discrete_one, f.one, g.one]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change R at x
  have he : x = (x : R) • (1 : R) := (mul_one (x : R)).symm
  change f.map.f 0 x = g.map.f 0 x
  rw [he]
  change f.map.f 0 (x • (show (Z).X.X 0 from (1 : R))) =
    g.map.f 0 (x • (show (Z).X.X 0 from (1 : R)))
  rw [map_smul, map_smul, h]

theorem unit_natural (f : A ⟶ B) : unitMap A ≫ f = unitMap B := unit_unique _ _

/-- The discrete diagonal factors through the realized interval for each
strict augmentation, with surjectivity given separately by `endpoints_surjective`. -/
theorem factorization (p : constRealization R ⟶ discreteBE R) :
    unitMap (realizedInterval R) ≫ endpoints R p = (discreteBE R).diagonal :=
  BEAlgebra.factor_diagonal _ _ fun _ ↦ unit_unique _ _

private theorem one_generates {Y : ModuleCat.{0} R} (m : Y →ₗ[R] Y →ₗ[R] Y)
    (a : Y) (ha : ∀ b, m a b = b) (e : Y ≅ ModuleCat.of R R) (b : Y) :
    ∃ r : R, r • a = b := by
  let g := e.inv (1 : R)
  have h (y : Y) : (e.hom y : R) • g = y := by
    apply (ConcreteCategory.isIso_iff_bijective e.hom).mp inferInstance |>.injective
    rw [map_smul, show (e.hom g : R) = 1 from ConcreteCategory.congr_hom e.inv_hom_id (1 : R)]
    exact mul_one _
  refine ⟨e.hom (m g b), ?_⟩
  calc
    _ = (e.hom (m g b) : R) • ((e.hom a : R) • g) := by rw [h a]
    _ = (e.hom a : R) • m g b := by rw [smul_comm, h]
    _ = m ((e.hom a : R) • g) b := by rw [map_smul]; rfl
    _ = b := by rw [h, ha]

private theorem iso_rank_one {Y T : ModuleCat.{0} R} (f : Y ⟶ T) (hf : Function.Surjective f)
    (e : Y ≅ ModuleCat.of R R) (d : T ≅ ModuleCat.of R R) : IsIso f := by
  apply (isIso_comp_left_iff e.inv _).mp
  apply (isIso_comp_right_iff _ d.hom).mp
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  apply OrzechProperty.bijective_of_surjective_endomorphism
    (((e.inv ≫ f) ≫ d.hom).hom : R →ₗ[R] R)
  exact ((ConcreteCategory.isIso_iff_bijective d.hom).mp inferInstance).surjective.comp
    (hf.comp ((ConcreteCategory.isIso_iff_bijective e.inv).mp inferInstance).surjective)

private theorem unit_weak_of_comparison {B : BEAlgebra R} (f : (Z).X ⟶ B.X) (hf : QuasiIso f) :
    BEQuasiIso R (unitMap B) := by
  apply (quasiIso_iff _).mpr
  intro i
  have := (quasiIsoAt_iff_isIso_homologyMap f i).mp ((quasiIso_iff _).mp hf i)
  rw [quasiIsoAt_iff_isIso_homologyMap]
  by_cases hi : i = 0
  · subst i
    let e : (Z).X.homology 0 ≅ ModuleCat.of R R :=
      singleObjHomologySelfIso (ComplexShape.up ℤ) 0 (ModuleCat.of R R)
    let d := (asIso (homologyMap f 0)).symm ≪≫ e
    refine iso_rank_one (R := R) _ ?_ e d
    intro b
    obtain ⟨r,hr⟩ := one_generates (R := R) (Y := B.X.homology 0) (B.product 0 0)
      B.unit (fun y ↦ eq_of_heq (B.unit_product 0 y)) d b
    exact ⟨r • (Z).unit, by
      change homologyMap (unitMap B).map 0 (r • (Z).unit) = b
      rw [map_smul, BEAlgebra.map_unit, hr]⟩
  · have hz : IsZero ((Z).X.homology i) :=
      isZero_single_obj_homology (ComplexShape.up ℤ) 0 (ModuleCat.of R R) i hi
    exact hz.isIso (hz.of_iso (asIso (homologyMap f i)).symm) _

variable (R)
local notation "constA" => Functor.obj RF K

private theorem ground_comparison :
    ∃ f : (Z).X ⟶ (constA).level pt, QuasiIso f := by
  refine RelativeAlgebra.of_weightPresentation R K
    (fun D _ ↦ ∃ f : (Z).X ⟶ D.level pt, QuasiIso f) ?_
  intro D W O _ _
  let Y := (RelativeAlgebra.discrete R).embed.obj (CommAlgCat.of R R)
  have e : Y.level pt = (Z).X :=
    congrArg (fun F ↦ F.obj (CommAlgCat.of R R)) (RelativeAlgebra.discrete_level R pt)
  let d := (D.toSimplexWeights.level pt).mapIso
    (Functor.constComp SimplexCategory (CommAlgCat.of R R) (RelativeAlgebra.discrete R).embed)
  exact ⟨eqToHom e.symm ≫ D.constantLevel Y pt ≫ d.inv,
    quasiIso_comp _ _ (hφ := quasiIso_of_isIso (eqToHom e.symm))
      (hφ' := quasiIso_comp _ _ (hφ := D.quasiIso_constantLevel Y pt ⟨0⟩)
        (hφ' := quasiIso_of_isIso d.inv))⟩

/-- The actual strict unit, compared to the weak equivalence at the singleton. -/
theorem const_unit_weak :
    BEQuasiIso R (unitMap (constRealization R)) := by
  obtain ⟨f,hf⟩ := ground_comparison R
  exact unit_weak_of_comparison (f ≫ RealizationBE.singleton constA)
    (quasiIso_comp _ _ (hφ := hf) (hφ' := RealizationBE.singleton_quasiIso constA))

/-- The strict map from the discrete ground ring to the interval is a quasi-isomorphism. -/
theorem interval_unit_weak :
    BEQuasiIso R (unitMap (realizedInterval R)) := by
  rw [← unit_natural (constants R)]
  exact quasiIso_comp _ _ (hφ := const_unit_weak R) (hφ' := constants_weak R)

/-- Every strict augmentation is automatically a quasi-isomorphism. -/
theorem augmentation_weak (p : constRealization R ⟶ discreteBE R) : BEQuasiIso R p := by
  apply (quasiIso_iff_comp_left (unitMap (constRealization R)).map p.map
    (hφ := const_unit_weak R)).mp
  have h := unit_unique (unitMap (constRealization R) ≫ p) (𝟙 _)
  rw [show (unitMap (constRealization R)).map ≫ p.map = 𝟙 _ from
    congrArg (fun u : discreteBE R ⟶ discreteBE R ↦ u.map) h]
  exact quasiIso_of_isIso _

end GroundRing

end Interval

/-! ## The underlying tensor maps for a given augmentation -/

section UnderlyingPath

open CategoryTheory.MonoidalCategory
open scoped Mixed TensorProduct
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable (R : CommRingCat.{0}) (p : constRealization R ⟶ discreteBE R)
local notation "J" => realizedInterval R

theorem unit_endpoint (i : Fin 2) : unitMap J ≫ endpoint R p i = 𝟙 _ :=
  unit_unique _ _

variable (Y : CochainComplex (ModuleCat.{0} R) ℤ)

/-- On underlying complexes the unit induces constant paths after tensoring. -/
@[expose] def tensorEnter : Y ⟶ Y ⊗ (J).X :=
  (ρ_ Y).inv ≫ (𝟙 Y ⊗ₘ (unitMap J).map)

/-- Evaluation of paths in the tensor product of cochain complexes. -/
@[expose] def tensorEvaluate (i : Fin 2) : Y ⊗ (J).X ⟶ Y :=
  (𝟙 Y ⊗ₘ (endpoint R p i).map) ≫ (ρ_ Y).hom

theorem tensorEnter_evaluate (i : Fin 2) : tensorEnter R Y ≫ tensorEvaluate R p Y i = 𝟙 _ := by
  have he : (unitMap J).map ≫ (endpoint R p i).map = 𝟙 _ :=
    congrArg (fun f : discreteBE R ⟶ discreteBE R ↦ f.map) (unit_endpoint R p i)
  erw [tensorEnter, tensorEvaluate, Category.assoc, tensorHom_comp_tensorHom_assoc,
    Category.id_comp, he, id_tensorHom, whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]

private def extendValue {n : ℤ} (y : Y.X n) (z : (J).X.X 0) : (Y ⊗ (J).X).X n :=
  ιTensorObj Y (J).X n 0 n (add_zero n) (y ⊗ₜ[R] z)

private theorem evaluate_extend {n : ℤ} (y : Y.X n) (z : (J).X.X 0) (i : Fin 2)
    (a : R) (ha : (endpoint R p i).map.f 0 z = a) :
    (tensorEvaluate R p Y i).f n (extendValue R Y y z) = a • y := by
  erw [tensorEvaluate, comp_f, extendValue, ← ModuleCat.comp_apply, ι_tensorHom_f_assoc,
    ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul, ha, ι_rightUnitor_hom_f]
  rfl

/-- The two singleton lifts suffice after tensoring with any cochain complex. -/
theorem tensorEndpoints_surjective (hp : ReadsSingleton R p) (n : ℤ) :
    Function.Surjective (fun z : (Y ⊗ (J).X).X n ↦
      ((tensorEvaluate R p Y 0).f n z, (tensorEvaluate R p Y 1).f n z)) := by
  obtain ⟨s,h₀,h₁⟩ := lift_endpoints R p hp 1 0
  obtain ⟨t,k₀,k₁⟩ := lift_endpoints R p hp 0 1
  rintro ⟨x,y⟩
  refine ⟨extendValue R Y x s + extendValue R Y y t, ?_⟩
  dsimp only
  rw [map_add, map_add, evaluate_extend R p Y x s 0 1 h₀, evaluate_extend R p Y x s 1 0 h₁,
    evaluate_extend R p Y y t 0 0 k₀, evaluate_extend R p Y y t 1 1 k₁,
    one_smul, one_smul, zero_smul, zero_smul, add_zero, zero_add]

/-- A contraction on the realization itself would survive tensoring, even
for unbounded complexes of nonflat modules. -/
theorem tensorEnter_weak_of_homotopy
    (h : Homotopy ((endpoint R p 0).map ≫ (unitMap J).map) (𝟙 _)) :
    QuasiIso (tensorEnter R Y) := by
  let e : HomotopyEquiv Y (Y ⊗ (J).X) := {
    hom := tensorEnter R Y
    inv := tensorEvaluate R p Y 0
    homotopyHomInvId := Homotopy.ofEq (tensorEnter_evaluate R p Y 0)
    homotopyInvHomId := by
      erw [tensorEvaluate, tensorEnter, Category.assoc, Iso.hom_inv_id_assoc,
        tensorHom_comp_tensorHom, Category.id_comp]
      have hh : Homotopy (𝟙 Y ⊗ₘ ((endpoint R p 0).map ≫ (unitMap J).map))
          (𝟙 Y ⊗ₘ 𝟙 (J).X) :=
        mapBifunctorMapHomotopy₂ (𝟙 Y) h (curriedTensor (ModuleCat R : Type 1)) (ComplexShape.up ℤ)
      exact hh.trans (Homotopy.ofEq (by rw [id_tensorHom, whiskerLeft_id])) }
  exact e.quasiIso_hom

end UnderlyingPath

/-! ## Positive terms of the constant realization -/

section Positive
open Masullo.ADII.Higher.Weighted
open CategoryTheory.Limits HomologicalComplex₂ AlgebraicTopology.DoldKan InjectionBar RealizationBE
open SimplicialShuffle
open scoped DoldKan
attribute [local instance] FintypeCat.fintype

local notation "pt" => FintypeCat.of (Fin 1)
local notation "c" => ComplexShape.up ℤ
local notation "Δ" => SimplexCategory

variable (R : CommRingCat.{0})
local notation "B₀" => Functor.obj (Functor.const Δ) (CommAlgCat.of R R)
local notation "Y₀" => B₀ ⋙ RelativeAlgebra.underlying R
local notation "S₀" => single (ModuleCat R) c 0

private theorem cell_nonzero [Nontrivial R] (o : Cell.Orders) (n : ℕ)
    (I : FintypeCat.{0}) (i : I) (hi : ∀ j : I, j = i) :
    Nontrivial (((Weighted.total ((Cell.diagram R o).K I)).obj (Y₀ ⋙ S₀)).X (n : ℤ)) := by
  have hI : Fintype.card I = 1 := Fintype.card_eq_one_iff.mpr ⟨i,hi⟩
  let t : Cell.Cells I ⦋0⦌ n :=
    ⟨⟨fun _ ↦ n, by rw [Finset.sum_const, Finset.card_univ, hI, one_smul]⟩,
      fun _ ↦ SimplexCategory.const _ _ 0⟩
  let v : ∀ b, Cell.Cells I b n → (Y₀).obj b := fun _ _ ↦ (1 : R)
  have hv : ∀ ⦃b d⦄ (g : b ⟶ d) (x : Cell.Cells I b n),
      ((Y₀).map g).hom (v b x) = v d (Cell.post g x) := by intros; rfl
  let f := Cell.cellWeightDesc R (o I) (F := Y₀) v hv
  let e := singletonComponentEquiv Y₀ (Cell.cellWeight R (o I)) n
  refine ⟨e.symm f, 0, fun h ↦ ?_⟩
  have hf : f = 0 := e.symm.injective (h.trans (map_zero e.symm).symm)
  have ht : (f.app ⦋0⦌).hom (Cell.cellWeightGen R (o I) t) = (1 : R) :=
    Cell.cellWeightDesc_gen R (o I) (F := Y₀) v hv t
  rw [hf] at ht
  exact zero_ne_one (α := R) ht

private theorem level_nonzero [Nontrivial R] (n : ℕ) :
    Nontrivial ((((RelativeAlgebra.functor R).obj B₀).level pt).X (n : ℤ)) := by
  obtain ⟨o,ho⟩ := RelativeAlgebra.cellPresentation_def
  let P := Cell.products R o
  let D := Cell.diagram R o
  have hn : P.Compatible :=
    P.compatible_iff.mpr (fun {_ _ _ _} ↦ Cell.products_compatible_apply R o)
  have hu : P.Unital := P.unital_iff.mpr (Cell.products_unital_explicit R o)
  have hc : P.Symmetric := P.symmetric_iff.mpr (Cell.products_symmetric R o)
  have ha : P.Associative := P.associative_iff.mpr (Cell.products_associative R o)
  let U := RelativeAlgebra.underlying R ⋙ S₀
  let F := (Functor.whiskeringRight Δ _ _).obj (RelativeAlgebra.discrete R).embed ⋙
    D.toSimplexWeights.functor (P.operations hn hu hc ha)
  have e : F ⋙ ChainAlgebra.evaluation R =
      (Functor.whiskeringRight Δ _ _).obj U ⋙ D.toSimplexWeights.total pt := by
    unfold F
    rw [Functor.assoc, SimplexWeights.evaluation_functor]
    unfold U
    rw [← RelativeAlgebra.discrete_evaluation]
    rfl
  apply (ho R B₀ (fun A _ ↦ Nontrivial ((A.level pt).X (n : ℤ))) hn hu hc ha e).mpr
  change Nontrivial (((F ⋙ ChainAlgebra.evaluation R).obj B₀).X (n : ℤ))
  rw [e]
  exact cell_nonzero R o n pt (0 : Fin 1) (fun _ ↦ Subsingleton.elim _ _)

private theorem zeroColumn_injective (K : HomologicalComplex₂ (ModuleCat.{0} R) c c) (p : ℤ) :
    Function.Injective (ιTotal K c 0 p p (zero_add p)) := by
  let g : (K.total c).X p ⟶ (K.X 0).X p :=
    K.totalDesc fun i j (_ : i + j = p) ↦
      if e : i = 0 ∧ j = p then eqToHom (by rw [e.1, e.2]) else 0
  have he : ιTotal K c 0 p p (zero_add p) ≫ g = 𝟙 _ := by
    unfold g
    rw [ι_totalDesc, dite_eq_left ⟨rfl,rfl⟩, eqToHom_refl]
  exact Function.LeftInverse.injective (show Function.LeftInverse g _ from
    fun x ↦ ConcreteCategory.congr_hom he x)

private theorem singleton_injective (A : ChainAlgebra R) (p : ℤ) :
    Function.Injective ((singleton A).f p) := by
  classical
  let X := replacement A
  let G := constantFlag 1 ⦋0⦌
  let π : row A ⦋0⦌ ⟶ A.level pt := Sigma.desc (fun H : Flag ⦋0⦌ ↦
    if e : H = G then eqToHom (by subst H; rfl) else 0)
  have hι : ι A G ≫ π = 𝟙 _ := by erw [ι, Sigma.ι_comp_desc, dite_eq_left rfl, eqToHom_refl]
  have hi : Function.Injective ((ι A G).f p) := by
    have he : (ι A G).f p ≫ π.f p = 𝟙 _ := by rw [← comp_f, hι, id_f]
    exact Function.LeftInverse.injective (show Function.LeftInverse (π.f p) _ from
      fun x ↦ ConcreteCategory.congr_hom he x)
  have hp : IsIso ((PInftyToNormalizedMooreComplex X).f 0) := by
    refine ⟨(inclusionOfMooreComplexMap X).f 0, ?_, ?_⟩
    · erw [← comp_f, PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap]
      rfl
    · erw [← comp_f, inclusion_projection, id_f]
      rfl
  have hj : Function.Injective (((PInftyToNormalizedMooreComplex X).f 0).f p) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  have hk : Function.Injective ((rowIso X 0).inv.f p) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  erw [RealizationBE.singleton, comp_f, includeZero_f]
  exact (zeroColumn_injective R ((mooreRows R).obj X) p).comp (hk.comp (hj.comp hi))

/-- Degenerate cells survive in the singleton level. Consequently the
constant realization has terms in every nonnegative degree, even though its
positive cohomology vanishes. -/
theorem constRealization_nontrivial [Nontrivial R] (n : ℕ) :
    Nontrivial ((constRealization R).X.X (n : ℤ)) := by
  have := level_nonzero R n
  exact (singleton_injective R ((RelativeAlgebra.functor R).obj B₀) n).nontrivial

end Positive

/-! ## A counterexample to strict braiding -/

open CategoryTheory Limits MonoidalCategory HomologicalComplex HomologicalComplex₂ Opposite
open AlgebraicTopology AlgebraicTopology.DoldKan SimplicialShuffle
open Masullo.ADII.Higher Masullo.ADII.Scholze BarrattEccles InjectionBar Equiv RealizationBE
open scoped Mixed DoldKan Simplicial TensorProduct
attribute [local instance] Functor.preservesInitialObject_of_preservesZeroMorphisms

variable {R : CommRingCat.{0}}
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ
local notation "M" => ModuleCat.of R R
local notation "τ" => Equiv.swap (0 : Fin 2) 1

section Evaluation

/-- Binary operation of a permutation word on two copies of a degree-zero element. -/
@[expose] def wordValue (A : BEAlgebra R) {n : ℕ} (w : Fin (n+1) → Perm (Fin 2))
    (x : A.X.X 0) : A.X.X (-↑n) :=
  A.term _ (A.run (r := 2) ⟨n, ShuffleCut.gen R w⟩ (fun _ ↦ ⟨0, x⟩))

private theorem pass {X Y : Ch} (f : X ⟶ Y) {a b : ℤ} (x : X.X a) :
    f.f b (if h : a = b then (X.XIsoOfEq h).hom x else 0) =
      (if h : a = b then (Y.XIsoOfEq h).hom (f.f a x) else 0) := by
  by_cases h : a = b
  · subst b
    simp
  · simp only [dite_eq_right h, map_zero]

private theorem wordValue_map {A B : BEAlgebra R} (f : A ⟶ B) {n : ℕ}
    (w : Fin (n+1) → Perm (Fin 2)) (x : A.X.X 0) :
    f.map.f _ (wordValue A w x) = wordValue B w (f.map.f 0 x) := by
  unfold wordValue BEOperations.term BEOperations.run
  dsimp only
  erw [pass, f.action]

end Evaluation

section Tensor

variable {X : CochainComplex (ModuleCat.{0} R) ℤ}

/-- Homogeneous tensor in the specified summand of the cochain tensor product. -/
@[expose] def pureAt {p q n : ℤ} (h : p + q = n) (x : X.X p) (y : X.X q) :
    (X ⊗ X).X n := ιTensorObj X X p q n h (x ⊗ₜ[R] y)

private theorem swap_pure {p q n : ℤ} (h : p + q = n) (x : X.X p) (y : X.X q) :
    (β_ X X).hom.f n (pureAt (X := X) h x y) =
      ((p*q).negOnePow : ℤ) • pureAt (X := X) ((add_comm _ _).trans h) y x :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (Mixed.ι_braiding X X p q n h))
    (x ⊗ₜ[R] y)

private theorem swap_zero (x : X.X 0) :
    (β_ X X).hom.f 0 (pureAt (X := X) rfl x x) = pureAt (X := X) rfl x x := by
  rw [swap_pure, zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]

private def select (f : X.X (-1) ⟶ M) (p q : ℤ) : X.X p ⊗ X.X q ⟶ M :=
  if h : p = -1 ∧ q = -1 then
    (((X.XIsoOfEq h.1).hom ≫ f) ⊗ₘ ((X.XIsoOfEq h.2).hom ≫ f)) ≫ (λ_ M).hom
  else 0

private def middle (f : X.X (-1) ⟶ M) : (X ⊗ X).X (-2) ⟶ M :=
  mapBifunctorDesc fun p q (_ : p + q = -2) ↦ select (X := X) f p q

private theorem middle_pure (f : X.X (-1) ⟶ M) {p q : ℤ} (h : p+q = -2)
    (x : X.X p) (y : X.X q) :
    middle (X := X) f (pureAt (X := X) h x y) = select (X := X) f p q (x ⊗ₜ[R] y) := by
  have he : ιTensorObj X X p q (-2) h ≫ middle (X := X) f = select (X := X) f p q :=
    ι_mapBifunctorDesc _ _ _ _
  exact ConcreteCategory.congr_hom he _

private theorem middle_one (f : X.X (-1) ⟶ M) (x y : X.X (-1)) :
    middle (X := X) f (pureAt (X := X) (n := -2) rfl x y) = (f x : R) * f y := by
  rw [middle_pure, select, dite_eq_left ⟨rfl,rfl⟩]
  change ((f ⊗ₘ f) ≫ (λ_ M).hom) (x ⊗ₜ[R] y) = _
  rfl

private theorem middle_zero (f : X.X (-1) ⟶ M) {p q : ℤ} (h : p+q = -2)
    (x : X.X p) (y : X.X q) (hp : p ≠ -1) :
    middle (X := X) f (pureAt (X := X) h x y) = 0 := by
  rw [middle_pure, select, dite_eq_right (fun e ↦ hp e.1)]
  rfl

end Tensor

section Flags

local notation "c" => ComplexShape.up ℤ
local notation "F" => constantFlag 1 ⦋1⦌
local notation "S" => Functor.obj (single (ModuleCat R) c 0) M

private def moves (G : Flag ⦋1⦌) : Prop :=
  ∃ i, (G.arrow (show (0 : Fin 2) ≤ 1 by decide) i).val ≠ i.val

private theorem stationary (H : Flag ⦋0⦌) (i : Fin 1) :
    ¬ moves (H.pull (SimplexCategory.σ i)) := by
  rintro ⟨j,hj⟩
  have h : ∀ a b : Fin 1, ∀ (e : a ≤ b) (k : Fin (H.size a)), (H.arrow e k).val = k.val := by
    intro a b e k
    obtain rfl := Subsingleton.elim a b
    rw [H.refl]
    rfl
  exact hj (h _ _ _ _)

private theorem forward_moves : moves (join F F ![1,τ]) := by
  refine ⟨number F F ![1,τ] 0 (Sum.inl (0 : Fin 1)), ?_⟩
  change (joinArrow _ _ _ _ _).val ≠ _
  rw [joinArrow_apply]
  decide

private theorem backward_moves : moves (join F F ![τ,1]) := by
  refine ⟨number F F ![τ,1] 0 (Sum.inl (0 : Fin 1)), ?_⟩
  change (joinArrow _ _ _ _ _).val ≠ _
  rw [joinArrow_apply]
  decide

variable (D : DiscreteAlgebras R)
local notation "B" => CommAlgCat.of R R
local notation "A" => D.embed.obj B
local notation "X" => replacement A

private def readLevel (I : FintypeCat.{0}) : (A).level I ⟶ S :=
  mkHomToSingle (j := 0) ((D.value B I).hom : _ ⟶ M) (by
    intro i h
    exact (D.zero_off B I i (by change i + 1 = 0 at h; omega)).eq_of_src _ _)

private theorem readLevel_zero (I : FintypeCat.{0}) :
    (readLevel D I).f 0 = (D.value B I).hom := by
  rw [readLevel, mkHomToSingle_f]
  rfl

open Classical in
private def readRow : row A ⦋1⦌ ⟶ S :=
  Sigma.desc fun G : Flag ⦋1⦌ ↦ if moves G then readLevel D G.start else 0

private theorem readRow_σ (i : Fin 1) : (X).σ i ≫ readRow D = 0 := by
  classical
  apply row_ext
  intro H
  erw [← Category.assoc, ι_restrict, Category.assoc, readRow, ι, Sigma.ι_comp_desc,
    ite_eq_right (stationary H i), comp_zero]

private theorem projector {C : Type*} [Category* C] [Abelian C]
    (Y : SimplicialObject C) {Z : C} (f : Y _⦋1⦌ ⟶ Z)
    (h : ∀ i : Fin 1, Y.σ i ≫ f = 0) :
    (PInftyToNormalizedMooreComplex Y).f 1 ≫ (inclusionOfMooreComplexMap Y).f 1 ≫ f = f := by
  have hz : (Q 1).f 1 ≫ f = 0 := by
    rw [decomposition_Q 0 1, Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [Category.assoc, Category.assoc, h, comp_zero, comp_zero]
  erw [← Category.assoc, ← comp_f, PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap,
    PInfty_f]
  have he := congrArg (fun k ↦ k ≫ f) (P_add_Q_f («X» := Y) 1 1)
  rwa [Preadditive.add_comp, hz, add_zero, Category.id_comp] at he

private def columnOne (K : HomologicalComplex₂ (ModuleCat.{0} R) c c) :
    (K.total c).X (-1) ⟶ (K.X (-1)).X 0 :=
  K.totalDesc fun i j (_ : i+j = -1) ↦
    if e : i = -1 ∧ j = 0 then eqToHom (by rw [e.1,e.2]) else 0

private theorem columnOne_ι (K : HomologicalComplex₂ (ModuleCat.{0} R) c c) :
    ιTotal K c (-1) 0 (-1) rfl ≫ columnOne K = 𝟙 _ := by
  rw [columnOne, ι_totalDesc, dite_eq_left ⟨rfl,rfl⟩, eqToHom_refl]

private def readEdge : ((realization R).obj A).X (-1) ⟶ M :=
  columnOne ((mooreRows R).obj X) ≫ (rowIso X 1).hom.f 0 ≫
    ((inclusionOfMooreComplexMap X).f 1).f 0 ≫ (readRow D).f 0

private theorem readEdge_lower :
    ((PInftyToNormalizedMooreComplex X).f 1).f 0 ≫ summand X 1 0 (-1) rfl ≫ readEdge D =
      (readRow D).f 0 := by
  erw [readEdge, summand, Category.assoc, ← Category.assoc (ιTotal _ _ _ _ _ _),
    columnOne_ι, Category.id_comp, ← Category.assoc ((rowIso X 1).inv.f 0),
    ← comp_f (rowIso X 1).inv, Iso.inv_hom_id, id_f, Category.id_comp]
  exact congrArg (fun t ↦ Hom.f t 0) (projector X (readRow D) (readRow_σ D))

local notation "pt" => FintypeCat.of (Fin 1)

private theorem readRow_entry (w : Fin 2 → Perm (Fin 2)) (h : moves (join F F w))
    (x : ((A).level pt).X 0) :
    (readRow D).f 0 (entry F F A ((word _ _).symm w) 0 0 x x) =
      ((D.value B pt).hom x : R) * ((D.value B pt).hom x : R) := by
  classical
  let g := join F F w
  have he : ι A g ≫ readRow D = readLevel D g.start := by
    erw [readRow, ι, Sigma.ι_comp_desc, ite_eq_left h]
  unfold entry
  rw [Equiv.apply_symm_apply]
  change ((ι A g ≫ readRow D).f 0) (InjectionBar.pair F F w A 0 0 x x) = _
  erw [he, readLevel_zero]
  let U := FintypeCat.of (Sum pt pt)
  let a := (number F F w 0).toEmbedding
  change (((A).rename (I := U) (J := g.start) a).f 0 ≫ (D.value B g.start).hom)
    ((A).mul pt pt 0 0 x x) = _
  erw [D.injection B (I := U) (J := g.start) a]
  exact D.mul_value B pt pt x x

private theorem readEdge_word (w : Fin 2 → Perm (Fin 2)) (h : moves (join F F w))
    (x : ((A).level pt).X 0) :
    readEdge D (wordValue (realizationBEAlgebra A) (n := 1) w ((singleton A).f 0 x)) =
      ((D.value B pt).hom x : R) * ((D.value B pt).hom x : R) := by
  let a := (word _ (op ⦋1⦌)).symm w
  let z : Σ i : ℤ, ↥(((realization R).obj A).X i) := ⟨0,(singleton A).f 0 x⟩
  have ht : ![z,z] = fun _ : Fin 2 ↦ z := by funext i; fin_cases i <;> rfl
  have hv := singleton_simplex A (m := 1) a 0 0 x x
  erw [ht] at hv
  have he := elem_injective (K := (realization R).obj A)
    (a₁ := (realizationBEAlgebra A).run (r := 2) ⟨1, ShuffleCut.gen R (n := 1) w⟩ (fun _ ↦ z))
    (a₂ := ⟨-1, (((PInftyToNormalizedMooreComplex X).f 1).f 0 ≫ summand X 1 0 (-1) rfl)
      (entry F F A a 0 0 x x)⟩) hv
  unfold wordValue
  erw [he, BEOperations.term, dite_eq_left rfl]
  exact (ConcreteCategory.congr_hom (readEdge_lower D) (entry F F A a 0 0 x x)).trans
    (readRow_entry D w h x)

end Flags

/-- The signed cut formula at the binary word `(1, τ, 1)` on equal degree-zero
inputs. All signs are positive because every input degree is zero. -/
private def threeCuts (A : BEAlgebra R) (x : A.X.X 0) : (A.X ⊗ A.X).X (-2) :=
  let v := wordValue A (n := 0) ![1] x
  let w := wordValue A (n := 2) ![1,τ,1] x
  let u := wordValue A (n := 1) ![1,τ] x
  let t := wordValue A (n := 1) ![τ,1] x
  pureAt (X := A.X) (n := -2) rfl v w + pureAt (X := A.X) (n := -2) rfl u t +
    pureAt (X := A.X) (n := -2) rfl w v

section

private theorem swap_changes {Y : CochainComplex (ModuleCat.{0} R) ℤ} (f : Y.X (-1) ⟶ M)
    (v : Y.X 0) (w : Y.X (-2)) (u t : Y.X (-1))
    (hu : (f u : R) = 1) (ht : (f t : R) = 1) (hn : (-1 : R) ≠ 1) :
    let z := pureAt (X := Y) (n := -2) rfl v w + pureAt (X := Y) (n := -2) rfl u t +
      pureAt (X := Y) (n := -2) rfl w v
    (β_ Y Y).hom.f (-2) z ≠ z := by
  intro z h
  have he := congrArg (middle (X := Y) f) h
  unfold z at he
  simp only [map_add, swap_pure, map_zsmul] at he
  rw [middle_zero _ _ w v (by decide), middle_zero _ _ v w (by decide),
    middle_one, middle_one] at he
  simp only [smul_zero, zero_add, add_zero, hu, ht, one_mul, neg_mul_neg,
    Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul, one_smul] at he
  exact hn he

end

/-- Alexander–Whitney cuts on a repeated degree-zero tensor input, using
the same front and back words as `ShuffleCut.diagonal_gen`. -/
@[expose] def diagonalCuts (A : BEAlgebra R) {n : ℕ} (w : Fin (n+1) → Perm (Fin 2))
    (x : A.X.X 0) : (A.X ⊗ A.X).X (-↑n) :=
  ∑ j : Fin (n+1), pureAt (X := A.X) (n := -↑n)
    (p := -(j.val : ℤ)) (q := -((n-j.val : ℕ) : ℤ)) (by omega)
    (wordValue A (ShuffleCut.frontWord w j) x) (wordValue A (ShuffleCut.backWord w j) x)

private theorem cuts_two (A : BEAlgebra R) (x : A.X.X 0) :
    diagonalCuts A (n := 2) ![1,τ,1] x = threeCuts A x := by
  let w : Fin 3 → Perm (Fin 2) := ![1,τ,1]
  have f₀ : ShuffleCut.frontWord (n := 2) w 0 = ![1] := by funext i; fin_cases i; rfl
  have f₁ : ShuffleCut.frontWord (n := 2) w 1 = ![1,τ] := by funext i; fin_cases i <;> rfl
  have f₂ : ShuffleCut.frontWord (n := 2) w 2 = w := by funext i; fin_cases i <;> rfl
  have b₀ : ShuffleCut.backWord (n := 2) w 0 = w := by funext i; fin_cases i <;> rfl
  have b₁ : ShuffleCut.backWord (n := 2) w 1 = ![τ,1] := by funext i; fin_cases i <;> rfl
  have b₂ : ShuffleCut.backWord (n := 2) w 2 = ![1] := by funext i; fin_cases i; rfl
  change diagonalCuts A (n := 2) w x = _
  erw [diagonalCuts, Fin.sum_univ_three, f₀, f₁, f₂, b₀, b₁, b₂]
  rfl

/-- Even on repeated inputs in degree zero, the signed cut construction
would have to satisfy this condition to admit the strict Koszul swap.
The comparison with the underlying tensor is allowed to be any chain isomorphism. -/
@[expose] def StrictSwap (A : BEAlgebra R) : Prop :=
  ∃ (T : BEAlgebra R) (e : T.X ≅ A.X ⊗ A.X) (s : T ⟶ T),
    s.map ≫ e.hom = e.hom ≫ (β_ A.X A.X).hom ∧
    ∀ (n : ℕ) (w : Fin (n+1) → Perm (Fin 2)) (x : A.X.X 0),
      e.hom.f (-↑n) (wordValue T w (e.inv.f 0 (pureAt (X := A.X) (n := 0) rfl x x))) =
        diagonalCuts A w x

private theorem fixed {A : BEAlgebra R} (h : StrictSwap A) (x : A.X.X 0) :
    (β_ A.X A.X).hom.f (-2) (threeCuts A x) = threeCuts A x := by
  obtain ⟨T,e,s,hs,he⟩ := h
  let y := pureAt (X := A.X) (n := 0) rfl x x
  have hi : e.inv ≫ s.map = (β_ A.X A.X).hom ≫ e.inv := by
    rw [← cancel_mono e.hom, Category.assoc, hs, Iso.inv_hom_id_assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hy : s.map.f 0 (e.inv.f 0 y) = e.inv.f 0 y := by
    change (e.inv ≫ s.map).f 0 y = _
    rw [hi, comp_f, ModuleCat.comp_apply, swap_zero x]
  rw [← cuts_two, ← he 2 ![1,τ,1] x]
  change (e.hom ≫ (β_ A.X A.X).hom).f (-2) (wordValue T (n := 2) ![1,τ,1] (e.inv.f 0 y)) = _
  erw [← hs, comp_f, ModuleCat.comp_apply, wordValue_map s, hy]
  rfl

/-- The singleton vertex with coefficient one detects the failure of the
Koszul swap for the Alexander–Whitney tensor of realized algebras. -/
theorem realization_not_strictSwap (D : DiscreteAlgebras R) (hn : (-1 : R) ≠ 1) :
    ¬ StrictSwap (realizationBEAlgebra (D.embed.obj (CommAlgCat.of R R))) := by
  let B := CommAlgCat.of R R
  let A := D.embed.obj B
  let V := realizationBEAlgebra A
  let e := D.value B (FintypeCat.of (Fin 1))
  let x := e.inv (1 : R)
  let y := (singleton A).f 0 x
  have hx : (e.hom x : R) = 1 := ConcreteCategory.congr_hom e.inv_hom_id (1 : R)
  have h (w : Fin 2 → Perm (Fin 2))
      (hw : moves (join (constantFlag 1 ⦋1⦌) (constantFlag 1 ⦋1⦌) w)) :
      (readEdge D (wordValue V (n := 1) w y) : R) = 1 :=
    (readEdge_word D w hw x).trans (by change (e.hom x : R) * (e.hom x : R) = 1; rw [hx,one_mul])
  intro hs
  exact swap_changes (Y := V.X) (readEdge D) (wordValue V (n := 0) ![1] y)
    (wordValue V (n := 2) ![1,τ,1] y) _ _ (h _ forward_moves) (h _ backward_moves) hn
    (fixed hs y)

/-- In particular the ordinary cochain braiding cannot be strict over the integers. -/
theorem integral_counterexample :
    ¬ StrictSwap (realizationBEAlgebra ((RelativeAlgebra.discrete ℤ).embed.obj
      (CommAlgCat.of ℤ ℤ))) :=
  realization_not_strictSwap (R := CommRingCat.of ℤ) (RelativeAlgebra.discrete ℤ)
    (show (-1 : ℤ) ≠ 1 by decide)

end Masullo.Complete.EInfinity.HopfPath
