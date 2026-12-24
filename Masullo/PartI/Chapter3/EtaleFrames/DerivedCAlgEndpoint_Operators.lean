module

public import Masullo.PartI.Chapter3.EtaleFrames.DerivedQuasicategoryPilot
public import TauCeti.CategoryTheory.CategoryOfOperators.Quasicategory
public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.FixedRestriction
public import StacksFrontier.Algebra.Homology.KFlat
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import StacksFrontier.Algebra.Homology.KoszulSymmetric
import Masullo.PartI.Chapter3.EtaleFrames.DerivedCAlgEndpoint_Operators_Imports

/-!
# Tensor operators for the derived algebra comparisons

Paper: Complete (2026-12-13), Theorem I.1.6.4.3, p. 46, (I.1.6.4.2).
The target of the limit there is CAlg(D(ℋ)). The same construction of the
ambient category is needed in I.1.6.3.1, I.2.1.2.1, I.3.2.1.4 and
I.3.5.1.1, I.3.5.2.2, I.3.5.4.1, I.3.5.5.1 over their respective rings.

The operator nerve before localization is symmetric monoidal. The relative
localization constructed below is an inner fibration. The statements that
require coCartesian transport after localization have explicit hypotheses.
-/

public section
noncomputable section

namespace Masullo.Complete.EInfinity

open CategoryTheory MonoidalCategory TauCeti CategoryOfOperators SSet
open scoped Simplicial

variable (R : Type) [CommRing R]
local notation "Ch" => CochainComplex (ModuleCat R : Type 1) ℤ

/-- K-flatness for unbounded cochain complexes of small modules. -/
@[expose] def flatCochains : ObjectProperty Ch := CochainComplex.KFlat

instance flatCochainsMonoidal : (flatCochains R).IsMonoidal where
  prop_unit M hM := hM.of_iso (ρ_ M).symm
  prop_tensor K L := CochainComplex.KFlat.tensor R K L

local notation "Flat" => ObjectProperty.FullSubcategory (flatCochains R)

/-- Koszul symmetry restricted to the full subcategory of K-flat complexes. -/
instance flatCochainsSymmetry : SymmetricCategory Flat := by
  letI := CochainComplex.symmetricCategory (ModuleCat.{0} R)
  exact ObjectProperty.fullSymmetricSubcategory _

/-- An object is a pointed arity and a tuple of K-flat complexes.
Over a pointed map the components are maps out of the ordered tensors of
its non-basepoint fibres. The empty tensor is the unit in degree zero. -/
@[expose, implicit_reducible] def KFlatOp : Type 1 := CategoryOfOperators.{1} Flat

instance kFlatOpCategory : Category.{1} (KFlatOp R) :=
  inferInstanceAs (Category.{1} (CategoryOfOperators.{1} Flat))

/-- Forget the complexes and keep the pointed arity. -/
@[expose] def arity : KFlatOp R ⥤ FinPointed.{1} := toFinPointed Flat

/-- Both coCartesian lifts and the inert Segal condition hold before localization. -/
theorem operatorNerve_symmetricMonoidal : SSet.SymmetricMonoidal (nerveMap.{1,1} (arity R)) :=
  symmetricMonoidal_nerveMap_toFinPointed Flat

section Transport

variable {R}
variable {m n : FinPointed.{1}}

/-- Tensor transport along an arbitrary pointed map, including active and inert maps. -/
@[expose, implicit_reducible] def tensorTransport (R : Type) [CommRing R] (u : m ⟶ n) :
    (Fin m.len → (flatCochains R).FullSubcategory) ⥤
      (Fin n.len → (flatCochains R).FullSubcategory) where
  obj X j := listTensor X (u.fiber j)
  map f j := listTensorMap f (u.fiber j)
  map_id X := funext fun j ↦ listTensorMap_id X (u.fiber j)
  map_comp f g := funext fun j ↦ (listTensorMap_comp f g (u.fiber j)).symm

/-- The canonical coCartesian arrows really do induce the indicated tensor transport. -/
theorem tensorTransport_naturality (u : m ⟶ n) {X Y : Fin m.len → Flat} (f : X ⟶ Y) :
    (ι Flat m).map f ≫ ((ι Flat m).obj Y).toPushforward u =
      ((ι Flat m).obj X).toPushforward u ≫ (ι Flat n).map ((tensorTransport R u).map f) := by
  refine CategoryOfOperators.hom_ext ((Category.id_comp u).trans (Category.comp_id u).symm) fun j ↦ ?_
  dsimp only [ι, tensorTransport]
  rw [ofFamily_comp_app]
  erw [comp_ofFamily_app]
  simp only [toPushforward_base, Category.id_comp, Category.comp_id,
    listTensorPermIso_hom_listTensorPermIso_hom_assoc]

private theorem tensor_quasi {X Y Z T : Flat} (f : X ⟶ Y) (g : Z ⟶ T)
    (hf : QuasiIso f.hom) (hg : QuasiIso g.hom) : QuasiIso (f ⊗ₘ g).hom := by
  change QuasiIso (f.hom ⊗ₘ g.hom)
  rw [tensorHom_def]
  have : QuasiIso (f.hom ▷ Z.obj) :=
    StacksDraft.TorAmplitude.quasiIso_tensorRight_map Z.property f.hom
  have : QuasiIso (Y.obj ◁ g.hom) :=
    StacksDraft.TorAmplitude.quasiIso_tensorLeft_map Y.obj Y.property g.hom
  infer_instance

/-- Exactly the componentwise quasi-isomorphisms in an arity. -/
@[expose] def tupleQuasiIso (R : Type) [CommRing R] (m : FinPointed.{1}) :
    MorphismProperty (Fin m.len → (flatCochains R).FullSubcategory) :=
  fun _ _ f ↦ ∀ i, QuasiIso (f i).hom

/-- Every tensor pushforward is relative for the componentwise markings. -/
theorem tensorTransport_quasiIso (u : m ⟶ n) {X Y : Fin m.len → Flat}
    (f : X ⟶ Y) (hf : tupleQuasiIso R m f) :
    tupleQuasiIso R n ((tensorTransport R u).map f) := by
  intro j
  change QuasiIso (listTensorMap f (u.fiber j)).hom
  induction u.fiber j with
  | nil =>
    rw [listTensorMap_nil]
    exact inferInstanceAs (QuasiIso (𝟙 (𝟙_ Flat).obj))
  | cons i l ih =>
    rw [listTensorMap_cons]
    exact tensor_quasi _ _ (hf i) ih

end Transport

/-- Mark only maps of tuples over identities, with every component a quasi-isomorphism. -/
@[expose] def operatorMarking : Set ((nerve (KFlatOp R)) _⦋1⦌) :=
  {w | ∃ (m : FinPointed.{1}) (X Y : Fin m.len → Flat) (f : X ⟶ Y),
    tupleQuasiIso R m f ∧ (nerve.edgeMk ((ι Flat m).map f)).edge = w}

/-- The arity of a marked edge is literally an identity. -/
theorem marked_degenerate (w : (nerve (KFlatOp R)) _⦋1⦌) (hw : w ∈ operatorMarking R) :
    (nerveMap.{1,1} (arity R)).app _ w ∈ (nerve FinPointed.{1}).degenerate 1 := by
  obtain ⟨m, X, Y, f, _, rfl⟩ := hw
  rw [nerve.edgeMk_edge, nerveMap_app_mk₁ (arity R)]
  change (nerve.edgeMk (𝟙 m)).edge ∈ _
  rw [nerve.edgeMk_id]
  exact σ_mem_degenerate _ 0 _

open MonoidalClosed CartesianMonoidalCategory

section Comparisons

variable {A B C : SSet.{1}}

/-- Equivalence in the functor quasicategory, for the comparison arguments below. -/
private def Related (f g : A ⟶ B) : Prop :=
  Nonempty (SSet.HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm f) ≅
    SSet.HomotopyCategory.mk ((ihomObj₀Equiv _ _).symm g))

private theorem Related.of_edge [Quasicategory B] {f g : A ⟶ B}
    (e : Edge ((ihomObj₀Equiv _ _).symm f) ((ihomObj₀Equiv _ _).symm g))
    (he : e.IsEquivalence) : Related f g :=
  SSet.HomotopyCategory.nonempty_iso_mk_iff.mpr ⟨e, he⟩

private theorem Related.edge [Quasicategory B] {f g : A ⟶ B} (h : Related f g) :
    ∃ e : Edge ((ihomObj₀Equiv _ _).symm f) ((ihomObj₀Equiv _ _).symm g),
      e.IsEquivalence :=
  SSet.HomotopyCategory.nonempty_iso_mk_iff.mp h

private theorem Related.trans {f g k : A ⟶ B} (h : Related f g) (h' : Related g k) :
    Related f k := ⟨h.some ≪≫ h'.some⟩

private theorem Related.pre {f g : A ⟶ B} (h : Related f g) (k : C ⟶ A) :
    Related (k ≫ f) (k ≫ g) := by
  have i := (mapHomotopyCategory ((MonoidalClosed.pre k).app B)).mapIso h.some
  simp only [mapHomotopyCategory_obj_mk, pre_app_app_ihomObj₀Equiv_symm] at i
  exact ⟨i⟩

private theorem Related.post {f g : A ⟶ B} (h : Related f g) (k : B ⟶ C) :
    Related (f ≫ k) (g ≫ k) := by
  have i := (mapHomotopyCategory ((ihom A).map k)).mapIso h.some
  have hv (l : A ⟶ B) : ((ihom A).map k).app _ ((ihomObj₀Equiv _ _).symm l) =
      (ihomObj₀Equiv _ _).symm (l ≫ k) :=
    (Equiv.eq_symm_apply _).2 (by simp)
  simp only [mapHomotopyCategory_obj_mk, hv] at i
  exact ⟨i⟩

private theorem categorical_of_inverse [Quasicategory A] [Quasicategory B]
    (f : A ⟶ B) (g : B ⟶ A) (h : Related (f ≫ g) (𝟙 A)) (h' : Related (g ≫ f) (𝟙 B)) :
    QCat.IsCategoricalEquivalence (X := ⟨A, inferInstance⟩) (Y := ⟨B, inferInstance⟩)
      (ObjectProperty.homMk f) := by
  let F : (⟨A, inferInstance⟩ : QCat) ⟶ ⟨B, inferInstance⟩ := ObjectProperty.homMk f
  let G : (⟨B, inferInstance⟩ : QCat) ⟶ ⟨A, inferInstance⟩ := ObjectProperty.homMk g
  obtain ⟨a, ha⟩ := h.edge
  obtain ⟨b, hb⟩ := h'.edge
  have i := QCat.nonempty_iso_of_isEquivalence (f := F ≫ G) (g := 𝟙 _) (α := a) ha
  have j := QCat.nonempty_iso_of_isEquivalence (f := G ≫ F) (g := 𝟙 _) (α := b) hb
  exact (QCat.isCategoricalEquivalence_iff_exists_equivalence _).2
    ⟨.mkOfAdjointifyCounit i.some.symm j.some, rfl⟩

private theorem related_of_cylinder [Quasicategory B] {f g : A ⟶ B}
    (H : A ⊗ Δ[1] ⟶ B) (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = g)
    (he : ∀ x : A _⦋0⦌, (Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const x) (𝟙 Δ[1]) ≫ H))).IsEquivalence) : Related f g := by
  let e : Edge ((ihomObj₀Equiv _ _).symm f) ((ihomObj₀Equiv _ _).symm g) :=
    Edge.mk (SSet.yonedaEquiv (curry H))
      (SSet.yonedaEquiv.symm.injective (by
        rw [yonedaEquiv_symm_δ_yonedaEquiv_curry, yonedaEquiv_symm_ihomObj₀Equiv_symm,
          whiskerLeft_stdSimplex_δ_one, Category.assoc, h₀]))
      (SSet.yonedaEquiv.symm.injective (by
        rw [yonedaEquiv_symm_δ_yonedaEquiv_curry, yonedaEquiv_symm_ihomObj₀Equiv_symm,
          whiskerLeft_stdSimplex_δ_zero, Category.assoc, h₁]))
  refine Related.of_edge e ((Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt e).2
    fun x ↦ ?_)
  apply (Edge.isEquivalence_iff_of_edge_eq (e' := Edge.mk' _ ) _).2 (he x)
  change (evalAt x B).app _ (SSet.yonedaEquiv (curry H)) = _
  rw [← SSet.yonedaEquiv_comp, curry_evalAt, Edge.mk'_edge]

private theorem related_full [Quasicategory B] (P : B _⦋0⦌ → Prop)
    (f g : A ⟶ (B.fullEnhancedSubcategory P : SSet))
    (h : Related (f ≫ (B.fullEnhancedSubcategory P).ι)
      (g ≫ (B.fullEnhancedSubcategory P).ι)) : Related f g := by
  let D := B.fullEnhancedSubcategory P
  obtain ⟨e, he⟩ := h.edge
  let H := uncurry (SSet.yonedaEquiv.symm e.edge)
  have h₀ : ι₀ ≫ H = f ≫ D.ι := by
    rw [← fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_one, Category.assoc,
      whiskerLeft_δ_uncurry_yonedaEquiv_symm, e.src_eq, Equiv.apply_symm_apply,
      ← fstStdSimplexZeroIso_hom, Iso.inv_hom_id_assoc]
  have h₁ : ι₁ ≫ H = g ≫ D.ι := by
    rw [← fstStdSimplexZeroIso_inv_whiskerLeft_stdSimplex_δ_zero, Category.assoc,
      whiskerLeft_δ_uncurry_yonedaEquiv_symm, e.tgt_eq, Equiv.apply_symm_apply,
      ← fstStdSimplexZeroIso_hom, Iso.inv_hom_id_assoc]
  have hD : Subcomplex.range H ≤ D := by
    apply (range_le_fullEnhancedSubcategory_iff _ _).2
    rintro ⟨x, t⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · change P ((ι₀ ≫ H).app _ x)
      rw [h₀]
      exact (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (f.app _ x).property
    · change P ((ι₁ ≫ H).app _ x)
      rw [h₁]
      exact (mem_fullEnhancedSubcategory_obj_zero_iff _ _).1 (g.app _ x).property
  let K := Subcomplex.lift H hD
  have hK : K ≫ D.ι = H := rfl
  refine related_of_cylinder K ((cancel_mono D.ι).mp (by rw [Category.assoc, hK, h₀]))
    ((cancel_mono D.ι).mp (by rw [Category.assoc, hK, h₁])) fun x ↦ ?_
  apply (Edge.isEquivalence_map_fullEnhancedSubcategory_ι_iff P _).mp
  apply (Edge.isEquivalence_iff_of_edge_eq (e' := e.map (evalAt x B)) _).2 (he.map _)
  rw [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc, hK,
    Edge.map_edge]
  dsimp only [H]
  rw [← curry_evalAt, curry_uncurry, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- Restrict a localization to its actual image on vertices. The two-sided
inverse comes from the universal property and fullness on cylinders. -/
private theorem restrict_vertices {W : Set (A _⦋1⦌)} [Quasicategory B]
    (L : A ⟶ B) (h : SSet.IsLocalization L W) :
    ∃ (D : B.Subcomplex) (K : A ⟶ D), InnerFibration D.ι ∧
      SSet.IsLocalization K W ∧ K ≫ D.ι = L ∧ Function.Surjective (K.app (.op ⦋0⦌)) := by
  let P : B _⦋0⦌ → Prop := fun y ↦ ∃ x, L.app (.op ⦋0⦌) x = y
  let D := B.fullEnhancedSubcategory P
  let K := Subcomplex.lift L ((range_le_fullEnhancedSubcategory_iff P L).mpr
    (fun x ↦ ⟨x, rfl⟩))
  have hk : K ≫ D.ι = L := rfl
  refine ⟨D, K, inferInstance, ?_, hk, ?_⟩
  · have hinv (w) (hw : w ∈ W) : ((Edge.mk' w).map K).IsEquivalence := by
      apply (Edge.isEquivalence_map_fullEnhancedSubcategory_ι_iff P _).mp
      exact h.isEquivalence_map w hw
    obtain ⟨G, a, ha⟩ := h.exists_factorization_up_to_equivalence K hinv
    have hg : Related (G ≫ D.ι) (𝟙 B) := by
      apply (h.nonempty_iso_comp_iff _ _).mp
      rw [← Category.assoc, Category.comp_id]
      exact (Related.of_edge a ha).post _
    have hd : Related (D.ι ≫ G) (𝟙 (D : SSet)) := by
      apply related_full P
      simpa only [Category.assoc, Category.comp_id, Category.id_comp] using hg.pre D.ι
    exact (SSet.IsLocalization.comp_iff (categorical_of_inverse D.ι G hd hg)).mp
      (by rw [hk]; exact h)
  · intro y
    obtain ⟨x, hx⟩ := (mem_fullEnhancedSubcategory_obj_zero_iff P _).mp y.property
    exact ⟨x, Subtype.ext hx⟩

end Comparisons

section Localization

private theorem relative_exists :
    ∃ (D : SSet.{1}) (L : nerve (KFlatOp R) ⟶ D) (p : D ⟶ nerve FinPointed.{1}),
      InnerFibration p ∧ SSet.IsLocalization L (operatorMarking R) ∧
        L ≫ p = nerveMap.{1,1} (arity R) ∧ Function.Surjective (L.app (.op ⦋0⦌)) := by
  obtain ⟨B, F, p, hp, hf, he⟩ :=
    exists_isLocalization_innerFibration_of_degenerate _ _ (marked_degenerate R)
  have := quasicategory_of_innerFibration p
  obtain ⟨D, K, hi, hk, h, hs⟩ := restrict_vertices F hf
  exact ⟨D, K, D.ι ≫ p, ⟨innerFibrations.comp_mem _ _ hi.mem hp.mem⟩, hk,
    by rw [← Category.assoc, h, he], hs⟩

/-- The total quasicategory localized at the vertical componentwise quasi-isomorphisms. -/
def derivedOp : SSet.{1} := (relative_exists R).choose

/-- Localization of the entire operator nerve, including all strings of operations. -/
def localizeOp : nerve (KFlatOp R) ⟶ derivedOp R :=
  (relative_exists R).choose_spec.choose

/-- The projection has unchanged base, even on higher simplices. -/
def derivedArity : derivedOp R ⟶ nerve FinPointed.{1} :=
  (relative_exists R).choose_spec.choose_spec.choose

instance derivedArityInner : InnerFibration (derivedArity R) :=
  (relative_exists R).choose_spec.choose_spec.choose_spec.1

instance derivedOpQuasicategory : Quasicategory (derivedOp R) :=
  quasicategory_of_innerFibration (derivedArity R)

theorem localizeOp_isLocalization :
    SSet.IsLocalization (localizeOp R) (operatorMarking R) :=
  (relative_exists R).choose_spec.choose_spec.choose_spec.2.1

theorem localizeOp_over : localizeOp R ≫ derivedArity R = nerveMap.{1,1} (arity R) :=
  (relative_exists R).choose_spec.choose_spec.choose_spec.2.2.1

/-- The chosen model needs no extra objects for formal inverses. -/
theorem localizeOp_surjective : Function.Surjective ((localizeOp R).app (.op ⦋0⦌)) :=
  (relative_exists R).choose_spec.choose_spec.choose_spec.2.2.2

/-- The comparison on strict fibres, with source identified with the nerve of tuples. -/
@[expose] def onTuples (n : FinPointed.{1}) :
    nerve (Fin n.len → Flat) ⟶ fiber (derivedArity R) n.vertex :=
  (nerveFiberIso Flat n).hom ≫ fiber.map (localizeOp R) (localizeOp_over R) n.vertex

/-- The actual map from the nerve of K-flat complexes into the singleton fibre. -/
@[expose] def onSingleton :
    nerve Flat ⟶ fiber (derivedArity R) (FinPointed.mk 1).vertex :=
  (nerveFiberOneIso Flat).inv ≫
    fiber.map (localizeOp R) (localizeOp_over R) (FinPointed.mk 1).vertex

end Localization

/-- The missing preservation property concerns specified ordinary tensor lifts,
one per tuple and pointed map. It does not quantify over arbitrary localized edges. -/
@[expose] def PreservesTensorLifts : Prop :=
  ∀ (X : CategoryOfOperators.{1} Flat) (n : FinPointed.{1}) (u : X.base ⟶ n),
    ((nerve.edgeMk (X.toPushforward u)).map (localizeOp R)).IsCoCartesian (derivedArity R)

/-- With the chosen vertex-surjective model it suffices to check the images
of the ordinary tensor arrows to obtain all coCartesian lifts. -/
theorem derivedArity_coCartesian (h : PreservesTensorLifts R) :
    CoCartesianFibration (derivedArity R) where
  exists_isCoCartesian_lift {x t} e := by
    obtain ⟨z, rfl⟩ := localizeOp_surjective R x
    obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective z
    obtain ⟨n, rfl⟩ := nerveEquiv.symm.surjective t
    have hx : (derivedArity R).app (.op ⦋0⦌) ((localizeOp R).app (.op ⦋0⦌) (nerveEquiv.symm X)) =
        nerveEquiv.symm ((arity R).obj X) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app (localizeOp_over R) (.op ⦋0⦌))
        (nerveEquiv.symm X)).trans (nerveMap_app_nerveEquiv_symm (arity R) X)
    obtain ⟨u, hu⟩ := nerve.edgeMk_surjective (e.ofEq hx rfl)
    change CategoryOfOperators.{1} Flat at X
    refine ⟨_, (nerve.edgeMk (X.toPushforward u)).map (localizeOp R), h X n u, ?_⟩
    change (localizeOp R ≫ derivedArity R).app (.op ⦋1⦌) (nerve.edgeMk (X.toPushforward u)).edge = e.edge
    rw [localizeOp_over, nerve.edgeMk_edge, nerveMap_app_mk₁]
    exact congrArg Edge.edge hu

open Masullo.ADII.Affine.DerivedPilot (marking)

section Fibre

private theorem inverse_triangles {B : SSet.{1}} [B.IsStrictSegal]
    {b : B _⦋0⦌} (I : (Edge.id b).InvStruct) :
    I.homInvId.simplex = B.σ 0 (B.σ 0 b) ∧ I.invHomId.simplex = B.σ 0 (B.σ 0 b) := by
  have hi := (Edge.CompStruct.idComp I.inv).eq_of_isStrictSegal I.homInvId
  have hh := congrArg Edge.edge hi
  let h := Edge.CompStruct.idCompId b
  rw [← Edge.CompStruct.idCompId_simplex]
  exact ⟨IsStrictSegal.ext_of_δ_zero_of_δ_last (n := 0)
    (I.homInvId.d₀.trans (hh.trans h.d₀.symm)) (I.homInvId.d₂.trans h.d₂.symm),
    IsStrictSegal.ext_of_δ_zero_of_δ_last (n := 0)
      (I.invHomId.d₀.trans h.d₀.symm) (I.invHomId.d₂.trans (hh.trans h.d₂.symm))⟩

/-- Over a strict Segal base, equivalences over identities have both inverse
triangles in the strict fibre. Used for tuples and for diagrams of sections. -/
theorem fibre_reflects {X B : SSet.{1}} [B.IsStrictSegal] {p : X ⟶ B}
    {b : B _⦋0⦌} {x y : (fiber p b : SSet) _⦋0⦌} (e : Edge x y)
    (h : (e.map (fiber p b).ι).IsEquivalence) : e.IsEquivalence := by
  let I := h.invStruct
  have he : ((e.map (fiber p b).ι).map p).edge = (Edge.id b).edge := by
    change ((fiber p b).ι ≫ p).app _ e.edge = _
    rw [fiber.ι_comp, const_app_one]
  have hI := inverse_triangles ((I.map p).ofEq he)
  have hm (z : X _⦋2⦌) (hz : p.app _ z = B.σ 0 (B.σ 0 b)) : z ∈ (fiber p b).obj _ :=
    mem_fiber_of_app_eq_map p b z (SimplexCategory.σ 0 ≫ SimplexCategory.σ 0) (by
      rw [hz, op_comp, Functor.map_comp_apply]
      rfl)
  exact e.isEquivalence_of_invStruct_map_ι I (hm _ hI.1) (hm _ hI.2)

/-- The tuple comparison already inverts all marked edges in the strict
fibre itself. Universality of this map is a separate question. -/
theorem onTuples_inverts (n : FinPointed.{1})
    (w : (nerve (Fin n.len → Flat)) _⦋1⦌) (hw : w ∈ marking (tupleQuasiIso R n)) :
    ((Edge.mk' w).map (onTuples R n)).IsEquivalence := by
  obtain ⟨X, Y, f, hf, rfl⟩ := hw
  apply fibre_reflects
  refine (Edge.isEquivalence_iff_of_edge_eq
    (e' := (Edge.mk' (nerve.edgeMk ((ι Flat n).map f)).edge).map (localizeOp R)) ?_).2
      ((localizeOp_isLocalization R).isEquivalence_map _ ⟨n, X, Y, f, hf, rfl⟩)
  change (onTuples R n ≫ (fiber (derivedArity R) n.vertex).ι).app (.op ⦋1⦌)
    (nerve.edgeMk f).edge = _
  erw [onTuples, Category.assoc, fiber.map_ι, NatTrans.comp_app_apply, NatTrans.comp_app_apply]
  apply congrArg ((localizeOp R).app (.op ⦋1⦌))
  exact (nerveFiberIso_hom_app_coe Flat n (.op ⦋1⦌) (nerve.edgeMk f).edge).trans
    (ComposableArrows.mk₁_hom ((nerve.edgeMk f).edge ⋙ ι Flat n)).symm

end Fibre

section ResolutionComparison

variable {C D : Type 1} [Category.{0} C] [Category.{0} D]
variable {A B : SSet.{1}} [Quasicategory A] [Quasicategory B]

private theorem related_natural (V : MorphismProperty D)
    {p : nerve D ⟶ B} (hp : SSet.IsLocalization p (marking V))
    {F G : C ⥤ D} (a : F ⟶ G) (ha : ∀ X, V (a.app X)) :
    Related (nerveMap F ≫ p) (nerveMap G ≫ p) := by
  let H := a.nerveHomotopy
  refine related_of_cylinder (H.h ≫ p) (by rw [← Category.assoc, H.h₀])
    (by rw [← Category.assoc, H.h₁]) fun x ↦ ?_
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
  erw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_lift_const_id (X := nerve C) (nerveEquiv.symm X),
    NatTrans.comp_app_apply, NatTrans.nerveHomotopy_h_app_verticalEdge a X]
  refine (Edge.isEquivalence_iff_of_edge_eq
    (e' := (Edge.mk' (nerve.edgeMk (a.app X)).edge).map p) ?_).mpr
    (hp.isEquivalence_map _ ⟨_, _, _, ha X, rfl⟩)
  rfl

private theorem factor_relative (W : MorphismProperty C) (V : MorphismProperty D)
    {i : nerve C ⟶ A} {p : nerve D ⟶ B} (hi : SSet.IsLocalization i (marking W))
    (hp : SSet.IsLocalization p (marking V))
    (F : C ⥤ D) (hf : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → V (F.map f)) :
    ∃ g : A ⟶ B, Related (i ≫ g) (nerveMap F ≫ p) := by
  have h (w) (hw : w ∈ marking W) : ((Edge.mk' w).map (nerveMap F ≫ p)).IsEquivalence := by
    obtain ⟨X, Y, f, hf', rfl⟩ := hw
    refine (Edge.isEquivalence_iff_of_edge_eq
      (e' := (Edge.mk' (nerve.edgeMk (F.map f)).edge).map p) ?_).mpr
      (hp.isEquivalence_map _ ⟨_, _, _, hf f hf', rfl⟩)
    rw [Edge.map_edge, Edge.mk'_edge, NatTrans.comp_app_apply, nerve.edgeMk_edge,
      nerveMap_app_mk₁, Edge.map_edge, Edge.mk'_edge, nerve.edgeMk_edge]
  obtain ⟨g, e, he⟩ := hi.exists_factorization_up_to_equivalence _ h
  exact ⟨g, Related.of_edge e he⟩

private theorem inverse_relative (W : MorphismProperty C)
    {i : nerve C ⟶ A} (hi : SSet.IsLocalization i (marking W))
    {p : nerve D ⟶ B} {F : C ⥤ D} {G : D ⥤ C}
    {g : A ⟶ B} {k : B ⟶ A}
    (hg : Related (i ≫ g) (nerveMap F ≫ p)) (hk : Related (p ≫ k) (nerveMap G ≫ i))
    (a : F ⋙ G ⟶ 𝟭 _) (ha : ∀ X, W (a.app X)) : Related (g ≫ k) (𝟙 A) := by
  apply (hi.nonempty_iso_comp_iff _ _).mp
  rw [← Category.assoc, Category.comp_id]
  apply (hg.post k).trans
  rw [Category.assoc]
  apply (hk.pre (nerveMap F)).trans
  exact related_natural W hi a ha

/-- A functor with a relative inverse and natural weak equivalences in both
directions induces a localization by restricting the original projection. -/
private theorem restrict_resolution (W : MorphismProperty C) (V : MorphismProperty D)
    {p : nerve D ⟶ B} (hp : SSet.IsLocalization p (marking V))
    (F : C ⥤ D) (G : D ⥤ C)
    (hf : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → V (F.map f))
    (hg : ∀ ⦃X Y : D⦄ (f : X ⟶ Y), V f → W (G.map f))
    (a : F ⋙ G ⟶ 𝟭 _) (ha : ∀ X, W (a.app X))
    (b : G ⋙ F ⟶ 𝟭 _) (hb : ∀ X, V (b.app X)) :
    SSet.IsLocalization (nerveMap F ≫ p) (marking W) := by
  obtain ⟨L, i, hL, hi⟩ := exists_isLocalization _ (marking W)
  obtain ⟨g, u⟩ := factor_relative W V hi hp F hf
  obtain ⟨k, v⟩ := factor_relative V W hp hi G hg
  have he := categorical_of_inverse g k (inverse_relative W hi u v a ha)
    (inverse_relative V hp v u b hb)
  obtain ⟨e, he'⟩ := u.edge
  exact ((SSet.IsLocalization.comp_iff he).mpr hi).of_isEquivalence e he'

end ResolutionComparison

/-- Tensor transport exists between independently localized tuple categories,
without assumptions on the fibres of the total localization. The comparison
is an equivalence of diagrams on the entire original tuple nerve. -/
theorem tensorTransport_descends {m n : FinPointed.{1}} (u : m ⟶ n)
    {A B : SSet.{1}} [Quasicategory A] [Quasicategory B]
    (a : nerve (Fin m.len → Flat) ⟶ A) (b : nerve (Fin n.len → Flat) ⟶ B)
    (ha : SSet.IsLocalization a (marking (tupleQuasiIso R m)))
    (hb : SSet.IsLocalization b (marking (tupleQuasiIso R n))) :
    ∃ F : A ⟶ B, ∃ e : Edge ((ihomObj₀Equiv _ _).symm (a ≫ F))
        ((ihomObj₀Equiv _ _).symm (nerveMap (tensorTransport R u) ≫ b)), e.IsEquivalence := by
  obtain ⟨F, hF⟩ := factor_relative _ _ ha hb (tensorTransport R u)
    (fun _ _ f hf ↦ tensorTransport_quasiIso u f hf)
  exact ⟨F, hF.edge⟩

section FlatResolution
variable {R}
open CategoryTheory.Limits HomologicalComplex

-- The ladder in DerivedMonoidalBridge_BaseChange is private. Here its target
-- is the full subcategory, and we retain the augmentation on that subcategory.
local notation "M" => (ModuleCat R : Type 1)
local notation "J" => (CochainComplex (ModuleCat R : Type 1) ℤ)
local notation "D" => (J ⥤ M)
private def tautological (R : Type) [CommRing R] :
    CochainComplex (CochainComplex (ModuleCat.{0} R) ℤ ⥤ ModuleCat.{0} R) ℤ where
  X n := eval _ _ n
  d i j := dNatTrans _ _ i j
  shape i j h := NatTrans.ext (funext fun U => U.shape i j h)
  d_comp_d' i j k _ _ := NatTrans.ext (funext fun U => U.d_comp_d i j k)

private def pointwise : ObjectProperty D := fun X ↦ ∀ j, Projective (X.obj j)

private theorem cover (X : D) : ∃ (Y : D) (_ : pointwise Y) (p : Y ⟶ X), Epi p := by
  let P := X ⋙ forget M ⋙ ModuleCat.free R
  let ε : P ⟶ X := Functor.whiskerLeft X (ModuleCat.adj R).counit
  have : ∀ U, Epi (ε.app U) := fun U ↦ (ModuleCat.adj R).counit_epi_of_R_faithful (X.obj U)
  refine ⟨P, fun j ↦ ?_, ε, NatTrans.epi_of_epi_app _⟩
  change Projective (ModuleCat.of R (X.obj j →₀ R))
  infer_instance

private theorem stable (X Y : D) (h : pointwise X) (k : pointwise Y) : pointwise (X ⊞ Y) := by
  intro j
  have := h j
  have := k j
  have := preservesBinaryBiproducts_of_preservesBinaryProducts ((evaluation J M).obj j)
  apply Projective.of_iso (((evaluation J M).obj j).mapBiprod X Y).symm
  exact inferInstanceAs (Projective (X.obj j ⊞ Y.obj j))

private theorem flat_resolution (R : Type) [CommRing R] :
    ∃ (F : CochainComplex (ModuleCat.{0} R) ℤ ⥤ CochainComplex (ModuleCat.{0} R) ℤ)
      (a : F ⟶ 𝟭 _), (∀ K, QuasiIso (a.app K)) ∧ ∀ K, (F.obj K).KFlat := by
  let K := tautological R
  have : (pointwise (R := R)).ContainsZero :=
    ⟨_, isZero_zero _, fun j ↦ ((evaluation _ (ModuleCat.{0} R)).obj j |>.map_isZero (isZero_zero _)).projective⟩
  obtain ⟨B,f,g,hf,-,hb,hp,-,hg⟩ :=
    CochainComplex.exists_sequence_quasiIso_truncLE pointwise stable cover K
  let L := Functor.ofSequence g
  let s : Cocone L := Cocone.mk K
    (NatTrans.ofSequence (fun n => f n ≫ K.ιTruncLE n) (fun n => by
      rw [Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map]
      exact (hg n).trans (Category.comp_id _).symm))
  let a := colimit.desc L s
  have ha : QuasiIso a :=
    StacksDraft.UnboundedLeftDerivedFunctor.quasiIso_of_isColimit_of_quasiIso_truncLE
      f hf (colimit.isColimit L) a (fun n ↦ colimit.ι_desc s n)
  refine ⟨(complexOfFunctorsToFunctorToComplex.obj (colimit L)),
    complexOfFunctorsToFunctorToComplex.map a, (quasiIso_iff_evaluation a).mp ha, fun X ↦ ?_⟩
  let E := ((evaluation _ (ModuleCat.{0} R)).obj X).mapHomologicalComplex (ComplexShape.up ℤ)
  refine CochainComplex.KFlat.of_iso (preservesColimitIso E L).symm
    (CochainComplex.KFlat.kFlat_colimit (L ⋙ E) (fun n ↦ ?_))
  have : (B n).IsStrictlyLE (n : ℤ) := hb n
  have : CochainComplex.IsStrictlyLE (E.obj (B n)) (n : ℤ) := by dsimp only [E]; infer_instance
  have (i : ℤ) : Module.Flat R ((E.obj (B n)).X i) := by
    have : Projective (((B n).X i).obj X) := hp n i X
    exact (Module.Flat.of_projective : Module.Flat R (((B n).X i).obj X))
  exact CochainComplex.KFlat.kFlat_of_flat (E.obj (B n)) n

end FlatResolution

/-- The marking for the singleton model. -/
@[expose] def flatQuasiIso : MorphismProperty Flat := fun _ _ f ↦ QuasiIso f.hom

/-- Functorial K-flat replacement of underlying cochains, with no multiplicative
structure presumed on the replacement. -/
def flatReplacement : Ch ⥤ Flat :=
  (flatCochains R).lift (flat_resolution R).choose
    (flat_resolution R).choose_spec.choose_spec.2

/-- The natural augmentation of the replacement. -/
def flatAugmentation : flatReplacement R ⋙ (flatCochains R).ι ⟶ 𝟭 Ch :=
  (flat_resolution R).choose_spec.choose

theorem flatAugmentation_quasiIso (X : Ch) : QuasiIso ((flatAugmentation R).app X) :=
  (flat_resolution R).choose_spec.choose_spec.1 X

theorem flatReplacement_quasiIso {X Y : Ch} (f : X ⟶ Y) (hf : QuasiIso f) :
    flatQuasiIso R ((flatReplacement R).map f) := by
  let a := flatAugmentation R
  have : QuasiIso (a.app Y) := flatAugmentation_quasiIso R Y
  have : QuasiIso (a.app X) := flatAugmentation_quasiIso R X
  change QuasiIso ((flatReplacement R ⋙ (flatCochains R).ι).map f)
  rw [← quasiIso_iff_comp_right _ (a.app Y), a.naturality]
  exact quasiIso_comp (a.app X) f

/-- Restricting a localization of all cochains to the K-flat subcategory
still has the full quasicategorical universal property. -/
theorem flat_isLocalization {B : SSet.{1}} [Quasicategory B] (p : nerve Ch ⟶ B)
    (hp : SSet.IsLocalization p (marking (HomologicalComplex.quasiIso
      (ModuleCat R : Type 1) (ComplexShape.up ℤ)))) :
    SSet.IsLocalization (nerveMap (flatCochains R).ι ≫ p) (marking (flatQuasiIso R)) := by
  let F := (flatCochains R).ι
  let G := flatReplacement R
  let a := flatAugmentation R
  let b : F ⋙ G ⟶ 𝟭 _ :=
    { app X := ObjectProperty.homMk (a.app X.obj)
      naturality X Y f := ObjectProperty.hom_ext _ (a.naturality f.hom) }
  exact restrict_resolution _ _ hp F G (fun _ _ _ h ↦ h)
    (fun _ _ f h ↦ flatReplacement_quasiIso R f h) b
    (fun X ↦ flatAugmentation_quasiIso R X.obj) a (flatAugmentation_quasiIso R)

section Singleton

private def diagonalOne : Flat ⥤ (Fin 1 → Flat) where
  obj X _ := X
  map f _ := f

private theorem diagonalOne_eq :
    nerveMap (diagonalOne R) ≫ onTuples R (FinPointed.mk 1) = onSingleton R := by
  have h : nerveMap (diagonalOne R) ≫ (nerveFiberIso Flat (FinPointed.mk 1)).hom =
      (nerveFiberOneIso Flat).inv := by
    rw [← cancel_mono (nerveFiberOneIso Flat).hom, Iso.inv_hom_id, nerveFiberOneIso_hom,
      Category.assoc, nerveFiberIso_hom_eval]
    rfl
  erw [onTuples, ← Category.assoc, h]
  rfl

/-- The singleton comparison inverts quasi-isomorphisms even before one
knows the universal property of the fibre. -/
theorem onSingleton_inverts (w : (nerve Flat) _⦋1⦌)
    (hw : w ∈ marking (flatQuasiIso R)) :
    ((Edge.mk' w).map (onSingleton R)).IsEquivalence := by
  obtain ⟨X, Y, f, hf, rfl⟩ := hw
  rw [← diagonalOne_eq]
  refine (Edge.isEquivalence_iff_of_edge_eq ?_).mpr
    (onTuples_inverts R (FinPointed.mk 1) (nerve.edgeMk ((diagonalOne R).map f)).edge
      ⟨_, _, _, fun _ ↦ hf, rfl⟩)
  rw [Edge.map_edge, Edge.mk'_edge, NatTrans.comp_app_apply, nerve.edgeMk_edge,
    nerveMap_app_mk₁, Edge.map_edge, Edge.mk'_edge, nerve.edgeMk_edge]

/-- The fibre theorem at arity one also holds in the single-complex
coordinates of the additive pilot. -/
theorem onSingleton_isLocalization
    (h : SSet.IsLocalization (onTuples R (FinPointed.mk 1))
      (marking (tupleQuasiIso R (FinPointed.mk 1)))) :
    SSet.IsLocalization (onSingleton R) (marking (flatQuasiIso R)) := by
  let G := CategoryTheory.Pi.eval (fun _ : Fin 1 ↦ Flat) 0
  let a : diagonalOne R ⋙ G ⟶ 𝟭 _ := 𝟙 (𝟭 _)
  let b : G ⋙ diagonalOne R ⟶ 𝟭 _ :=
    { app X i := eqToHom (congrArg X (Subsingleton.elim 0 i))
      naturality X Y f := by
        funext i
        obtain rfl : i = 0 := Subsingleton.elim _ _
        change f 0 ≫ eqToHom _ = eqToHom _ ≫ f 0
        simp }
  rw [← diagonalOne_eq]
  refine restrict_resolution _ _ h (diagonalOne R) G (fun _ _ _ hf _ ↦ hf)
    (fun _ _ _ hf ↦ hf 0) a (fun X ↦ ?_) b (fun X i ↦ ?_)
  · exact inferInstanceAs (QuasiIso (𝟙 X.obj))
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact inferInstanceAs (QuasiIso (𝟙 (X 0).obj))

end Singleton


section Pilot

open Masullo.ADII Masullo.ADII.Affine.DerivedPilot
local notation "Base" => AdicCompletion (Ideal.span (Set.singleton h)) (Polynomial ℤ)

/-- Over the completed base, the K-flat singleton model presents precisely
the existing additive derived quasicategory, without a fibre hypothesis. -/
theorem pilot_flat_isLocalization :
    SSet.IsLocalization (nerveMap (flatCochains Base).ι ≫ project)
      (marking (flatQuasiIso Base)) :=
  flat_isLocalization Base project project_isLocalization

/-- The comparison, including an equivalence on the original diagram of
complexes, conditional only on the localized singleton fibre theorem. -/
theorem singleton_pilot
    (hl : SSet.IsLocalization (onSingleton Base) (marking (flatQuasiIso Base))) :
    ∃ g : (fiber (derivedArity Base) (FinPointed.mk 1).vertex : SSet) ⟶ derived,
      QCat.IsCategoricalEquivalence
        (X := ⟨fiber (derivedArity Base) (FinPointed.mk 1).vertex, inferInstance⟩)
        (Y := ⟨derived, inferInstance⟩) (ObjectProperty.homMk g) ∧
      ∃ e : Edge ((ihomObj₀Equiv _ _).symm (onSingleton Base ≫ g))
        ((ihomObj₀Equiv _ _).symm (nerveMap (flatCochains Base).ι ≫ project)),
        e.IsEquivalence :=
  hl.exists_isCategoricalEquivalence pilot_flat_isLocalization

end Pilot

section Powers
open CategoryTheory.Limits

variable {A B D K : SSet.{1}}

private theorem Related.curry_map [Quasicategory D] {f g : K ⊗ A ⟶ D} (h : Related f g) :
    Related (curry f) (curry g) := by
  obtain ⟨a, ha⟩ := h.edge
  let H := ihomEdgeEquiv f g a
  have hi (z : (K ⊗ A) _⦋0⦌) :
      (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ H.h))).IsEquivalence := by
    have h' := ha.map (evalAt z D)
    rw [← (ihomEdgeEquiv f g).symm_apply_apply a] at h'
    exact (Edge.isEquivalence_iff_of_edge_eq
      (e' := Edge.mk' _) (ihomEdgeEquiv_symm_map_evalAt_edge _ H z)).mp h'
  refine related_of_cylinder (curry ((α_ K A Δ[1]).inv ≫ H.h)) ?_ ?_ ?_
  · rw [← curry_natural_left, ← Category.assoc]
    have hu : K ◁ (ι₀ : A ⟶ A ⊗ Δ[1]) ≫ (α_ K A Δ[1]).inv = ι₀ := by
      apply NatTrans.ext
      funext n
      rfl
    rw [hu, H.h₀]
  · rw [← curry_natural_left, ← Category.assoc]
    have hu : K ◁ (ι₁ : A ⟶ A ⊗ Δ[1]) ≫ (α_ K A Δ[1]).inv = ι₁ := by
      apply NatTrans.ext
      funext n
      rfl
    rw [hu, H.h₁]
  · intro x
    refine (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).mpr fun y ↦ ?_
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).mpr (hi (y,x))
    rw [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, Category.assoc, curry_evalAt]
    rfl

private theorem Related.uncurry_map [Quasicategory D] {f g : A ⟶ (ihom K).obj D}
    (h : Related f g) : Related (uncurry f) (uncurry g) := by
  obtain ⟨a, ha⟩ := h.edge
  let H := ihomEdgeEquiv f g a
  refine related_of_cylinder ((α_ K A Δ[1]).hom ≫ uncurry H.h) ?_ ?_ ?_
  · rw [← Category.assoc]
    have hu : ι₀ ≫ (α_ K A Δ[1]).hom = K ◁ (ι₀ : A ⟶ A ⊗ Δ[1]) := rfl
    rw [hu, ← uncurry_natural_left, H.h₀]
  · rw [← Category.assoc]
    have hu : ι₁ ≫ (α_ K A Δ[1]).hom = K ◁ (ι₁ : A ⟶ A ⊗ Δ[1]) := rfl
    rw [hu, ← uncurry_natural_left, H.h₁]
  · rintro ⟨y, x⟩
    have hx := (ha.map (evalAt x _)).map (evalAt y _)
    rw [← (ihomEdgeEquiv f g).symm_apply_apply a] at hx
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).mp hx
    rw [Edge.map_edge, ihomEdgeEquiv_symm_map_evalAt_edge, ← SSet.yonedaEquiv_comp,
      Category.assoc]
    have hv : H.h ≫ evalAt y D = lift (SSet.const y) (𝟙 _) ≫ uncurry H.h := by
      rw [← curry_evalAt, curry_uncurry]
    rw [hv]
    rfl

private theorem related_curry_iff [Quasicategory D] (f g : K ⊗ A ⟶ D) :
    Related (curry f) (curry g) ↔ Related f g :=
  ⟨fun h ↦ by simpa only [uncurry_curry] using h.uncurry_map, Related.curry_map⟩

private def Inverts (f : A ⟶ D) (W : Set (A _⦋1⦌)) : Prop :=
  ∀ w ∈ W, ((Edge.mk' w).map f).IsEquivalence

-- The two consequences of localization used for products: extension up
-- to equivalence and detection of equivalence between parallel functors.
private structure Tests (q : A ⟶ B) (W : Set (A _⦋1⦌)) : Prop where
  extend : ∀ {Y : SSet.{1}} [Quasicategory Y] (f : A ⟶ Y), Inverts f W →
    ∃ g : B ⟶ Y, Related (q ≫ g) f
  detect : ∀ {Y : SSet.{1}} [Quasicategory Y] (f g : B ⟶ Y),
    Related (q ≫ f) (q ≫ g) → Related f g

private theorem tests_of_localization {q : A ⟶ B} {W : Set (A _⦋1⦌)}
    (hq : SSet.IsLocalization q W) : Tests q W where
  extend f h := by
    obtain ⟨g, e, he⟩ := hq.exists_factorization_up_to_equivalence f h
    exact ⟨g, Related.of_edge e he⟩
  detect f g := (hq.nonempty_iso_comp_iff f g).mp

private theorem Tests.extend_param {q : A ⟶ B} {W : Set (A _⦋1⦌)}
    (hq : Tests q W) [Quasicategory D] (f : K ⊗ A ⟶ D)
    (h : ∀ x : K _⦋0⦌, Inverts (lift (SSet.const x) (𝟙 _) ≫ f) W) :
    ∃ g : K ⊗ B ⟶ D, Related (K ◁ q ≫ g) f := by
  have hi : Inverts (curry f) W := by
    intro w hw
    refine (Edge.isEquivalence_iff_forall_isEquivalence_map_evalAt _).mpr fun x ↦ ?_
    refine (Edge.isEquivalence_iff_of_edge_eq ?_).mpr (h x w hw)
    change (curry f ≫ evalAt x _).app _ w = _
    rw [curry_evalAt]
    rfl
  obtain ⟨k, hk⟩ := hq.extend _ hi
  refine ⟨uncurry k, (related_curry_iff _ _).mp ?_⟩
  rw [curry_natural_left, curry_uncurry]
  exact hk

private theorem Tests.detect_param {q : A ⟶ B} {W : Set (A _⦋1⦌)}
    (hq : Tests q W) [Quasicategory D] (f g : K ⊗ B ⟶ D)
    (h : Related (K ◁ q ≫ f) (K ◁ q ≫ g)) : Related f g := by
  apply (related_curry_iff _ _).mp
  apply hq.detect
  rw [← curry_natural_left, ← curry_natural_left]
  exact h.curry_map

private theorem Related.inverts {f g : A ⟶ D} [Quasicategory D]
    {W : Set (A _⦋1⦌)} (h : Related f g) (hg : Inverts g W) : Inverts f W := by
  obtain ⟨e, he⟩ := h.edge
  intro w hw
  exact (Edge.isEquivalence_iff_isIso_homotopyCategoryHomMk _).mpr
    ((he.isIso_homotopyCategoryHomMk_map_iff w).mpr (hg w hw).isIso_homotopyCategoryHomMk)

variable {L : SSet.{1}}

private theorem Tests.pair {q : A ⟶ B} {r : K ⟶ L}
    {W : Set (A _⦋1⦌)} {V : Set (K _⦋1⦌)}
    (hq : Tests q W) (hr : Tests r V) (hs : Function.Surjective (q.app (.op ⦋0⦌)))
    (hw : ∀ x, (Edge.id x).edge ∈ W) (hv : ∀ y, (Edge.id y).edge ∈ V) :
    Tests (K ◁ q ≫ (β_ K B).hom ≫ B ◁ r)
      {z | z.1 ∈ V ∧ z.2 ∈ W} where
  extend {Y} _ f hf := by
    have hi (x : K _⦋0⦌) : Inverts (lift (SSet.const x) (𝟙 _) ≫ f) W := by
      intro w h
      apply (Edge.isEquivalence_iff_of_edge_eq (e' := (Edge.mk' ((Edge.id x).edge,w)).map f)
        ?_).mpr (hf _ ⟨hv x, h⟩)
      rw [Edge.map_edge, Edge.mk'_edge, NatTrans.comp_app_apply]
      exact congrArg (f.app _) (Prod.ext (const_app_one x w) rfl)
    obtain ⟨g, hg⟩ := hq.extend_param f hi
    have hj (y : B _⦋0⦌) :
        Inverts (lift (SSet.const y) (𝟙 _) ≫ (β_ B K).hom ≫ g) V := by
      obtain ⟨x, rfl⟩ := hs y
      have he := hg.pre (lift (𝟙 K) (SSet.const x))
      rw [lift_braiding_hom_assoc]
      rw [lift_whiskerLeft_assoc, const_comp] at he
      apply he.inverts
      intro w h
      apply (Edge.isEquivalence_iff_of_edge_eq (e' := (Edge.mk' (w,(Edge.id x).edge)).map f)
        ?_).mpr (hf _ ⟨h, hw x⟩)
      rw [Edge.map_edge, Edge.mk'_edge, NatTrans.comp_app_apply, lift_id_const_app_one]
      rfl
    obtain ⟨k, hk⟩ := hr.extend_param _ hj
    have ht := hk.pre (K ◁ q ≫ (β_ K B).hom)
    simp only [Category.assoc, SymmetricCategory.symmetry_assoc] at ht
    exact ⟨k, by simpa only [Category.assoc] using ht.trans hg⟩
  detect f g h := by
    simp only [Category.assoc] at h
    have ht := (hq.detect_param _ _ h).pre (β_ B K).hom
    rw [SymmetricCategory.symmetry_assoc, SymmetricCategory.symmetry_assoc] at ht
    exact hr.detect_param f g ht

local notation "powS" n:arg X:arg => ∏ᶜ (fun _ : Fin n ↦ (X : SSet))
private def coord (X : SSet.{1}) {n : ℕ} (i : Fin n) : powS n X ⟶ X :=
  Limits.Pi.π (fun _ ↦ X) i

private def joinPower (X : SSet.{1}) (n : ℕ) : powS n X ⊗ X ⟶ powS (n+1) X :=
  Limits.Pi.lift fun i ↦ Fin.cases (snd _ _) (fun j ↦ fst _ _ ≫ coord X j) i

private def splitPower (X : SSet.{1}) (n : ℕ) : powS (n+1) X ⟶ X ⊗ powS n X :=
  lift (coord X 0) (Limits.Pi.lift fun i ↦ coord X i.succ)

private def powerMap (q : A ⟶ B) (n : ℕ) : powS n A ⟶ powS n B :=
  Limits.Pi.lift fun i ↦ coord A i ≫ q

private def powerMark (W : Set (A _⦋1⦌)) (n : ℕ) : Set ((powS n A) _⦋1⦌) :=
  {z | ∀ i : Fin n, (coord A i).app _ z ∈ W}

private theorem split_join (X : SSet.{1}) (n : ℕ) :
    splitPower X n ≫ (β_ _ _).hom ≫ joinPower X n = 𝟙 _ := by
  refine Limits.Pi.hom_ext _ _ fun i ↦ ?_
  cases i using Fin.cases <;> simp [splitPower, joinPower, coord]

private theorem join_split (X : SSet.{1}) (n : ℕ) :
    joinPower X n ≫ splitPower X n = (β_ _ _).hom := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [splitPower, joinPower, coord]
  · refine Limits.Pi.hom_ext _ _ fun i ↦ ?_
    simp [splitPower, joinPower, coord]

private theorem power_square (q : A ⟶ B) (n : ℕ) :
    joinPower A n ≫ powerMap q (n+1) ≫ splitPower B n =
      (powS n A) ◁ q ≫ (β_ _ _).hom ≫ B ◁ powerMap q n := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [splitPower, joinPower, powerMap, coord]
  · refine Limits.Pi.hom_ext _ _ fun i ↦ ?_
    simp [splitPower, joinPower, powerMap, coord]

private theorem Tests.transport {q : A ⟶ B} {r : K ⟶ L}
    {W : Set (A _⦋1⦌)} {V : Set (K _⦋1⦌)} (hr : Tests r V)
    (e : K ⟶ A) (k : A ⟶ K) (p : B ⟶ L) (l : L ⟶ B)
    (he : k ≫ e = 𝟙 _) (hp : p ≫ l = 𝟙 _) (h : e ≫ q ≫ p = r)
    (hw : ∀ z ∈ V, e.app _ z ∈ W) : Tests q W where
  extend f hf := by
    have hi : Inverts (e ≫ f) V := by
      intro z hz
      exact (Edge.isEquivalence_iff_of_edge_eq (e := (Edge.mk' z).map (e ≫ f))
        (e' := (Edge.mk' (e.app _ z)).map f) rfl).mpr
        (hf _ (hw z hz))
    obtain ⟨g, hg⟩ := hr.extend _ hi
    have ht := hg.pre k
    rw [← h, ← Category.assoc, ← Category.assoc, he, Category.id_comp, Category.assoc,
      ← Category.assoc k, he, Category.id_comp] at ht
    exact ⟨_, ht⟩
  detect f g hfg := by
    have ht : Related (r ≫ l ≫ f) (r ≫ l ≫ g) := by
      simp only [← h, Category.assoc, ← Category.assoc p, hp, Category.id_comp]
      exact hfg.pre e
    have hh := (hr.detect _ _ ht).pre p
    simpa only [← Category.assoc, hp, Category.id_comp] using hh

private theorem Tests.power {q : A ⟶ B} {W : Set (A _⦋1⦌)}
    (hq : Tests q W) (hs : Function.Surjective (q.app (.op ⦋0⦌)))
    (hw : ∀ x, (Edge.id x).edge ∈ W) (n : ℕ) :
    Tests (powerMap q n) (powerMark W n) := by
  induction n with
  | zero =>
    let k : powS 0 B ⟶ powS 0 A := Limits.Pi.lift fun i ↦ i.elim0
    have h : powerMap q 0 ≫ k = 𝟙 _ := Limits.Pi.hom_ext _ _ fun i ↦ i.elim0
    have h' : k ≫ powerMap q 0 = 𝟙 _ := Limits.Pi.hom_ext _ _ fun i ↦ i.elim0
    constructor
    · intro Y _ f _
      refine ⟨k ≫ f, ?_⟩
      rw [← Category.assoc, h, Category.id_comp]
      exact ⟨Iso.refl _⟩
    · intro Y _ f g he
      simpa only [← Category.assoc, h', Category.id_comp] using he.pre k
  | succ n ih =>
    have hv : ∀ y, (Edge.id y).edge ∈ powerMark W n := by
      intro y i
      change ((Edge.id y).map (coord A i)).edge ∈ W
      rw [Edge.map_id]
      exact hw _
    refine (hq.pair ih hs hw hv).transport (joinPower A n)
      (splitPower A n ≫ (β_ _ _).hom) (splitPower B n)
      ((β_ _ _).hom ≫ joinPower B n) (by rw [Category.assoc, split_join])
      (split_join B n) (power_square q n) ?_
    intro z hz i
    change (joinPower A n ≫ coord A i).app _ z ∈ W
    cases i using Fin.cases with
    | zero =>
      simp only [joinPower, coord, Limits.Pi.lift_comp_π, Fin.cases_zero]
      exact hz.2
    | succ i =>
      simp only [joinPower, coord, Limits.Pi.lift_comp_π, Fin.cases_succ]
      exact hz.1 i

/-- Every object of the strict singleton fibre has a K-flat representative,
with equality of vertices in our chosen model. -/
theorem onSingleton_surjective : Function.Surjective ((onSingleton R).app (.op ⦋0⦌)) := by
  intro y
  obtain ⟨x, hx⟩ := localizeOp_surjective R y.val
  let b := (FinPointed.mk 1).vertex
  have h : x ∈ (fiber (nerveMap.{1,1} (arity R)) b).obj (.op ⦋0⦌) := by
    rw [mem_fiber_iff, ← localizeOp_over, NatTrans.comp_app_apply, hx]
    exact (mem_fiber_iff _ _ _).mp y.property
  let z : (fiber (nerveMap.{1,1} (arity R)) b : SSet) _⦋0⦌ := ⟨x, h⟩
  refine ⟨(nerveFiberOneIso Flat).hom.app _ z, ?_⟩
  change ((nerveFiberOneIso Flat).hom ≫ onSingleton R).app _ z = _
  erw [onSingleton, Iso.hom_inv_id_assoc]
  apply Subtype.ext
  change (fiber.map (localizeOp R) (localizeOp_over R) b ≫ (fiber (derivedArity R) b).ι).app _ z = _
  rw [fiber.map_ι]
  exact hx

/-- Coordinate evaluation followed by localization at arity one. -/
@[expose] def tupleProduct (n : FinPointed.{1}) :
    nerve (Fin n.len → Flat) ⟶
      ∏ᶜ fun _ : Fin n.len ↦ (fiber (derivedArity R) (FinPointed.mk 1).vertex : SSet) :=
  Limits.Pi.lift fun i ↦ nerveMap (CategoryTheory.Pi.eval (fun _ : Fin n.len ↦ Flat) i) ≫
    onSingleton R

private theorem tupleProduct_tests (n : FinPointed.{1})
    (h : SSet.IsLocalization (onSingleton R) (marking (flatQuasiIso R))) :
    Tests (tupleProduct R n) (marking (tupleQuasiIso R n)) := by
  have hw : ∀ x, (Edge.id x).edge ∈ marking (flatQuasiIso R) := by
    intro x
    obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
    refine ⟨X, X, 𝟙 X, ?_, by rw [nerve.edgeMk_id]⟩
    exact inferInstanceAs (QuasiIso (𝟙 X.obj))
  let e := asIso (nerve.piComparison Flat (Fin n.len))
  refine ((tests_of_localization h).power (onSingleton_surjective R) hw n.len).transport
    e.inv e.hom (𝟙 _) (𝟙 _) e.hom_inv_id (Category.id_comp _) ?_ ?_
  · rw [Category.comp_id, Iso.inv_comp_eq]
    refine Limits.Pi.hom_ext _ _ fun i ↦ ?_
    simp [tupleProduct, powerMap, coord, e]
  · intro z hz
    let t := e.inv.app (.op ⦋1⦌) z
    refine ⟨t.left, t.right, t.hom, ?_, ComposableArrows.mk₁_hom t⟩
    intro i
    have hi := hz i
    have he : e.inv ≫ nerveMap (CategoryTheory.Pi.eval (fun _ : Fin n.len ↦ Flat) i) =
        coord _ i := by
      rw [Iso.inv_comp_eq]
      exact (nerve.piComparison_π _ _ _).symm
    rw [← he, NatTrans.comp_app_apply, ← show ComposableArrows.mk₁ t.hom = e.inv.app _ z from
      ComposableArrows.mk₁_hom t, nerveMap_app_mk₁] at hi
    obtain ⟨X, Y, f, hf, hff⟩ := hi
    have hh : flatQuasiIso R (nerve.edgeMk f).edge.hom := hf
    rw [hff] at hh
    exact hh

private theorem Tests.compare {q : A ⟶ B} {r : A ⟶ K} {f : B ⟶ K}
    [Quasicategory B] [Quasicategory K] {W : Set (A _⦋1⦌)}
    (hq : SSet.IsLocalization q W) (hr : Tests r W) (h : Related (q ≫ f) r) :
    QCat.IsCategoricalEquivalence (X := ⟨B, inferInstance⟩) (Y := ⟨K, inferInstance⟩)
      (ObjectProperty.homMk f) := by
  obtain ⟨g, hg⟩ := hr.extend q hq.isEquivalence_map
  apply categorical_of_inverse f g
  · apply (hq.nonempty_iso_comp_iff _ _).mp
    rw [← Category.assoc, Category.comp_id]
    exact (h.post g).trans hg
  · apply hr.detect
    rw [← Category.assoc, Category.comp_id]
    exact (hg.post f).trans h

/-- The specific inert transport comparison needed on the original tuples.
Only the restrictions are prescribed. There is no equivalence hypothesis
on the Segal maps of the localized fibres. -/
@[expose] def InertComparison : Prop :=
  ∀ n : FinPointed.{1}, ∃ T : ∀ i : Fin n.len,
      CoCartesianTransport (derivedArity R) (nerve.edgeMk (FinPointed.ρ i)),
    ∃ e : Edge ((ihomObj₀Equiv _ _).symm (onTuples R n ≫ CoCartesianTransport.piFunctor T))
      ((ihomObj₀Equiv _ _).symm (tupleProduct R n)), e.IsEquivalence

/-- Finite products of the singleton presentation detect and extend functors
out of the tuples. Thus compatible inert transports satisfy the Segal condition. -/
theorem derivedArity_segal
    (hf : ∀ n, SSet.IsLocalization (onTuples R n) (marking (tupleQuasiIso R n)))
    (hi : InertComparison R) : SSet.IsSegal (derivedArity R) := by
  apply (SSet.isSegal_iff _).mpr
  intro n
  obtain ⟨T, e, he⟩ := hi n
  have hs := onSingleton_isLocalization R (hf _)
  exact ⟨T, Tests.compare (B := (fiber (derivedArity R) n.vertex : SSet))
    (K := ∏ᶜ fun _ : Fin n.len ↦ (fiber (derivedArity R) (FinPointed.mk 1).vertex : SSet))
    (f := CoCartesianTransport.piFunctor T) (hf n) (tupleProduct_tests R n hs)
    (Related.of_edge e he)⟩

end Powers

end Masullo.Complete.EInfinity
