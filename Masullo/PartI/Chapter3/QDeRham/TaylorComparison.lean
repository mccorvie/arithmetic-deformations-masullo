module

public import Masullo.PartI.Chapter1.Completion.HabiroEnvelope
public import Masullo.PartI.Chapter1.TaylorModel.Presentations.Common
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import StacksFrontier.CategoryTheory.Triangulated.HomotopyLimit
import Masullo.PartI.Chapter3.QDeRham.TaylorComparison_Imports
import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.Milnor
import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.Normalize
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import StacksFrontier.Algebra.Category.CommAlgCat.CoconeOfRingCocone

/-! Complete, Part I, Chapter 3.

ADII v1, §10.1, pp. 32–33 (TeX lines 2481–2528). The Čech–Alexander nerve
(10.1.2) over Habiro's ring, its derived cyclotomic completion, and the Taylor
comparison of Proposition 10.1.1. The global smooth-scheme comparison stated after
Proposition 10.1.1 is not formalized here (see the `TODO(later)` note before
`taylorCompletion_complete`).

The nerve is built for any `EnvelopeData`. Derived limits in a triangulated category
are unique only up to non-unique isomorphism, so the completions `C_ℋ(A)` and
`Rlim_s (C_ℋ(A) ⊗ᴸ ℋ/hˢ)` are recorded by the predicate `IsDerivedLimit` of an
object, not by a construction. -/

public section
noncomputable section

namespace Masullo.ADII.Hab

open CategoryTheory
local notation "S" => Polynomial ℤ

/-! ### Envelope data for the nerve -/

/-- Paper: Complete §I.3.1.2. The identity map of presentations carries `J` into `J`. -/
theorem id_mem_J {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R) :
    ∀ x ∈ U.J, (PresentationMap.id U.toAmbient U.J).toRingHom x ∈ U.J := by
  intro x hx
  simpa only [PresentationMap.id, TauCeti.PreLambdaHom.coe_toRingHom,
    TauCeti.PreLambdaHom.coe_id, id_eq] using hx

/-- Paper: Complete Equation (I.1.6.1.2), p. 42 and §10.4, p. 35. An assignment of
`ℋ`-algebras to finite toric presentations, functorial in the maps of presentations
which carry `J` into `J'` (such as the labelled substitutions of Definition 7.1.1).
The nerve of (10.1.2) only uses this data; §10.1 takes `𝒟_ℋ`, and §10.4 takes
`B̂^ord` and `B̂^Ad`, on which only maps preserving `J` are asserted to act. -/
structure EnvelopeData where
  /-- The algebra attached to a presentation. -/
  obj : ∀ {e : ℕ} {R : Type} [CommRing R] [Algebra S R], ToricPresentation e R →
    CommAlgCat.{0} Habiro
  /-- The map attached to a map of presentations carrying `J` into `J'`. -/
  map : ∀ {e k : ℕ} {R R' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
    {U : ToricPresentation e R} {V : ToricPresentation k R'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J),
    (∀ x ∈ U.J, g.toRingHom x ∈ V.J) → (obj U ⟶ obj V)
  map_id : ∀ {e : ℕ} {R : Type} [CommRing R] [Algebra S R] (U : ToricPresentation e R),
    map (PresentationMap.id U.toAmbient U.J) (id_mem_J U) = 𝟙 (obj U)
  map_comp : ∀ {e k l : ℕ} {R R' R'' : Type} [CommRing R] [Algebra S R] [CommRing R']
    [Algebra S R'] [CommRing R''] [Algebra S R''] {U : ToricPresentation e R}
    {V : ToricPresentation k R'} {W : ToricPresentation l R''}
    (f : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (g : PresentationMap V.toAmbient V.J W.toAmbient W.J)
    (hf : ∀ x ∈ U.J, f.toRingHom x ∈ V.J) (hg : ∀ x ∈ V.J, g.toRingHom x ∈ W.J)
    (hgf : ∀ x ∈ U.J, (g.comp f).toRingHom x ∈ W.J),
    map (g.comp f) hgf = map f hf ≫ map g hg

namespace EnvelopeData

variable (F : EnvelopeData)

/-- Paper: Complete Equation (I.1.6.1.2), p. 42. A map of presentations equal to the identity
acts as the identity. -/
theorem map_eq_id {e : ℕ} {R : Type} [CommRing R] [Algebra S R] {U : ToricPresentation e R}
    (g : PresentationMap U.toAmbient U.J U.toAmbient U.J) (hg : ∀ x ∈ U.J, g.toRingHom x ∈ U.J)
    (h : g = PresentationMap.id U.toAmbient U.J) : F.map g hg = 𝟙 (F.obj U) := by
  subst h
  exact F.map_id U

/-- Paper: Complete Equation (I.1.6.1.2), p. 42. A map of presentations equal to a composite
acts as the composite. -/
theorem map_eq_comp {e k l : ℕ} {R R' R'' : Type} [CommRing R] [Algebra S R] [CommRing R']
    [Algebra S R'] [CommRing R''] [Algebra S R''] {U : ToricPresentation e R}
    {V : ToricPresentation k R'} {W : ToricPresentation l R''}
    (f : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (g : PresentationMap V.toAmbient V.J W.toAmbient W.J)
    (c : PresentationMap U.toAmbient U.J W.toAmbient W.J)
    (hf : ∀ x ∈ U.J, f.toRingHom x ∈ V.J) (hg : ∀ x ∈ V.J, g.toRingHom x ∈ W.J)
    (hc : ∀ x ∈ U.J, c.toRingHom x ∈ W.J) (h : c = g.comp f) :
    F.map c hc = F.map f hf ≫ F.map g hg := by
  subst h
  exact F.map_comp f g hf hg hc

end EnvelopeData

/-- Paper: Complete Equation (I.1.4.2.1), p. 39. The factorial completion `𝒟_ℋ` as envelope data. -/
@[expose] def habiroData : EnvelopeData where
  obj U := U.habiroEnvelope
  map g _ := ToricPresentation.habiroEnvelopeMap g
  map_id U := ToricPresentation.habiroEnvelopeMap_id U
  map_comp f g _ _ _ := ToricPresentation.habiroEnvelopeMap_comp f g

end Masullo.ADII.Hab

namespace Masullo.ADII.Hab

open CategoryTheory Limits SimplexCategory _root_.Masullo.ADII.Affine CochainComplex.DerivedTensor Pretriangulated
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "SmoothZ" => smoothRings.FullSubcategory

variable (F : EnvelopeData)

/-! ### Private helpers for maps of presentations -/

section SweepHelpers

private theorem pm_ext {n m : ℕ} {T T' : Type} [CommRing T] [Algebra S T]
    [CommRing T'] [Algebra S T'] {D : ToricPresentation n T} {E : ToricPresentation m T'}
    {g g' : PresentationMap D.toAmbient D.J E.toAmbient E.J}
    (he : g.toRingHom = g'.toRingHom) : g = g' := by
  cases g with
  | mk g _ _ =>
    cases g' with
    | mk g' _ _ =>
      have hh : g = g' := TauCeti.PreLambdaHom.ext (RingHom.congr_fun he)
      subst g'
      rfl

private theorem pm_comp_apply {n m l : ℕ} {T T' T'' : Type}
    [CommRing T] [Algebra S T] [CommRing T'] [Algebra S T'] [CommRing T''] [Algebra S T'']
    {D : ToricPresentation n T} {E : ToricPresentation m T'} {G : ToricPresentation l T''}
    (g : PresentationMap D.toAmbient D.J E.toAmbient E.J)
    (g' : PresentationMap E.toAmbient E.J G.toAmbient G.J) (x : MvPolynomial (Fin n) S) :
    (g'.comp g).toRingHom x = g'.toRingHom (g.toRingHom x) := by
  change (g'.toPreLambdaHom.comp g.toPreLambdaHom).toRingHom x = _
  simp only [TauCeti.PreLambdaHom.coe_toRingHom, TauCeti.PreLambdaHom.comp_apply]

private theorem pm_id_apply {n : ℕ} {T : Type} [CommRing T] [Algebra S T]
    (D : ToricPresentation n T) (x : MvPolynomial (Fin n) S) :
    (PresentationMap.id D.toAmbient D.J).toRingHom x = x := by
  change TauCeti.PreLambdaHom.id _ x = x
  rw [TauCeti.PreLambdaHom.coe_id, id_eq]

/-- Two composable pairs of presentation maps with the same composite act equally. -/
private theorem pm_map_square (F : EnvelopeData) {n m m' l : ℕ} {T T' T'' T₃ : Type}
    [CommRing T] [Algebra S T] [CommRing T'] [Algebra S T'] [CommRing T''] [Algebra S T'']
    [CommRing T₃] [Algebra S T₃]
    {D : ToricPresentation n T} {E : ToricPresentation m T'} {E' : ToricPresentation m' T''}
    {G : ToricPresentation l T₃}
    (f : PresentationMap D.toAmbient D.J E.toAmbient E.J)
    (g : PresentationMap E.toAmbient E.J G.toAmbient G.J)
    (f' : PresentationMap D.toAmbient D.J E'.toAmbient E'.J)
    (g' : PresentationMap E'.toAmbient E'.J G.toAmbient G.J)
    (hf : ∀ x ∈ D.J, f.toRingHom x ∈ E.J) (hg : ∀ x ∈ E.J, g.toRingHom x ∈ G.J)
    (hf' : ∀ x ∈ D.J, f'.toRingHom x ∈ E'.J) (hg' : ∀ x ∈ E'.J, g'.toRingHom x ∈ G.J)
    (h : ∀ x, g.toRingHom (f.toRingHom x) = g'.toRingHom (f'.toRingHom x)) :
    F.map f hf ≫ F.map g hg = F.map f' hf' ≫ F.map g' hg' := by
  have hc : ∀ x ∈ D.J, (g.comp f).toRingHom x ∈ G.J := fun x hx => by
    rw [pm_comp_apply]
    exact hg _ (hf x hx)
  rw [← F.map_comp f g hf hg hc]
  refine F.map_eq_comp f' g' (g.comp f) hf' hg' hc (pm_ext (RingHom.ext fun x => ?_))
  rw [pm_comp_apply, pm_comp_apply, h]

/-- A composable pair of presentation maps acts as its composite. -/
private theorem pm_map_triangle (F : EnvelopeData) {n m l : ℕ} {T T' T'' : Type}
    [CommRing T] [Algebra S T] [CommRing T'] [Algebra S T'] [CommRing T''] [Algebra S T'']
    {D : ToricPresentation n T} {E : ToricPresentation m T'} {G : ToricPresentation l T''}
    (f : PresentationMap D.toAmbient D.J E.toAmbient E.J)
    (g : PresentationMap E.toAmbient E.J G.toAmbient G.J)
    (c : PresentationMap D.toAmbient D.J G.toAmbient G.J)
    (hf : ∀ x ∈ D.J, f.toRingHom x ∈ E.J) (hg : ∀ x ∈ E.J, g.toRingHom x ∈ G.J)
    (hc : ∀ x ∈ D.J, c.toRingHom x ∈ G.J)
    (h : ∀ x, g.toRingHom (f.toRingHom x) = c.toRingHom x) :
    F.map f hf ≫ F.map g hg = F.map c hc := by
  refine (F.map_eq_comp f g c hf hg hc (pm_ext (RingHom.ext fun x => ?_))).symm
  rw [pm_comp_apply, h]

-- Testing at the zero section isolates compatibility with the ambient lambda structures.
private def pm_zeroPresentation {n : ℕ} {T : Type} [CommRing T] [Algebra S T]
    (D : ToricPresentation n T) : ToricPresentation n S where
  toAmbient := D.toAmbient
  indSmooth := D.indSmooth
  smooth := inferInstance
  ε := MvPolynomial.aeval fun _ => 0
  onto := Function.RightInverse.surjective (fun s => AlgHom.commutes _ s)
  toric := D.toric

/-- A relabelling of variables compatible with the evaluations through an algebra map
is a map of presentations carrying `J` into `J'`. -/
private theorem pm_exists_renameOver {n m : ℕ} {T T' : Type} [CommRing T] [Algebra S T]
    [CommRing T'] [Algebra S T'] (D : ToricPresentation n T) (E : ToricPresentation m T')
    (φ : T →ₐ[S] T') (v : Fin n → Fin m)
    (hv : ∀ i, φ (D.ε (MvPolynomial.X i)) = E.ε (MvPolynomial.X (v i))) :
    ∃ g : PresentationMap D.toAmbient D.J E.toAmbient E.J,
      g.toRingHom = (MvPolynomial.rename v (R := S)).toRingHom ∧
        ∀ x ∈ D.J, g.toRingHom x ∈ E.J := by
  let G := MvPolynomial.rename v (R := S)
  have he : E.ε.comp G = φ.comp D.ε := by
    apply MvPolynomial.algHom_ext
    intro i
    simpa only [AlgHom.comp_apply, G, MvPolynomial.rename_X] using (hv i).symm
  have hJ : ∀ x ∈ D.J, G.toRingHom x ∈ E.J := fun x hx =>
    RingHom.mem_ker.mpr ((DFunLike.congr_fun he x).trans
      ((congrArg φ (RingHom.mem_ker.mp hx)).trans (map_zero φ)))
  obtain ⟨g, hg⟩ := (pm_zeroPresentation D).exists_rename (pm_zeroPresentation E) v
    (fun i => by
      change (MvPolynomial.aeval (fun _ : Fin m => (0 : S))) (MvPolynomial.X (v i)) =
        (MvPolynomial.aeval (fun _ : Fin n => (0 : S))) (MvPolynomial.X i)
      rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X])
  refine ⟨{ toPreLambdaHom := g.toPreLambdaHom, over := g.over, carries := ?_ }, hg,
    fun x hx => (RingHom.congr_fun hg x).symm ▸ hJ x hx⟩
  show D.J ⊔ Ideal.span {algebraMap S (MvPolynomial (Fin n) S) h} ≤
    (E.J ⊔ Ideal.span {algebraMap S (MvPolynomial (Fin m) S) h}).comap g.toRingHom
  apply sup_le
  · intro x hx
    apply Ideal.mem_sup_left
    exact (RingHom.congr_fun hg x).symm ▸ hJ x hx
  · apply Ideal.span_le.mpr
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact Ideal.mem_sup_right ((g.over h).symm ▸ Ideal.mem_span_singleton_self _)

/-- The labelling which applies `v` inside every block. -/
private def pm_blockLabels {n m : ℕ} (v : Fin n → Fin m) (a : ℕ) (t : Fin ((a + 1) * n)) :
    Fin ((a + 1) * m) :=
  finProdFinEquiv ((finProdFinEquiv.symm t).1, v (finProdFinEquiv.symm t).2)

private theorem pm_blockLabels_comp {n m l : ℕ} (v : Fin n → Fin m) (w : Fin m → Fin l) (a : ℕ) :
    pm_blockLabels (w ∘ v) a = pm_blockLabels w a ∘ pm_blockLabels v a := by
  funext t
  simp only [Function.comp_apply, pm_blockLabels, Equiv.symm_apply_apply]

private theorem pm_blockLabels_id {n : ℕ} (a : ℕ) :
    pm_blockLabels (id : Fin n → Fin n) a = id := by
  funext t
  simp only [pm_blockLabels, id_eq, Prod.mk.eta, Equiv.apply_symm_apply]

private theorem pm_blockLabels_blockIndex {n m : ℕ} (v : Fin n → Fin m) {a b : ℕ}
    (f : Fin (a + 1) → Fin (b + 1)) :
    pm_blockLabels v b ∘ ToricPresentation.blockIndex f =
      ToricPresentation.blockIndex f ∘ pm_blockLabels v a := by
  funext t
  simp only [Function.comp_apply, pm_blockLabels, ToricPresentation.blockIndex,
    Equiv.symm_apply_apply]

end SweepHelpers

/-! ### The finite nerve of one presentation -/

section Finite

variable {e k : ℕ} {R R' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']

/-- Paper: Complete Equation (I.1.6.1.2), p. 42. The map of tensor-power presentations
`P(a) → P(b)` attached to a map of simplices, relabelling the blocks. -/
def blockPresentationMap (U : ToricPresentation e R) {a b : ℕ}
    (f : Fin (a + 1) → Fin (b + 1)) :
    PresentationMap (U.blocks a).toAmbient (U.blocks a).J (U.blocks b).toAmbient (U.blocks b).J :=
  (ToricPresentation.exists_rename (U := U.blocks a) (U.blocks b)
    (ToricPresentation.blockIndex f) (U.blockIndex_eval f)).choose

/-- Paper: Complete Equation (I.1.6.1.2), p. 42. The block map of a simplex map is the
substitution `T_{j,v} ↦ T_{f(j),v}`. -/
theorem blockPresentationMap_toRingHom (U : ToricPresentation e R) {a b : ℕ}
    (f : Fin (a + 1) → Fin (b + 1)) :
    (blockPresentationMap U f).toRingHom =
      (MvPolynomial.rename (ToricPresentation.blockIndex (e := e) f) (R := S)).toRingHom :=
  (ToricPresentation.exists_rename (U := U.blocks a) (U.blocks b)
    (ToricPresentation.blockIndex f) (U.blockIndex_eval f)).choose_spec

/-- Paper: Complete Equation (I.1.6.1.2), p. 42. The identity simplex gives the identity map. -/
theorem blockPresentationMap_id (U : ToricPresentation e R) (a : SimplexCategory) :
    blockPresentationMap U (Hom.toOrderHom (𝟙 a)) =
      PresentationMap.id (U.blocks a.len).toAmbient (U.blocks a.len).J := by
  apply pm_ext
  apply RingHom.ext
  intro x
  have hlabels : ToricPresentation.blockIndex (e := e) (Hom.toOrderHom (𝟙 a)) = id := by
    funext t
    simp only [ToricPresentation.blockIndex, SimplexCategory.id_toOrderHom, OrderHom.id_coe,
      id_eq, Prod.mk.eta, Equiv.apply_symm_apply]
  rw [blockPresentationMap_toRingHom, hlabels, MvPolynomial.rename_id, pm_id_apply]
  rfl

/-- Paper: Complete Equation (I.1.6.1.2), p. 42. Block maps compose. -/
theorem blockPresentationMap_comp (U : ToricPresentation e R) {a b c : SimplexCategory}
    (f : a ⟶ b) (g : b ⟶ c) :
    blockPresentationMap U (Hom.toOrderHom (f ≫ g)) =
      (blockPresentationMap U g.toOrderHom).comp (blockPresentationMap U f.toOrderHom) := by
  apply pm_ext
  apply RingHom.ext
  intro x
  have hlabels : ToricPresentation.blockIndex (e := e) (Hom.toOrderHom (f ≫ g)) =
      ToricPresentation.blockIndex g.toOrderHom ∘ ToricPresentation.blockIndex f.toOrderHom := by
    funext t
    simp only [Function.comp_apply, ToricPresentation.blockIndex, Equiv.symm_apply_apply,
      SimplexCategory.comp_toOrderHom, OrderHom.comp_coe]
  rw [pm_comp_apply, blockPresentationMap_toRingHom, blockPresentationMap_toRingHom,
    blockPresentationMap_toRingHom, hlabels, ← MvPolynomial.rename_comp_rename]
  rfl

/-- Paper: Complete §I.3.1.2. Block maps are labelled substitutions: they carry `J(a)`
into `J(b)`. -/
theorem blockPresentationMap_J (U : ToricPresentation e R) {a b : ℕ}
    (f : Fin (a + 1) → Fin (b + 1)) :
    ∀ x ∈ (U.blocks a).J, (blockPresentationMap U f).toRingHom x ∈ (U.blocks b).J := by
  intro x hx
  have he : (U.blocks b).ε.comp (MvPolynomial.rename (ToricPresentation.blockIndex f) (R := S)) =
      (U.blocks a).ε := by
    apply MvPolynomial.algHom_ext
    intro t
    simpa only [AlgHom.comp_apply, MvPolynomial.rename_X] using U.blockIndex_eval f t
  rw [blockPresentationMap_toRingHom]
  exact RingHom.mem_ker.mpr ((DFunLike.congr_fun he x).trans (RingHom.mem_ker.mp hx))

/-- Paper: Complete Equation (I.1.6.1.2), p. 42. The cosimplicial `ℋ`-algebra
`a ↦ F(P(a), J(a))` of one finite toric presentation, with the block maps as cofaces
and codegeneracies. For `F = habiroData` its terms are `𝒟_ℋ(P(a), J(a))`. -/
@[expose] def cech (U : ToricPresentation e R) : SimplexCategory ⥤ CommAlgCat.{0} Habiro where
  obj a := F.obj (U.blocks a.len)
  map f := F.map (blockPresentationMap U f.toOrderHom) (blockPresentationMap_J U _)
  map_id a := F.map_eq_id _ _ (blockPresentationMap_id U a)
  map_comp f g := F.map_eq_comp _ _ _ _ _ _ (blockPresentationMap_comp U f g)

/-- Paper: Complete §I.3.2.1 and §10.4, p. 35. A labelled substitution `T_v ↦ T_{f(v)}`,
compatible with the evaluations through an algebra map `φ`, acts on the nerve through
the maps of presentations which relabel every block. These carry `J(a)` into `J'(a)`.
As in Lemma 7.1.2 the transformation is unique. -/
theorem exists_substitution (U : ToricPresentation e R) (V : ToricPresentation k R')
    (φ : R →ₐ[S] R') (v : Fin e → Fin k)
    (hv : ∀ i, φ (U.ε (MvPolynomial.X i)) = V.ε (MvPolynomial.X (v i))) :
    ∃! η : cech F U ⟶ cech F V, ∀ a : SimplexCategory,
      let B := U.blocks a.len
      let C := V.blocks a.len
      let labels := fun t : Fin ((a.len+1)*e) =>
        let ji := finProdFinEquiv.symm t
        finProdFinEquiv (ji.1, v ji.2)
      ∃ (g : PresentationMap B.toAmbient B.J C.toAmbient C.J)
        (hg : ∀ x ∈ B.J, g.toRingHom x ∈ C.J),
        g.toRingHom = (MvPolynomial.rename labels (R := S)).toRingHom ∧ η.app a = F.map g hg := by
  have key (a : ℕ) := pm_exists_renameOver (U.blocks a) (V.blocks a) φ (pm_blockLabels v a)
    (fun t => by
      simpa only [ToricPresentation.blocks_eval, ToricPresentation.blockEval,
        MvPolynomial.aeval_X, pm_blockLabels, Equiv.symm_apply_apply]
        using hv (finProdFinEquiv.symm t).2)
  let g (a : ℕ) := (key a).choose
  have hg (a : ℕ) : (g a).toRingHom =
      (MvPolynomial.rename (pm_blockLabels v a) (R := S)).toRingHom := (key a).choose_spec.1
  have hgJ (a : ℕ) : ∀ x ∈ (U.blocks a).J, (g a).toRingHom x ∈ (V.blocks a).J :=
    (key a).choose_spec.2
  let η : cech F U ⟶ cech F V :=
    { app := fun a => F.map (g a.len) (hgJ a.len)
      naturality := by
        intro a b j
        refine pm_map_square F _ _ _ _ _ _ _ _ fun x => ?_
        rw [hg, hg, blockPresentationMap_toRingHom, blockPresentationMap_toRingHom]
        exact DFunLike.congr_fun (((MvPolynomial.rename_comp_rename (R := S) _ _).trans
          (congrArg (MvPolynomial.rename (R := S))
            (pm_blockLabels_blockIndex v j.toOrderHom))).trans
          (MvPolynomial.rename_comp_rename (R := S) _ _).symm) x }
  refine ⟨η, fun a => ⟨g a.len, hgJ a.len, hg a.len, rfl⟩, fun ξ hξ => ?_⟩
  apply NatTrans.ext
  funext a
  obtain ⟨g', hg', he, hξa⟩ := hξ a
  have heq : g' = g a.len := pm_ext (he.trans (hg a.len).symm)
  subst heq
  exact hξa

/-- Paper: Complete §I.3.2.1. The transformation of nerves induced by a substitution. -/
def substitution (U : ToricPresentation e R) (V : ToricPresentation k R')
    (φ : R →ₐ[S] R') (v : Fin e → Fin k)
    (hv : ∀ i, φ (U.ε (MvPolynomial.X i)) = V.ε (MvPolynomial.X (v i))) : cech F U ⟶ cech F V :=
  (exists_substitution F U V φ v hv).exists.choose

/-- Paper: Complete §I.3.2.1 and §10.4, p. 35. In each cosimplicial degree, `substitution`
acts by the presentation map relabelling every block via `v`. -/
theorem substitution_app (U : ToricPresentation e R) (V : ToricPresentation k R')
    (φ : R →ₐ[S] R') (v : Fin e → Fin k)
    (hv : ∀ i, φ (U.ε (MvPolynomial.X i)) = V.ε (MvPolynomial.X (v i)))
    (a : SimplexCategory) :
    let B := U.blocks a.len
    let C := V.blocks a.len
    let labels := fun t : Fin ((a.len+1)*e) =>
      let ji := finProdFinEquiv.symm t
      finProdFinEquiv (ji.1, v ji.2)
    ∃ (g : PresentationMap B.toAmbient B.J C.toAmbient C.J)
      (hg : ∀ x ∈ B.J, g.toRingHom x ∈ C.J),
      g.toRingHom = (MvPolynomial.rename labels (R := S)).toRingHom ∧
        (substitution F U V φ v hv).app a = F.map g hg :=
  (exists_substitution F U V φ v hv).exists.choose_spec a

end Finite

/-! ### The colimit over generating sets -/

variable {A B C : SmoothZ}

/-- Paper: Complete §I.3.2.1. The constant lifts are compatible with an algebra map
`f : A → B` on the nose: `(S ⊗ f)(1 ⊗ x_v) = 1 ⊗ f(x_v)` is the label of `f(x_v)`. -/
theorem stage_eval_labelMap (f : A ⟶ B) (V : generatingSets A.obj) (W : generatingSets B.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (i : Fin V.val.card) :
    Algebra.TensorProduct.map (AlgHom.id S S) f.hom.hom.toIntAlgHom
        ((stage A V).ε (MvPolynomial.X i)) =
      (stage B W).ε (MvPolynomial.X (labelMap f V W hw i)) := by
  rw [stage_eval, stage_eval, Algebra.TensorProduct.map_tmul]
  have hval : (W.val.equivFin.symm (labelMap f V W hw i)).val =
      f.hom.hom (V.val.equivFin.symm i).val :=
    congrArg Subtype.val (W.val.equivFin.symm_apply_apply
      ⟨f.hom.hom (V.val.equivFin.symm i).val, hw _ (V.val.equivFin.symm i).property⟩)
  rw [hval]
  rfl

/-- Paper: Complete §I.3.2.1. The substitution attached to an algebra map and a target
generating set containing the images of the source labels. -/
@[expose] def stageMap (f : A ⟶ B) (V : generatingSets A.obj) (W : generatingSets B.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) : cech F (stage A V) ⟶ cech F (stage B W) :=
  substitution F _ _ (Algebra.TensorProduct.map (AlgHom.id S S) f.hom.hom.toIntAlgHom)
    (labelMap f V W hw) (stage_eval_labelMap f V W hw)

section SweepStage

private theorem pm_stageMap_app (f : A ⟶ B) (V : generatingSets A.obj) (W : generatingSets B.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (a : SimplexCategory) :
    ∃ (g : PresentationMap ((stage A V).blocks a.len).toAmbient ((stage A V).blocks a.len).J
        ((stage B W).blocks a.len).toAmbient ((stage B W).blocks a.len).J)
      (hg : ∀ x ∈ ((stage A V).blocks a.len).J, g.toRingHom x ∈ ((stage B W).blocks a.len).J),
      g.toRingHom =
        (MvPolynomial.rename (pm_blockLabels (labelMap f V W hw) a.len) (R := S)).toRingHom ∧
        (stageMap F f V W hw).app a = F.map g hg :=
  substitution_app F _ _ _ _ _ a

private theorem pm_labelMap_value (f : A ⟶ B) (V : generatingSets A.obj)
    (W : generatingSets B.obj) (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (i : Fin V.val.card) :
    (W.val.equivFin.symm (labelMap f V W hw i)).val = f.hom.hom (V.val.equivFin.symm i).val :=
  congrArg Subtype.val (W.val.equivFin.symm_apply_apply
    ⟨f.hom.hom (V.val.equivFin.symm i).val, hw _ (V.val.equivFin.symm i).property⟩)

end SweepStage

/-- Paper: Complete §I.3.2.1. Identity substitutions act identically. -/
theorem stageMap_id (V : generatingSets A.obj) :
    stageMap F (𝟙 A) V V (fun _ hx => hx) = 𝟙 _ := by
  have hl : labelMap (𝟙 A) V V (fun _ hx => hx) = id := by
    funext i
    change V.val.equivFin (V.val.equivFin.symm i) = i
    exact Equiv.apply_symm_apply _ _
  apply NatTrans.ext
  funext a
  obtain ⟨g, hgJ, hg, he⟩ := pm_stageMap_app F (𝟙 A) V V (fun _ hx => hx) a
  refine he.trans (F.map_eq_id g hgJ (pm_ext (RingHom.ext fun x => ?_)))
  rw [hg, hl, pm_blockLabels_id, MvPolynomial.rename_id, pm_id_apply]
  rfl

/-- Paper: Complete §I.3.2.1. Substitutions compose. -/
theorem stageMap_comp (f : A ⟶ B) (g : B ⟶ C) (V : generatingSets A.obj)
    (W : generatingSets B.obj) (Z : generatingSets C.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) (hz : ∀ y ∈ W.val, g.hom.hom y ∈ Z.val) :
    stageMap F f V W hw ≫ stageMap F g W Z hz =
      stageMap F (f ≫ g) V Z (fun x hx => hz _ (hw x hx)) := by
  have hl : labelMap (f ≫ g) V Z (fun x hx => hz _ (hw x hx)) =
      labelMap g W Z hz ∘ labelMap f V W hw := by
    funext i
    apply Z.val.equivFin.symm.injective
    apply Subtype.ext
    rw [Function.comp_apply, pm_labelMap_value, pm_labelMap_value, pm_labelMap_value]
    rfl
  apply NatTrans.ext
  funext a
  rw [NatTrans.comp_app]
  obtain ⟨u, huJ, hu, eu⟩ := pm_stageMap_app F f V W hw a
  obtain ⟨v, hvJ, hv, ev⟩ := pm_stageMap_app F g W Z hz a
  obtain ⟨w, hwJ, hw', ew⟩ := pm_stageMap_app F (f ≫ g) V Z (fun x hx => hz _ (hw x hx)) a
  refine (congrArg₂ (· ≫ ·) eu ev).trans ((pm_map_triangle F u v w huJ hvJ hwJ fun x => ?_).trans
    ew.symm)
  rw [hv, hu, hw', hl, pm_blockLabels_comp, ← MvPolynomial.rename_comp_rename]
  rfl

/-- Paper: Complete Equation (I.1.6.1.2), p. 42. The diagram of nerves over the finite
generating sets `V` of `A`, ordered by inclusion. -/
@[expose] def stages (A : SmoothZ) : generatingSets A.obj ⥤ (SimplexCategory ⥤ CommAlgCat.{0} Habiro) where
  obj V := cech F (stage A V)
  map {V W} i := stageMap F (𝟙 A) V W (fun _ hx => leOfHom i hx)
  map_id V := stageMap_id F V
  map_comp {V W Z} i j := by
    simpa only [Category.comp_id] using (stageMap_comp F (𝟙 A) (𝟙 A) V W Z
      (fun _ hx => leOfHom i hx) (fun _ hy => leOfHom j hy)).symm

/-- Paper: Complete Equation (I.1.6.1.2), p. 42. The cosimplicial `ℋ`-algebra
`E^a(A) = colim_V F(P_V(a), J_V(a))`. Colimits in the functor category are pointwise. -/
@[expose] def common (A : SmoothZ) : SimplexCategory ⥤ CommAlgCat.{0} Habiro :=
  colimit (stages F A)

section SweepCommon

private theorem pm_stageMap_enlarge (f : A ⟶ B)
    (V : generatingSets A.obj) {W Z : generatingSets B.obj} (j : W ⟶ Z)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) :
    stageMap F f V W hw ≫ colimit.ι (stages F B) W =
      stageMap F f V Z (fun x hx => leOfHom j (hw x hx)) ≫ colimit.ι (stages F B) Z := by
  have hwj : (stageMap F (𝟙 B) W Z (fun _ hy => leOfHom j hy) :
      (stages F B).obj W ⟶ (stages F B).obj Z) ≫ colimit.ι (stages F B) Z =
        colimit.ι (stages F B) W := colimit.w (stages F B) j
  have hc : stageMap F f V W hw ≫ stageMap F (𝟙 B) W Z (fun _ hy => leOfHom j hy) =
      stageMap F f V Z (fun x hx => leOfHom j (hw x hx)) := by
    simpa only [Category.comp_id] using
      stageMap_comp F f (𝟙 B) V W Z hw (fun _ hy => leOfHom j hy)
  erw [← hwj, ← Category.assoc, hc]

private theorem pm_stageMap_independent (f : A ⟶ B)
    (V : generatingSets A.obj) (W W' : generatingSets B.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val)
    (hw' : ∀ x ∈ V.val, f.hom.hom x ∈ W'.val) :
    stageMap F f V W hw ≫ colimit.ι (stages F B) W =
      stageMap F f V W' hw' ≫ colimit.ι (stages F B) W' := by
  let := generatingSets_filtered B
  rw [pm_stageMap_enlarge F f V (IsFiltered.leftToMax W W') hw,
    pm_stageMap_enlarge F f V (IsFiltered.rightToMax W W') hw']

end SweepCommon

/-- Paper: Complete §I.3.2.1. The filtered colimit makes (10.1.2) functorial in `A`:
the induced map is characterized on every stage by any permitted target generating set. -/
theorem exists_commonMap (f : A ⟶ B) :
    ∃! η : common F A ⟶ common F B, ∀ (V : generatingSets A.obj) (W : generatingSets B.obj)
      (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val),
      colimit.ι (stages F A) V ≫ η = stageMap F f V W hw ≫ colimit.ι (stages F B) W := by
  classical
  let W := fun V => (exists_targetStage f V).choose
  let hw := fun V => (exists_targetStage f V).choose_spec
  let c : Cocone (stages F A) :=
    { pt := common F B
      ι :=
        { app := fun V => stageMap F f V (W V) (hw V) ≫ colimit.ι (stages F B) (W V)
          naturality := by
            intro V V' i
            erw [Functor.const_obj_map, Category.comp_id, ← Category.assoc]
            have hcomp : stageMap F (𝟙 A) V V' (fun _ hx => leOfHom i hx) ≫
                stageMap F f V' (W V') (hw V') =
                stageMap F f V (W V') (fun x hx => hw V' x (leOfHom i hx)) := by
              simpa only [Category.id_comp] using
                stageMap_comp F (𝟙 A) f V V' (W V') (fun _ hx => leOfHom i hx) (hw V')
            erw [show (stages F A).map i = stageMap F (𝟙 A) V V'
              (fun _ hx => leOfHom i hx) from rfl, hcomp]
            exact pm_stageMap_independent F f V _ _ _ _ } }
  refine ⟨colimit.desc (stages F A) c, ?_, ?_⟩
  · intro V Z hz
    rw [colimit.ι_desc]
    exact pm_stageMap_independent F f V _ Z (hw V) hz
  · intro η hη
    apply colimit.hom_ext
    intro V
    rw [colimit.ι_desc, hη V (W V) (hw V)]
    rfl

/-- Paper: Complete §I.3.2.1. The pullback of nerves along an algebra map. -/
def commonMap (f : A ⟶ B) : common F A ⟶ common F B := (exists_commonMap F f).exists.choose

/-- Paper: Complete §I.3.2.1. On each stage, `commonMap` is given by `stageMap` followed by
the colimit inclusion. -/
theorem ι_commonMap (f : A ⟶ B) (V : generatingSets A.obj) (W : generatingSets B.obj)
    (hw : ∀ x ∈ V.val, f.hom.hom x ∈ W.val) :
    colimit.ι (stages F A) V ≫ commonMap F f = stageMap F f V W hw ≫ colimit.ι (stages F B) W :=
  (exists_commonMap F f).exists.choose_spec V W hw

/-- Paper: Complete §I.3.2.1. The identity map acts identically. -/
theorem commonMap_id (A : SmoothZ) : commonMap F (𝟙 A) = 𝟙 _ := by
  apply colimit.hom_ext
  intro V
  erw [ι_commonMap F (𝟙 A) V V (fun _ hx => hx), stageMap_id, Category.id_comp]

/-- Paper: Complete §I.3.2.1. Pullbacks compose. -/
theorem commonMap_comp (f : A ⟶ B) (g : B ⟶ C) :
    commonMap F (f ≫ g) = commonMap F f ≫ commonMap F g := by
  apply colimit.hom_ext
  intro V
  obtain ⟨W, hw⟩ := exists_targetStage f V
  obtain ⟨Z, hz⟩ := exists_targetStage g W
  erw [ι_commonMap F (f ≫ g) V Z (fun x hx => hz _ (hw x hx)), ← Category.assoc,
    ι_commonMap F f V W hw, Category.assoc, ι_commonMap F g W Z hz, ← Category.assoc,
    stageMap_comp F f g V W Z hw hz]
  rfl

/-- Paper: Complete §I.3.2.1. The cosimplicial algebra `E^•(A)` as a functor of `A`. -/
@[expose] def commonFunctor : SmoothZ ⥤ (SimplexCategory ⥤ CommAlgCat.{0} Habiro) where
  obj := common F
  map := commonMap F
  map_id := commonMap_id F
  map_comp := commonMap_comp F

/-- Paper: Complete Equation (I.1.6.1.2), p. 42. The underlying cosimplicial `ℋ`-module of `E^•(A)`. -/
@[expose] def cosimplicialModule (A : SmoothZ) : CosimplicialObject (ModuleCat.{0} Habiro) :=
  common F A ⋙ forget₂ (CommAlgCat.{0} Habiro) (AlgCat.{0} Habiro) ⋙
    forget₂ (AlgCat.{0} Habiro) (ModuleCat.{0} Habiro)

/-- Paper: Complete Equation (I.1.6.1.2), p. 42. `E(A) = Tot E^•(A)`, the cochain complex of the
cosimplicial module with the alternating sum of the cofaces.
Deviation: we use the unnormalized alternating complex. It is chain homotopy
equivalent to the normalized complex `N E^•` written in §10.4, so both give the same
object of the derived category. -/
@[expose] def totalComplex (A : SmoothZ) : CochainComplex (ModuleCat.{0} Habiro) ℕ :=
  (AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{0} Habiro)).obj
    (cosimplicialModule F A)

attribute [local instance] HasDerivedCategory.standard Stacks.DerivedProducts.hasProductsOfShape_nat

/-- Paper: Complete Equation (I.1.6.1.2), p. 42. `E(A)` as an object of `D(ℋ)`. -/
@[expose] def derivedTotal (A : SmoothZ) : DerivedCategory (ModuleCat.{0} Habiro) :=
  DerivedCategory.Q.obj ((totalComplex F A).extend ComplexShape.embeddingUpNat)

/-! ### Derived cyclotomic and Taylor completion -/

/-- Paper: Complete Equation (I.1.6.1.2), p. 42. The tower of cyclic `ℋ`-modules `ℋ/(x_r)` for a
sequence of scalars with `x_r ∣ x_{r+1}`, with the quotient maps. -/
@[expose] def quotientTower (x : ℕ → S) (hx : ∀ r, x r ∣ x (r + 1)) :
    ℕᵒᵖ ⥤ ModuleCat.{0} Habiro :=
  Functor.ofOpSequence (X := fun r => ModuleCat.of Habiro
      (Habiro ⧸ Ideal.span {algebraMap S Habiro (x r)}))
    (fun r => ModuleCat.ofHom (Ideal.Quotient.factorₐ Habiro (Ideal.span_singleton_le_span_singleton.mpr
      (map_dvd (algebraMap S Habiro) (hx r)))).toLinearMap)

/-- Paper: Complete Equation (I.1.6.1.2), p. 42. The derived quotients `K ⊗ᴸ_ℋ ℋ/(x_r)` with the
maps induced by the quotient maps. -/
@[expose] def derivedQuotientTower (K : DerivedCategory (ModuleCat.{0} Habiro)) (x : ℕ → S)
    (hx : ∀ r, x r ∣ x (r + 1)) : ℕᵒᵖ ⥤ DerivedCategory (ModuleCat.{0} Habiro) :=
  quotientTower x hx ⋙ DerivedCategory.singleFunctor (ModuleCat.{0} Habiro) 0 ⋙
    (canonicalDerivedTensorProductFunctor Habiro).obj K

/-- Paper: Complete §I.3.2.1. The scalars `a_r` divide one another. -/
theorem a_dvd_succ (r : ℕ) : a r ∣ a (r + 1) := ⟨_, a_succ r⟩

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. The powers of `h` divide one another. -/
theorem h_pow_dvd_succ (s : ℕ) : h ^ s ∣ h ^ (s + 1) := pow_dvd_pow h (Nat.le_succ s)

/-- Paper: Complete Equation (I.1.6.1.2), p. 42. `C` is the derived cyclotomic completion
`Rlim_r (K ⊗ᴸ_ℋ ℋ/(a_r))` of `K`. -/
@[expose] def IsCyclotomicCompletion (K C : DerivedCategory (ModuleCat.{0} Habiro)) : Prop :=
  IsDerivedLimit (derivedQuotientTower K a a_dvd_succ) C

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. `T` is the derived `h`-adic completion
`Rlim_s (K ⊗ᴸ_ℋ ℋ/hˢ)` of `K`. -/
@[expose] def IsTaylorCompletion (K T : DerivedCategory (ModuleCat.{0} Habiro)) : Prop :=
  IsDerivedLimit (derivedQuotientTower K (h ^ ·) h_pow_dvd_succ) T

/-- Paper: Complete Equation (I.1.6.1.2), p. 42. Non-vacuity: every object has a derived
cyclotomic completion. In particular `C_ℋ(A)` exists. -/
theorem exists_isCyclotomicCompletion (K : DerivedCategory (ModuleCat.{0} Habiro)) :
    ∃ C, IsCyclotomicCompletion K C :=
  exists_isDerivedLimit _

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. Non-vacuity: every object has a derived
`h`-adic completion. -/
theorem exists_isTaylorCompletion (K : DerivedCategory (ModuleCat.{0} Habiro)) :
    ∃ T, IsTaylorCompletion K T :=
  exists_isDerivedLimit _

section SweepComplete

open MonoidalCategory

-- Scalar linearity of the derived tensor product in the second variable, computed on
-- K-flat representatives as in StacksFrontier, `Stacks.DerivedTensor.map_smul_id_right`.
private theorem pm_tensor_smul (K L : DerivedCategory (ModuleCat.{0} Habiro)) (c : Habiro) :
    ((canonicalDerivedTensorProductFunctor Habiro).obj K).map (c • 𝟙 L) =
      c • 𝟙 (((canonicalDerivedTensorProductFunctor Habiro).obj K).obj L) := by
  obtain ⟨P, hP, ⟨eP⟩⟩ := CochainComplex.KFlat.exists_kFlat_representative K
  obtain ⟨Q, hQ, ⟨eQ⟩⟩ := CochainComplex.KFlat.exists_kFlat_representative L
  let T := canonicalDerivedTensorProduct Habiro
  change (T.tensor.obj K).map (c • 𝟙 L) = c • 𝟙 ((T.tensor.obj K).obj L)
  have hpq := T.comparison_naturality (𝟙 P) (c • 𝟙 Q) hP hP hQ hQ
  simp only [Functor.map_smul, DerivedCategory.Q.map_id, T.tensor.map_id, NatTrans.id_app,
    Category.id_comp] at hpq
  have ht : HomologicalComplex.tensorHom (𝟙 P) (c • 𝟙 Q) = c • 𝟙 (tensorObj P Q) := by
    ext1 n
    apply HomologicalComplex.mapBifunctor.hom_ext
    intro i j hij
    simp only [curriedTensor_obj_obj, HomologicalComplex.ι_mapBifunctorMap,
      HomologicalComplex.id_f, CategoryTheory.Functor.map_id, NatTrans.id_app,
      HomologicalComplex.smul_f_apply, curriedTensor_obj_map, MonoidalLinear.whiskerLeft_smul,
      whiskerLeft_id, Linear.smul_comp, Category.id_comp, Linear.comp_smul]
    exact (Category.comp_id _).symm
  have h₁ : (T.tensor.obj (DerivedCategory.Q.obj P)).map (c • 𝟙 (DerivedCategory.Q.obj Q)) =
      c • 𝟙 ((T.tensor.obj (DerivedCategory.Q.obj P)).obj (DerivedCategory.Q.obj Q)) := by
    rw [← cancel_mono (T.comparison P Q hP hQ).hom, hpq, ht, Functor.map_smul,
      DerivedCategory.Q.map_id]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.comp_id, Category.id_comp]
  have h₂ : (T.tensor.obj (DerivedCategory.Q.obj P)).map (c • 𝟙 L) =
      c • 𝟙 ((T.tensor.obj (DerivedCategory.Q.obj P)).obj L) := by
    rw [← cancel_epi ((T.tensor.obj (DerivedCategory.Q.obj P)).map eQ.hom), ← Functor.map_comp]
    simp only [Linear.comp_smul, Category.comp_id]
    rw [show c • eQ.hom = (c • 𝟙 _) ≫ eQ.hom by
      rw [Linear.smul_comp, Category.id_comp], Functor.map_comp, h₁]
    simp only [Linear.smul_comp, Category.id_comp]
  change (T.tensor.obj K).map _ = _
  have hnat := (T.tensor.map eP.hom).naturality (c • 𝟙 L)
  rw [← cancel_epi ((T.tensor.mapIso eP).app L).hom]
  dsimp only [Iso.app_hom, Functor.mapIso_hom]
  rw [← hnat, h₂]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

-- A scalar in the ideal acts as zero on the cyclic quotient module.
private theorem pm_quotient_smul_zero (x : S) (c : Habiro)
    (hc : c ∈ Ideal.span {algebraMap S Habiro x}) :
    c • 𝟙 (ModuleCat.of Habiro (Habiro ⧸ Ideal.span {algebraMap S Habiro x})) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective m
  change c • Ideal.Quotient.mk _ y = 0
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ hc)

-- A scalar in the `r`-th ideal acts as zero on the `r`-th derived quotient.
private theorem pm_tower_smul_zero (K : DerivedCategory (ModuleCat.{0} Habiro)) (x : ℕ → S)
    (hx : ∀ r, x r ∣ x (r + 1)) (r : ℕ) (c : Habiro)
    (hc : c ∈ Ideal.span {algebraMap S Habiro (x r)}) :
    c • 𝟙 ((derivedQuotientTower K x hx).obj ⟨r⟩) = 0 := by
  change c • 𝟙 (((canonicalDerivedTensorProductFunctor Habiro).obj K).obj
    ((DerivedCategory.singleFunctor (ModuleCat.{0} Habiro) 0).obj
      (ModuleCat.of Habiro (Habiro ⧸ Ideal.span {algebraMap S Habiro (x r)})))) = 0
  rw [← pm_tensor_smul, ← (DerivedCategory.singleFunctor (ModuleCat.{0} Habiro) 0).map_id,
    ← Functor.map_smul, pm_quotient_smul_zero (x r) c hc, Functor.map_zero, Functor.map_zero]

end SweepComplete

section QuotientTriangles

local notation "D" => DerivedCategory (ModuleCat Habiro)
local notation "ι₀" => DerivedCategory.singleFunctor (ModuleCat Habiro) 0
local notation "H₀" => ModuleCat.of Habiro Habiro
local notation "τ" => canonicalDerivedTensorProductFunctor Habiro

/-- The two-term free resolution of a quotient by a regular scalar. -/
private def principalSeq (r : Habiro) : ShortComplex (ModuleCat.{0} Habiro) :=
  ShortComplex.mk (r • 𝟙 H₀)
    (ModuleCat.ofHom (Ideal.Quotient.mkₐ Habiro (Ideal.span {r})).toLinearMap) (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro y
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right r y)))

private theorem principal_exact {r : Habiro} (hr : IsLeftRegular r) :
    (principalSeq r).ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ (fun (y : Habiro) => ?_) hr
    (@Ideal.Quotient.mk_surjective Habiro _ (Ideal.span {r}) _)
  change Ideal.Quotient.mk (Ideal.span {r}) y = 0 ↔ ∃ x : Habiro, r * x = y
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact exists_congr fun _ => eq_comm

variable (x : ℕ → S)

private theorem principal_compat (hx : ∀ n, x n ∣ x (n+1)) {n m : ℕ} (hnm : n ≤ m) :
    (principalSeq (algebraMap S Habiro (x m))).g ≫ (quotientTower x hx).map (homOfLE hnm).op =
      (principalSeq (algebraMap S Habiro (x n))).g := by
  induction hnm with
  | refl =>
    erw [show (homOfLE (le_refl n)).op = 𝟙 _ from rfl, (quotientTower x hx).map_id,
      Category.comp_id]
  | @step m h ih =>
    erw [show (homOfLE (Nat.le.step h)).op =
        (homOfLE (Nat.le_succ m)).op ≫ (homOfLE h).op from rfl,
      Functor.map_comp, ← Category.assoc]
    have hstep : (principalSeq (algebraMap S Habiro (x (m+1)))).g ≫
        (quotientTower x hx).map (homOfLE (Nat.le_succ m)).op =
        (principalSeq (algebraMap S Habiro (x m))).g := by
      unfold quotientTower
      erw [Functor.ofOpSequence_map_homOfLE_succ]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro y
      rfl
    erw [hstep, ih]

private def principalMap (hx : ∀ n, x n ∣ x (n+1)) {n m : ℕ} (hnm : n ≤ m) (b : Habiro)
    (hb : algebraMap S Habiro (x m) = algebraMap S Habiro (x n) * b) :
    principalSeq (algebraMap S Habiro (x m)) ⟶ principalSeq (algebraMap S Habiro (x n)) :=
  ShortComplex.homMk (b • 𝟙 H₀) (𝟙 H₀) ((quotientTower x hx).map (homOfLE hnm).op) (by
    change (b • 𝟙 H₀) ≫ (algebraMap S Habiro (x n) • 𝟙 H₀) =
      (algebraMap S Habiro (x m) • 𝟙 H₀) ≫ 𝟙 H₀
    rw [hb, Linear.comp_smul, Category.comp_id, Category.comp_id, mul_smul])
    (by erw [Category.id_comp]; exact (principal_compat x hx hnm).symm)

private theorem principal_dist (K : D) {r : Habiro} (hr : IsLeftRegular r) :
    let T := canonicalDerivedTensorProduct Habiro
    letI := T.commShift_right K
    let G := T.tensor.obj K
    Triangle.mk (r • 𝟙 (G.obj ((ι₀).obj H₀))) (G.map ((ι₀).map (principalSeq r).g))
      (G.mapTriangle.obj (principal_exact hr).singleTriangle).mor₃ ∈ distTriang D := by
  let T := canonicalDerivedTensorProduct Habiro
  let := T.commShift_right K
  let := T.exact_right K
  let G := T.tensor.obj K
  have hd := G.map_distinguished _ (principal_exact hr).singleTriangle_distinguished
  have he : G.map ((ι₀).map (r • 𝟙 H₀)) = r • 𝟙 (G.obj ((ι₀).obj H₀)) := by
    rw [Functor.map_smul, (ι₀).map_id]
    exact pm_tensor_smul K _ _
  dsimp only
  rw [← he]
  exact hd

/-- Tensor the short exact sequences with K. Naturality of the boundary
for the maps of short complexes gives the transition multiplier on every interval. -/
private def principalTriangles (hx : ∀ n, x n ∣ x (n+1)) (K : D)
    (hr : ∀ n, IsLeftRegular (algebraMap S Habiro (x n))) :
    Milnor.Quotients (derivedQuotientTower K x hx) (((τ).obj K).obj ((ι₀).obj H₀))
      (fun n => algebraMap S Habiro (x n)) := by
  let T := canonicalDerivedTensorProduct Habiro
  letI := T.commShift_right K
  let G := T.tensor.obj K
  refine ⟨fun n => G.map ((ι₀).map (principalSeq (algebraMap S Habiro (x n))).g),
    fun n => (G.mapTriangle.obj (principal_exact (hr n)).singleTriangle).mor₃,
    fun n => principal_dist K (hr n), ?_, ?_⟩
  · intro n m hnm
    exact (G.map_comp _ _).symm.trans (congrArg G.map
      (((ι₀).map_comp _ _).symm.trans (congrArg (ι₀).map (principal_compat x hx hnm))))
  · intro n m hnm b hb
    let φ := ShortComplex.ShortExact.singleTriangle.map (principal_exact (hr m))
      (principal_exact (hr n)) (principalMap x hx hnm b hb)
    let ψ := G.mapTriangle.map φ
    have hψ : ψ.hom₁ = b • 𝟙 (G.obj ((ι₀).obj H₀)) := by
      change G.map ((ι₀).map (b • 𝟙 H₀)) = _
      rw [Functor.map_smul, (ι₀).map_id]
      exact pm_tensor_smul K _ _
    refine ψ.comm₃.symm.trans ?_
    erw [hψ, Functor.map_smul, (shiftFunctor D (1 : ℤ)).map_id, Linear.comp_smul]
    exact congrArg (b • ·) (Category.comp_id _)

/-- The two-term resolution detects a derived quotient isomorphism by
invertibility of the corresponding scalar on the cone. -/
private theorem principal_isIso_iff {K C W : D} {η : K ⟶ C}
    {v : C ⟶ W} {w : W ⟶ K⟦(1 : ℤ)⟧} (hd : Triangle.mk η v w ∈ distTriang D)
    {r : Habiro} (hr : IsLeftRegular r) :
    IsIso (((τ).map η).app ((ι₀).obj (ModuleCat.of Habiro (Habiro ⧸ Ideal.span {r})))) ↔
      IsIso (r • 𝟙 W) := by
  let M := (ι₀).obj (ModuleCat.of Habiro (Habiro ⧸ Ideal.span {r}))
  let T := canonicalDerivedTensorProduct Habiro
  let G := T.tensor.flip.obj M
  let := T.commShift_left M
  have := T.exact_left M
  refine (Triangle.isZero₃_iff_isIso₁ _ (G.map_distinguished _ hd)).symm.trans
    ((Triangle.isZero₃_iff_isIso₁ _ (principal_dist W hr)).trans ?_)
  let E := derivedTensorProductRightUnitorIso W
  change IsIso (r • 𝟙 ((T.tensor.obj W).obj ((ι₀).obj H₀))) ↔ IsIso (r • 𝟙 W)
  have he : (r • 𝟙 ((T.tensor.obj W).obj ((ι₀).obj H₀))) ≫ E.hom = E.hom ≫ (r • 𝟙 W) := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  constructor
  · intro hi
    have hh : IsIso (E.hom ≫ (r • 𝟙 W)) := he ▸ inferInstance
    exact IsIso.of_isIso_comp_left E.hom _
  · intro hi
    have hh : IsIso ((r • 𝟙 ((T.tensor.obj W).obj ((ι₀).obj H₀))) ≫ E.hom) := he.symm ▸ inferInstance
    exact IsIso.of_isIso_comp_right _ E.hom

private theorem tower_comparison (hx : ∀ n, x n ∣ x (n+1)) {K C : D}
    (hr : ∀ n, IsLeftRegular (algebraMap S Habiro (x n)))
    (hC : IsDerivedLimit (derivedQuotientTower K x hx) C) :
    ∃ η : K ⟶ C, ∀ (r : Habiro), IsLeftRegular r → ∀ c : ℕ,
      (∀ n, ∃ b, algebraMap S Habiro (x (n+c)) = algebraMap S Habiro (x n) * b ∧ r ^ 2 ∣ b) →
      IsIso (((τ).map η).app ((ι₀).obj (ModuleCat.of Habiro (Habiro ⧸ Ideal.span {r})))) := by
  obtain ⟨η, hη⟩ := (principalTriangles x hx K hr).exists_map hC
  obtain ⟨W, v, w, hd⟩ := distinguished_cocone_triangle η
  refine ⟨(derivedTensorProductRightUnitorIso K).inv ≫ η, fun r hr' c hc => ?_⟩
  have hi := (principal_isIso_iff hd hr').mpr (hη hd r c hc)
  rw [Functor.map_comp, NatTrans.comp_app]
  infer_instance

/-- Every block of m factors contains one indexed by a multiple of m. -/
private theorem interval_dvd {t : S} (ht : IsTaylorOrCyclotomic t) :
    ∃ m : ℕ, ∀ n : ℕ, a n * t ∣ a (n+m) := by
  obtain ⟨m, hm, hd⟩ : ∃ m : ℕ, 0 < m ∧ t ∣ 1 - Polynomial.X ^ m := by
    rcases ht with rfl | ⟨m, hm, rfl⟩
    · exact ⟨1, Nat.one_pos, -1, by rw [h]; ring⟩
    · exact ⟨m, Nat.zero_lt_one.trans hm,
        (Polynomial.cyclotomic.dvd_X_pow_sub_one m ℤ).trans ⟨-1, by ring⟩⟩
  have dvd_a {i j : ℕ} (hij : i ≤ j) : a i ∣ a j :=
    Ideal.span_singleton_le_span_singleton.mp (habiroSystem.anti hij)
  refine ⟨m, fun n => ?_⟩
  have hlo := Nat.lt_mul_div_succ n hm
  have hup : m * (n / m + 1) ≤ n + m := by
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_lt_of_lt hlo))
  rw [hj] at hlo hup
  apply Dvd.dvd.trans _ (dvd_a hup)
  rw [a_succ]
  refine mul_dvd_mul (dvd_a (Nat.le_of_lt_succ hlo)) (hd.trans ?_)
  rw [← Nat.succ_eq_add_one, ← hj, pow_mul]
  exact one_sub_dvd_one_sub_pow _ _

private theorem interval_pow_dvd {t : S} (ht : IsTaylorOrCyclotomic t) (s : ℕ) :
    ∃ c : ℕ, ∀ n : ℕ, ∃ b, algebraMap S Habiro (a (n+c)) = algebraMap S Habiro (a n) * b ∧
      algebraMap S Habiro (t ^ s) ^ 2 ∣ b := by
  obtain ⟨m, hm⟩ := interval_dvd ht
  have hpow (k n : ℕ) : a n * t ^ k ∣ a (n + m * k) := by
    induction k with
    | zero => simp only [pow_zero, mul_one, mul_zero, add_zero, dvd_refl]
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, Nat.mul_succ, ← Nat.add_assoc]
      exact (mul_dvd_mul_right ih t).trans (hm _)
  refine ⟨m * (s * 2), fun n => ?_⟩
  obtain ⟨b, hb⟩ := hpow (s * 2) n
  refine ⟨algebraMap S Habiro (t ^ s) ^ 2 * algebraMap S Habiro b, ?_, dvd_mul_right _ _⟩
  rw [hb, mul_assoc, pow_mul, map_mul, map_mul, map_pow]

end QuotientTriangles

/-- Paper: Complete Proposition I.3.2.1.3 (proof), p. 84. For any complex `K` and any derived
cyclotomic completion `C` of `K`, there is a morphism `η : K ⟶ C` inducing an
isomorphism on derived quotients modulo `tˢ` simultaneously for all `t = h` or
`t = Φ_m(q)`, `m > 1`, and all `s ≥ 1`. Naturality of `η` identifies both the
`h`-adic quotient towers and the Bockstein triangles for `t, t²`. -/
theorem cyclotomicCompletion_quotient {K C : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion K C) :
    ∃ η : K ⟶ C, ∀ {t : S}, IsTaylorOrCyclotomic t → ∀ {s : ℕ}, 1 ≤ s →
      let M := (DerivedCategory.singleFunctor (ModuleCat.{0} Habiro) 0).obj
        (ModuleCat.of Habiro (Habiro ⧸ Ideal.span {algebraMap S Habiro (t ^ s)}))
      IsIso (((canonicalDerivedTensorProductFunctor Habiro).map η).app M) := by
  obtain ⟨η, hη⟩ := tower_comparison a a_dvd_succ (fun n => (a_isRegular n).left) hC
  refine ⟨η, fun {t} ht {s} _ => ?_⟩
  obtain ⟨c, hc⟩ := interval_pow_dvd ht s
  have hr : IsLeftRegular (algebraMap S Habiro (t ^ s)) := by
    rw [map_pow]
    exact IsLeftRegular.pow s (isRegular_of_isTaylorOrCyclotomic ht).left
  exact hη _ hr c hc

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. The complex `𝒦(A)` of Definition 7.1.1 as a
complex of `ℋ`-modules through the Taylor homomorphism. -/
@[expose] def taylorRestrictedCochains (A : SmoothZ) : DerivedCategory (ModuleCat.{0} Habiro) :=
  DerivedCategory.Q.obj ((((ModuleCat.restrictScalars.{0} taylor).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj (cochains.obj A)).extend ComplexShape.embeddingUpNat)

-- TODO(later): ADII p. 33 (paragraph after Proposition 10.1.1, TeX lines 2523–2527)
-- asserts that for a smooth scheme `Y`, étale hypersheafification of the affine functor
-- `C_ℋ` followed by derived global sections recovers `RΓ(Y_ét, 𝒦_Y)` after Taylor
-- completion. The functorial affine input now exists:
-- `Masullo.ADII.Hab.habiroCohomology : SmoothZ ⥤ D(ℋ)`
-- (`TaylorComparison/Functorial.lean`). Only the global étale comparison itself (feeding
-- this functor to the étale sections of §7.3, `Sec7h`) remains open and is not stated here.

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. The left side is derived `h`-complete. -/
theorem taylorCompletion_complete {K T : DerivedCategory (ModuleCat.{0} Habiro)}
    (hT : IsTaylorCompletion K T) :
    IsDerivedComplete (Ideal.span {algebraMap S Habiro h}) T := by
  obtain ⟨p, δ, hdist⟩ := hT
  intro f hf
  have hterm : ∀ n : ℕ, IsDerivedCompleteAt
      ((derivedQuotientTower K (h ^ ·) h_pow_dvd_succ).obj ⟨n⟩) f := fun n => by
    apply isDerivedCompleteAt_of_isNilpotent
    refine ⟨n, ?_⟩
    have hfn : f ^ n ∈ Ideal.span {algebraMap S Habiro (h ^ n)} := by
      rw [map_pow, ← Ideal.span_singleton_pow]
      exact Ideal.pow_mem_pow hf n
    apply CategoryTheory.End.ext
    rw [smul_id_pow]
    exact pm_tower_smul_zero K (h ^ ·) h_pow_dvd_succ n (f ^ n) hfn
  have hprod := isDerivedCompleteAt_pi hterm
  exact isDerivedCompleteAt_of_distTriang hdist hprod hprod

/-! ### Comparison of the finite nerves and their filtered colimits -/

section TaylorNerve

open scoped Simplicial
local notation "U₀" => Taylor.underlying
local notation "U₁" => Taylor.restricted
local notation "H" => algebraMap S Habiro h

private def finiteTaylor {e : ℕ} {R : Type} [CommRing R] [Algebra S R]
    (U : ToricPresentation e R) : cech habiroData U ⋙ U₀ ⟶ finiteCech U ⋙ U₁ where
  app a := Taylor.map (U.blocks a.len)
  naturality a b f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact Taylor.natural _ _ (blockPresentationMap U f.toOrderHom)

variable (A)

private def leftCocone (a : SimplexCategory) :=
  (U₀).mapCocone (((evaluation SimplexCategory (CommAlgCat.{0} Habiro)).obj a).mapCocone
    (colimit.cocone (stages habiroData A)))

private def rightCocone (a : SimplexCategory) :=
  (U₁).mapCocone (((evaluation SimplexCategory (CommAlgCat.{0} Sh)).obj a).mapCocone
    (colimit.cocone (Affine.stages A)))

private def leftColimit (a : SimplexCategory) :
    IsColimit ((forget (ModuleCat.{0} Habiro)).mapCocone (leftCocone A a)) := by
  let := generatingSets_filtered A
  exact isColimitOfPreserves (forget (CommAlgCat.{0} Habiro))
    (isColimitOfPreserves ((evaluation SimplexCategory (CommAlgCat.{0} Habiro)).obj a)
      (colimit.isColimit (stages habiroData A)))

private def rightColimit (a : SimplexCategory) :
    IsColimit ((forget (ModuleCat.{0} Habiro)).mapCocone (rightCocone A a)) := by
  let := generatingSets_filtered A
  exact isColimitOfPreserves (forget (CommAlgCat.{0} Sh))
    (isColimitOfPreserves ((evaluation SimplexCategory (CommAlgCat.{0} Sh)).obj a)
      (colimit.isColimit (Affine.stages A)))

private def stagesTaylor (a : SimplexCategory) :
    (stages habiroData A ⋙ (evaluation _ _).obj a) ⋙ U₀ ⟶
    (Affine.stages A ⋙ (evaluation _ _).obj a) ⋙ U₁ where
  app V := (finiteTaylor (stage A V)).app a
  naturality V W i := by
    let hw : ∀ x ∈ V.val, (𝟙 A : A ⟶ A).hom.hom x ∈ W.val := fun _ hx => leOfHom i hx
    let v := labelMap (𝟙 A) V W hw
    obtain ⟨g, hgJ, hg, eg⟩ := substitution_app habiroData (stage A V) (stage A W) _ v
      (stage_eval_labelMap (𝟙 A) V W hw) a
    obtain ⟨f, hf, ef⟩ := Affine.substitution_spec (stage A V) (stage A W) _ v
      (labelMap_eval (𝟙 A) V W hw) a
    have e : f = g := pm_ext (hf.trans hg.symm)
    subst f
    change (U₀).map ((stageMap habiroData (𝟙 A) V W hw).app a) ≫ _ =
      _ ≫ (U₁).map ((Affine.stageMap (𝟙 A) V W hw).app a)
    unfold stageMap
    rw [eg]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (Taylor.natural _ _ g x).trans (RingHom.congr_fun ef _).symm

private def moduleColimit (a : SimplexCategory) : IsColimit (leftCocone A a) := by
  let := generatingSets_filtered A
  exact isColimitOfReflects (forget (ModuleCat.{0} Habiro)) (leftColimit A a)

private def taylorAt (a : SimplexCategory) : (leftCocone A a).pt ⟶ (rightCocone A a).pt :=
  (moduleColimit A a).desc ⟨_, stagesTaylor A a ≫ (rightCocone A a).ι⟩

private theorem taylorAt_fac (a : SimplexCategory) (V : generatingSets A.obj) :
    (leftCocone A a).ι.app V ≫ taylorAt A a =
      (stagesTaylor A a).app V ≫ (rightCocone A a).ι.app V :=
  (moduleColimit A a).fac ⟨_, stagesTaylor A a ≫ (rightCocone A a).ι⟩ V

private theorem taylorAt_reduction (a : SimplexCategory) : Reduction H (taylorAt A a) := by
  let := generatingSets_filtered A
  exact Reduction.filtered (leftColimit A a) (rightColimit A a) (stagesTaylor A a)
    (fun V => Taylor.reduction ((stage A V).blocks a.len)) (taylorAt A a) (taylorAt_fac A a)

private def taylorNerve :
    cosimplicialModule habiroData A ⟶ Affine.common A ⋙ U₁ where
  app := taylorAt A
  naturality a b f := by
    apply (moduleColimit A a).hom_ext
    intro V
    have hl : (leftCocone A a).ι.app V ≫ (cosimplicialModule habiroData A).map f =
        (cech habiroData (stage A V) ⋙ U₀).map f ≫ (leftCocone A b).ι.app V :=
      (Functor.whiskerRight (colimit.ι (stages habiroData A) V) U₀).naturality f |>.symm
    have hr : (rightCocone A a).ι.app V ≫ (Affine.common A ⋙ U₁).map f =
        (finiteCech (stage A V) ⋙ U₁).map f ≫ (rightCocone A b).ι.app V :=
      (Functor.whiskerRight (colimit.ι (Affine.stages A) V) U₁).naturality f |>.symm
    erw [← Category.assoc, hl, Category.assoc, taylorAt_fac, ← Category.assoc,
      ← Category.assoc ((leftCocone A a).ι.app V), taylorAt_fac, Category.assoc ((stagesTaylor A a).app V), hr,
      ← Category.assoc]
    exact congrArg (· ≫ (rightCocone A b).ι.app V) ((finiteTaylor (stage A V)).naturality f)

private theorem taylorNerve_cone :
    let g := (AlgebraicTopology.alternatingCofaceMapComplex _).map (taylorNerve A)
    IsIso (H • 𝟙 (DerivedCategory.Q.obj (CochainComplex.mappingCone
      (HomologicalComplex.extendMap g ComplexShape.embeddingUpNat)))) :=
  Reduction.cone (g := (AlgebraicTopology.alternatingCofaceMapComplex _).map (taylorNerve A))
    (fun n => taylorAt_reduction A ⦋n⦌)

end TaylorNerve

/-! ### Mapping into derived `h`-complete complexes -/

section CompleteTargets

local notation "H" => algebraMap S Habiro h
local notation "D" => DerivedCategory (ModuleCat Habiro)

/-- A map from an object on which h is invertible gives a sequence of maps
each divisible by h via the next. Derived completeness forces that sequence to vanish. -/
private theorem orthogonal {W Y : D} (hw : IsIso (H • 𝟙 W))
    (hy : IsDerivedCompleteAt Y H) (g : W ⟶ Y) : g = 0 := by
  let v := inv (H • 𝟙 W)
  let a : ℕ → (W ⟶ Y) := fun n => (v ≫ ·)^[n] g
  have ha (n : ℕ) : H • a (n+1) = a n := by
    rw [show a (n+1) = v ≫ a n from Function.iterate_succ_apply' _ n g,
      ← Linear.smul_comp]
    have hv : H • v = 𝟙 W := by
      simpa only [Linear.smul_comp, Category.id_comp] using IsIso.hom_inv_id (H • 𝟙 W)
    rw [hv, Category.id_comp]
  have := isDerivedCompleteAt_iff_isIso.mp hy
  have hz : Pi.lift a = 0 := by
    rw [← cancel_mono (oneSubSmulShift Y H), zero_comp]
    apply Pi.hom_ext
    intro n
    rw [Category.assoc, oneSubSmulShift_π, Preadditive.comp_sub, Linear.comp_smul,
      Pi.lift_comp_π, Pi.lift_comp_π, ha, sub_self, zero_comp]
  exact (Pi.lift_comp_π a 0).symm.trans (by rw [hz, zero_comp])

/-- Precomposition is bijective on maps to every derived h-complete target. -/
private def Universal {K C : D} (η : K ⟶ C) : Prop :=
  ∀ Y : D, IsDerivedCompleteAt Y H → Function.Bijective (fun g : C ⟶ Y => η ≫ g)

private theorem universal_of_cone {K C W : D} {η : K ⟶ C}
    {v : C ⟶ W} {w : W ⟶ K⟦(1 : ℤ)⟧} (hd : Triangle.mk η v w ∈ distTriang D)
    (hw : IsIso (H • 𝟙 W)) : Universal η := by
  intro Y hy
  constructor
  · intro f g he
    obtain ⟨k, hk⟩ := Triangle.yoneda_exact₂ _ hd (f-g)
      (by rw [Preadditive.comp_sub, sub_eq_zero]; exact he)
    exact sub_eq_zero.mp (hk.trans (by rw [orthogonal hw hy k, comp_zero]))
  · intro f
    have hw' : IsIso (H • 𝟙 (W⟦(-1 : ℤ)⟧)) := by
      rw [← (shiftFunctor D (-1 : ℤ)).map_id, ← Functor.map_smul]
      infer_instance
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hd) f
      (orthogonal hw' hy _)
    exact ⟨g, hg.symm⟩

private theorem universal_iso {K L T : D} {u : K ⟶ L} {v : K ⟶ T}
    (hu : Universal u) (hv : Universal v) (hl : IsDerivedCompleteAt L H)
    (ht : IsDerivedCompleteAt T H) : Nonempty (T ≅ L) := by
  obtain ⟨f, hf⟩ := (hv L hl).surjective u
  obtain ⟨g, hg⟩ := (hu T ht).surjective v
  change v ≫ f = u at hf
  change u ≫ g = v at hg
  refine ⟨f, g, (hv T ht).injective ?_, (hu L hl).injective ?_⟩
  · simp only [← Category.assoc, hf, hg, Category.comp_id]
  · simp only [← Category.assoc, hg, hf, Category.comp_id]

private theorem universal_of_mod {K C : D} {η : K ⟶ C}
    (hi : IsIso (((canonicalDerivedTensorProductFunctor Habiro).map η).app
      ((DerivedCategory.singleFunctor (ModuleCat.{0} Habiro) 0).obj
        (ModuleCat.of Habiro (Habiro ⧸ Ideal.span {H}))))) : Universal η := by
  obtain ⟨W, v, w, hd⟩ := distinguished_cocone_triangle η
  exact universal_of_cone hd ((principal_isIso_iff hd
    (isRegular_of_isTaylorOrCyclotomic isTaylorOrCyclotomic_h).left).mp hi)

private theorem universal_composite {K C T : D} (hC : IsCyclotomicCompletion K C)
    (hT : IsTaylorCompletion C T) : ∃ η : K ⟶ T, Universal η := by
  obtain ⟨u, hu⟩ := cyclotomicCompletion_quotient hC
  have hu' := hu isTaylorOrCyclotomic_h (le_refl 1)
  dsimp only at hu'
  rw [pow_one] at hu'
  have hr := (isRegular_of_isTaylorOrCyclotomic isTaylorOrCyclotomic_h).left
  have hreg (n : ℕ) : IsLeftRegular (algebraMap S Habiro (h ^ n)) := by
    rw [map_pow]
    exact IsLeftRegular.pow n hr
  obtain ⟨v, hv⟩ := tower_comparison (h ^ ·) h_pow_dvd_succ hreg hT
  have hv' := hv H hr 2 (fun n => ⟨H ^ 2, by simp only [pow_add, map_mul, map_pow], dvd_refl _⟩)
  refine ⟨u ≫ v, universal_of_mod ?_⟩
  rw [Functor.map_comp, NatTrans.comp_app]
  infer_instance

private theorem universal_post_iso {K C L : D} {u : K ⟶ C} (hu : Universal u) (e : C ≅ L) :
    Universal (u ≫ e.hom) := by
  intro Y hY
  have hb : Function.Bijective (fun g : L ⟶ Y => e.hom ≫ g) :=
    ⟨fun _ _ he => (cancel_epi e.hom).mp he,
      fun g => ⟨e.inv ≫ g, by simp only [Iso.hom_inv_id_assoc]⟩⟩
  simp only [Category.assoc]
  exact (hu Y hY).comp hb

end CompleteTargets

/-- Paper: Complete Proposition I.3.2.1.3, p. 84. Taylor comparison: for `C = C_ℋ(A)` the derived
`h`-adic completion `Rlim_s (C_ℋ(A) ⊗ᴸ_ℋ ℋ/hˢ)` is equivalent to `𝒦(A)`.
Deviation: the paper asserts a natural equivalence. Derived limits are unique only
up to non-unique isomorphism, so the equivalence is stated for each `A`, for every
choice of the two derived limits. The comparison is in `D(ℋ)`, with `𝒦(A)` restricted
along the Taylor homomorphism. -/
theorem taylor_comparison (A : SmoothZ) {C T : DerivedCategory (ModuleCat.{0} Habiro)}
    (hC : IsCyclotomicCompletion (derivedTotal habiroData A) C) (hT : IsTaylorCompletion C T) :
    Nonempty (T ≅ taylorRestrictedCochains A) := by
  obtain ⟨v, hv⟩ := universal_composite hC hT
  let f := HomologicalComplex.extendMap
    ((AlgebraicTopology.alternatingCofaceMapComplex _).map (taylorNerve A))
    ComplexShape.embeddingUpNat
  have hu : Universal (DerivedCategory.Q.map f) :=
    universal_of_cone (DerivedCategory.mappingCone_triangle_distinguished f) (taylorNerve_cone A)
  obtain ⟨e⟩ := Taylor.normalize_iso (Affine.common A)
  have hl := Taylor.restrict_complete (cochains.obj A)
    (cochains_complete A _ (Ideal.mem_span_singleton_self _))
  have ht := taylorCompletion_complete hT _ (Ideal.mem_span_singleton_self _)
  exact universal_iso (universal_post_iso hu e) hv hl ht

end Masullo.ADII.Hab
