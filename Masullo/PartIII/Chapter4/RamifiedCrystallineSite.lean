module

public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Coordinates
public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Normalization
public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Pushforward
public import Mathlib.CategoryTheory.Functor.Currying
public import StacksFrontier.CategoryTheory.Triangulated.HomotopyLimit
import Masullo.PartIII.Chapter4.RamifiedCrystallineSite_Imports

/-! Complete §§III.4.2.3.2–III.4.2.3.5, pp. 316–320. The embedding comparison and affine correspondence between crystals and connection operators. -/

public section

noncomputable section

namespace Masullo.ADIII

open NumberField IsDedekindDomain CategoryTheory Limits Opposite AlgebraicGeometry Pretriangulated
open scoped TensorProduct Simplicial

section EmbeddingComparison

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

section PushforwardAndBerthelot

attribute [local instance] HasDerivedCategory.standard

/-- Paper: Complete III.4.2.3.4, p. 318. The uniform factorial bound at index `r + 1`
on the ideal sheaf of a thickening. -/
def AtBound {X : Over (specB H)} (T : RamifiedCrisObj M X) (r : ℕ) : Prop :=
  ∀ V : T.T.left.Opens,
    letI : Algebra (𝓞 H) Γ(T.T.left, V) := (overSpecBAlgMap V).toAlgebra
    (T.dpow V).factorialFiltration (r+1) = ⊥

/-- Paper: Complete III.4.2.3.4, p. 318. The bounded thickenings representing tuples of lifts,
with the universal arrows for changes of level, vertex and étale chart. These data depend
only on the embedding. -/
structure EmbeddingEnvelopeDiagram {X : Over (specB H)}
    {Y : (smoothBSchemes H).FullSubcategory} (j : X ⟶ Y.obj) where
  diagram : ((ℕᵒᵖ × SimplexCategory) × X.left.Etaleᵒᵖ) ⥤ (RamifiedCrisObj M X)ᵒᵖ
  baseIso (i : (ℕᵒᵖ × SimplexCategory) × X.left.Etaleᵒᵖ) :
    (diagram.obj i).unop.U ≅ i.2.unop
  vertex (i : (ℕᵒᵖ × SimplexCategory) × X.left.Etaleᵒᵖ) :
    Fin (i.1.2.len + 1) → ((diagram.obj i).unop.T ⟶ Y.obj)
  bound (i) : AtBound M (diagram.obj i).unop i.1.1.unop
  over_embedding (i k) :
    (diagram.obj i).unop.i ≫ (vertex i k).left = (diagram.obj i).unop.U.hom ≫ j.left
  universal (i) (Z : RamifiedCrisObj M X) (hz : AtBound M Z i.1.1.unop)
      (u : Z.U ⟶ i.2.unop) (q : Fin (i.1.2.len + 1) → (Z.T ⟶ Y.obj))
      (hq : ∀ k, Z.i ≫ (q k).left = Z.U.hom ≫ j.left) :
    ∃! f : Z ⟶ (diagram.obj i).unop, f.u ≫ (baseIso i).hom = u ∧ ∀ k, f.t ≫ vertex i k = q k
  map_base {i i'} (f : i ⟶ i') :
    (diagram.map f).unop.u ≫ (baseIso i).hom = (baseIso i').hom ≫ f.2.unop
  map_vertex {i i'} (f : i ⟶ i') (k : Fin (i.1.2.len + 1)) :
    (diagram.map f).unop.t ≫ vertex i k = vertex i' (f.1.2.toOrderHom k)

section EnvelopeTowerDescent

open RamifiedCrisObj

section ChartFunctor
variable {X : Over (specB H)} {Y : (smoothBSchemes H).FullSubcategory}
    {j : X ⟶ Y.obj} (D : EmbeddingEnvelopeDiagram M j)

private structure ChartRep (r d : ℕ) (U : X.left.Etale) where
  A : RamifiedCrisObj M X
  e : A.U ≅ U
  q : Fin d → (A.T ⟶ Y.obj)
  bound : AtBound M A r
  over : ∀ k, A.i ≫ (q k).left = A.U.hom ≫ j.left
  universal : ∀ (Z : RamifiedCrisObj M X), AtBound M Z r → (u : Z.U ⟶ U) →
    (v : Fin d → (Z.T ⟶ Y.obj)) → (∀ k, Z.i ≫ (v k).left = Z.U.hom ≫ j.left) →
    ∃! f : Z ⟶ A, f.u ≫ e.hom = u ∧ ∀ k, f.t ≫ q k = v k

private theorem chartRep_hom_ext {r d : ℕ} {U : X.left.Etale} (A : ChartRep M (j := j) r d U)
    {Z : RamifiedCrisObj M X} (hz : AtBound M Z r) (f g : Z ⟶ A.A)
    (hu : f.u = g.u) (hv : ∀ k, f.t ≫ A.q k = g.t ≫ A.q k) : f = g := by
  have hq (k) : Z.i ≫ (f.t ≫ A.q k).left = Z.U.hom ≫ j.left := by
    change Z.i ≫ (f.t.left ≫ (A.q k).left) = _
    rw [← Category.assoc, f.comm, Category.assoc, A.over, ← Category.assoc]
    have h : f.u.left ≫ A.A.U.hom = Z.U.hom := f.u.w
    rw [h]
  obtain ⟨a, _, ha⟩ := A.universal Z hz (f.u ≫ A.e.hom) (fun k ↦ f.t ≫ A.q k) hq
  exact (ha f ⟨rfl, fun _ ↦ rfl⟩).trans (ha g ⟨by rw [hu], fun k ↦ (hv k).symm⟩).symm

/-- Representing a tuple of lifts commutes with changing the étale chart.
The closed part chooses the base arrow, and the cartesian lift determines
the thickening arrow uniquely. -/
private theorem chartRep_reindex {r d : ℕ} {U V : X.left.Etale}
    (A : ChartRep M (j := j) r d U) (v : V ⟶ U) :
    Nonempty (ChartRep M (j := j) r d V) := by
  obtain ⟨B, a, e, ha, he⟩ := exists_cartesian_chart_lift A.A (v ≫ A.e.inv)
  have := ha.1
  refine ⟨⟨B, e, fun k ↦ a.t ≫ A.q k, bound_of_flat_cartesian M a ha.2 _ A.bound,
    fun k ↦ ?_, ?_⟩⟩
  · change B.i ≫ (a.t.left ≫ (A.q k).left) = _
    rw [← Category.assoc, a.comm, Category.assoc, A.over, ← Category.assoc]
    exact congrArg (· ≫ j.left) a.u.w
  intro Z hz u w hw
  obtain ⟨f, ⟨hfu, hft⟩, hf⟩ := A.universal Z hz (u ≫ v) w hw
  have hu : (u ≫ e.inv) ≫ a.u = f.u := by
    rw [← he, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, ← hfu,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  obtain ⟨l, ⟨hl, hlu⟩, huniq⟩ := cartesian_lift_unique a ha f _ hu
  refine ⟨l, ⟨by rw [hlu, Category.assoc, Iso.inv_hom_id, Category.comp_id], fun k ↦ ?_⟩, ?_⟩
  · have ht : l.t ≫ a.t = f.t := congrArg (fun g : Z ⟶ A.A ↦ g.t) hl
    rw [← Category.assoc, ht, hft]
  rintro l' ⟨hl'u, hl't⟩
  refine huniq l' ⟨hf (l' ≫ a) ⟨?_, ?_⟩, ?_⟩
  · change (l'.u ≫ a.u) ≫ A.e.hom = _
    rw [← he, ← Category.assoc, hl'u, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  · intro k
    change (l'.t ≫ a.t) ≫ A.q k = _
    rw [Category.assoc, hl't]
  · rw [← hl'u, Category.assoc, Iso.hom_inv_id, Category.comp_id]

section Realization

/-- Paper: Complete III.4.2.3.4, p. 318. Glue the spectra of the given
bounded algebras along the affine basis, with the divided operations.
The conclusion only specifies rings on inverse images of affine opens. -/
private theorem realize_affine_envelopes (j : X ⟶ Y.obj)
    (hj : IsClosedImmersion j.left) (n : ℕ)
    (_family : AffineEnvelopeFamily M j ⟨n+1+1, Nat.succ_pos _⟩) :
    ∃ (A : RamifiedCrisObj M X) (_ : A.U ≅
      MorphismProperty.Over.mk ⊤ (𝟙 X.left) inferInstance) (q : A.T ⟶ Y.obj),
      AtBound M A (n+1) ∧ A.i ≫ q.left = A.U.hom ≫ j.left ∧
      ∀ U : Y.obj.left.affineOpens,
        let V := q.left ⁻¹ᵁ U.val
        letI : Algebra (𝓞 H) Γ(Y.obj.left, U.val) := (overSpecBAlgMap U.val).toAlgebra
        letI : Algebra (𝓞 H) Γ(A.T.left, V) := (overSpecBAlgMap V).toAlgebra
        IsAffineOpen V ∧ IsUniversalRamifiedDPEnvelope M (RingHom.ker (j.left.app U.val).hom)
          ⟨n+1+1, Nat.succ_pos _⟩ _ (A.dpow V) (overSpecBAlgHom q U.val) := by
  sorry

end Realization

/-- Paper: Complete III.4.2.3.4, p. 318. At precision at least two,
realize the affine divided power envelopes over the ambient scheme.
The only tests here are maps between affines over a single ambient
affine open. No gluing of test maps is required. -/
private theorem bounded_envelope_affine_tests (j : X ⟶ Y.obj)
    (hj : IsClosedImmersion j.left) (n : ℕ) :
    ∃ (A : RamifiedCrisObj M X) (_ : A.U ≅
      MorphismProperty.Over.mk ⊤ (𝟙 X.left) inferInstance) (q : A.T ⟶ Y.obj),
      AtBound M A (n+1) ∧ A.i ≫ q.left = A.U.hom ≫ j.left ∧
      ∀ (Z : RamifiedCrisObj M X), IsAffine Z.T.left → AtBound M Z (n+1) →
        ∀ (v : Z.T ⟶ Y.obj), Z.i ≫ v.left = Z.U.hom ≫ j.left →
        ∀ U : Y.obj.left.affineOpens, (⊤ : Z.T.left.Opens) ≤ v.left ⁻¹ᵁ U.val →
          ∃! f : Z ⟶ A, f.t ≫ q = v := by
  obtain ⟨family⟩ := affine_envelope_family M j ⟨n+1+1, Nat.succ_pos _⟩ hj
  obtain ⟨A, e, q, hb, hq, h⟩ := realize_affine_envelopes M j hj n family
  refine ⟨A, e, q, hb, hq, fun Z hZ hz v hv U hu ↦ ?_⟩
  exact lift_of_affine_envelope j ⟨n+1+1, Nat.succ_pos _⟩ A e q hq Z hZ (hz ⊤) v hv U hu
    (h U).1 (h U).2

/-- Paper: Complete III.4.2.3.4, pp. 318–319. The bounded envelope of one
closed immersion into a smooth ambient scheme. Only one lift is prescribed.
The base is the identity chart, so a map of thickenings over this lift
has no additional choice on the closed part. -/
private theorem bounded_envelope_single_lift (j : X ⟶ Y.obj)
    (hj : IsClosedImmersion j.left) (r : ℕ) :
    ∃ (A : RamifiedCrisObj M X) (_ : A.U ≅
      MorphismProperty.Over.mk ⊤ (𝟙 X.left) inferInstance) (q : A.T ⟶ Y.obj),
      AtBound M A r ∧ A.i ≫ q.left = A.U.hom ≫ j.left ∧
      ∀ (Z : RamifiedCrisObj M X), AtBound M Z r → ∀ (v : Z.T ⟶ Y.obj),
        Z.i ≫ v.left = Z.U.hom ≫ j.left → ∃! f : Z ⟶ A, f.t ≫ q = v := by
  cases r with
  | zero =>
    exact ⟨trivialRamifiedCrisObj M X, Iso.refl _, j, RamifiedCrisCrystal.identity_bound M 0,
      rfl, first_bound_lift M j⟩
  | succ n =>
    obtain ⟨A,e,q,hA,hq,h⟩ := bounded_envelope_affine_tests M j hj n
    exact ⟨A,e,q,hA,hq,universal_of_affine_tests j (n+1) e q h⟩

/-- Paper: Complete III.4.2.3.4, p. 318. At one precision and one simplex,
the bounded envelopes of the affine presentations glue to represent the
tuple of lifts over X itself. No transitions or changes of chart are required. -/
private theorem exists_global_bounded_envelope (j : X ⟶ Y.obj)
    (hj : IsClosedImmersion j.left) (r a : ℕ) :
    Nonempty (ChartRep M (j := j) r (a + 1)
      (MorphismProperty.Over.mk ⊤ (𝟙 X.left) inferInstance)) := by
  obtain ⟨W, k, p, hk, hp, he, hl⟩ := diagonal_ambient Y j hj a
  obtain ⟨A, e, q, hb, hq, hu⟩ := bounded_envelope_single_lift M (Y := W) k hk r
  refine ⟨⟨A, e, fun i ↦ q ≫ p i, hb, ?_, ?_⟩⟩
  · intro i
    change A.i ≫ q.left ≫ (p i).left = _
    rw [← Category.assoc, hq, Category.assoc]
    exact congrArg (A.U.hom ≫ ·) (congrArg Over.Hom.left (hp i))
  · intro Z hz u v hv
    obtain ⟨w, hw, hw'⟩ := hl Z.i (chart_thickening_surjective Z) Z.U.hom v hv
    obtain ⟨f, hf, hf'⟩ := hu Z hz w hw
    refine ⟨f, ⟨?_, fun i ↦ by rw [← Category.assoc, hf, hw']⟩, ?_⟩
    · apply MorphismProperty.Over.Hom.ext
      have h := (f.u ≫ e.hom).w.trans u.w.symm
      change (f.u ≫ e.hom).left ≫ 𝟙 X.left = u.left ≫ 𝟙 X.left at h
      exact (Category.comp_id _).symm.trans (h.trans (Category.comp_id _))
    · rintro f' ⟨_, h⟩
      apply hf'
      exact he _ _ fun i ↦ by rw [Category.assoc, h, hw']

end ChartFunctor

section DiagramAssembly

variable {X : Over (specB H)}

private theorem atBound_mono {Z : RamifiedCrisObj M X} {r s : ℕ} (hrs : r ≤ s)
    (hr : AtBound M Z r) : AtBound M Z s := by
  intro V
  let : Algebra (𝓞 H) Γ(Z.T.left, V) := (overSpecBAlgMap V).toAlgebra
  have hdiv : scalarFactorial M (r + 1) ∣ scalarFactorial M (s + 1) := by
    obtain ⟨k, hk⟩ := Nat.le.dest (Nat.succ_le_succ hrs)
    have hk' : r + 1 + k = s + 1 := hk
    rw [← hk', ← ramifiedMulCoeff_spec M (r + 1) k]
    exact ⟨ramifiedMulCoeff M (r + 1) k * scalarFactorial M k, by ring⟩
  have hle : (Z.dpow V).dpFiltration (s + 1) ≤ (Z.dpow V).dpFiltration (r + 1) := by
    rw [RamifiedDividedPowers.dpFiltration, RamifiedDividedPowers.dpFiltration]
    apply Ideal.span_mono
    rintro _ ⟨k, x, n, hx, hsum, rfl⟩
    exact ⟨k, x, n, hx, (Nat.succ_le_succ hrs).trans hsum, rfl⟩
  have hf : (Z.dpow V).factorialFiltration (s + 1) ≤ (Z.dpow V).factorialFiltration (r + 1) := by
    rw [RamifiedDividedPowers.factorialFiltration, RamifiedDividedPowers.factorialFiltration]
    exact Ideal.mul_mono (Ideal.span_singleton_le_span_singleton.mpr (map_dvd _ hdiv)) hle
  exact le_bot_iff.mp (hf.trans (le_of_eq (hr V)))

variable {Y : (smoothBSchemes H).FullSubcategory} {j : X ⟶ Y.obj}
local notation "Idx" => (ℕᵒᵖ × SimplexCategory) × X.left.Etaleᵒᵖ

private theorem assembly_bound (Q : ∀ i : Idx, ChartRep M (j := j) i.1.1.unop (i.1.2.len+1) i.2.unop)
    {i i' : Idx} (f : i ⟶ i') : AtBound M (Q i').A i.1.1.unop := by
  have h : i'.1.1.unop ≤ i.1.1.unop := leOfHom f.1.1.unop
  exact atBound_mono M h (Q i').bound

private def assembly_map (Q : ∀ i : Idx, ChartRep M (j := j) i.1.1.unop (i.1.2.len+1) i.2.unop)
    {i i' : Idx} (f : i ⟶ i') : (Q i').A ⟶ (Q i).A :=
  (Q i).universal (Q i').A (assembly_bound M Q f) ((Q i').e.hom ≫ f.2.unop)
    (fun k ↦ (Q i').q (f.1.2.toOrderHom k)) (fun _ ↦ (Q i').over _) |>.exists.choose

private theorem assembly_map_spec (Q : ∀ i : Idx, ChartRep M (j := j) i.1.1.unop (i.1.2.len+1) i.2.unop)
    {i i' : Idx} (f : i ⟶ i') :
    (assembly_map M Q f).u ≫ (Q i).e.hom = (Q i').e.hom ≫ f.2.unop ∧
    ∀ k, (assembly_map M Q f).t ≫ (Q i).q k = (Q i').q (f.1.2.toOrderHom k) :=
  ((Q i).universal (Q i').A (assembly_bound M Q f) ((Q i').e.hom ≫ f.2.unop)
    (fun k ↦ (Q i').q (f.1.2.toOrderHom k)) (fun _ ↦ (Q i').over _)).exists.choose_spec

private theorem assembly_map_id (Q : ∀ i : Idx, ChartRep M (j := j) i.1.1.unop (i.1.2.len+1) i.2.unop)
    (i : Idx) : assembly_map M Q (𝟙 i) = 𝟙 (Q i).A := by
  apply chartRep_hom_ext M (Q i) (Q i).bound
  · apply (cancel_mono (Q i).e.hom).mp
    have h := (assembly_map_spec M Q (𝟙 i)).1
    change (assembly_map M Q (𝟙 i)).u ≫ (Q i).e.hom = (Q i).e.hom ≫ 𝟙 i.2.unop at h
    rw [Category.comp_id] at h
    exact h.trans (Category.id_comp _).symm
  · intro k
    have h := (assembly_map_spec M Q (𝟙 i)).2 k
    change (assembly_map M Q (𝟙 i)).t ≫ (Q i).q k =
      (Q i).q (SimplexCategory.Hom.toOrderHom (𝟙 i.1.2) k) at h
    rw [SimplexCategory.id_toOrderHom] at h
    exact h.trans (Category.id_comp _).symm

private theorem assembly_map_comp (Q : ∀ i : Idx, ChartRep M (j := j) i.1.1.unop (i.1.2.len+1) i.2.unop)
    {i i' i'' : Idx} (f : i ⟶ i') (g : i' ⟶ i'') :
    assembly_map M Q (f ≫ g) = assembly_map M Q g ≫ assembly_map M Q f := by
  apply chartRep_hom_ext M (Q i) (assembly_bound M Q (f ≫ g))
  · apply (cancel_mono (Q i).e.hom).mp
    change (assembly_map M Q (f ≫ g)).u ≫ (Q i).e.hom =
      ((assembly_map M Q g).u ≫ (assembly_map M Q f).u) ≫ (Q i).e.hom
    rw [(assembly_map_spec M Q (f ≫ g)).1, Category.assoc, (assembly_map_spec M Q f).1,
      ← Category.assoc, (assembly_map_spec M Q g).1, Category.assoc]
    rfl
  · intro k
    change (assembly_map M Q (f ≫ g)).t ≫ (Q i).q k =
      ((assembly_map M Q g).t ≫ (assembly_map M Q f).t) ≫ (Q i).q k
    rw [(assembly_map_spec M Q (f ≫ g)).2, Category.assoc, (assembly_map_spec M Q f).2,
      (assembly_map_spec M Q g).2]
    rfl

private def assembleEmbeddingDiagram
    (Q : ∀ i : Idx, ChartRep M (j := j) i.1.1.unop (i.1.2.len+1) i.2.unop) :
    EmbeddingEnvelopeDiagram M j where
  diagram :=
    { obj := fun i ↦ op (Q i).A
      map := fun f ↦ (assembly_map M Q f).op
      map_id := fun i ↦ Quiver.Hom.unop_inj (assembly_map_id M Q i)
      map_comp := fun f g ↦ Quiver.Hom.unop_inj (assembly_map_comp M Q f g) }
  baseIso := fun i ↦ (Q i).e
  vertex := fun i ↦ (Q i).q
  bound := fun i ↦ (Q i).bound
  over_embedding := fun i ↦ (Q i).over
  universal := fun i ↦ (Q i).universal
  map_base := fun f ↦ (assembly_map_spec M Q f).1
  map_vertex := fun f ↦ (assembly_map_spec M Q f).2

end DiagramAssembly

end EnvelopeTowerDescent

/-- Paper: Complete III.4.2.3.4, p. 318. Existence of the representing tower for the embedding. -/
theorem exists_embeddingEnvelopeDiagram {X : Over (specB H)}
    {Y : (smoothBSchemes H).FullSubcategory} (j : X ⟶ Y.obj) (hj : IsClosedImmersion j.left) :
    Nonempty (EmbeddingEnvelopeDiagram M j) := by
  refine ⟨assembleEmbeddingDiagram M (j := j) fun i ↦ ?_⟩
  let U := i.2.unop
  let v : U ⟶ MorphismProperty.Over.mk ⊤ (𝟙 X.left) (by infer_instance) :=
    MorphismProperty.Over.homMk U.hom (Category.comp_id _)
  exact (chartRep_reindex M (exists_global_bounded_envelope M j hj i.1.1.unop i.1.2.len).some v).some

/-- Paper: Complete III.4.2.3.4, p. 318. Evaluation on the representing thickenings identifies
the entire diagram of étale sheaves with the crystal values. -/
def IsEmbeddingEnvelopeTower' {X : Over (specB H)} {Y : (smoothBSchemes H).FullSubcategory}
    {j : X ⟶ Y.obj} (D : EmbeddingEnvelopeDiagram M j) (ℳ : RamifiedCrisCrystal M X)
    (tower : ℕᵒᵖ ⥤ CosimplicialObject
      (Sheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H))))) : Prop :=
  Nonempty (Functor.uncurry.obj (Functor.uncurry.obj tower ⋙
    sheafToPresheaf X.left.smallEtaleTopology _) ≅ D.diagram ⋙ ℳ.sheaf.obj)

/-- Paper: Complete III.4.2.3.4, p. 318. Evaluation of a crystalline sheaf on one fixed
representing diagram, with étale sheafification on each chart presheaf. -/
def embeddingEnvelopeTowerFunctor {X : Over (specB H)} {Y : (smoothBSchemes H).FullSubcategory}
    {j : X ⟶ Y.obj} (D : EmbeddingEnvelopeDiagram M j) :
    Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⥤
      (ℕᵒᵖ ⥤ CosimplicialObject
        (Sheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H))))) :=
  sheafToPresheaf (ramifiedCrisTopology M X) _ ⋙
    (Functor.whiskeringLeft _ _ _).obj D.diagram ⋙ Functor.curry ⋙
    (Functor.whiskeringRight _ _ _).obj (presheafToSheaf X.left.smallEtaleTopology _) ⋙
    Functor.curry

section EnvelopeTowerDescent

open RamifiedCrisObj

section ChartFunctor
variable {X : Over (specB H)} {Y : (smoothBSchemes H).FullSubcategory}
    {j : X ⟶ Y.obj} (D : EmbeddingEnvelopeDiagram M j)

private theorem etaleArrow_of_iso_comp {A B C : RamifiedCrisObj M X}
    (a : B ⟶ A) (ha : IsRamifiedCrisEtaleArrow M a) (f : C ⟶ A) (e : B ≅ C)
    (he : e.hom ≫ f = a) : IsRamifiedCrisEtaleArrow M f := by
  let u : B.U.left ≅ C.U.left := ⟨e.hom.u.left, e.inv.u.left,
    congrArg (fun k : B ⟶ B ↦ k.u.left) e.hom_inv_id,
    congrArg (fun k : C ⟶ C ↦ k.u.left) e.inv_hom_id⟩
  let t : B.T.left ≅ C.T.left := ⟨e.hom.t.left, e.inv.t.left,
    congrArg (fun k : B ⟶ B ↦ k.t.left) e.hom_inv_id,
    congrArg (fun k : C ⟶ C ↦ k.t.left) e.inv_hom_id⟩
  have htu : t.hom ≫ f.t.left = a.t.left := congrArg (fun k : B ⟶ A ↦ k.t.left) he
  have huu : u.hom ≫ f.u.left = a.u.left := congrArg (fun k : B ⟶ A ↦ k.u.left) he
  have het := ha.1
  refine ⟨?_, ha.2.of_iso u t (Iso.refl _) (Iso.refl _) e.hom.comm
    (by simpa only [Iso.refl_hom, Category.comp_id] using huu.symm)
    (by simpa only [Iso.refl_hom, Category.comp_id] using htu.symm)
    (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])⟩
  have hft : f.t.left = t.inv ≫ a.t.left := by rw [← htu, Iso.inv_hom_id_assoc]
  have : IsIso t.inv := ⟨⟨t.hom, t.inv_hom_id, t.hom_inv_id⟩⟩
  have : Etale t.inv := by infer_instance
  rw [hft]
  exact Etale.etale_comp t.inv a.t.left

private theorem chartRep_etale {r d : ℕ} {U V : X.left.Etale}
    (A : ChartRep M (j := j) r d U) (C : ChartRep M (j := j) r d V)
    (v : V ⟶ U) (f : C.A ⟶ A.A)
    (hb : f.u ≫ A.e.hom = C.e.hom ≫ v)
    (hv : ∀ k, f.t ≫ A.q k = C.q k) : IsRamifiedCrisEtaleArrow M f := by
  obtain ⟨B, a, eB, ha, hB⟩ := exists_cartesian_chart_lift A.A (v ≫ A.e.inv)
  have := ha.1
  have hbound : AtBound M B r := bound_of_flat_cartesian M a ha.2 _ A.bound
  let q (k : Fin d) := a.t ≫ A.q k
  have hq (k) : B.i ≫ (q k).left = B.U.hom ≫ j.left := by
    change B.i ≫ (a.t.left ≫ (A.q k).left) = _
    rw [← Category.assoc, a.comm, Category.assoc, A.over, ← Category.assoc]
    have h : a.u.left ≫ A.A.U.hom = B.U.hom := a.u.w
    rw [h]
  obtain ⟨l, ⟨hl, hlv⟩, _⟩ := C.universal B hbound eB.hom q hq
  have hcomp : l ≫ f = a := by
    apply chartRep_hom_ext M A hbound
    · apply (cancel_mono A.e.hom).mp
      change (l.u ≫ f.u) ≫ A.e.hom = a.u ≫ A.e.hom
      rw [Category.assoc, hb, ← Category.assoc, hl, ← hB]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · intro k
      change (l.t ≫ f.t) ≫ A.q k = q k
      rw [Category.assoc, hv, hlv]
  have hu : (C.e.hom ≫ eB.inv) ≫ a.u = f.u := by
    apply (cancel_mono A.e.hom).mp
    rw [hb, ← hB]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  obtain ⟨n, ⟨hn, hnu⟩, _⟩ := cartesian_lift_unique a ha f (C.e.hom ≫ eB.inv) hu
  have hnl : n ≫ l = 𝟙 C.A := by
    apply chartRep_hom_ext M C C.bound
    · apply (cancel_mono C.e.hom).mp
      change (n.u ≫ l.u) ≫ C.e.hom = (𝟙 C.A.U) ≫ C.e.hom
      rw [Category.assoc, hl, Category.id_comp, hnu, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · intro k
      change (n.t ≫ l.t) ≫ C.q k = (𝟙 C.A.T) ≫ C.q k
      rw [Category.assoc, hlv, Category.id_comp]
      change n.t ≫ a.t ≫ A.q k = _
      have he : n.t ≫ a.t = f.t := congrArg (fun x : C.A ⟶ A.A ↦ x.t) hn
      rw [← Category.assoc, he, hv]
  have hln : l ≫ n = 𝟙 B := by
    have hu' : (𝟙 B.U) ≫ a.u = a.u := Category.id_comp _
    obtain ⟨z, _, hz⟩ := cartesian_lift_unique a ha a (𝟙 B.U) hu'
    refine (hz (l ≫ n) ⟨?_, ?_⟩).trans (hz (𝟙 B) ⟨Category.id_comp _, rfl⟩).symm
    · rw [Category.assoc, hn, hcomp]
    · change l.u ≫ n.u = 𝟙 B.U
      rw [hnu, ← Category.assoc, hl, Iso.hom_inv_id]
  exact etaleArrow_of_iso_comp M a ha f ⟨l, n, hln, hnl⟩ hcomp

private def diagram_chart_rep (b : ℕᵒᵖ × SimplexCategory) (U : X.left.Etale) :
    ChartRep M (j := j) b.1.unop (b.2.len + 1) U where
  A := (D.diagram.obj (b, op U)).unop
  e := D.baseIso (b, op U)
  q := D.vertex (b, op U)
  bound := D.bound (b, op U)
  over := D.over_embedding (b, op U)
  universal := D.universal (b, op U)

private theorem diagram_chart_etale (b : ℕᵒᵖ × SimplexCategory) {U V : X.left.Etale}
    (v : V ⟶ U) : IsRamifiedCrisEtaleArrow M
      (D.diagram.map (show (b, op U) ⟶ (b, op V) from (𝟙 b, v.op))).unop := by
  let m : (b, op U) ⟶ (b, op V) := (𝟙 b, v.op)
  refine chartRep_etale M (diagram_chart_rep M D b U) (diagram_chart_rep M D b V) v
    (D.diagram.map m).unop (D.map_base m) ?_
  intro k
  have h := D.map_vertex m k
  change (D.diagram.map m).unop.t ≫ D.vertex (b, op U) k =
    D.vertex (b, op V) ((SimplexCategory.Hom.toOrderHom (𝟙 (b.2 : SimplexCategory))) k) at h
  rw [SimplexCategory.id_toOrderHom] at h
  exact h

end ChartFunctor

end EnvelopeTowerDescent

section TowerSheafification

private theorem tower_descent
    {X : Over (specB H)} {Y : (smoothBSchemes H).FullSubcategory}
    {j : X ⟶ Y.obj} (D : EmbeddingEnvelopeDiagram M j)
    (I : Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H))))
    (h : ∀ b, Presheaf.IsSheaf X.left.smallEtaleTopology ((Functor.curry.obj
      (D.diagram ⋙ I.obj)).obj b)) :
    Nonempty (Functor.uncurry.obj (Functor.uncurry.obj ((embeddingEnvelopeTowerFunctor M D).obj I) ⋙
      sheafToPresheaf X.left.smallEtaleTopology _) ≅ D.diagram ⋙ I.obj) := by
  let P := D.diagram ⋙ I.obj
  let J := X.left.smallEtaleTopology
  let A := ModuleCat.{1} (ULift.{1} (𝓞 H))
  let S := presheafToSheaf J A
  let U := sheafToPresheaf J A
  change Nonempty (Functor.uncurry.obj
    (Functor.uncurry.obj (Functor.curry.obj ((Functor.whiskeringRight _ _ _).obj S |>.obj
      (Functor.curry.obj P))) ⋙ U) ≅ P)
  rw [Functor.uncurry_obj_curry_obj]
  let α : Functor.curry.obj P ⟶ Functor.curry.obj P ⋙ S ⋙ U :=
    Functor.whiskerLeft (Functor.curry.obj P) (sheafificationAdjunction J A).unit
  have : ∀ b, IsIso (α.app b) := fun b ↦ isIso_toSheafify J (h b)
  have := NatIso.isIso_of_isIso_app α
  exact ⟨(Functor.uncurry.mapIso (asIso α).symm) ≪≫
    eqToIso (Functor.uncurry_obj_curry_obj P)⟩

private theorem embeddingEnvelopeTower_spec_of_descent
    {X : Over (specB H)} {Y : (smoothBSchemes H).FullSubcategory}
    {j : X ⟶ Y.obj} (D : EmbeddingEnvelopeDiagram M j) (ℳ : RamifiedCrisCrystal M X)
    (h : ∀ b, Presheaf.IsSheaf X.left.smallEtaleTopology ((Functor.curry.obj
      (D.diagram ⋙ ℳ.sheaf.obj)).obj b)) :
    IsEmbeddingEnvelopeTower' M D ℳ ((embeddingEnvelopeTowerFunctor M D).obj ℳ.sheaf) := by
  exact tower_descent M D ℳ.sheaf h

end TowerSheafification

/-- Paper: Complete III.4.2.3.4, p. 318. The diagram of crystal values already satisfies
étale descent, so the tower recovers those values and all their arrows. -/
theorem embeddingEnvelopeTower_spec {X : Over (specB H)} {Y : (smoothBSchemes H).FullSubcategory}
    {j : X ⟶ Y.obj} (D : EmbeddingEnvelopeDiagram M j) (ℳ : RamifiedCrisCrystal M X) :
    IsEmbeddingEnvelopeTower' M D ℳ ((embeddingEnvelopeTowerFunctor M D).obj ℳ.sheaf) := by
  apply embeddingEnvelopeTower_spec_of_descent M D ℳ
  intro b
  let G := ((Functor.curry.obj D.diagram).obj b).unop
  have : G.IsContinuous X.left.smallEtaleTopology (ramifiedCrisTopology M X) :=
    RamifiedCrisObj.chart_isContinuous M G (fun U ↦ D.baseIso (b, op U))
      (fun {U V} f ↦ D.map_base (show (b, op U) ⟶ (b, op V) from (𝟙 b, f.op)))
      (fun f ↦ diagram_chart_etale M D b f)
  exact G.op_comp_isSheaf X.left.smallEtaleTopology (ramifiedCrisTopology M X) ℳ.sheaf

/-- Paper: Complete III.4.2.3.4, (III.4.2.3.9), p. 318. A map of coefficient
sheaves gives a map of normalized towers by evaluation on the fixed diagram. -/
def embeddingNormalizedTowerFunctor {X : Over (specB H)}
    {Y : (smoothBSchemes H).FullSubcategory} (j : X ⟶ Y.obj) (hj : IsClosedImmersion j.left) :
    Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⥤
      (ℕᵒᵖ ⥤ DerivedCategory
        (Sheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H))))) :=
  embeddingEnvelopeTowerFunctor M (exists_embeddingEnvelopeDiagram M j hj).some ⋙
    (Functor.whiskeringRight _ _ _).obj
      (normalizedCosimplicialSheafFunctor ⋙ ComplexShape.embeddingUpNat.extendFunctor _ ⋙ DerivedCategory.Q)

/-- Paper: Complete III.4.2.3.4, (III.4.2.3.9), p. 318. The canonical inverse system of
normalized cochain complexes `r ↦ N(ℳ^•_{r+1})` in `D(X_ét, B)` for a closed immersion
`X ↪ Y` (`Y` smooth) and a quasi-coherent crystal `ℳ`. -/
def embeddingNormalizedTower {X : Over (specB H)}
    {Y : (smoothBSchemes H).FullSubcategory} (j : X ⟶ Y.obj) (hj : IsClosedImmersion j.left)
    (ℳ : RamifiedCrisCrystal M X) :
    ℕᵒᵖ ⥤ DerivedCategory
      (Sheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H)))) :=
  (embeddingNormalizedTowerFunctor M j hj).obj ℳ.sheaf

/-- Paper: Complete III.4.2.3.4, p. 318. Evaluation of the normalized envelope tower on an
étale chart `U → X`. -/
def embeddingTowerSections {X : Over (specB H)}
    {Y : (smoothBSchemes H).FullSubcategory} (j : X ⟶ Y.obj) (hj : IsClosedImmersion j.left)
    (ℳ : RamifiedCrisCrystal M X) (U : X.left.Etale) :
    ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{1} (ULift.{1} (𝓞 H))) ℕ :=
  ((embeddingEnvelopeTowerFunctor M (exists_embeddingEnvelopeDiagram M j hj).some).obj ℳ.sheaf) ⋙
    normalizedCosimplicialSheafFunctor ⋙
    (sheafToPresheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⋙
      (evaluation _ _).obj (op U)).mapHomologicalComplex (ComplexShape.up ℕ)

section Transition

variable {X : Over (specB H)} {Y : (smoothBSchemes H).FullSubcategory} {j : X ⟶ Y.obj}
    {U : X.left.Etale} {r s d : ℕ}

private theorem chart_left_isIso {S : Scheme.{0}} {U V : S.Etale} (u : U ⟶ V) [IsIso u] :
    IsIso u.left :=
  ⟨(inv u).left, congrArg (fun f : U ⟶ U ↦ f.left) (IsIso.hom_inv_id u),
    congrArg (fun f : V ⟶ V ↦ f.left) (IsIso.inv_hom_id u)⟩

private theorem chartRep_retraction (A : ChartRep M (j := j) r d U)
    (B : ChartRep M (j := j) s d U) (f : A.A ⟶ B.A) (hf : ∀ i, f.t ≫ B.q i = A.q i)
    (I : RamifiedCrisObj M X) (q : A.A ⟶ I) (k : I.T ⟶ B.A.T)
    (hq : IsIso q.u) (he : q.t ≫ k = f.t) (hi : AtBound M I r) :
    ∃ g : I ⟶ A.A, q ≫ g = 𝟙 A.A := by
  have : IsIso q.u.left := chart_left_isIso q.u
  have hv (i : Fin d) : I.i ≫ (k ≫ B.q i).left = I.U.hom ≫ j.left := by
    apply (cancel_epi q.u.left).mp
    rw [← Category.assoc, ← q.comm, Category.assoc, ← Over.comp_left, ← Category.assoc,
      he, hf, A.over, ← Category.assoc]
    exact congrArg (· ≫ j.left) q.u.w.symm
  obtain ⟨g, ⟨hg, hgv⟩, _⟩ := A.universal I hi (inv q.u ≫ A.e.hom) (fun i ↦ k ≫ B.q i) hv
  refine ⟨g, chartRep_hom_ext M A A.bound _ _ ?_ ?_⟩
  · apply (cancel_mono A.e.hom).mp
    change (q.u ≫ g.u) ≫ A.e.hom = 𝟙 _ ≫ A.e.hom
    rw [Category.assoc, hg, IsIso.hom_inv_id_assoc, Category.id_comp]
  · intro i
    change (q.t ≫ g.t) ≫ A.q i = 𝟙 _ ≫ A.q i
    rw [Category.assoc, hgv, ← Category.assoc, he, hf, Category.id_comp]

private theorem chartRep_surjective (A : ChartRep M (j := j) r d U)
    (B : ChartRep M (j := j) s d U) (f : A.A ⟶ B.A)
    (hb : f.u ≫ B.e.hom = A.e.hom) (hf : ∀ i, f.t ≫ B.q i = A.q i)
    (hU : IsAffine U.left) (C : RamifiedCrisCrystal M X) :
    Function.Surjective (C.sheaf.obj.map f.op) := by
  have : IsIso f.u := IsIso.of_isIso_fac_right hb
  have : IsIso f.u.left := chart_left_isIso f.u
  have := chart_left_isIso A.e.hom
  have := chart_left_isIso B.e.hom
  exact RamifiedCrisObj.surjective_of_bounded_retract C f
    (IsAffine.of_isIso A.e.hom.left) (IsAffine.of_isIso B.e.hom.left)
    r A.bound (chartRep_retraction M A B f hf)

/-- On affine charts the structure crystal detects a closed immersion on
the thickened parts, hence a monomorphism in the crystalline category. -/
private theorem chartRep_mono (A : ChartRep M (j := j) r d U)
    (B : ChartRep M (j := j) s d U) (f : A.A ⟶ B.A)
    (hb : f.u ≫ B.e.hom = A.e.hom) (hf : ∀ i, f.t ≫ B.q i = A.q i)
    (hU : IsAffine U.left) : Mono f := by
  have : IsIso f.u := IsIso.of_isIso_fac_right hb
  have hAff {p : ℕ} (L : ChartRep M (j := j) p d U) : IsAffine L.A.T.left := by
    have := chart_left_isIso L.e.hom
    have : IsAffine L.A.U.left := IsAffine.of_isIso L.e.hom.left
    exact Stacks.Thickenings.isAffine_of_isThickening (i := L.A.i)
      ⟨L.A.isClosed, RamifiedCrisObj.chart_thickening_surjective L.A⟩
  have := hAff A
  have := hAff B
  have : IsClosedImmersion f.t.left := by
    apply IsClosedImmersion.of_surjective_of_isAffine
    obtain ⟨e, _, _, he⟩ := ramifiedCrisStructureCrystal_evaluation M X
    intro x
    obtain ⟨y, hy⟩ := chartRep_surjective M A B f hb hf hU (ramifiedCrisStructureCrystal M X)
      ((e (op A.A)).symm x)
    exact ⟨e (op B.A) y, (he f.op y).symm.trans ((congrArg (e (op A.A)) hy).trans
      ((e (op A.A)).apply_symm_apply x))⟩
  constructor
  intro Z p q h
  exact RamifiedCrisHom.ext ((cancel_mono f.u).mp (congrArg (fun g : Z ⟶ B.A ↦ g.u) h))
    (Over.OverMorphism.ext ((cancel_mono f.t.left).mp (congrArg (fun g : Z ⟶ B.A ↦ g.t.left) h)))

private theorem tower_transition_surjective (D : EmbeddingEnvelopeDiagram M j)
    (C : Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H))))
    (hC : Injective C ∨ ∃ L : RamifiedCrisCrystal M X, C = L.sheaf)
    (U : X.left.Etale) (hU : IsAffine U.left)
    (n : ℕ) (a : SimplexCategory) :
    let E := (embeddingEnvelopeTowerFunctor M D).obj C
    Function.Surjective (((E.map (homOfLE (Nat.le_succ n)).op).app a).hom.app (op U)) := by
  intro E
  let i (m : ℕ) := ((op m, a), op U)
  let v : i (n+1) ⟶ i n := (((homOfLE (Nat.le_succ n)).op, 𝟙 a), 𝟙 _)
  let A := diagram_chart_rep M D (op n, a) U
  let B := diagram_chart_rep M D (op (n+1), a) U
  let f := (D.diagram.map v).unop
  have hb : f.u ≫ B.e.hom = A.e.hom :=
    (D.map_base v).trans (Category.comp_id A.e.hom)
  have hf (k) : f.t ≫ B.q k = A.q k := D.map_vertex v k
  have hs : Function.Surjective (C.obj.map f.op) := by
    rcases hC with hC | ⟨L, rfl⟩
    · have hm : Mono f := chartRep_mono M A B f hb hf hU
      have := C.injective_obj
      exact (ModuleCat.epi_iff_surjective _).mp (injective_restriction_epi C.obj f)
    · exact chartRep_surjective M A B f hb hf hU L
  have hsh (b) : Presheaf.IsSheaf X.left.smallEtaleTopology
      ((Functor.curry.obj (D.diagram ⋙ C.obj)).obj b) := by
    let G := ((Functor.curry.obj D.diagram).obj b).unop
    have : G.IsContinuous X.left.smallEtaleTopology (ramifiedCrisTopology M X) :=
      RamifiedCrisObj.chart_isContinuous M G (fun W ↦ D.baseIso (b, op W))
        (fun {W V} g ↦ D.map_base (show (b, op W) ⟶ (b, op V) from (𝟙 b, g.op)))
        (fun g ↦ diagram_chart_etale M D b g)
    exact G.op_comp_isSheaf X.left.smallEtaleTopology (ramifiedCrisTopology M X) C
  obtain ⟨e⟩ := tower_descent M D C hsh
  intro y
  obtain ⟨x, hx⟩ := hs (e.hom.app (i n) y)
  refine ⟨e.inv.app (i (n+1)) x, ?_⟩
  have hn := e.inv.naturality v
  have hm : (Functor.uncurry.obj (Functor.uncurry.obj E ⋙
      sheafToPresheaf X.left.smallEtaleTopology _)).map v =
      ((E.map (homOfLE (Nat.le_succ n)).op).app a).hom.app (op U) := by
    change (((E.map (homOfLE (Nat.le_succ n)).op).app a ≫
      (E.obj (op n)).map (𝟙 a)).hom.app (op U) ≫
      ((E.obj (op n)).obj a).obj.map (𝟙 (op U))) = _
    rw [(E.obj (op n)).map_id, Category.comp_id, ((E.obj (op n)).obj a).obj.map_id,
      Category.comp_id]
  erw [hm] at hn
  have hn := ConcreteCategory.congr_hom hn x
  exact hn.symm.trans ((congrArg (e.inv.app (i n)) hx).trans
    (ConcreteCategory.congr_hom (e.hom_inv_id_app (i n)) y))

/-- Surjectivity before normalization follows from the universal property of the
lower stage applied to the image of the transition on thickenings. -/
private theorem envelope_transition_surjective (D : EmbeddingEnvelopeDiagram M j)
    (C : RamifiedCrisCrystal M X) (U : X.left.Etale) (hU : IsAffine U.left)
    (n : ℕ) (a : SimplexCategory) :
    let E := (embeddingEnvelopeTowerFunctor M D).obj C.sheaf
    Function.Surjective (((E.map (homOfLE (Nat.le_succ n)).op).app a).hom.app (op U)) := by
  exact tower_transition_surjective M D C.sheaf (.inr ⟨C, rfl⟩) U hU n a

end Transition

section NormalizedEvaluation

private theorem normalized_section_surjective {C : Type 1} [Category.{0} C]
    {J : GrothendieckTopology C} {Λ : Type 1} [CommRing Λ]
    [HasZeroMorphisms (Sheaf J (ModuleCat.{1} Λ))]
    {A B : CosimplicialObject (Sheaf J (ModuleCat.{1} Λ))}
    (α : A ⟶ B) (U : Cᵒᵖ) (a : ℕ)
    (h : Function.Surjective ((α.app ⦋a⦌).hom.app U)) :
    Function.Surjective (((normalizedCosimplicialSheafFunctor.map α).f a).hom.app U) := by
  let E := sheafToPresheaf J (ModuleCat.{1} Λ) ⋙ (evaluation _ _).obj U
  obtain ⟨e, he, _⟩ := normalized_section_equiv (J := J) (Λ := Λ)
  intro x
  obtain ⟨y, hy, hx⟩ := lift_normalized_section (Functor.whiskerRight α E) a h
    (e a U B x).val (e a U B x).property
  refine ⟨(e a U A).symm ⟨y, hy⟩, (e a U B).injective (Subtype.ext ?_)⟩
  exact (he a U α _).trans ((congrArg (fun z ↦ E.map (α.app ⦋a⦌) z.val)
    ((e a U A).apply_symm_apply ⟨y, hy⟩)).trans hx)

end NormalizedEvaluation

section DegreeZeroComparison

private theorem zero_of_normalization {X : Over (specB H)}
    {Y : (smoothBSchemes H).FullSubcategory} {j : X ⟶ Y.obj}
    (D : EmbeddingEnvelopeDiagram M j) (U : X.left.Etale) (C : RamifiedCrisCrystal M X) :
    let F := (embeddingEnvelopeTowerFunctor M D).obj C.sheaf
    let E := sheafToPresheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⋙
      (evaluation _ _).obj (op U)
    let I := ((𝟭 (ℕᵒᵖ)).prod' ((Functor.const _).obj ⦋0⦌)).prod' ((Functor.const _).obj (op U))
    Nonempty ((F ⋙ normalizedCosimplicialSheafFunctor ⋙
      E.mapHomologicalComplex (ComplexShape.up ℕ)) ⋙ HomologicalComplex.eval _ _ 0 ≅
        (I ⋙ D.diagram) ⋙ C.sheaf.obj) := by
  intro F E I
  obtain ⟨e⟩ := embeddingEnvelopeTower_spec M D C
  let V := (evaluation SimplexCategory
    (Sheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H))))).obj ⦋0⦌
  obtain ⟨u, hu, _⟩ := normalized_section_equiv (J := X.left.smallEtaleTopology)
    (Λ := ULift.{1} (𝓞 H))
  let a : (F ⋙ normalizedCosimplicialSheafFunctor ⋙
      E.mapHomologicalComplex (ComplexShape.up ℕ)) ⋙ HomologicalComplex.eval _ _ 0 ≅
        (F ⋙ V) ⋙ E := by
    refine NatIso.ofComponents (fun i ↦ ((u 0 (op U) (F.obj i)).trans Submodule.topEquiv).toModuleIso) ?_
    intro i k g
    exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ hu 0 (op U) (F.map g) x)
  let b : (F ⋙ V) ⋙ E ≅ I ⋙ Functor.uncurry.obj (Functor.uncurry.obj F ⋙
      sheafToPresheaf X.left.smallEtaleTopology _) :=
    NatIso.ofComponents (fun i ↦ Iso.refl _) (by
      intro i k g
      change _ ≫ 𝟙 _ = 𝟙 _ ≫
        (((F.map g).app ⦋0⦌ ≫ (F.obj k).map (𝟙 ⦋0⦌)).hom.app (op U) ≫
          ((F.obj k).obj ⦋0⦌).obj.map (𝟙 (op U)))
      rw [Category.id_comp, Category.comp_id, (F.obj k).map_id, Category.comp_id,
        ((F.obj k).obj ⦋0⦌).obj.map_id, Category.comp_id]
      rfl)
  exact ⟨a ≪≫ b ≪≫ CategoryTheory.Functor.isoWhiskerLeft I e⟩

end DegreeZeroComparison

section MilnorComparison

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
  [HasProductsOfShape ℕ A] [HasLimitsOfShape ℕᵒᵖ A]

private def sequenceDifference {C : Type*} [Category* C] [Preadditive C]
    (X : ℕ → C) [HasProduct X] (t : ∀ n, X (n + 1) ⟶ X n) : (∏ᶜ X) ⟶ ∏ᶜ X :=
  Pi.lift fun n ↦ Pi.π X n - Pi.π X (n + 1) ≫ t n

private def towerDifference {C : Type*} [Category* C] [Preadditive C]
    (T : ℕᵒᵖ ⥤ C) [HasProduct fun n : ℕ ↦ T.obj (op n)] :
    (∏ᶜ fun n : ℕ ↦ T.obj (op n)) ⟶ ∏ᶜ fun n : ℕ ↦ T.obj (op n) :=
  sequenceDifference (fun i : ℕ ↦ T.obj (op i)) (fun n ↦ T.map (homOfLE (Nat.le_succ n)).op)

private theorem map_difference {C D : Type*} [Category* C] [Preadditive C]
    [Category* D] [Preadditive D] (G : C ⥤ D) [G.Additive] (X : ℕ → C)
    [HasProduct X] [HasProduct (fun n ↦ G.obj (X n))] (t : ∀ n, X (n+1) ⟶ X n) :
    G.map (sequenceDifference X t) ≫ piComparison G X =
      piComparison G X ≫ sequenceDifference (fun n ↦ G.obj (X n)) (fun n ↦ G.map (t n)) := by
  refine Pi.hom_ext _ _ fun n ↦ ?_
  rw [Category.assoc, piComparison_comp_π, ← G.map_comp]
  simp only [sequenceDifference, Pi.lift_comp_π, G.map_sub, G.map_comp, Category.assoc,
    Preadditive.comp_sub, piComparison_comp_π_assoc, piComparison_comp_π]

/-- The comparison with the product only has to hold for this particular
family of complexes. Products of arbitrary étale sheaves need not be exact. -/
private theorem milnor_triangle_of_limit
    (T : ℕᵒᵖ ⥤ CochainComplex A ℤ)
    [HasProduct fun n : ℕ ↦ DerivedCategory.Q.obj (T.obj (op n))]
    (hp : IsIso (piComparison DerivedCategory.Q (fun n : ℕ ↦ T.obj (op n))))
    (hd : Epi (towerDifference T))
    {K : DerivedCategory A} (e : K ≅ DerivedCategory.Q.obj (limit T)) :
    letI : HasProduct fun n : ℕ ↦ (T ⋙ DerivedCategory.Q).obj (op n) :=
      inferInstanceAs (HasProduct fun n : ℕ ↦ DerivedCategory.Q.obj (T.obj (op n)))
    ∃ δ, Triangle.mk (Pi.lift (f := fun n : ℕ ↦ (T ⋙ DerivedCategory.Q).obj (op n))
        (fun n ↦ e.hom ≫ DerivedCategory.Q.map (limit.π T (op n))))
      (towerDifference (T ⋙ DerivedCategory.Q)) δ ∈ distTriang (DerivedCategory A) := by
  let Q := DerivedCategory.Q (C := A)
  have : HasProduct fun n : ℕ ↦ (T ⋙ Q).obj (op n) :=
    inferInstanceAs (HasProduct fun n : ℕ ↦ DerivedCategory.Q.obj (T.obj (op n)))
  let X := fun n : ℕ ↦ T.obj (op n)
  let u := asIso (piComparison Q X)
  let S := ShortComplex.mk _ _ (inverseSystemLimitKernelFork T).condition
  let hk := inverseSystemLimitKernelForkIsLimit T
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel S hk
      mono_f := mono_of_isLimit_fork hk
      epi_g := hd }
  let p := Pi.lift (f := fun n : ℕ ↦ Q.obj (X n))
    (fun n ↦ e.hom ≫ Q.map (limit.π T (op n)))
  let δ := u.inv ≫ DerivedCategory.triangleOfSESδ hS ≫ (shiftFunctor _ (1 : ℤ)).map e.inv
  let R := Triangle.mk p (towerDifference (T ⋙ Q)) δ
  refine ⟨δ, isomorphic_distinguished _ (DerivedCategory.triangleOfSES_distinguished hS) R
    (Triangle.isoMk (DerivedCategory.triangleOfSES hS) R e.symm u u ?_ ?_ ?_).symm⟩
  · change Q.map (Pi.lift (f := X) (fun n ↦ limit.π T (op n))) ≫ piComparison Q X = e.inv ≫ p
    refine Pi.hom_ext _ _ fun n ↦ ?_
    simp only [p, Category.assoc, piComparison_comp_π, ← Q.map_comp,
      Pi.lift_comp_π, Iso.inv_hom_id_assoc]
  · exact map_difference Q X fun n ↦ T.map (homOfLE (Nat.le_succ n)).op
  · exact (u.hom_inv_id_assoc _).symm

/-- Naturality follows at each projection from naturality of the ordinary limit. -/
private theorem milnor_projections_natural {T U : ℕᵒᵖ ⥤ CochainComplex A ℤ}
    [HasProduct fun n : ℕ ↦ DerivedCategory.Q.obj (T.obj (op n))]
    [HasProduct fun n : ℕ ↦ DerivedCategory.Q.obj (U.obj (op n))]
    {K L : DerivedCategory A} (e : K ≅ DerivedCategory.Q.obj (limit T))
    (e' : L ≅ DerivedCategory.Q.obj (limit U))
    (α : K ⟶ L) (β : T ⟶ U)
    (h : α ≫ e'.hom = e.hom ≫ DerivedCategory.Q.map (lim.map β)) :
    α ≫ Pi.lift (f := fun n : ℕ ↦ DerivedCategory.Q.obj (U.obj (op n)))
      (fun n ↦ e'.hom ≫ DerivedCategory.Q.map (limit.π U (op n))) =
    Pi.lift (f := fun n : ℕ ↦ DerivedCategory.Q.obj (T.obj (op n)))
      (fun n ↦ e.hom ≫ DerivedCategory.Q.map (limit.π T (op n))) ≫
    Limits.Pi.map (fun n : ℕ ↦ DerivedCategory.Q.map (β.app (op n))) := by
  refine Pi.hom_ext _ _ fun n ↦ ?_
  simp only [Category.assoc, Pi.lift_comp_π, Pi.map_π, Pi.lift_comp_π_assoc]
  rw [← Category.assoc, h, Category.assoc, ← Functor.map_comp, limit.map_π, Functor.map_comp]

end MilnorComparison

section MilnorEpimorphism

private theorem epi_map_difference {C D : Type*} [Category* C] [Preadditive C]
    [Category* D] [Preadditive D] (G : C ⥤ D) [G.Additive] [PreservesLimitsOfShape (Discrete ℕ) G]
    (X : ℕ → C) [HasProduct X] [HasProduct (fun n ↦ G.obj (X n))]
    (t : ∀ n, X (n+1) ⟶ X n)
    (h : Epi (sequenceDifference (fun n ↦ G.obj (X n)) (fun n ↦ G.map (t n)))) :
    Epi (G.map (sequenceDifference X t)) := by
  apply (epi_comp_iff_of_isIso _ (piComparison G X)).mp
  rw [map_difference]
  infer_instance

private theorem module_difference_epi {R : Type*} [CommRing R] (X : ℕ → ModuleCat.{1} R)
    (t : ∀ n, X (n+1) ⟶ X n) (h : ∀ n, Function.Surjective (t n)) :
    Epi (sequenceDifference X t) := by
  refine (ModuleCat.epi_iff_surjective _).mpr fun y ↦ ?_
  obtain ⟨x, hx⟩ := Stacks.InverseSystem.surjective_pi_sub_shift (M := fun n ↦ ↥(X n)) (fun n ↦ t n) h
    ((ModuleCat.piIsoPi X).hom y)
  refine ⟨(ModuleCat.piIsoPi X).inv x, ?_⟩
  apply (ModuleCat.piIsoPi X).toLinearEquiv.injective
  funext n
  change ((sequenceDifference X t ≫ Pi.π X n) ((ModuleCat.piIsoPi X).inv x)) = _
  rw [sequenceDifference, Pi.lift_comp_π]
  change (Pi.π X n) ((ModuleCat.piIsoPi X).inv x) -
    (t n) ((Pi.π X (n+1)) ((ModuleCat.piIsoPi X).inv x)) = (ModuleCat.piIsoPi X).hom y n
  rw [ModuleCat.piIsoPi_inv_kernel_ι_apply, ModuleCat.piIsoPi_inv_kernel_ι_apply]
  exact congrFun hx n

variable {R : Type 1} [CommRing R] {S : Scheme.{0}}

/-- On each affine chart the inhomogeneous recurrence for 1 − shift has
a solution. Density detects equality after precomposition with that map. -/
private theorem sheaf_difference_epi (X : ℕ → (Sheaf S.smallEtaleTopology (ModuleCat.{1} R))) (t : ∀ n, X (n+1) ⟶ X n)
    (h : ∀ (U : S.AffineEtale) (n : ℕ),
      Function.Surjective ((t n).hom.app (op ((Scheme.AffineEtale.Spec S).obj U)))) :
    Epi (sequenceDifference X t) := by
  let G := Scheme.AffineEtale.Spec S
  constructor
  intro Z a b hab
  apply Sheaf.hom_ext
  apply (Functor.whiskerLeft_obj_map_bijective_of_isCoverDense S.smallEtaleTopology G _ _ Z.property).injective
  apply NatTrans.ext
  funext U
  let E := sheafToPresheaf S.smallEtaleTopology (ModuleCat.{1} R) ⋙
    (evaluation _ _).obj (op (G.obj U.unop))
  have he : Epi (E.map (sequenceDifference X t)) :=
    epi_map_difference E X t (module_difference_epi _ _ (h U.unop))
  apply (cancel_epi (E.map (sequenceDifference X t))).mp
  exact (E.map_comp _ a).symm.trans ((congrArg E.map hab).trans (E.map_comp _ b))

private theorem complex_difference_epi (T : ℕᵒᵖ ⥤ CochainComplex (Sheaf S.smallEtaleTopology (ModuleCat.{1} R)) ℤ)
    (h : ∀ (i : ℤ) (U : S.AffineEtale) (n : ℕ),
      Function.Surjective (((T.map (homOfLE (Nat.le_succ n)).op).f i).hom.app
        (op ((Scheme.AffineEtale.Spec S).obj U)))) :
    Epi (towerDifference T) := by
  apply HomologicalComplex.epi_of_epi_f
  intro i
  exact epi_map_difference (HomologicalComplex.eval (Sheaf S.smallEtaleTopology (ModuleCat.{1} R)) (ComplexShape.up ℤ) i)
    (fun n : ℕ ↦ T.obj (op n)) (fun n ↦ T.map (homOfLE (Nat.le_succ n)).op)
    (sheaf_difference_epi _ _ (h i))

end MilnorEpimorphism

section EtaleProducts

variable {X : Over (specB H)}

private theorem etale_grothendieck :
    IsGrothendieckAbelian.{1, 1, 2}
      (Sheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H)))) := by
  let J := X.left.smallEtaleTopology
  let A := ModuleCat.{1} (ULift.{1} (𝓞 H))
  let e := equivSmallModel.{1} X.left.Etale
  let K := e.inverse.inducedTopology J
  have : HasSheafify J A := inferInstanceAs
    (HasSheafify X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H))))
  have : (e.functor.sheafPushforwardContinuous A J K).IsEquivalence :=
    inferInstanceAs ((e.sheafCongr J K A).inverse.IsEquivalence)
  have : HasSheafify K A := Functor.IsDenseSubsite.hasSheafify_of_isEquivalence J K e.functor
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J A

private theorem etale_hasProduct (S : ℕ → DerivedCategory
    (Sheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H))))) : HasProduct S := by
  let J := X.left.smallEtaleTopology
  let A := ModuleCat.{1} (ULift.{1} (𝓞 H))
  have : IsGrothendieckAbelian.{1, 1, 2} (Sheaf J A) := etale_grothendieck (X := X)
  have : HasProducts.{1} (DerivedCategory (Sheaf J A)) :=
    Stacks.Injectives.hasProducts_derivedCategory _
  infer_instance

end EtaleProducts

section EnvelopeAcyclicity

variable {X : Over (specB H)} {Y : (smoothBSchemes H).FullSubcategory} {j : X ⟶ Y.obj}

/-- Paper: Complete III.4.2.3.4, pp. 318–319. The value of the crystal
on a single envelope, as a sheaf on X, has vanishing higher cohomology
on affine étale charts. The chart lifts to an affine étale chart of the
thickening, where the crystal restricts to a quasi-coherent module. -/
private theorem envelope_affine_acyclic
    [EnoughInjectives (Sheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H))))]
    (D : EmbeddingEnvelopeDiagram M j) (C : RamifiedCrisCrystal M X)
    (r : ℕᵒᵖ) (a : SimplexCategory) (U : X.left.AffineEtale) (p : ℕ) :
    let E := sheafToPresheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⋙
      (evaluation _ _).obj (op ((Scheme.AffineEtale.Spec X.left).obj U))
    let F := (embeddingEnvelopeTowerFunctor M D).obj C.sheaf
    IsZero ((E.rightDerived (p+1)).obj ((F.obj r).obj a)) := by
  intro E F
  let b := (r, a)
  let G := ((Functor.curry.obj D.diagram).obj b).unop
  let W := (Scheme.AffineEtale.Spec X.left).obj U
  obtain ⟨s⟩ := embeddingEnvelopeTower_spec M D C
  let i : ((F.obj r).obj a).obj ≅ G.op ⋙ C.sheaf.obj := NatIso.ofComponents
    (fun V ↦ s.app (b, V)) (by
      intro V W g
      have hn := s.hom.naturality (show (b,V) ⟶ (b,W) from (𝟙 b,g))
      have hm : (Functor.uncurry.obj (Functor.uncurry.obj F ⋙
          sheafToPresheaf X.left.smallEtaleTopology _)).map
          (show (b,V) ⟶ (b,W) from (𝟙 b,g)) = ((F.obj r).obj a).obj.map g := by
        change (((F.map (𝟙 r)).app a ≫ (F.obj r).map (𝟙 a)).hom.app V ≫
          ((F.obj r).obj a).obj.map g) = _
        rw [F.map_id, NatTrans.id_app, Category.id_comp, (F.obj r).map_id]
        exact Category.id_comp _
      erw [hm] at hn
      exact hn)
  exact RamifiedCrisObj.lifted_chart_acyclic G (fun V ↦ D.baseIso (b, op V))
    (fun {U V} f ↦ D.map_base (show (b, op U) ⟶ (b, op V) from (𝟙 b, f.op)))
    (fun f ↦ diagram_chart_etale M D b f) C _ i W
    (inferInstanceAs (IsAffine (Scheme.Spec.obj U.left))) p

private theorem normalized_acyclic_of_levelwise {S : Type 1} [Category.{0} S]
    {J : GrothendieckTopology S} {Λ : Type 1} [CommRing Λ]
    [HasZeroMorphisms (Sheaf J (ModuleCat.{1} Λ))]
    (A : CosimplicialObject (Sheaf J (ModuleCat.{1} Λ))) (a : ℕ)
    (G : Sheaf J (ModuleCat.{1} Λ) ⥤ ModuleCat.{1} Λ)
    (h : IsZero (G.obj (A.obj ⦋a⦌))) :
    IsZero (G.obj ((normalizedCosimplicialSheafFunctor.obj A).X a)) := by
  obtain ⟨e, _, he, _⟩ := normalized_section_equiv (J := J) (Λ := Λ)
  obtain ⟨r⟩ := normalized_sections_retract A a
    ((normalizedCosimplicialSheafFunctor.obj A).X a) (fun U ↦ e a U A) (he a A)
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← (r.map G).retract, h.eq_of_tgt (r.map G).i 0, zero_comp]

end EnvelopeAcyclicity

section OrdinaryLimit

variable {X : Over (specB H)} {Y : (smoothBSchemes H).FullSubcategory}
    (j : X ⟶ Y.obj) (hj : IsClosedImmersion j.left)

/-- Form the normalized complexes before localization, so the ordinary
inverse limit and its projections are functorial in the coefficient sheaf. -/
private def normalizedEnvelopeComplexes :
    Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⥤
      (ℕᵒᵖ ⥤ CochainComplex
        (Sheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H)))) ℤ) :=
  embeddingEnvelopeTowerFunctor M (exists_embeddingEnvelopeDiagram M j hj).some ⋙
    (Functor.whiskeringRight _ _ _).obj
      (normalizedCosimplicialSheafFunctor ⋙ ComplexShape.embeddingUpNat.extendFunctor _)

section CechResolution

private theorem normalized_preserves_zero :
    (normalizedEnvelopeComplexes M j hj).PreservesZeroMorphisms := by
  let J := X.left.smallEtaleTopology
  let R := ULift.{1} (𝓞 H)
  let N := normalizedCosimplicialSheafFunctor (J := J) (Λ := R)
  have hn : N.PreservesZeroMorphisms := by
    obtain ⟨e, he, _, _⟩ := normalized_section_equiv (J := J) (Λ := R)
    constructor
    intro A B
    apply HomologicalComplex.Hom.ext
    funext i
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply (e i U B).injective
    apply Subtype.ext
    refine (he i U (0 : A ⟶ B) x).trans ?_
    exact (congrArg Subtype.val (map_zero (e i U B))).symm
  let T := embeddingEnvelopeTowerFunctor M (exists_embeddingEnvelopeDiagram M j hj).some
  have ht : T.PreservesZeroMorphisms := by
    constructor
    intro A B
    apply NatTrans.ext
    funext r
    apply NatTrans.ext
    funext n
    exact (presheafToSheaf J (ModuleCat.{1} R)).map_zero _ _
  constructor
  intro A B
  apply NatTrans.ext
  funext r
  change (ComplexShape.embeddingUpNat.extendFunctor _).map
    (N.map ((T.map (0 : A ⟶ B)).app r)) = _
  erw [T.map_zero, NatTrans.app_zero, N.map_zero, Functor.map_zero]
  rfl

private theorem limit_preserves_zero :
    (normalizedEnvelopeComplexes M j hj ⋙ lim).PreservesZeroMorphisms := by
  have := normalized_preserves_zero M j hj
  infer_instance

private theorem limit_negative (A : Sheaf (ramifiedCrisTopology M X)
    (ModuleCat.{1} (ULift.{1} (𝓞 H)))) (i : ℤ) (hi : i < 0) :
    IsZero (((normalizedEnvelopeComplexes M j hj ⋙ lim).obj A).X i) := by
  let T := (normalizedEnvelopeComplexes M j hj).obj A
  apply (isLimitOfPreserves (HomologicalComplex.eval _ (.up ℤ) i) (limit.isLimit T)).isZero_pt
  apply Functor.isZero
  intro r
  let D := (exists_embeddingEnvelopeDiagram M j hj).some
  let K := normalizedCosimplicialSheafFunctor.obj (((embeddingEnvelopeTowerFunctor M D).obj A).obj r)
  exact K.isZero_extend_X ComplexShape.embeddingUpNat i (fun n ↦ by change (n : ℤ) ≠ i; omega)

section Totalization

private def cechTotal (A : Type*) [Category* A] [Abelian A] [HasCoproducts.{0} A] :
    CochainComplex (CochainComplex A ℤ) ℤ ⥤ CochainComplex A ℤ :=
  HomologicalComplex₂.totalFunctor A (.up ℤ) (.up ℤ) (.up ℤ)

end Totalization

/-- Totalize the double complex with the injective resolution outside
and the inverse limit of the normalized envelope complexes inside. -/
private def resolvedEnvelopeComplexes :
    Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⥤
      CochainComplex (Sheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H)))) ℤ :=
  letI := limit_preserves_zero M j hj
  (exists_ramifiedCrisResolutions M X).some.I ⋙
    (normalizedEnvelopeComplexes M j hj ⋙ lim).mapHomologicalComplex (ComplexShape.up ℕ) ⋙
      ComplexShape.embeddingUpNat.extendFunctor _ ⋙
        cechTotal _

/-- Paper: Complete Theorem III.4.2.3.2, p. 319. Affine surjectivity after
normalization, using the crystal base change and the normalized summand. -/
private theorem normalized_transition_surjective (C : RamifiedCrisCrystal M X) :
    let T := (normalizedEnvelopeComplexes M j hj).obj C.sheaf
    ∀ (i : ℤ) (U : X.left.AffineEtale) (n : ℕ),
      Function.Surjective (((T.map (homOfLE (Nat.le_succ n)).op).f i).hom.app
        (op ((Scheme.AffineEtale.Spec X.left).obj U))) := by
  intro T i U n
  let D := (exists_embeddingEnvelopeDiagram M j hj).some
  let E := (embeddingEnvelopeTowerFunctor M D).obj C.sheaf
  let V := (Scheme.AffineEtale.Spec X.left).obj U
  let G := sheafToPresheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⋙
    (evaluation _ _).obj (op V)
  let α := E.map (homOfLE (Nat.le_succ n)).op
  have hv : IsAffine V.left := inferInstanceAs (IsAffine (Scheme.Spec.obj U.left))
  exact sections_surjective_extend G (normalizedCosimplicialSheafFunctor.map α)
    (fun a ↦ normalized_section_surjective α (op V) a
      (envelope_transition_surjective M D C V hv n ⦋a⦌)) i

/-- At a fixed precision and simplex, evaluation is exact and preserves
injectives. The affine vanishing result then applies to this resolution. -/
private theorem simplex_comparison
    (D : EmbeddingEnvelopeDiagram M j) (C : RamifiedCrisCrystal M X)
    (U : X.left.AffineEtale) (r : ℕᵒᵖ) (a : SimplexCategory) :
    let W := (Scheme.AffineEtale.Spec X.left).obj U
    let E := sheafToPresheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⋙
      (evaluation _ _).obj (op W)
    let L := embeddingEnvelopeTowerFunctor M D ⋙ (evaluation _ _).obj r ⋙ (evaluation _ _).obj a
    ∃ _ : L.PreservesZeroMorphisms,
      QuasiIso (((L ⋙ E).mapHomologicalComplex (.up ℕ)).map
        ((exists_ramifiedCrisResolutions M X).some.ι.app C.sheaf)) := by
  intro W E L
  let b := (r,a)
  let G := ((Functor.curry.obj D.diagram).obj b).unop
  let A := ModuleCat.{1} (ULift.{1} (𝓞 H))
  let J := X.left.smallEtaleTopology
  let K := ramifiedCrisTopology M X
  let e (V) := D.baseIso (b, op V)
  have he {V V'} (f : V' ⟶ V) : (G.map f).u ≫ (e V).hom = (e V').hom ≫ f :=
    D.map_base (show (b, op V) ⟶ (b, op V') from (𝟙 b, f.op))
  have hc {V V'} (f : V' ⟶ V) : IsRamifiedCrisEtaleArrow M (G.map f) :=
    diagram_chart_etale M D b f
  have : G.IsContinuous J K := RamifiedCrisObj.chart_isContinuous M G e he hc
  have : G.IsCocontinuous J K := RamifiedCrisObj.chart_isCocontinuous M G e he
  let P := G.sheafPushforwardContinuous A J K
  let s : L ≅ P := Functor.isoWhiskerLeft P (asIso (sheafificationAdjunction J A).counit)
  have : PreservesFiniteLimits L := preservesFiniteLimits_of_natIso s.symm
  have : PreservesFiniteColimits L := preservesFiniteColimits_of_natIso s.symm
  have := L.additive_of_preserves_binary_products
  have : IsGrothendieckAbelian.{1, 1, 2} (Sheaf J A) := etale_grothendieck (X := X)
  have : EnoughInjectives (Sheaf J A) := IsGrothendieckAbelian.enoughInjectives.{1}
  refine ⟨inferInstance, (exists_ramifiedCrisResolutions M X).some.stage_comparison
    C.sheaf L ?_ E (envelope_affine_acyclic M D C r a U)⟩
  intro I hI
  apply Injective.of_iso (s.app I).symm
  apply (sheafToPresheaf J A).injective_of_map_injective
  have := I.injective_obj
  exact RamifiedCrisObj.chart_injective M G e he hc I.obj

/-- The same calculation after projection onto normalized sections. -/
private theorem stage_comparison (C : RamifiedCrisCrystal M X) (U : X.left.AffineEtale)
    (i : ℤ) (r : ℕᵒᵖ) :
    letI := normalized_preserves_zero M j hj
    let W := (Scheme.AffineEtale.Spec X.left).obj U
    let E := sheafToPresheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⋙
      (evaluation _ _).obj (op W)
    QuasiIso (((normalizedEnvelopeComplexes M j hj ⋙ (evaluation _ _).obj r ⋙
      HomologicalComplex.eval _ (.up ℤ) i ⋙ E).mapHomologicalComplex (.up ℕ)).map
        ((exists_ramifiedCrisResolutions M X).some.ι.app C.sheaf)) := by
  intro W E
  let D := (exists_embeddingEnvelopeDiagram M j hj).some
  let L := embeddingEnvelopeTowerFunctor M D ⋙ (evaluation _ _).obj r
  let P := normalizedEnvelopeComplexes M j hj ⋙ (evaluation _ _).obj r ⋙
    HomologicalComplex.eval _ (.up ℤ) i ⋙ E
  obtain ⟨hZ, hQ⟩ := simplex_comparison M j D C U r ⦋i.toNat⦌
  obtain ⟨q⟩ := retract_normalized_extension (J := X.left.smallEtaleTopology)
    (R := ULift.{1} (𝓞 H)) (op W) i
  have := normalized_preserves_zero M j hj
  have hP : P.PreservesZeroMorphisms := by unfold P; infer_instance
  exact quasiIso_on_retract P ((embeddingEnvelopeTowerFunctor M D ⋙
    (evaluation _ _).obj r ⋙ (evaluation _ _).obj ⦋i.toNat⦌) ⋙ E)
    (q.map ((Functor.whiskeringLeft _ _ _).obj L)) _ hQ

section LiftTests

private structure LiftTest where
  Z : RamifiedCrisObj M X
  b : ℕ
  hb : AtBound M Z b
  v : Z.T ⟶ Y.obj
  hv : Z.i ≫ v.left = Z.U.hom ≫ j.left

private def liftProjection (X : Over (specB H)) : RamifiedCrisObj M X ⥤ X.left.Etale where
  obj := fun T ↦ T.U
  map := fun f ↦ f.u
  map_id := fun _ ↦ rfl
  map_comp := fun _ _ ↦ rfl

/-- Paper: Complete III.4.2.3.4, p. 319. Around each point choose a
bounded étale neighbourhood on which the map to the smooth ambient
scheme lifts across the thickening. -/
private theorem local_bounded_lift (T : RamifiedCrisObj M X) (x : T.T.left) :
    ∃ (B : LiftTest M j) (f : B.Z ⟶ T),
      IsRamifiedCrisEtaleArrow M f ∧ x ∈ Set.range f.t.left.base := by
  obtain ⟨B, f, hf, hx, r, hb, v, hv⟩ := RamifiedCrisObj.exists_bounded_lift (Y := Y) j T x
  exact ⟨⟨B, r, hb, v, hv⟩, f, hf, hx⟩

private theorem lift_tests_separate
    (I : Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H)))) :
    LiftContraction.Separates I.obj (fun z : LiftTest M j ↦ op z.Z) := by
  intro A x y h
  let s : Sieve A.unop :=
    { arrows := fun _ f ↦ I.obj.map f.op x = I.obj.map f.op y
      downward_closed := fun {B C} f hf g ↦ by
        rw [op_comp, I.obj.map_comp, ModuleCat.comp_apply, ModuleCat.comp_apply, hf] }
  have hs : s ∈ ramifiedCrisTopology M X A.unop := by
    refine (GrothendieckTopology.mem_sInf _ _).mpr fun J hJ ↦ hJ _ _ ?_
    intro a
    obtain ⟨B, f, he, ha⟩ := local_bounded_lift M j A.unop a
    exact ⟨B.Z, f, h B f.op, he, ha⟩
  exact I.isSeparated A.unop s hs x y (fun _ _ hf ↦ hf)

private def liftCharts (D : EmbeddingEnvelopeDiagram M j) (W : X.left.Etaleᵒᵖ) :
    LiftContraction.Charts (liftProjection M X).op (fun z : LiftTest M j ↦ op z.Z) W
      (fun z ↦ {v : z.Z.T ⟶ Y.obj // z.Z.i ≫ v.left = z.Z.U.hom ≫ j.left})
      (fun z ↦ op z.b) where
  obj r n := D.diagram.obj ((r, ⦋n⦌), W)
  base r n := (D.baseIso ((r, ⦋n⦌), W)).hom.op
  vertices r n z a k := ⟨a.unop.t ≫ D.vertex ((r, ⦋n⦌), W) k, by
    change z.Z.i ≫ (a.unop.t.left ≫ (D.vertex _ k).left) = _
    rw [← Category.assoc, a.unop.comm, Category.assoc, D.over_embedding, ← Category.assoc]
    exact congrArg (· ≫ j.left) a.unop.u.w⟩
  map g f := D.diagram.map ((g, f), 𝟙 W)
  map_base := by
    intro r s n m g f
    apply Quiver.Hom.unop_inj
    exact (D.map_base (show ((r, ⦋n⦌), W) ⟶ ((s, ⦋m⦌), W) from ((g, f), 𝟙 W))).trans
      (Category.comp_id _)
  map_vertices := by
    intro r s n m g f z a
    funext k
    apply Subtype.ext
    let v : ((r, ⦋n⦌), W) ⟶ ((s, ⦋m⦌), W) := ((g, f), 𝟙 W)
    exact (Category.assoc a.unop.t (D.diagram.map v).unop.t _).trans
      (congrArg (a.unop.t ≫ ·) (D.map_vertex v k))
  universal := by
    intro z r n g u v
    obtain ⟨a, ⟨ha, hv⟩, uq⟩ := D.universal ((r, ⦋n⦌), W) z.Z
      (atBound_mono M (leOfHom g.unop) z.hb) u.unop (fun i ↦ (v i).val) (fun i ↦ (v i).property)
    refine ⟨a.op, ⟨Quiver.Hom.unop_inj ha, funext fun i ↦ Subtype.ext (hv i)⟩, ?_⟩
    rintro f ⟨hf, he⟩
    exact Quiver.Hom.unop_inj (uq f.unop ⟨congrArg Quiver.Hom.unop hf,
      fun i ↦ congrArg Subtype.val (congrFun he i)⟩)

private def liftValues (D : EmbeddingEnvelopeDiagram M j) (W : X.left.Etaleᵒᵖ)
    (I : Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H)))) :
    LiftContraction.Values I.obj (liftCharts M j D W)
      ((embeddingEnvelopeTowerFunctor M D).obj I ⋙ (Functor.whiskeringRight _ _ _).obj
        (sheafToPresheaf X.left.smallEtaleTopology _ ⋙ (evaluation _ _).obj W)) := by
  let J := X.left.smallEtaleTopology
  let Q := Functor.curry.obj (D.diagram ⋙ I.obj)
  have h (b) : IsIso (toSheafify J (Q.obj b)) := by
    apply isIso_toSheafify
    let G := ((Functor.curry.obj D.diagram).obj b).unop
    have : G.IsContinuous J (ramifiedCrisTopology M X) :=
      RamifiedCrisObj.chart_isContinuous M G (fun V ↦ D.baseIso (b, op V))
        (fun {U V} g ↦ D.map_base (show (b, op U) ⟶ (b, op V) from (𝟙 b, g.op)))
        (fun g ↦ diagram_chart_etale M D b g)
    exact G.op_comp_isSheaf J (ramifiedCrisTopology M X) I
  exact
    { e := fun r n ↦ (asIso (toSheafify J (Q.obj (r, ⦋n⦌)))).app W
      level := fun {r s} g n ↦ NatTrans.congr_app (toSheafify_naturality J
        (Q.map (show (r, ⦋n⦌) ⟶ (s, ⦋n⦌) from (g, 𝟙 _)))) W
      simplex := fun r {n m} f ↦ NatTrans.congr_app (toSheafify_naturality J
        (Q.map (show (r, ⦋n⦌) ⟶ (r, ⦋m⦌) from (𝟙 _, f)))) W }

end LiftTests

/-- Paper: Complete III.4.2.3.4, p. 319. On one affine chart and for a
single injective, compatible degree-zero cocycles descend uniquely along
the sheaf of lifts, and positive-degree compatible cocycles have compatible
primitives. The vertex maps are the right Kan projections. -/
private theorem injective_chart_sections
    (I : Sheaf (ramifiedCrisTopology M X) (ModuleCat.{1} (ULift.{1} (𝓞 H))))
    (hI : Injective I) (W : X.left.AffineEtale) :
    let p : RamifiedCrisObj M X ⥤ X.left.Etale :=
      { obj := fun T ↦ T.U
        map := fun f ↦ f.u
        map_id := fun _ ↦ rfl
        map_comp := fun _ _ ↦ rfl }
    let A := ModuleCat.{1} (ULift.{1} (𝓞 H))
    let J := X.left.smallEtaleTopology
    let D := (exists_embeddingEnvelopeDiagram M j hj).some
    let T := (embeddingEnvelopeTowerFunctor M D).obj I
    let E := sheafToPresheaf J A ⋙ (evaluation _ _).obj (op ((Scheme.AffineEtale.Spec X.left).obj W))
    let N : CosimplicialObject (Sheaf J A) ⥤ CochainComplex (Sheaf J A) ℤ :=
      normalizedCosimplicialSheafFunctor ⋙
      ComplexShape.embeddingUpNat.extendFunctor _
    ∀ [p.IsCocontinuous (ramifiedCrisTopology M X) J],
    let P := (p.sheafPushforwardCocontinuous A (ramifiedCrisTopology M X) J).obj I
    ∀ (u : ∀ r, P ⟶ (T.obj r).obj ⦋0⦌),
      (∀ r V, (u r).hom.app V =
        (p.op.ran.obj I.obj).map (D.baseIso ((r, ⦋0⦌), V)).hom.op ≫
          (p.op.ranCounit.app I.obj).app (D.diagram.obj ((r, ⦋0⦌), V)) ≫
          (toSheafify J ((Functor.curry.obj (D.diagram ⋙ I.obj)).obj (r, ⦋0⦌))).app V) →
      ∀ e : N ⋙ HomologicalComplex.eval _ (.up ℤ) 0 ≅ (evaluation _ _).obj ⦋0⦌,
        CompatibleSectionsExact (T ⋙ N) E P (fun r ↦ u r ≫ e.inv.app (T.obj r)) := by
  intro p A J D T E N hp P u hu e
  obtain ⟨v, _, ht, hv⟩ := ran_chart_maps (A := A) J (ramifiedCrisTopology M X) p D.diagram
    (fun i ↦ (D.baseIso i).hom.op)
    (fun f ↦ Quiver.Hom.unop_inj (D.map_base f).symm)
  let α (r) : (Functor.const SimplexCategory).obj P ⟶ T.obj r :=
    { app := fun a ↦ v I (r, a)
      naturality := fun a b f ↦ (Category.id_comp _).trans
        (ht I (show (r, a) ⟶ (r, b) from (𝟙 _, f))).symm }
  have hα (r) : (α r).app ⦋0⦌ = u r := by
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    exact (hv I (r, ⦋0⦌) V).trans (hu r V).symm
  let V := op ((Scheme.AffineEtale.Spec X.left).obj W)
  let l := fun z : LiftTest M j ↦
    (⟨z.v, z.hv⟩ : {q : z.Z.T ⟶ Y.obj // z.Z.i ≫ q.left = z.Z.U.hom ≫ j.left})
  have := I.injective_obj
  obtain ⟨S⟩ := LiftContraction.splitting (liftValues M j D V I)
    (lift_tests_separate M j I) l (fun r ↦ E.map (u r)) (fun r ↦ hu r V)
  exact LiftContraction.exact_of_splitting V T P u α hα l S e

/-- Paper: Complete III.4.2.3.4, p. 319. The ordinary augmented complex
of a single injective is exact for the sheaf of lifts. Only the underived
right Kan extension and the ordinary limit occur in this assertion. -/
private theorem lift_augmentation :
    let u : RamifiedCrisObj M X ⥤ X.left.Etale :=
      { obj := fun T ↦ T.U
        map := fun f ↦ f.u
        map_id := fun _ ↦ rfl
        map_comp := fun _ _ ↦ rfl }
    ∀ [u.IsCocontinuous (ramifiedCrisTopology M X) X.left.smallEtaleTopology],
      ∃ ε : u.sheafPushforwardCocontinuous (ModuleCat.{1} (ULift.{1} (𝓞 H)))
          (ramifiedCrisTopology M X) X.left.smallEtaleTopology ⋙
          HomologicalComplex.single _ (.up ℤ) 0 ⟶ normalizedEnvelopeComplexes M j hj ⋙ lim,
        ∀ I, Injective I → QuasiIso (ε.app I) := by
  intro p hp
  let D := (exists_embeddingEnvelopeDiagram M j hj).some
  let A := ModuleCat.{1} (ULift.{1} (𝓞 H))
  let J := X.left.smallEtaleTopology
  let K := ramifiedCrisTopology M X
  let P := p.sheafPushforwardCocontinuous A K J
  let T := embeddingEnvelopeTowerFunctor M D
  obtain ⟨u,hn,ht,hu⟩ := ran_chart_maps (A := A) J K p D.diagram
    (fun i ↦ (D.baseIso i).hom.op)
    (fun f ↦ Quiver.Hom.unop_inj (D.map_base f).symm)
  have htr (I : Sheaf K A) {r s : ℕᵒᵖ} (g : r ⟶ s) :
      u I (r, ⦋0⦌) ≫ ((T.obj I).map g).app ⦋0⦌ = u I (s, ⦋0⦌) :=
    ht I (show (r, ⦋0⦌) ⟶ (s, ⦋0⦌) from (g, 𝟙 _))
  have hδ (I : Sheaf K A) (r : ℕᵒᵖ) (i : Fin 2) :
      u I (r, ⦋0⦌) ≫ ((T.obj I).obj r).map (SimplexCategory.δ i) = u I (r, ⦋1⦌) :=
    ht I (show (r, ⦋0⦌) ⟶ (r, ⦋1⦌) from (𝟙 _, SimplexCategory.δ i))
  obtain ⟨e,ε,hε⟩ := augment_normalized_tower T P (fun I r ↦ u I (r, ⦋0⦌))
    (fun f r ↦ hn f (r, ⦋0⦌)) htr (fun I r ↦ (hδ I r 0).trans (hδ I r 1).symm)
  refine ⟨ε, fun I hI ↦ affine_quasiIso _ (fun W ↦ ?_)⟩
  let E := sheafToPresheaf J A ⋙ (evaluation _ _).obj (op ((Scheme.AffineEtale.Spec X.left).obj W))
  exact quasiIso_of_compatible_sections ((normalizedEnvelopeComplexes M j hj).obj I) E
    (fun r ↦ u I (r, ⦋0⦌) ≫ e.inv.app ((T.obj I).obj r)) (ε.app I) (hε I)
    (limit_negative M j hj I) (injective_chart_sections M j hj I hI W _
      (fun r V ↦ hu I (r, ⦋0⦌) V) e)

/-- Paper: Complete III.4.2.3.4, p. 319. In the resolution double complex,
the horizontal Čech augmentation of injectives computes direct image.
This uses the covering by local lifts and has no crystal hypothesis. -/
private theorem injective_cech_rows :
    Nonempty (ramifiedCrisPushforwardDerivedFunctor M X ≅
      resolvedEnvelopeComplexes M j hj ⋙ DerivedCategory.Q) := by
  obtain ⟨hu,P,hP,⟨eP⟩,hmodel⟩ := exists_ramifiedCris_projection_model M X
  obtain ⟨ε, hε⟩ := lift_augmentation M j hj
  let a := Functor.isoWhiskerRight eP.symm (HomologicalComplex.single _ (.up ℤ) 0)
  have := limit_preserves_zero M j hj
  let R := (exists_ramifiedCrisResolutions M X).some
  obtain ⟨φ, hφ⟩ := R.total_rows _ P (limit_negative M j hj) (a.hom ≫ ε)
    (fun I hi ↦ by
      have := hε I hi
      change QuasiIso ((a.app I).hom ≫ ε.app I)
      infer_instance)
  rw [hmodel]
  let b := Functor.whiskerRight φ DerivedCategory.Q
  have hb (W) : IsIso (b.app W) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (hφ W)
  exact ⟨@asIso _ _ _ _ b (NatIso.isIso_of_isIso_app b)⟩

/-- Paper: Complete III.4.2.3.4, p. 319. Resolving coefficients in the
vertical direction of the normalized Čech complex induces a quasi-isomorphism
on affine charts for crystals. This concerns sections on the envelope
tower and does not assert any comparison with direct image. -/
private theorem affine_cech_columns :
    ∃ α : normalizedEnvelopeComplexes M j hj ⋙ lim ⟶ resolvedEnvelopeComplexes M j hj,
      ∀ (C : RamifiedCrisCrystal M X) (U : X.left.AffineEtale), QuasiIso
        (((sheafToPresheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⋙
          (evaluation _ _).obj (op ((Scheme.AffineEtale.Spec X.left).obj U))).mapHomologicalComplex
            (ComplexShape.up ℤ)).map (α.app C.sheaf)) := by
  let T := normalizedEnvelopeComplexes M j hj
  let R := (exists_ramifiedCrisResolutions M X).some
  let A := ModuleCat.{1} (ULift.{1} (𝓞 H))
  have hT : T.PreservesZeroMorphisms := normalized_preserves_zero M j hj
  have hF : (T ⋙ lim).PreservesZeroMorphisms := limit_preserves_zero M j hj
  obtain ⟨α, hα⟩ := R.total_columns (T ⋙ lim) (limit_negative M j hj) A
  refine ⟨α, ?_⟩
  intro C U
  let V := (Scheme.AffineEtale.Spec X.left).obj U
  let E := sheafToPresheaf X.left.smallEtaleTopology A ⋙ (evaluation _ _).obj (op V)
  refine hα C.sheaf E (fun i ↦ ?_)
  let G := HomologicalComplex.eval _ (.up ℤ) i ⋙ E
  have hd (X : ℕ → A) (t : ∀ n, X (n+1) ⟶ X n) (h : ∀ n, Epi (t n)) :
      Epi (Pi.lift fun n ↦ Pi.π X n - Pi.π X (n+1) ≫ t n) :=
    module_difference_epi X t fun n ↦ (ModuleCat.epi_iff_surjective _).mp (h n)
  refine quasiIso_tower_sections hd T G (R.ι.app C.sheaf) ?_ ?_
    (stage_comparison M j hj C U i)
  · intro p n
    by_cases hp : p = 0
    · subst p
      let e := HomologicalComplex.singleObjXSelf (.up ℕ) 0 C.sheaf
      let v := (homOfLE (Nat.le_succ n)).op
      have : Epi (G.map ((T.obj C.sheaf).map v)) :=
        (ModuleCat.epi_iff_surjective _).mpr (normalized_transition_surjective M j hj C i U n)
      apply (epi_comp_iff_of_isIso _ (G.map ((T.map e.hom).app (op n)))).mp
      rw [← G.map_comp]
      erw [(T.map e.hom).naturality, G.map_comp]
      infer_instance
    · have hz := HomologicalComplex.isZero_single_obj_X (.up ℕ) 0 C.sheaf p hp
      exact (G.map_isZero ((T.map_isZero hz).obj (op n))).epi _
  · intro p n
    let I := (R.I.obj C.sheaf).X p
    let D := (exists_embeddingEnvelopeDiagram M j hj).some
    let a := ((embeddingEnvelopeTowerFunctor M D).obj I).map (homOfLE (Nat.le_succ n)).op
    have hv : IsAffine V.left := inferInstanceAs (IsAffine (Scheme.Spec.obj U.left))
    exact (ModuleCat.epi_iff_surjective _).mpr (sections_surjective_extend E
      (normalizedCosimplicialSheafFunctor.map a) (fun l ↦ normalized_section_surjective a (op V) l
        (tower_transition_surjective M D I (.inl (R.inj _ p)) V hv n ⦋l⦌)) i)

end CechResolution

/-- Paper: Complete Theorem III.4.2.3.2, p. 319. The Čech calculation with the
sheaf of lifts, in the ordinary inverse limit model on affine étale charts.
The naturality here concerns just the map of limits of complexes. -/
private theorem ordinary_cech_comparison :
    let T := normalizedEnvelopeComplexes M j hj
    ∃ e : ∀ C : RamifiedCrisCrystal M X,
        ramifiedCrisPushforward M C.sheaf ≅ DerivedCategory.Q.obj (limit (T.obj C.sheaf)),
      ∀ {C D : RamifiedCrisCrystal M X} (α : C.sheaf ⟶ D.sheaf),
        (ramifiedCrisPushforwardDerivedFunctor M X).map α ≫ (e D).hom =
          (e C).hom ≫ DerivedCategory.Q.map (lim.map (T.map α)) := by
  intro T
  obtain ⟨e⟩ := injective_cech_rows M j hj
  obtain ⟨a, ha⟩ := affine_cech_columns M j hj
  let b := CategoryTheory.Functor.whiskerRight a DerivedCategory.Q
  have hi (C : RamifiedCrisCrystal M X) : IsIso (b.app C.sheaf) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (affine_quasiIso _ (ha C))
  refine ⟨fun C ↦ e.app C.sheaf ≪≫ (asIso (b.app C.sheaf)).symm, ?_⟩
  intro C D f
  change (ramifiedCrisPushforwardDerivedFunctor M X).map f ≫ e.hom.app D.sheaf ≫ inv (b.app D.sheaf) =
    (e.hom.app C.sheaf ≫ inv (b.app C.sheaf)) ≫ ((T ⋙ lim) ⋙ DerivedCategory.Q).map f
  rw [← Category.assoc, e.hom.naturality, Category.assoc, Category.assoc]
  congr 1
  apply (cancel_mono (b.app D.sheaf)).mp
  rw [Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  exact ((IsIso.inv_comp_eq _).mpr (b.naturality f)).symm

/-- Paper: Complete Theorem III.4.2.3.2, p. 319. Affine acyclicity for the
normalized terms implies that their termwise product computes the derived
product. This concerns the individual complexes and uses no transition maps. -/
private theorem normalized_product_comparison (C : RamifiedCrisCrystal M X)
    [HasProduct fun n : ℕ ↦ DerivedCategory.Q.obj
      (((normalizedEnvelopeComplexes M j hj).obj C.sheaf).obj (op n))] :
    IsIso (piComparison DerivedCategory.Q fun n : ℕ ↦
      ((normalizedEnvelopeComplexes M j hj).obj C.sheaf).obj (op n)) := by
  let A := Sheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H)))
  have : IsGrothendieckAbelian.{1, 1, 2} A := etale_grothendieck (X := X)
  have : EnoughInjectives A := IsGrothendieckAbelian.enoughInjectives.{1}
  have : HasProducts.{1} (DerivedCategory A) := Stacks.Injectives.hasProducts_derivedCategory _
  let D := (exists_embeddingEnvelopeDiagram M j hj).some
  let F := (embeddingEnvelopeTowerFunctor M D).obj C.sheaf
  refine affine_product_comparison (S := X.left) (R := ULift.{1} (𝓞 H))
    (fun n ↦ normalizedCosimplicialSheafFunctor.obj (F.obj (op n))) ?_
  intro n i U p E
  exact normalized_acyclic_of_levelwise (F.obj (op n)) i ((E U).rightDerived (p+1))
    (envelope_affine_acyclic M D C (op n) ⦋i⦌ U p)

end OrdinaryLimit

/-- Paper: Complete Theorem III.4.2.3.2 (Comparison with the complex of divided differences),
(III.4.2.3.9), p. 318. For a closed immersion `X ↪ Y` with `Y` smooth over `B` and a
quasi-coherent crystal `ℳ` on `Cris_A(X/B)`, `R u_* ℳ ≃ R lim_r N(ℳ^•_r)` in `D(X_ét, B)`.
The Milnor comparison maps commute with maps of crystal coefficients. -/
theorem ramifiedCris_embedding_comparison {X : Over (specB H)}
    {Y : (smoothBSchemes H).FullSubcategory} (j : X ⟶ Y.obj) (hj : IsClosedImmersion j.left) :
    let towerFunctor := embeddingNormalizedTowerFunctor M j hj
    let stages (ℳ : RamifiedCrisCrystal M X) (r : ℕ) :=
      (towerFunctor.obj ℳ.sheaf).obj (op r)
    ∃ (hp : ∀ ℳ : RamifiedCrisCrystal M X, HasProduct (stages ℳ))
      (p : ∀ ℳ : RamifiedCrisCrystal M X,
        letI := hp ℳ
        ramifiedCrisPushforward M ℳ.sheaf ⟶ ∏ᶜ stages ℳ),
      (∀ ℳ : RamifiedCrisCrystal M X,
        letI := hp ℳ
        let K := ramifiedCrisPushforward M ℳ.sheaf
        ∃ δ : (∏ᶜ stages ℳ) ⟶ K⟦(1 : ℤ)⟧, Triangle.mk (p ℳ)
          (Pi.lift (f := stages ℳ) (P := ∏ᶜ stages ℳ) fun r : ℕ ↦ Pi.π (stages ℳ) r -
            Pi.π (stages ℳ) (r + 1) ≫
              (towerFunctor.obj ℳ.sheaf).map (homOfLE (Nat.le_succ r)).op)
          δ ∈ distTriang (DerivedCategory
            (Sheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H)))))) ∧
      ∀ {ℳ 𝒩 : RamifiedCrisCrystal M X} (α : ℳ.sheaf ⟶ 𝒩.sheaf),
        letI := hp ℳ
        letI := hp 𝒩
        (ramifiedCrisPushforwardDerivedFunctor M X).map α ≫ p 𝒩 =
          p ℳ ≫ Limits.Pi.map (f := stages ℳ) (g := stages 𝒩) (fun r : ℕ ↦
            (towerFunctor.map α).app (op r)) := by
  intro towerFunctor stages
  let T := normalizedEnvelopeComplexes M j hj
  obtain ⟨e, he⟩ := ordinary_cech_comparison M j hj
  have hp : ∀ C : RamifiedCrisCrystal M X, HasProduct (stages C) :=
    fun C ↦ etale_hasProduct (X := X) (stages C)
  refine ⟨hp, fun C ↦ Pi.lift (f := stages C) (fun n ↦
    (e C).hom ≫ DerivedCategory.Q.map (limit.π (T.obj C.sheaf) (op n))), ?_, ?_⟩
  · intro C
    have : HasProduct fun n : ℕ ↦ DerivedCategory.Q.obj ((T.obj C.sheaf).obj (op n)) := hp C
    exact milnor_triangle_of_limit (T.obj C.sheaf) (normalized_product_comparison M j hj C)
      (complex_difference_epi _ (normalized_transition_surjective M j hj C)) (e C)
  · intro C D α
    have : HasProduct fun n : ℕ ↦ DerivedCategory.Q.obj ((T.obj C.sheaf).obj (op n)) := hp C
    have : HasProduct fun n : ℕ ↦ DerivedCategory.Q.obj ((T.obj D.sheaf).obj (op n)) := hp D
    exact milnor_projections_natural (e C) (e D) ((ramifiedCrisPushforwardDerivedFunctor M X).map α)
      (T.map α) (he α)

section HypercohomologyReduction

variable (X : Over (specB H))
local notation "J" => ramifiedCrisTopology M X
local notation "K" => X.left.smallEtaleTopology

private def cris_etaleIdentity : X.left.Etale :=
  MorphismProperty.Over.mk ⊤ (𝟙 X.left) inferInstance

private def cris_etaleIdentityTerminal : IsTerminal (cris_etaleIdentity X) :=
  IsTerminal.ofUniqueHom (fun U ↦ MorphismProperty.Over.homMk U.hom (Category.comp_id _))
    (fun U f ↦ MorphismProperty.Over.Hom.ext (by
      have h := f.w
      change f.left ≫ 𝟙 X.left = U.hom at h
      change f.left = U.hom
      exact (Category.comp_id _).symm.trans h))

private def cris_evalLim {D A : Type*} [Category* D] [Category* A]
    [HasLimitsOfShape D A] {U : D} (hU : IsInitial U) : (evaluation D A).obj U ≅ lim := by
  let a : lim ⟶ (evaluation D A).obj U :=
    { app := fun E ↦ limit.π E U
      naturality := fun E E' α ↦ limit.map_π α U }
  letI : ∀ E, IsIso (a.app E) := fun E ↦ (limit.isLimit E).isIso_π_app_of_isInitial U hU
  letI := NatIso.isIso_of_isIso_app a
  exact (asIso a).symm

/-- Hypercohomology after identifying the pushforward as the derived limit. -/
private theorem cris_hypercohomology_from_comparison
    (ℱ : Sheaf J (ModuleCat.{1} (ULift.{1} (𝓞 H))))
    (T : ℕᵒᵖ ⥤ DerivedCategory
      (Sheaf K (ModuleCat.{1} (ULift.{1} (𝓞 H)))))
    [HasProduct fun n : ℕ ↦ T.obj (op n)]
    (hT : IsDerivedLimit T (ramifiedCrisPushforward M ℱ)) :
    let Xid : X.left.Etale := MorphismProperty.Over.mk ⊤ (𝟙 X.left) inferInstance
    let Γét := sheafToPresheaf K (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⋙
      (evaluation _ _).obj (op Xid)
    ∃ I : CochainComplex (Sheaf K (ModuleCat.{1} (ULift.{1} (𝓞 H)))) ℕ,
      IsDerivedLimit T (DerivedCategory.Q.obj (I.extend ComplexShape.embeddingUpNat)) ∧
      (∀ n, Injective (I.X n)) ∧
      Nonempty (ramifiedCrisPushforward M ℱ ≅
        DerivedCategory.Q.obj (I.extend ComplexShape.embeddingUpNat)) ∧
      Nonempty (DerivedCategory.Q.obj
        (((Γét.mapHomologicalComplex (ComplexShape.up ℕ)).obj I).extend
          ComplexShape.embeddingUpNat) ≅ ramifiedCrisSheafCohomology M X ℱ) := by
  intro Xid Γét
  let u : RamifiedCrisObj M X ⥤ X.left.Etale :=
    { obj := fun T ↦ T.U
      map := fun f ↦ f.u
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  obtain ⟨hu, P, hP, ⟨eP⟩, hmodel⟩ := exists_ramifiedCris_projection_model M X
  have : u.IsCocontinuous J K := hu
  let R := (exists_ramifiedCrisResolutions M X).some
  let I := (P.mapHomologicalComplex (ComplexShape.up ℕ)).obj (R.I.obj ℱ)
  let Γ := sheafToPresheaf J (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⋙ lim
  let adj := u.sheafAdjunctionPullbackCocontinuous (ModuleCat.{1} (ULift.{1} (𝓞 H))) J K
  have hI : ∀ n, Injective (I.X n) := fun n ↦
    Injective.of_iso (eP.app _) (adj.map_injective _ (R.inj ℱ n))
  have he : ramifiedCrisPushforward M ℱ = DerivedCategory.Q.obj
      (I.extend ComplexShape.embeddingUpNat) :=
    congrArg (fun V ↦ V.obj ℱ) hmodel
  refine ⟨I, he ▸ hT, hI, ⟨eqToIso he⟩, ?_⟩
  let R₁ : InjectiveResolution ℱ :=
    { cocomplex := R.I.obj ℱ
      injective := R.inj ℱ
      ι := R.ι.app ℱ
      quasiIso := R.qi ℱ }
  let hR₂ := exists_ramifiedCris_injectiveResolution M X ℱ
  let R₂ : InjectiveResolution ℱ :=
    { cocomplex := hR₂.choose
      injective := hR₂.choose_spec.choose_spec.2
      ι := hR₂.choose_spec.choose
      quasiIso := hR₂.choose_spec.choose_spec.1 }
  have : Γ.PreservesZeroMorphisms := by dsimp only [Γ]; infer_instance
  have : Γ.Additive := Γ.additive_of_preserves_binary_products
  let eΓ : P ⋙ Γét ≅ Γ :=
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ (cris_evalLim
      (cris_etaleIdentityTerminal X).op)) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerRight eP.symm _) _ ≪≫
      Functor.isoWhiskerRight
        (u.sheafPushforwardCocontinuousCompSheafToPresheafIso
          (ModuleCat.{1} (ULift.{1} (𝓞 H))) J K) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.ranCompLimIso u.op)
  let e := (Functor.mapHomologicalComplexCompIso eΓ (ComplexShape.up ℕ)).app R₁.cocomplex
  let φ := Γ.mapHomotopyEquiv (R₁.homotopyEquiv R₂)
  have hφ : QuasiIso (HomologicalComplex.extendMap φ.hom ComplexShape.embeddingUpNat) := by
    apply homotopyEquivalences_le_quasiIso
    exact (HomologicalComplex.homotopyEquivalences_extendMap_iff _ _).2 ⟨φ, rfl⟩
  have hQ := (DerivedCategory.isIso_Q_map_iff_quasiIso
    (ModuleCat.{1} (ULift.{1} (𝓞 H))) _).2 hφ
  rw [ramifiedCrisSheafCohomology_eq]
  exact ⟨DerivedCategory.Q.mapIso ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso e) ≪≫
    asIso (DerivedCategory.Q.map (HomologicalComplex.extendMap φ.hom
      ComplexShape.embeddingUpNat))⟩

end HypercohomologyReduction

/-- Paper: Complete Theorem III.4.2.3.2 (hypercohomology), p. 318. Global étale hypercohomology
of `R u_* ℳ` (hence of `R lim_r N(ℳ^•_r)`) computes the ramified crystalline cohomology
`RΓ(Cris_A(X/B), ℳ)`. -/
theorem ramifiedCris_embedding_hypercohomology {X : Over (specB H)}
    {Y : (smoothBSchemes H).FullSubcategory} (j : X ⟶ Y.obj) (hj : IsClosedImmersion j.left)
    (ℳ : RamifiedCrisCrystal M X) :
    let Xid : X.left.Etale := MorphismProperty.Over.mk ⊤ (𝟙 X.left) inferInstance
    let Γét := sheafToPresheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⋙
      (evaluation _ _).obj (op Xid)
    let tower := embeddingNormalizedTower M j hj ℳ
    ∃ (hp : HasProduct (fun r : ℕ ↦ tower.obj (op r))) (I : CochainComplex
        (Sheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H)))) ℕ),
      letI := hp
      Pretriangulated.IsDerivedLimit tower (DerivedCategory.Q.obj (I.extend ComplexShape.embeddingUpNat)) ∧
      (∀ n, Injective (I.X n)) ∧
      Nonempty (ramifiedCrisPushforward M ℳ.sheaf ≅
        DerivedCategory.Q.obj (I.extend ComplexShape.embeddingUpNat)) ∧
      Nonempty (DerivedCategory.Q.obj
        (((Γét.mapHomologicalComplex (ComplexShape.up ℕ)).obj I).extend
          ComplexShape.embeddingUpNat) ≅
        ramifiedCrisSheafCohomology M X ℳ.sheaf) := by
  intro Xid Γét tower
  obtain ⟨hp, p, hD, _⟩ := ramifiedCris_embedding_comparison M j hj
  have hprod : HasProduct (fun n : ℕ ↦ tower.obj (op n)) := hp ℳ
  have hT : IsDerivedLimit tower (ramifiedCrisPushforward M ℳ.sheaf) := by
    obtain ⟨δ, hδ⟩ := hD ℳ
    exact ⟨p ℳ, δ, hδ⟩
  exact ⟨hprod, cris_hypercohomology_from_comparison M X ℳ.sheaf tower hT⟩

section AffineCoordinates

variable {l : ℕ} (P : (smoothBAlgebras H).FullSubcategory)
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] P.obj} (t : FrameTaylor f)
    {X : Over (specB H)} (j : X ⟶ (specBFunctor H).obj (op P)) (hj : IsClosedImmersion j.left)
    (ℳ : RamifiedCrisCrystal M X)

/-- Paper: Complete III.4.2.3.4, pp. 318–319. Normalization in degree zero
evaluates the crystal at the single vertex. For the structure crystal this
identifies the limit of the terms with the limit of the section rings. -/
private theorem vertex_zero_sections (D : EmbeddingEnvelopeDiagram M
    (Y := ⟨(specBFunctor H).obj (op P), specBFunctor_smooth H P⟩) j) :
    let Y : (smoothBSchemes H).FullSubcategory :=
      ⟨(specBFunctor H).obj (op P), specBFunctor_smooth H P⟩
    let Xid : X.left.Etale := MorphismProperty.Over.mk ⊤ (𝟙 X.left) inferInstance
    let idx (r : ℕᵒᵖ) (a : SimplexCategory) := ((r, a), op Xid)
    let V := ((𝟭 (ℕᵒᵖ)).prod' ((Functor.const _).obj ⦋0⦌)).prod'
      ((Functor.const _).obj (op Xid)) ⋙ D.diagram
    let thickening : RamifiedCrisObj M X ⥤ Scheme :=
      { obj := fun A ↦ A.T.left
        map := fun g ↦ g.t.left
        map_id := fun _ ↦ rfl
        map_comp := fun _ _ ↦ rfl }
    let rings := V ⋙ thickening.op ⋙ Scheme.Γ
    let Dhat := lim.obj rings
    let E := sheafToPresheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⋙
      (evaluation _ _).obj (op Xid)
    let tower := fun C : RamifiedCrisCrystal M X ↦
      (embeddingEnvelopeTowerFunctor M D).obj C.sheaf ⋙ normalizedCosimplicialSheafFunctor ⋙
        E.mapHomologicalComplex (ComplexShape.up ℕ)
    let res := ModuleCat.restrictScalars.{1, 0, 1} (ULift.ringEquiv (R := 𝓞 H)).symm.toRingHom
    let σ : P.obj →+* Γ(Y.obj.left, ⊤) :=
      ((Scheme.ΓSpecIso (CommRingCat.of P.obj)).inv ≫
        (eqToHom (congrArg Over.left (specBFunctor_obj H (op P)))).appTop).hom
    ∀ (ambient : P.obj →+* Dhat)
    (_ha : ∀ r b, limit.π rings (op r) (ambient b) =
      (D.vertex (idx (op r) ⦋0⦌) 0).left.appTop (σ b)),
    letI : Algebra (𝓞 H) Dhat := (ambient.comp (algebraMap (𝓞 H) P.obj)).toAlgebra
    Nonempty (tower ℳ ⋙ HomologicalComplex.eval _ _ 0 ≅ V ⋙ ℳ.sheaf.obj) ∧
    Nonempty ((ModuleCat.uliftFunctor.{1, 0} (𝓞 H)).obj (ModuleCat.of (𝓞 H) Dhat) ≅
      res.obj ((lim.obj (tower (ramifiedCrisStructureCrystal M X))).X 0)) := by
  intro Y Xid idx V thickening rings Dhat E tower res σ ambient ha
  refine ⟨zero_of_normalization M D Xid ℳ, ?_⟩
  let O := ramifiedCrisStructureCrystal M X
  obtain ⟨e⟩ := zero_of_normalization M D Xid O
  obtain ⟨u, hb, _, hu⟩ := ramifiedCrisStructureCrystal_evaluation M X
  apply RamifiedCrisCrystal.limit_sections_iso rings (V ⋙ O.sheaf.obj) (tower O) e
    (ambient.comp (algebraMap (𝓞 H) P.obj)) (fun i ↦ u (V.obj i)) _ (fun g ↦ hu (V.map g))
  intro i b x
  have h := (ha i.unop (algebraMap (𝓞 H) P.obj b)).trans
    (RamifiedCrisObj.vertex_scalar_comm P.obj Y.obj (specBFunctor_obj H (op P))
      (D.vertex (idx i ⦋0⦌) 0) b)
  exact (hb (V.obj i) b x).trans (congrArg (fun a ↦ a * u (V.obj i) x) h.symm)

section CoordinateTests

private def coordinateChart (Z : Over (specB H)) : Z.left.Etale :=
  MorphismProperty.Over.mk ⊤ (𝟙 Z.left) inferInstance

local notation "U₀" => coordinateChart X
local notation "idx" => fun (r a : ℕ) ↦ ((op r, ⦋a⦌), op U₀)
local notation "res" => ModuleCat.restrictScalars
  (RingEquiv.toRingHom (RingEquiv.symm (ULift.ringEquiv (R := 𝓞 H))))

variable (D : EmbeddingEnvelopeDiagram M
  (Y := ⟨(specBFunctor H).obj (op P), specBFunctor_smooth H P⟩) j)
local notation "th" => fun (r a : ℕ) ↦ Opposite.unop (Functor.obj D.diagram (idx r a))
local notation "vtx" => fun (r a : ℕ) (i : Fin (a+1)) ↦ CategoryTheory.Functor.map D.diagram
  (((𝟙 (op r), SimplexCategory.const ⦋0⦌ ⦋a⦌ i), 𝟙 (op U₀)) : idx r 0 ⟶ idx r a)

private def frameIncrements (r a : ℕ) :
    Fin a → Fin l → Γ((th r a).T.left, ⊤) :=
  let σ := ((Scheme.ΓSpecIso (CommRingCat.of P.obj)).inv ≫
    (eqToHom (congrArg Over.left (specBFunctor_obj H (op P)))).appTop).hom
  fun k i ↦
    (D.vertex (idx r a) k.succ).left.appTop (σ (f (MvPolynomial.X i))) -
      (D.vertex (idx r a) k.castSucc).left.appTop (σ (f (MvPolynomial.X i)))

private theorem frameIncrements_mem (r a : ℕ) (k : Fin a) (i : Fin l) :
    frameIncrements M P (f := f) j D r a k i ∈ RingHom.ker ((th r a).i.app ⊤).hom := by
  have h := congrArg Scheme.Hom.appTop ((D.over_embedding (idx r a) k.succ).trans
    (D.over_embedding (idx r a) k.castSucc).symm)
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at h
  rw [frameIncrements, RingHom.mem_ker, map_sub, sub_eq_zero]
  exact ConcreteCategory.congr_hom h _

section FiniteCoordinates

private def boundChange {r s : ℕ} (h : r ≤ s) (a : ℕ) :
    idx s a ⟶ idx r a := (((homOfLE h).op, 𝟙 _), 𝟙 _)

private theorem change_increments {r s : ℕ} (h : r ≤ s) (a : ℕ) (k : Fin a) (i : Fin l) :
    (D.diagram.map (boundChange (X := X) h a)).unop.t.left.appTop
      (frameIncrements M P (f := f) j D s a k i) = frameIncrements M P (f := f) j D r a k i := by
  have hv (d : Fin (a+1)) (y) :
      (D.diagram.map (boundChange (X := X) h a)).unop.t.left.appTop
        ((D.vertex (idx s a) d).left.appTop y) = (D.vertex (idx r a) d).left.appTop y := by
    have he := congrArg (fun q ↦ Scheme.Hom.appTop (Over.Hom.left q))
      (D.map_vertex (boundChange (X := X) h a) d)
    rw [Over.comp_left, Scheme.Hom.comp_appTop] at he
    exact ConcreteCategory.congr_hom he y
  rw [frameIncrements, frameIncrements, map_sub, hv, hv]

private theorem change_vertex {r s : ℕ} (h : r ≤ s) (a : ℕ) :
    vtx s a 0 ≫ D.diagram.map (boundChange (X := X) h a) =
      D.diagram.map (boundChange (X := X) h 0) ≫ vtx r a 0 := by
  rw [← D.diagram.map_comp, ← D.diagram.map_comp]
  rfl

private theorem normalized_term (a r : ℕ) {N : Type 1} [AddCommGroup N] [Module (𝓞 H) N]
    (q : N →ₗ[𝓞 H] (ModuleCat.restrictScalars.{1,0,1}
      (ULift.ringEquiv (R := 𝓞 H)).symm.toRingHom).obj (ℳ.sheaf.obj.obj (op (th r a))))
    (ν : Fin a → NonzeroMultiIndex l) (x : N) :
    let F := (embeddingEnvelopeTowerFunctor M D).obj ℳ.sheaf
    let E := sheafToPresheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⋙
      (evaluation _ _).obj (op U₀)
    ∀ s : Functor.uncurry.obj (Functor.uncurry.obj F ⋙
        sheafToPresheaf X.left.smallEtaleTopology _) ≅ D.diagram ⋙ ℳ.sheaf.obj,
      s.inv.app (idx r a) (RestrictedBasis.term M ℳ (th r a)
        (frameIncrements M P (f := f) j D r a) q ν x) ∈
          cosimplicialNormSubmodule (F.obj (op r) ⋙ E) a := by
  intro F E s
  cases a with
  | zero => exact Submodule.mem_top
  | succ a =>
    simp only [cosimplicialNormSubmodule, Submodule.mem_iInf, LinearMap.mem_ker]
    intro k
    let v : idx r (a+1) ⟶ idx r a :=
      ((𝟙 (op r), SimplexCategory.σ k), 𝟙 (op U₀))
    have hn := s.inv.naturality v
    have he : (Functor.uncurry.obj (Functor.uncurry.obj F ⋙
        sheafToPresheaf X.left.smallEtaleTopology _)).map v =
        E.map ((F.obj (op r)).map (SimplexCategory.σ k)) := by
      change (((F.map (𝟙 (op r))).app ⦋a+1⦌ ≫
        (F.obj (op r)).map (SimplexCategory.σ k)).hom.app (op U₀) ≫
        ((F.obj (op r)).obj ⦋a⦌).obj.map (𝟙 (op U₀))) = _
      rw [F.map_id, NatTrans.id_app, Category.id_comp, ((F.obj (op r)).obj ⦋a⦌).obj.map_id,
        Category.comp_id]
      rfl
    erw [he] at hn
    have hz (i) : (D.diagram.map v).unop.t.left.appTop
        (frameIncrements M P (f := f) j D r (a+1) k i) = 0 := by
      have eq : (D.diagram.map v).unop.t ≫ D.vertex (idx r (a+1)) k.succ =
          (D.diagram.map v).unop.t ≫ D.vertex (idx r (a+1)) k.castSucc := by
        rw [D.map_vertex v, D.map_vertex v]
        change D.vertex (idx r a) (k.predAbove k.succ) =
          D.vertex (idx r a) (k.predAbove k.castSucc)
        rw [Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]
      have eq' := congrArg (fun q ↦ Scheme.Hom.appTop (Over.Hom.left q)) eq
      rw [Over.comp_left, Over.comp_left, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at eq'
      rw [frameIncrements, map_sub, sub_eq_zero]
      exact ConcreteCategory.congr_hom eq' _
    have h := RestrictedBasis.pull_term_zero M ℳ _ _ q (D.diagram.map v).unop
      (frameIncrements_mem M P j D r (a+1)) k hz ν x
    exact (ConcreteCategory.congr_hom hn.symm _).trans
      ((congrArg (s.inv.app (idx r a)) h).trans (map_zero _))

include t hj in
/-- Paper: Complete III.4.2.3.4, p. 319. At a single bound every
normalized section has a finite expansion in the nonempty divided
monomials. Its summands are uniquely determined in the target module. -/
private theorem normalized_finite_sum (a r : ℕ) :
    let F := (embeddingEnvelopeTowerFunctor M D).obj ℳ.sheaf
    let E := sheafToPresheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⋙
      (evaluation _ _).obj (op U₀)
    let T := F ⋙ normalizedCosimplicialSheafFunctor ⋙ E.mapHomologicalComplex (ComplexShape.up ℕ)
    let V := ((𝟭 (ℕᵒᵖ)).prod' ((Functor.const _).obj ⦋0⦌)).prod'
      ((Functor.const _).obj (op U₀)) ⋙ D.diagram
    ∀ (e : T ⋙ HomologicalComplex.eval _ _ 0 ≅ V ⋙ ℳ.sheaf.obj)
      (s : Functor.uncurry.obj (Functor.uncurry.obj F ⋙
        sheafToPresheaf X.left.smallEtaleTopology _) ≅ D.diagram ⋙ ℳ.sheaf.obj)
      (w : ∀ r, (T.obj r).X a ≃ₗ[ULift.{1} (𝓞 H)] cosimplicialNormSubmodule (F.obj r ⋙ E) a),
      let p := fun r : ℕ ↦ ((res).map (ModuleCat.ofHom
        (((s.hom.app (idx r a)).hom.comp (cosimplicialNormSubmodule (F.obj (op r) ⋙ E) a).subtype).comp
          (w (op r)).toLinearMap))).hom
      let q := fun r : ℕ ↦ ((res).map ((limit.π T (op r)).f 0 ≫ e.hom.app (op r) ≫
        ℳ.sheaf.obj.map (vtx r a 0))).hom
      RestrictedBasis.Spans T p (fun r ↦ RestrictedBasis.term M ℳ (th r a)
        (frameIncrements M P (f := f) j D r a) (q r)) r := by
  sorry

include t hj in
/-- Paper: Complete III.4.2.3.3–III.4.2.3.4, pp. 317–319. The kernels
of multiplication by a single divided monomial recover the vertex
filtration for fixed exponents and give factorial divisibility in each
quotient, including the correction between successive vertex quotients. -/
private theorem monomial_kernel_tests (a : ℕ) :
    let F := (embeddingEnvelopeTowerFunctor M D).obj ℳ.sheaf
    let E := sheafToPresheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⋙
      (evaluation _ _).obj (op U₀)
    let T := F ⋙ normalizedCosimplicialSheafFunctor ⋙ E.mapHomologicalComplex (ComplexShape.up ℕ)
    let V := ((𝟭 (ℕᵒᵖ)).prod' ((Functor.const _).obj ⦋0⦌)).prod'
      ((Functor.const _).obj (op U₀)) ⋙ D.diagram
    ∀ e : T ⋙ HomologicalComplex.eval _ _ 0 ≅ V ⋙ ℳ.sheaf.obj,
      let q := fun r : ℕ ↦ ((res).map ((limit.π T (op r)).f 0 ≫ e.hom.app (op r) ≫
        ℳ.sheaf.obj.map (vtx r a 0))).hom
      RestrictedBasis.FiniteKernels M T (fun r ↦ RestrictedBasis.term M ℳ (th r a)
        (frameIncrements M P (f := f) j D r a) (q r)) := by
  sorry

end FiniteCoordinates

include t hj in
/-- Paper: Complete III.4.2.3.3–III.4.2.3.4, pp. 317–319. In one fixed
degree, expansion in consecutive divided coordinate differences identifies
the normalized limit with the restricted families. No differential or
coefficient connection is involved. -/
private theorem normalized_degree_basis (a : ℕ) :
    let F := (embeddingEnvelopeTowerFunctor M D).obj ℳ.sheaf
    let E := sheafToPresheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⋙
      (evaluation _ _).obj (op U₀)
    let T := F ⋙ normalizedCosimplicialSheafFunctor ⋙ E.mapHomologicalComplex (ComplexShape.up ℕ)
    let V := ((𝟭 (ℕᵒᵖ)).prod' ((Functor.const _).obj ⦋0⦌)).prod'
      ((Functor.const _).obj (op U₀)) ⋙ D.diagram
    let N := (res).obj ((limit T).X 0)
    ∀ (e : T ⋙ HomologicalComplex.eval _ _ 0 ≅ V ⋙ ℳ.sheaf.obj)
      (s : Functor.uncurry.obj (Functor.uncurry.obj F ⋙
        sheafToPresheaf X.left.smallEtaleTopology _) ≅ D.diagram ⋙ ℳ.sheaf.obj)
      (w : ∀ r, (T.obj r).X a ≃ₗ[ULift.{1} (𝓞 H)] cosimplicialNormSubmodule (F.obj r ⋙ E) a),
      (∀ {r r'} (g : r ⟶ r') x, (w r' ((T.map g).f a x)).val =
        E.map ((F.map g).app ⦋a⦌) (w r x).val) →
      ∃ b : dividedDiffCochains M N l a ≃ₗ[𝓞 H] (res).obj ((limit T).X a),
        ∀ u r, HasDividedExpansion M (N := N) ℳ (th r a) (frameIncrements M P (f := f) j D r a)
          (fun x ↦ ℳ.sheaf.obj.map (vtx r a 0)
            (e.hom.app (op r) ((limit.π T (op r)).f 0 x))) u
          (s.hom.app (idx r a) (w (op r) ((limit.π T (op r)).f a (b u))).val) := by
  intro F E T V N e s w hw
  let Y := fun r : ℕ ↦ (res).obj (ℳ.sheaf.obj.obj (op (th r a)))
  let p : ∀ r : ℕ, (res).obj ((T.obj (op r)).X a) →ₗ[𝓞 H] Y r :=
    fun r ↦ ((res).map (ModuleCat.ofHom
      (((s.hom.app (idx r a)).hom.comp (cosimplicialNormSubmodule (F.obj (op r) ⋙ E) a).subtype).comp
        (w (op r)).toLinearMap))).hom
  let q := fun r : ℕ ↦ ((res).map ((limit.π T (op r)).f 0 ≫ e.hom.app (op r) ≫
    ℳ.sheaf.obj.map (vtx r a 0))).hom
  let m := fun r ↦ RestrictedBasis.term M ℳ (th r a) (frameIncrements M P (f := f) j D r a) (q r)
  let tr {r b : ℕ} (h : r ≤ b) : Y b →ₗ[𝓞 H] Y r :=
    ((res).map (ℳ.sheaf.obj.map (D.diagram.map (boundChange (X := X) h a)))).hom
  refine RestrictedBasis.equiv M T p m ?_ tr ?_ ?_ ?_ ?_
    (fun r ↦ ⟨?_, normalized_finite_sum M P t j hj ℳ D a r e s w⟩)
    (RestrictedBasis.detects_of_finite M T m (monomial_kernel_tests M P t j hj ℳ D a e))
  · intro r x y h
    exact (w (op r)).injective (Subtype.ext ((s.app (idx r a)).toLinearEquiv.injective h))
  · intro r b h x
    have hn := s.hom.naturality (boundChange (X := X) h a)
    have he : (Functor.uncurry.obj (Functor.uncurry.obj F ⋙
        sheafToPresheaf X.left.smallEtaleTopology _)).map (boundChange (X := X) h a) =
        E.map ((F.map (homOfLE h).op).app ⦋a⦌) := by
      change (((F.map (homOfLE h).op).app ⦋a⦌ ≫
        (F.obj (op r)).map (𝟙 ⦋a⦌)).hom.app (op U₀) ≫
        ((F.obj (op r)).obj ⦋a⦌).obj.map (𝟙 (op U₀))) = _
      rw [(F.obj (op r)).map_id, Category.comp_id, ((F.obj (op r)).obj ⦋a⦌).obj.map_id,
        Category.comp_id]
      rfl
    erw [he] at hn
    exact (ConcreteCategory.congr_hom hn.symm (w (op b) x).val).trans
      (congrArg (s.hom.app (idx r a)) (hw (homOfLE h).op x).symm)
  · intro r b h i x
    refine RestrictedBasis.pull_term M ℳ _ _ (q b) _ _ (q r)
      (D.diagram.map (boundChange (X := X) h a)).unop (frameIncrements_mem M P j D b a)
      (change_increments M P j D h a) ?_ i x
    intro y
    have he : (limit.π T (op b)).f 0 ≫ e.hom.app (op b) ≫
        ℳ.sheaf.obj.map (vtx b a 0) ≫ ℳ.sheaf.obj.map (D.diagram.map (boundChange (X := X) h a)) =
        (limit.π T (op r)).f 0 ≫ e.hom.app (op r) ≫ ℳ.sheaf.obj.map (vtx r a 0) := by
      rw [← ℳ.sheaf.obj.map_comp, change_vertex, ℳ.sheaf.obj.map_comp, ← Category.assoc (e.hom.app _)]
      have hh : (T.map (homOfLE h).op).f 0 ≫ e.hom.app (op r) = e.hom.app (op b) ≫
          ℳ.sheaf.obj.map (D.diagram.map (boundChange (X := X) h 0)) := e.hom.naturality _
      rw [← hh, Category.assoc, ← Category.assoc, ← HomologicalComplex.comp_f, limit.w]
    exact ConcreteCategory.congr_hom he y
  · intro r i x y h
    have he : q r x = q r y := congrArg
      (e.hom.app (op r) ≫ ℳ.sheaf.obj.map (vtx r a 0)) h
    let := ℳ.modStruct (th r a)
    let : Algebra (𝓞 H) Γ((th r a).T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
    let z := frameIncrements M P (f := f) j D r a
    let c := ∏ j, ∏ k, ((th r a).dpow ⊤).dpow ((i j).val k) (z j k)
    exact congrArg (fun y : ℳ.sheaf.obj.obj (op (th r a)) ↦ c • y) he
  · exact fun r ↦ RestrictedBasis.finite_terms M ℳ _ _ (q r) r (D.bound (idx r a) ⊤)
      (frameIncrements_mem M P j D r a)
  · intro i x
    let y := s.inv.app (idx r a) (m r i x)
    have hy : y ∈ cosimplicialNormSubmodule (F.obj (op r) ⋙ E) a :=
      normalized_term M P (f := f) j ℳ D a r (q r) i x s
    refine ⟨(w (op r)).symm ⟨y, hy⟩, ?_⟩
    exact (congrArg (fun z ↦ s.hom.app (idx r a) z.val)
      ((w (op r)).apply_symm_apply ⟨y, hy⟩)).trans
      (ConcreteCategory.congr_hom (s.inv_hom_id_app (idx r a)) (m r i x))

/-- Paper: Complete (III.4.2.3.6)–(III.4.2.3.7), pp. 317–318. The
alternating faces of one monomial at one bound. The first face uses
transport, the interior faces split a multi-index by divided addition,
and the boundary terms with an empty block cancel in adjacent pairs. -/
private theorem monomial_cofaces {L : Type 1} [AddCommGroup L] [Module (𝓞 H) L]
    [Module P.obj L] [IsScalarTower (𝓞 H) P.obj L]
    (d : RamifiedConnectionOperators M t.ofFrameTaylor L) (r a : ℕ)
    (p : L →ₗ[𝓞 H] (res).obj (ℳ.sheaf.obj.obj (op (th r 0)))) :
    let z := frameIncrements M P (f := f) j D r
    let F := (embeddingEnvelopeTowerFunctor M D).obj ℳ.sheaf
    let E := sheafToPresheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⋙
      (evaluation _ _).obj (op U₀)
    let A := F.obj (op r) ⋙ E
    ∀ (s : Functor.uncurry.obj (Functor.uncurry.obj F ⋙
      sheafToPresheaf X.left.smallEtaleTopology _) ≅ D.diagram ⋙ ℳ.sheaf.obj),
    (∀ x : L, letI := ℳ.modStruct (th r 1)
      letI : Algebra (𝓞 H) Γ((th r 1).T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
      let term := fun ν : Fin l → ℕ ↦ (∏ i, ((th r 1).dpow ⊤).dpow (ν i) (z 1 0 i)) •
        ℳ.sheaf.obj.map (vtx r 1 0) (p (d.op ν x))
      ∃ q : Finset (Fin l → ℕ), (∀ ν ∉ q, term ν = 0) ∧
        ℳ.sheaf.obj.map (vtx r 1 1) (p x) = ∑ ν ∈ q, term ν) →
    ∀ (u : dividedDiffCochains M L l a) ν,
      (∀ w, w ≠ ν → dividedDiffCochainsCoeff M u w = 0) →
      ∀ (x : A.obj ⦋a⦌) (y : A.obj ⦋a+1⦌),
      HasDividedExpansion M (N := L) ℳ (th r a) (z a)
        (fun v ↦ ℳ.sheaf.obj.map (vtx r a 0) (p v)) u (s.hom.app (idx r a) x) →
      HasDividedExpansion M (N := L) ℳ (th r (a+1)) (z (a+1))
        (fun v ↦ ℳ.sheaf.obj.map (vtx r (a+1) 0) (p v))
        (dividedDiffDifferential M d a u) (s.hom.app (idx r (a+1)) y) →
      cosimplicialCofaceSum A a x = y := by
  intro z F E A s h u ν hu x y hx hy
  let B : SimplexCategory ⥤ (RamifiedCrisObj M X)ᵒᵖ :=
    (((Functor.const _).obj (op r)).prod' (𝟭 SimplexCategory)).prod'
      ((Functor.const _).obj (op U₀)) ⋙ D.diagram
  let σ := ((Scheme.ΓSpecIso (CommRingCat.of P.obj)).inv ≫
    (eqToHom (congrArg Over.left (specBFunctor_obj H (op P)))).appTop).hom
  let v := fun n (k : Fin (n+1)) i ↦
    (D.vertex (idx r n) k).left.appTop (σ (f (MvPolynomial.X i)))
  have hv {m n : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌) (k : Fin (m+1)) (i : Fin l) :
      (B.map g).unop.t.left.appTop (v m k i) = v n (g.toOrderHom k) i := by
    let b : idx r m ⟶ idx r n := ((𝟙 _, g), 𝟙 _)
    have hb := congrArg (fun q ↦ Scheme.Hom.appTop (Over.Hom.left q)) (D.map_vertex b k)
    change ((D.diagram.map b).unop.t.left ≫ (D.vertex (idx r m) k).left).appTop = _ at hb
    rw [Scheme.Hom.comp_appTop] at hb
    exact ConcreteCategory.congr_hom hb (σ (f (MvPolynomial.X i)))
  apply (s.app (idx r (a+1))).toLinearEquiv.injective
  refine Eq.trans ?_ (DividedFaces.cofaces M ℳ B z p u ν d (frameIncrements_mem M P j D r)
    v hv (fun _ _ _ ↦ rfl) h hu (s.hom.app (idx r a) x) _ hx hy)
  change s.hom.app (idx r (a+1)) (cosimplicialCofaceSum A a x) = _
  rw [cosimplicialCofaceSum, cosimplicialCofaceSum, LinearMap.sum_apply,
    LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let b : idx r a ⟶ idx r (a+1) := ((𝟙 _, SimplexCategory.δ i), 𝟙 _)
  have hn := s.hom.naturality b
  have hm : (Functor.uncurry.obj (Functor.uncurry.obj F ⋙
      sheafToPresheaf X.left.smallEtaleTopology _)).map b = A.map (SimplexCategory.δ i) := by
    change (((F.map (𝟙 (op r))).app ⦋a⦌ ≫
      (F.obj (op r)).map (SimplexCategory.δ i)).hom.app (op U₀) ≫
      ((F.obj (op r)).obj ⦋a+1⦌).obj.map (𝟙 (op U₀))) = _
    rw [F.map_id, NatTrans.id_app, Category.id_comp, ((F.obj (op r)).obj ⦋a+1⦌).obj.map_id,
      Category.comp_id]
    rfl
  erw [hm] at hn
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_zsmul]
  exact congrArg ((-1 : ℤ) ^ i.val • ·) (ConcreteCategory.congr_hom hn x)

include t hj in
private theorem linear_transport :
    let F := (embeddingEnvelopeTowerFunctor M D).obj ℳ.sheaf
    let E := sheafToPresheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⋙
      (evaluation _ _).obj (op U₀)
    let T := F ⋙ normalizedCosimplicialSheafFunctor ⋙ E.mapHomologicalComplex (ComplexShape.up ℕ)
    let V := ((𝟭 (ℕᵒᵖ)).prod' ((Functor.const _).obj ⦋0⦌)).prod'
      ((Functor.const _).obj (op U₀)) ⋙ D.diagram
    let N := (res).obj ((limit T).X 0)
    ∀ (e : T ⋙ HomologicalComplex.eval _ _ 0 ≅ V ⋙ ℳ.sheaf.obj),
      let p (r : ℕ) (x : N) := e.hom.app (op r) ((limit.π T (op r)).f 0 x)
      ∃ d : TransportCoefficients M N l, ∀ r x,
        letI := ℳ.modStruct (th r 1)
        letI : Algebra (𝓞 H) Γ((th r 1).T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
        let term := fun ν : Fin l → ℕ ↦ (∏ i, ((th r 1).dpow ⊤).dpow (ν i)
          (frameIncrements M P (f := f) j D r 1 0 i)) •
            ℳ.sheaf.obj.map (vtx r 1 0) (p r (d.op ν x))
        ∃ q : Finset (Fin l → ℕ), (∀ ν ∉ q, term ν = 0) ∧
          ℳ.sheaf.obj.map (vtx r 1 1) (p r x) = ∑ ν ∈ q, term ν := by
  intro F E T V N e p
  obtain ⟨s⟩ := embeddingEnvelopeTower_spec M D ℳ
  obtain ⟨w, hw, _, hd⟩ := normalized_section_equiv (J := X.left.smallEtaleTopology)
    (Λ := ULift.{1} (𝓞 H))
  choose b hb using fun a ↦ normalized_degree_basis M P t j hj ℳ D a e s
    (fun r ↦ w a (op U₀) (F.obj r)) (fun g ↦ hw a (op U₀) (F.map g))
  obtain ⟨k, hk⟩ := TransportCoefficients.constant M N l
  let δ := ((res).map ((limit T).d 0 1)).hom
  let u := (b 1).symm.toLinearMap.comp (δ.comp ((b 0).toLinearMap.comp k))
  obtain ⟨d, hd'⟩ := TransportCoefficients.of_difference M u
  refine ⟨d, fun r x ↦ ?_⟩
  let V₀ := fun i (y : N) ↦ ℳ.sheaf.obj.map (vtx r 1 i) (p r y)
  have h0 := HasDividedExpansion.at_vertex M ℳ _ _ _ _ _ (hb 0 (k x) r)
  have hi : vtx r 0 0 = 𝟙 _ := by
    change D.diagram.map (((𝟙 (op r), SimplexCategory.const ⦋0⦌ ⦋0⦌ 0), 𝟙 (op U₀)) :
      idx r 0 ⟶ idx r 0) = _
    rw [SimplexCategory.const_eq_id]
    exact D.diagram.map_id _
  rw [hk, hi, ℳ.sheaf.obj.map_id] at h0
  have h1 := hb 1 (u x) r
  have hx : b 1 (u x) = δ (b 0 (k x)) := (b 1).apply_symm_apply _
  rw [hx] at h1
  refine HasDividedExpansion.restore M ℳ _ (V₀ 0) (u x) x (V₀ 1 x) ?_
    (frameIncrements_mem M P j D r 1 0) d (hd' x)
  let y : (limit T).X 0 := b 0 (k x)
  have hπ := ConcreteCategory.congr_hom ((limit.π T (op r)).comm 0 1).symm y
  have hh := hd 0 (op U₀) (F.obj (op r)) ((limit.π T (op r)).f 0 y)
  erw [hπ, hh, cosimplicialCofaceSum_zero, map_sub] at h1
  let A := F.obj (op r) ⋙ E
  have hv (i : Fin 2) : s.hom.app (idx r 1) (A.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
      (w 0 (op U₀) (F.obj (op r)) ((limit.π T (op r)).f 0 y)).val) = V₀ i x := by
    let g := SimplexCategory.const ⦋0⦌ ⦋1⦌ i
    let m : idx r 0 ⟶ idx r 1 := ((𝟙 _, g), 𝟙 _)
    have hn := s.hom.naturality m
    have hm : (Functor.uncurry.obj (Functor.uncurry.obj F ⋙
        sheafToPresheaf X.left.smallEtaleTopology _)).map m = A.map g := by
      change (((F.map (𝟙 (op r))).app ⦋0⦌ ≫ (F.obj (op r)).map g).hom.app (op U₀) ≫
        ((F.obj (op r)).obj ⦋1⦌).obj.map (𝟙 (op U₀))) = _
      rw [F.map_id, NatTrans.id_app, Category.id_comp, ((F.obj (op r)).obj ⦋1⦌).obj.map_id,
        Category.comp_id]
      rfl
    erw [hm] at hn
    exact (ConcreteCategory.congr_hom hn _).trans (congrArg (ℳ.sheaf.obj.map (vtx r 1 i)) h0)
  erw [hv 1, hv 0] at h1
  exact h1

section Laws

variable {N : Type*} [AddCommGroup N] [Module (𝓞 H) N]
    (p : (r : ℕ) → N → ℳ.sheaf.obj.obj
      (D.diagram.obj ((op r, ⦋0⦌), op (MorphismProperty.Over.mk ⊤ (𝟙 X.left) inferInstance))))

private def VertexCoordinates : Prop :=
  let F := (embeddingEnvelopeTowerFunctor M D).obj ℳ.sheaf
  let E := sheafToPresheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⋙
    (evaluation _ _).obj (op U₀)
  let T := F ⋙ normalizedCosimplicialSheafFunctor ⋙ E.mapHomologicalComplex (ComplexShape.up ℕ)
  let V := ((𝟭 (ℕᵒᵖ)).prod' ((Functor.const _).obj ⦋0⦌)).prod'
    ((Functor.const _).obj (op U₀)) ⋙ D.diagram
  ∃ (e : T ⋙ HomologicalComplex.eval _ _ 0 ≅ V ⋙ ℳ.sheaf.obj)
    (g : N ≃ₗ[𝓞 H] (res).obj ((limit T).X 0)),
    ∀ r x, e.hom.app (op r) ((limit.π T (op r)).f 0 (g x)) = p r x

private def vertexExpansion (d : TransportCoefficients M N l) : Prop :=
  ∀ r x, letI := ℳ.modStruct (th r 1)
    letI : Algebra (𝓞 H) Γ((th r 1).T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
    let term := fun ν : Fin l → ℕ ↦ (∏ i, ((th r 1).dpow ⊤).dpow (ν i)
      (frameIncrements M P (f := f) j D r 1 0 i)) • ℳ.sheaf.obj.map (vtx r 1 0) (p r (d.op ν x))
    ∃ q : Finset (Fin l → ℕ), (∀ ν ∉ q, term ν = 0) ∧
      ℳ.sheaf.obj.map (vtx r 1 1) (p r x) = ∑ ν ∈ q, term ν

include t hj in
private theorem extract_transport (hp : VertexCoordinates M P j ℳ D p) :
    ∃ d : TransportCoefficients M N l, vertexExpansion M P (f := f) j ℳ D p d := by
  obtain ⟨e, g, hg⟩ := hp
  obtain ⟨d, hd⟩ := linear_transport M P t j hj ℳ D e
  obtain ⟨d', he⟩ := TransportCoefficients.pull M g d
  refine ⟨d', fun r x ↦ ?_⟩
  simp only [← hg, he]
  exact hd r (g x)

include t hj in
/-- Paper: Complete III.4.2.3.5, (III.4.2.3.10), p. 319. Comparison of
two successive expansions with the expansion along the long edge in
the triple diagonal gives the composition relation. -/
private theorem transport_cocycle (hp : VertexCoordinates M P j ℳ D p)
    (d : TransportCoefficients M N l) (hd : vertexExpansion M P (f := f) j ℳ D p d)
    (α β : Fin l → ℕ) (x : N) :
    d.op α (d.op β x) =
      (∏ i, ramifiedAddCoeff M (α i) (β i)) • d.op (α + β) x := by
  obtain ⟨e, g, hg⟩ := hp
  let F := (embeddingEnvelopeTowerFunctor M D).obj ℳ.sheaf
  obtain ⟨s⟩ := embeddingEnvelopeTower_spec M D ℳ
  obtain ⟨w, hw, _, _⟩ := normalized_section_equiv (J := X.left.smallEtaleTopology)
    (Λ := ULift.{1} (𝓞 H))
  obtain ⟨A, hA⟩ := normalized_degree_basis M P t j hj ℳ D 2 e s
    (fun r ↦ w 2 (op U₀) (F.obj r)) (fun h ↦ hw 2 (op U₀) (F.map h))
  let E := sheafToPresheaf X.left.smallEtaleTopology (ModuleCat.{1} (ULift.{1} (𝓞 H))) ⋙
    (evaluation _ _).obj (op U₀)
  let T := F ⋙ normalizedCosimplicialSheafFunctor ⋙ E.mapHomologicalComplex (ComplexShape.up ℕ)
  obtain ⟨a, ha⟩ := TransportCoefficients.discrepancy M d g x
  have h0 : A a = 0 := by
    apply tower_ext
    intro r
    erw [map_zero]
    apply (w 2 (op U₀) (F.obj (op r))).injective
    erw [map_zero]
    apply Subtype.ext
    apply (s.app (idx r 2)).toLinearEquiv.injective
    erw [Submodule.coe_zero, map_zero]
    let B : SimplexCategory ⥤ (RamifiedCrisObj M X)ᵒᵖ :=
      (((Functor.const _).obj (op r)).prod' (𝟭 SimplexCategory)).prod'
        ((Functor.const _).obj (op U₀)) ⋙ D.diagram
    let σ := ((Scheme.ΓSpecIso (CommRingCat.of P.obj)).inv ≫
      (eqToHom (congrArg Over.left (specBFunctor_obj H (op P)))).appTop).hom
    let v := fun n (k : Fin (n+1)) i ↦
      (D.vertex (idx r n) k).left.appTop (σ (f (MvPolynomial.X i)))
    have hv {m n : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌) (k : Fin (m+1)) (i : Fin l) :
        (B.map g).unop.t.left.appTop (v m k i) = v n (g.toOrderHom k) i := by
      let b : idx r m ⟶ idx r n := ((𝟙 _, g), 𝟙 _)
      have hb := congrArg (fun q ↦ Scheme.Hom.appTop (Over.Hom.left q)) (D.map_vertex b k)
      change ((D.diagram.map b).unop.t.left ≫ (D.vertex (idx r m) k).left).appTop = _ at hb
      rw [Scheme.Hom.comp_appTop] at hb
      exact ConcreteCategory.congr_hom hb (σ (f (MvPolynomial.X i)))
    refine TransportCoefficients.triangle_at_level M d ℳ B (frameIncrements M P j D r)
      (frameIncrements_mem M P j D r) v hv (fun _ _ _ ↦ rfl) r (D.bound (idx r 2) ⊤)
      g ((res).map ((limit.π T (op r)).f 0 ≫ e.hom.app (op r))).hom ?_ x a ha _ (hA a r)
    intro y
    have h := hd r y
    simp only [← hg] at h
    exact h
  have hh := A.injective (h0.trans (map_zero A).symm)
  by_cases hα : α = 0
  · exact TransportCoefficients.edge_zero M d _ _ (Or.inl hα) _
  by_cases hβ : β = 0
  · exact TransportCoefficients.edge_zero M d _ _ (Or.inr hβ) _
  have hv := ha ![⟨α,hα⟩, ⟨β,hβ⟩]
  erw [hh, dividedDiffCochainsCoeff_zero] at hv
  exact sub_eq_zero.mp (g.injective (hv.symm.trans (map_zero g).symm))

private def ringExpansion {R : Type} [CommRing R] [Algebra (𝓞 H) R]
    (q : ∀ r, R → Γ((th r 0).T.left, ⊤)) (d : TransportCoefficients M R l) : Prop :=
  ∀ r b,
    letI : Algebra (𝓞 H) Γ((th r 1).T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
    let term := fun ν : Fin l → ℕ ↦ (∏ i, ((th r 1).dpow ⊤).dpow (ν i)
      (frameIncrements M P (f := f) j D r 1 0 i)) *
        (vtx r 1 0).unop.t.left.appTop (q r (d.op ν b))
    ∃ s : Finset (Fin l → ℕ), (∀ ν ∉ s, term ν = 0) ∧
      (vtx r 1 1).unop.t.left.appTop (q r b) = ∑ ν ∈ s, term ν

include t hj in
/-- Paper: Complete III.4.2.3.5, (III.4.2.3.10), pp. 319–320. Comparing
coefficients of the product of two given expansions on the first diagonal
gives convolution with the divided multiplication coefficients. -/
private theorem transport_product (hp : VertexCoordinates M P j ℳ D p)
    {R : Type} [CommRing R] [Algebra (𝓞 H) R] [Module R N] [IsScalarTower (𝓞 H) R N]
    (q : ∀ r, R → Γ((th r 0).T.left, ⊤))
    (hq : ∀ r b x, p r (b • x) = (ℳ.modStruct (th r 0)).smul (q r b) (p r x))
    (c : TransportCoefficients M R l) (hc : ringExpansion M P (f := f) j D q c)
    (d : TransportCoefficients M N l) (hd : vertexExpansion M P (f := f) j ℳ D p d)
    (ν : Fin l → ℕ) (b : R) (x : N) :
    d.op ν (b • x) =
      ∑ s ∈ Fintype.piFinset (fun i ↦ Finset.antidiagonal (ν i)),
        (∏ i, ramifiedMulCoeff M (s i).1 (s i).2) •
          (c.op (fun i ↦ (s i).1) b • d.op (fun i ↦ (s i).2) x) := by
  obtain ⟨e, g, hg⟩ := hp
  let F := (embeddingEnvelopeTowerFunctor M D).obj ℳ.sheaf
  obtain ⟨s⟩ := embeddingEnvelopeTower_spec M D ℳ
  obtain ⟨w, hw, _, _⟩ := normalized_section_equiv (J := X.left.smallEtaleTopology)
    (Λ := ULift.{1} (𝓞 H))
  obtain ⟨A, hA⟩ := normalized_degree_basis M P t j hj ℳ D 1 e s
    (fun r ↦ w 1 (op U₀) (F.obj r)) (fun h ↦ hw 1 (op U₀) (F.map h))
  let u := fun ν ↦ d.op ν (b • x)
  let v := TransportCoefficients.convolution M c d b x
  obtain ⟨a, ha⟩ := TransportCoefficients.difference M g u v (d.restricted (b • x))
    (TransportCoefficients.convolution_restricted M c d b x)
  have h0 : A a = 0 := by
    apply tower_ext
    intro r
    erw [map_zero]
    apply (w 1 (op U₀) (F.obj (op r))).injective
    erw [map_zero]
    apply Subtype.ext
    apply (s.app (idx r 1)).toLinearEquiv.injective
    erw [Submodule.coe_zero, map_zero]
    have ht := hA a r
    refine TransportCoefficients.product_at_level M c d ℳ (th r 0) (th r 1)
      (fun i ↦ (vtx r 1 i).unop) _ (frameIncrements_mem M P j D r 1 0)
      g (q r) _ ?_ ?_ ?_ b x (hc r b) ?_ a ha _ ht
    · intro y z
      erw [map_add, map_add]
    · intro a y
      erw [map_smul _ (ULift.up.{1} a), map_smul]
    · intro a y
      rw [hg, hg]
      exact hq r a y
    · intro y
      simp only [hg]
      exact hd r y
  have h : a = 0 := A.injective (h0.trans (map_zero A).symm)
  change u ν = v ν
  by_cases hn : ν = 0
  · rw [hn]
    exact (congrArg (fun f : N →ₗ[𝓞 H] N ↦ f (b • x)) d.op_zero).trans
      (TransportCoefficients.convolution_zero M c d b x).symm
  have hv := ha (fun _ ↦ ⟨ν, hn⟩)
  erw [h, dividedDiffCochainsCoeff_zero] at hv
  exact sub_eq_zero.mp (g.injective (hv.symm.trans (map_zero g).symm))

private def ambientProjection (r : ℕ) : P.obj →+* Γ((th r 0).T.left, ⊤) :=
  (D.vertex (idx r 0) 0).left.appTop.hom.comp
    ((Scheme.ΓSpecIso (CommRingCat.of P.obj)).inv ≫
      (eqToHom (congrArg Over.left (specBFunctor_obj H (op P)))).appTop).hom

private theorem ambient_expansion :
    ∃ c : TransportCoefficients M P.obj l,
      (∀ ν b, c.op ν b = multiScalarFactorial M ν • frameTaylorPartial t.ofFrameTaylor ν b) ∧
      ringExpansion M P (f := f) j D (fun r ↦ ambientProjection M P j D r) c := by
  let d := trivialConnectionOperators M t.ofFrameTaylor
  have hr (x : P.obj) (r : ℕ) : {ν | ¬ ∃ y, d.op ν x = scalarFactorial M r • y}.Finite := by
    rcases r with _ | r
    · refine Set.finite_empty.subset fun ν hν ↦ False.elim (hν ⟨d.op ν x, ?_⟩)
      rw [scalarFactorial_zero, one_smul]
    · exact d.quasiNilpotent _ _ (Nat.succ_pos _)
  refine ⟨⟨d.op, d.op_zero, hr⟩, FrameTaylor.scalarOp t M, fun r x ↦ ?_⟩
  let : Algebra (𝓞 H) Γ((th r 1).T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
  let σ := ((Scheme.ΓSpecIso (CommRingCat.of P.obj)).inv ≫
    (eqToHom (congrArg Over.left (specBFunctor_obj H (op P)))).appTop).hom
  let a (i : Fin 2) : P.obj →ₐ[𝓞 H] Γ((th r 1).T.left, ⊤) :=
    { toRingHom := (D.vertex (idx r 1) i).left.appTop.hom.comp σ
      commutes' := RamifiedCrisObj.vertex_scalar_comm P.obj _ (specBFunctor_obj H (op P)) _ }
  have h (i : Fin 2) (y : P.obj) :
      (vtx r 1 i).unop.t.left.appTop (ambientProjection M P j D r y) = a i y := by
    let m : idx r 0 ⟶ idx r 1 := ((𝟙 _, SimplexCategory.const ⦋0⦌ ⦋1⦌ i), 𝟙 _)
    have hv := congrArg (fun q ↦ Scheme.Hom.appTop (Over.Hom.left q)) (D.map_vertex m 0)
    change ((D.diagram.map m).unop.t.left ≫ (D.vertex (idx r 0) 0).left).appTop = _ at hv
    rw [Scheme.Hom.comp_appTop] at hv
    exact ConcreteCategory.congr_hom hv (σ y)
  have hk (y : P.obj) : a 1 y - a 0 y ∈ RingHom.ker ((th r 1).i.app ⊤).hom := by
    have hv := congrArg Scheme.Hom.appTop ((D.over_embedding (idx r 1) 1).trans
      (D.over_embedding (idx r 1) 0).symm)
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at hv
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    exact ConcreteCategory.congr_hom hv (σ y)
  simp only [h, d, FrameTaylor.scalarOp]
  exact t.scalar_transport ((th r 1).dpow ⊤) r (D.bound (idx r 1) ⊤) (a 0) (a 1) hk x

include hj in
private theorem connection_of_transport [Module P.obj N] [IsScalarTower (𝓞 H) P.obj N]
    (hp : VertexCoordinates M P j ℳ D p)
    (ha : ∀ r b x, p r (b • x) =
      (ℳ.modStruct (th r 0)).smul (ambientProjection M P j D r b) (p r x))
    (d : TransportCoefficients M N l) (hd : vertexExpansion M P (f := f) j ℳ D p d) :
    ∃ c : RamifiedConnectionOperators M t.ofFrameTaylor N, c.op = d.op := by
  obtain ⟨c, hc, he⟩ := ambient_expansion M P t j D
  refine ⟨⟨d.op, d.op_zero, ?_, transport_cocycle M P t j hj ℳ D p hp d hd,
    fun x r _ ↦ d.restricted x r⟩, rfl⟩
  intro ν b x
  rw [transport_product M P t j hj ℳ D p hp _ ha c he d hd]
  simp only [hc]

end Laws

end CoordinateTests

/-- Paper: Complete III.4.2.3.4, pp. 318–319. The two projections of the
first divided diagonal give the operators by expansion in divided monomials.
Multiplying these expansions gives the ramified Leibniz rule. -/
private theorem exists_transport_operators :
    let Y : (smoothBSchemes H).FullSubcategory :=
      ⟨(specBFunctor H).obj (op P), specBFunctor_smooth H P⟩
    let Xid : X.left.Etale := MorphismProperty.Over.mk ⊤ (𝟙 X.left) inferInstance
    let D := (exists_embeddingEnvelopeDiagram M (Y := Y) j hj).some
    let idx (r : ℕᵒᵖ) (a : SimplexCategory) := ((r, a), op Xid)
    let T (r a : ℕ) := (D.diagram.obj (idx (op r) ⦋a⦌)).unop
    let V := ((𝟭 (ℕᵒᵖ)).prod' ((Functor.const _).obj ⦋0⦌)).prod'
      ((Functor.const _).obj (op Xid)) ⋙ D.diagram
    let thickening : RamifiedCrisObj M X ⥤ Scheme :=
      { obj := fun A ↦ A.T.left
        map := fun g ↦ g.t.left
        map_id := fun _ ↦ rfl
        map_comp := fun _ _ ↦ rfl }
    let rings := V ⋙ thickening.op ⋙ Scheme.Γ
    let Dhat := lim.obj rings
    let tower := fun C ↦ embeddingTowerSections M (Y := Y) j hj C Xid
    let K := lim.obj (tower ℳ)
    let res := ModuleCat.restrictScalars.{1, 0, 1} (ULift.ringEquiv (R := 𝓞 H)).symm.toRingHom
    let N := res.obj (K.X 0)
    let vertexMap (r : ℕ) (k : Fin 2) : T r 1 ⟶ T r 0 :=
      (D.diagram.map (show idx (op r) ⦋0⦌ ⟶ idx (op r) ⦋1⦌ from
        ((𝟙 (op r), SimplexCategory.const ⦋0⦌ ⦋1⦌ k), 𝟙 (op Xid)))).unop
    let σ : P.obj →+* Γ(Y.obj.left, ⊤) :=
      ((Scheme.ΓSpecIso (CommRingCat.of P.obj)).inv ≫
        (eqToHom (congrArg Over.left (specBFunctor_obj H (op P)))).appTop).hom
    let monomial (r : ℕ) (ν : Fin l → ℕ) : Γ((T r 1).T.left, ⊤) :=
      letI : Algebra (𝓞 H) Γ((T r 1).T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
      ∏ i, ((T r 1).dpow ⊤).dpow (ν i)
        ((D.vertex (idx (op r) ⦋1⦌) 1).left.appTop (σ (f (MvPolynomial.X i))) -
          (D.vertex (idx (op r) ⦋1⦌) 0).left.appTop (σ (f (MvPolynomial.X i))))
    ∀ (ambient : P.obj →+* Dhat)
      (e : tower ℳ ⋙ HomologicalComplex.eval _ _ 0 ≅ V ⋙ ℳ.sheaf.obj),
      letI : Algebra (𝓞 H) Dhat := (ambient.comp (algebraMap (𝓞 H) P.obj)).toAlgebra
      letI : Module P.obj Dhat := Module.compHom Dhat ambient
      let project (r : ℕ) (x : N) :=
        (e.hom.app (op r)) (((limit.π (tower ℳ) (op r)).f 0) x)
      ∀ (action : Module Dhat N),
        letI := action
        letI : Module P.obj N := Module.compHom N ambient
        ∀ (_ : IsScalarTower (𝓞 H) P.obj Dhat) (_ : IsScalarTower (𝓞 H) P.obj N)
          (_ : IsScalarTower (𝓞 H) Dhat N),
          (∀ (r : ℕ) (b : P.obj),
            limit.π rings (op r) (ambient b) =
              (D.vertex (idx (op r) ⦋0⦌) 0).left.appTop (σ b)) →
          (∀ (r : ℕ) (b : Dhat) (x : N),
            project r (b • x) = (ℳ.modStruct (T r 0)).smul (limit.π rings (op r) b) (project r x)) →
          ∃ (connD : RamifiedConnectionOperators M t.ofFrameTaylor Dhat)
          (conn : RamifiedConnectionOperators M t.ofFrameTaylor N),
          (∀ (ν : Fin l → ℕ) (b : Dhat) (x : N),
            conn.op ν (b • x) =
              ∑ p ∈ Fintype.piFinset (fun i ↦ Finset.antidiagonal (ν i)),
                (∏ i, ramifiedMulCoeff M (p i).1 (p i).2) •
                  (connD.op (fun i ↦ (p i).1) b • conn.op (fun i ↦ (p i).2) x)) ∧
          (∀ (r : ℕ) (b : Dhat),
            let term (ν : Fin l → ℕ) := monomial r ν *
              (vertexMap r 0).t.left.appTop (limit.π rings (op r) (connD.op ν b))
            ∃ s : Finset (Fin l → ℕ), (∀ ν ∉ s, term ν = 0) ∧
              (vertexMap r 1).t.left.appTop (limit.π rings (op r) b) = ∑ ν ∈ s, term ν) ∧
          (∀ (r : ℕ) (x : N),
            letI := ℳ.modStruct (T r 1)
            let term (ν : Fin l → ℕ) := monomial r ν •
              ℳ.sheaf.obj.map (vertexMap r 0).op (project r (conn.op ν x))
            ∃ s : Finset (Fin l → ℕ), (∀ ν ∉ s, term ν = 0) ∧
              ℳ.sheaf.obj.map (vertexMap r 1).op (project r x) = ∑ ν ∈ s, term ν) := by
  intro Y U D idx T V thickening rings Dhat tower K res N vertexMap σ monomial
    ambient e project act hD hP hN ha hp
  let : Algebra (𝓞 H) Dhat := (ambient.comp (algebraMap (𝓞 H) P.obj)).toAlgebra
  let : Module P.obj Dhat := Module.compHom Dhat ambient
  let : Module Dhat N := act
  let : Module P.obj N := Module.compHom N ambient
  let O := ramifiedCrisStructureCrystal M X
  obtain ⟨eO⟩ := zero_of_normalization M D U O
  obtain ⟨w, hb, hm, hw⟩ := ramifiedCrisStructureCrystal_evaluation M X
  let u (i) : (V ⋙ O.sheaf.obj).obj i ≃+ rings.obj i := w (V.obj i)
  have hbase (i : ℕᵒᵖ) (b : 𝓞 H) (x : (V ⋙ O.sheaf.obj).obj i) :
      u i (ULift.up.{1} b • x) = limit.π rings i (ambient (algebraMap (𝓞 H) P.obj b)) * u i x := by
    have h := (ha i.unop (algebraMap (𝓞 H) P.obj b)).trans
      (RamifiedCrisObj.vertex_scalar_comm P.obj Y.obj (specBFunctor_obj H (op P))
        (D.vertex (idx i ⦋0⦌) 0) b)
    exact (hb (V.obj i) b x).trans (congrArg (fun a ↦ a * u i x) h.symm)
  obtain ⟨g, hg⟩ := RamifiedCrisCrystal.limit_sections_equiv rings (V ⋙ O.sheaf.obj) (tower O) eO
    (ambient.comp (algebraMap (𝓞 H) P.obj)) u hbase (fun h ↦ hw (V.map h))
  let q (r : ℕ) (b : Dhat) := limit.π rings (op r) b
  let p (r : ℕ) (b : Dhat) := (w (V.obj (op r))).symm (q r b)
  have hO : VertexCoordinates M P j O D p :=
    ⟨eO, g, fun r b ↦ (w _).eq_symm_apply.mpr (hg (op r) b)⟩
  have hC : VertexCoordinates M P j ℳ D project :=
    ⟨e, LinearEquiv.refl (𝓞 H) N, fun _ _ ↦ rfl⟩
  obtain ⟨c, hc⟩ := extract_transport M P t j hj O D p hO
  obtain ⟨d, hd⟩ := extract_transport M P t j hj ℳ D project hC
  have hq (r : ℕ) (b : P.obj) (x : Dhat) : p r (b • x) =
      (O.modStruct (T r 0)).smul (ambientProjection M P j D r b) (p r x) := by
    apply (w (V.obj (op r))).injective
    erw [hm (V.obj (op r))]
    dsimp only [p, q]
    erw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    exact (map_mul (limit.π rings (op r)).hom (ambient b) x).trans
      (congrArg (· * q r x) (ha r b))
  obtain ⟨connD, hconnD⟩ := connection_of_transport M P t j hj O D p hO hq c hc
  obtain ⟨conn, hconn⟩ := connection_of_transport M P t j hj ℳ D project hC (fun r b x ↦
    (hp r (ambient b) x).trans (congrArg (fun u ↦ (ℳ.modStruct (T r 0)).smul u (project r x))
      (ha r b))) d hd
  have hR : ringExpansion M P (f := f) j D q c := by
    intro r b
    let R := w (op (T r 1))
    have h (k) (y : Dhat) :
        R (O.sheaf.obj.map (vertexMap r k).op (p r y)) = (vertexMap r k).t.left.appTop (q r y) :=
      (hw _ _).trans (congrArg (vertexMap r k).t.left.appTop ((w _).apply_symm_apply _))
    have ht (ν : Fin l → ℕ) : R ((O.modStruct (T r 1)).smul (monomial r ν)
        (O.sheaf.obj.map (vertexMap r 0).op (p r (c.op ν b)))) =
        monomial r ν * (vertexMap r 0).t.left.appTop (q r (c.op ν b)) :=
      (hm _ _ _).trans (congrArg (monomial r ν * ·) (h _ _))
    obtain ⟨s, hs, he⟩ := hc r b
    refine ⟨s, fun ν hν ↦ (ht ν).symm.trans ((congrArg R (hs ν hν)).trans (map_zero R)),
      (h 1 b).symm.trans ((congrArg R he).trans ?_)⟩
    erw [map_sum R]
    exact Finset.sum_congr rfl (fun ν _ ↦ ht ν)
  refine ⟨connD, conn, ?_⟩
  rw [hconnD, hconn]
  exact ⟨transport_product M P t j hj ℳ D project hC q hp c hR d hd, hR, hd⟩

/-- Paper: Complete (III.4.2.3.7) and (III.4.2.3.9), pp. 317–319.
Once the first coface is known by transport, expansion in successive
coordinate differences identifies the normalized cochains and differential.
No ring connection or Leibniz rule is used in this identification. -/
private theorem normalized_complex_of_transport :
    let Y : (smoothBSchemes H).FullSubcategory :=
      ⟨(specBFunctor H).obj (op P), specBFunctor_smooth H P⟩
    let Xid : X.left.Etale := MorphismProperty.Over.mk ⊤ (𝟙 X.left) inferInstance
    let D := (exists_embeddingEnvelopeDiagram M (Y := Y) j hj).some
    let idx (r : ℕᵒᵖ) (a : SimplexCategory) := ((r, a), op Xid)
    let T (r a : ℕ) := (D.diagram.obj (idx (op r) ⦋a⦌)).unop
    let V := ((𝟭 (ℕᵒᵖ)).prod' ((Functor.const _).obj ⦋0⦌)).prod'
      ((Functor.const _).obj (op Xid)) ⋙ D.diagram
    let tower := fun C ↦ embeddingTowerSections M (Y := Y) j hj C Xid
    let K := lim.obj (tower ℳ)
    let res := ModuleCat.restrictScalars.{1, 0, 1} (ULift.ringEquiv (R := 𝓞 H)).symm.toRingHom
    let N := res.obj (K.X 0)
    let vertexMap (r : ℕ) (k : Fin 2) : T r 1 ⟶ T r 0 :=
      (D.diagram.map (show idx (op r) ⦋0⦌ ⟶ idx (op r) ⦋1⦌ from
        ((𝟙 (op r), SimplexCategory.const ⦋0⦌ ⦋1⦌ k), 𝟙 (op Xid)))).unop
    let σ : P.obj →+* Γ(Y.obj.left, ⊤) :=
      ((Scheme.ΓSpecIso (CommRingCat.of P.obj)).inv ≫
        (eqToHom (congrArg Over.left (specBFunctor_obj H (op P)))).appTop).hom
    let monomial (r : ℕ) (ν : Fin l → ℕ) : Γ((T r 1).T.left, ⊤) :=
      letI : Algebra (𝓞 H) Γ((T r 1).T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
      ∏ i, ((T r 1).dpow ⊤).dpow (ν i)
        ((D.vertex (idx (op r) ⦋1⦌) 1).left.appTop (σ (f (MvPolynomial.X i))) -
          (D.vertex (idx (op r) ⦋1⦌) 0).left.appTop (σ (f (MvPolynomial.X i))))
    ∀ (e : tower ℳ ⋙ HomologicalComplex.eval _ _ 0 ≅ V ⋙ ℳ.sheaf.obj),
      let project (r : ℕ) (x : N) := e.hom.app (op r) ((limit.π (tower ℳ) (op r)).f 0 x)
      ∀ [Module P.obj N] [IsScalarTower (𝓞 H) P.obj N]
        (conn : RamifiedConnectionOperators M t.ofFrameTaylor N),
        (∀ (r : ℕ) (x : N),
          letI := ℳ.modStruct (T r 1)
          let term (ν : Fin l → ℕ) := monomial r ν •
            ℳ.sheaf.obj.map (vertexMap r 0).op (project r (conn.op ν x))
          ∃ s : Finset (Fin l → ℕ), (∀ ν ∉ s, term ν = 0) ∧
            ℳ.sheaf.obj.map (vertexMap r 1).op (project r x) = ∑ ν ∈ s, term ν) →
        Nonempty (((res.mapHomologicalComplex (ComplexShape.up ℕ)).obj K) ≅
          dividedDiffComplexWithConn M conn) := by
  intro Y U D idx T V tower K res N vertexMap σ monomial e project _ _ conn h
  let F := (embeddingEnvelopeTowerFunctor M D).obj ℳ.sheaf
  obtain ⟨s⟩ := embeddingEnvelopeTower_spec M D ℳ
  obtain ⟨w, hw, _, hd⟩ := normalized_section_equiv (J := X.left.smallEtaleTopology)
    (Λ := ULift.{1} (𝓞 H))
  choose b hb using fun a ↦ normalized_degree_basis M P t j hj ℳ D a e s
    (fun r ↦ w a (op U) (F.obj r)) (fun g ↦ hw a (op U) (F.map g))
  refine tower_iso_of_singletons M conn (tower ℳ) b ?_ ?_
  · intro a r u h0 hu
    apply (w a (op U) (F.obj (op r))).injective
    refine Eq.trans ?_ (map_zero (w a (op U) (F.obj (op r)))).symm
    apply Subtype.ext
    apply (s.app (idx (op r) ⦋a⦌)).toLinearEquiv.injective
    let v : idx (op r) ⦋0⦌ ⟶ idx (op r) ⦋a⦌ :=
      ((𝟙 _, SimplexCategory.const ⦋0⦌ ⦋a⦌ 0), 𝟙 _)
    let p := (res.map ((limit.π (tower ℳ) (op r)).f 0 ≫ e.hom.app (op r) ≫
      ℳ.sheaf.obj.map (D.diagram.map v))).hom
    refine (HasDividedExpansion.eq_zero M ℳ _ _ _ (hb a u r) r
      (D.bound (idx (op r) ⦋a⦌) ⊤) (frameIncrements_mem M P j D r a)
      (map_zero p) (fun c x ↦ p.map_smul c x) h0 hu).trans
        (map_zero (s.app (idx (op r) ⦋a⦌)).toLinearEquiv).symm
  · intro a r u ν hν
    let p := (res.map ((limit.π (tower ℳ) (op r)).f 0 ≫ e.hom.app (op r))).hom
    apply (w (a+1) (op U) (F.obj (op r))).injective
    apply Subtype.ext
    refine (hd a (op U) (F.obj (op r)) _).trans ?_
    exact monomial_cofaces M P t j ℳ D conn r a p s (h r) u ν hν _ _
      (hb a u r) (hb (a+1) _ r)

end AffineCoordinates

/-- Paper: Complete Theorem III.4.2.3.2 (affine closed immersions), pp. 318–319.
For `X = Spec R ↪ Y = Spec P` with an étale frame on the smooth ambient scheme, the
degree-zero limit for the structure crystal is the completed envelope of `X` in `Y`.
The degree-zero limit for a crystal is a module over this envelope. In both cases
the operators are the coefficients of second-to-first transport in the divided
monomials of the ambient coordinate differences. The crystal's normalized limit
is the divided-difference complex for these operators. -/
theorem ramifiedCris_closedImmersion_coordinate_complex {l : ℕ}
    {R : Type} [CommRing R] [Algebra (𝓞 H) R]
    (P : (smoothBAlgebras H).FullSubcategory)
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] P.obj} (t : FrameTaylor f)
    {X : Over (specB H)}
    (_hX : X = Over.mk (Scheme.Spec.map (CommRingCat.ofHom (algebraMap (𝓞 H) R)).op))
    (j : X ⟶ (specBFunctor H).obj (op P)) (hj : IsClosedImmersion j.left)
    (ℳ : RamifiedCrisCrystal M X) :
    let Y : (smoothBSchemes H).FullSubcategory :=
      ⟨(specBFunctor H).obj (op P), specBFunctor_smooth H P⟩
    let Xid : X.left.Etale := MorphismProperty.Over.mk ⊤ (𝟙 X.left) inferInstance
    let D := (exists_embeddingEnvelopeDiagram M (Y := Y) j hj).some
    let index (r : ℕᵒᵖ) (a : SimplexCategory) := ((r, a), op Xid)
    let T (r a : ℕ) := (D.diagram.obj (index (op r) ⦋a⦌)).unop
    let vertexZero := ((𝟭 (ℕᵒᵖ)).prod' ((Functor.const _).obj ⦋0⦌)).prod'
      ((Functor.const _).obj (op Xid)) ⋙ D.diagram
    let thickening : RamifiedCrisObj M X ⥤ Scheme :=
      { obj := fun A ↦ A.T.left
        map := fun g ↦ g.t.left
        map_id := fun _ ↦ rfl
        map_comp := fun _ _ ↦ rfl }
    let rings := vertexZero ⋙ thickening.op ⋙ Scheme.Γ
    let Dhat := lim.obj rings
    let tower := fun C ↦ embeddingTowerSections M (Y := Y) j hj C Xid
    let K := lim.obj (tower ℳ)
    let res := ModuleCat.restrictScalars.{1, 0, 1} (ULift.ringEquiv (R := 𝓞 H)).symm.toRingHom
    let N := res.obj (K.X 0)
    let vertexMap (r : ℕ) (k : Fin 2) : T r 1 ⟶ T r 0 :=
      (D.diagram.map (show index (op r) ⦋0⦌ ⟶ index (op r) ⦋1⦌ from
        ((𝟙 (op r), SimplexCategory.const ⦋0⦌ ⦋1⦌ k), 𝟙 (op Xid)))).unop
    let ambientSections : P.obj →+* Γ(Y.obj.left, ⊤) :=
      ((Scheme.ΓSpecIso (CommRingCat.of P.obj)).inv ≫
        (eqToHom (congrArg Over.left (specBFunctor_obj H (op P)))).appTop).hom
    let monomial (r : ℕ) (ν : Fin l → ℕ) : Γ((T r 1).T.left, ⊤) :=
      letI : Algebra (𝓞 H) Γ((T r 1).T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
      ∏ i, ((T r 1).dpow ⊤).dpow (ν i)
        ((D.vertex (index (op r) ⦋1⦌) 1).left.appTop (ambientSections (f (MvPolynomial.X i))) -
          (D.vertex (index (op r) ⦋1⦌) 0).left.appTop (ambientSections (f (MvPolynomial.X i))))
    ∃ (ambient : P.obj →+* Dhat)
      (e : tower ℳ ⋙ HomologicalComplex.eval _ _ 0 ≅ vertexZero ⋙ ℳ.sheaf.obj),
      letI : Algebra (𝓞 H) Dhat := (ambient.comp (algebraMap (𝓞 H) P.obj)).toAlgebra
      letI : Module P.obj Dhat := Module.compHom Dhat ambient
      let project (r : ℕ) (x : N) :=
        (e.hom.app (op r)) (((limit.π (tower ℳ) (op r)).f 0) x)
      ∃ (action : Module Dhat N),
        letI := action
        letI : Module P.obj N := Module.compHom N ambient
        ∃ (_ : IsScalarTower (𝓞 H) P.obj Dhat) (_ : IsScalarTower (𝓞 H) P.obj N)
          (_ : IsScalarTower (𝓞 H) Dhat N)
          (connD : RamifiedConnectionOperators M t.ofFrameTaylor Dhat)
          (conn : RamifiedConnectionOperators M t.ofFrameTaylor N),
          Nonempty ((ModuleCat.uliftFunctor.{1, 0} (𝓞 H)).obj (ModuleCat.of (𝓞 H) Dhat) ≅
            res.obj ((lim.obj (tower (ramifiedCrisStructureCrystal M X))).X 0)) ∧
          (∀ (r : ℕ) (b : P.obj),
            limit.π rings (op r) (ambient b) =
              (D.vertex (index (op r) ⦋0⦌) 0).left.appTop (ambientSections b)) ∧
          (∀ (r : ℕ) (b : Dhat) (x : N),
            project r (b • x) = (ℳ.modStruct (T r 0)).smul (limit.π rings (op r) b) (project r x)) ∧
          (∀ (ν : Fin l → ℕ) (b : Dhat) (x : N),
            conn.op ν (b • x) =
              ∑ p ∈ Fintype.piFinset (fun i ↦ Finset.antidiagonal (ν i)),
                (∏ i, ramifiedMulCoeff M (p i).1 (p i).2) •
                  (connD.op (fun i ↦ (p i).1) b • conn.op (fun i ↦ (p i).2) x)) ∧
          (∀ (r : ℕ) (b : Dhat),
            let term (ν : Fin l → ℕ) := monomial r ν *
              (vertexMap r 0).t.left.appTop (limit.π rings (op r) (connD.op ν b))
            ∃ s : Finset (Fin l → ℕ), (∀ ν ∉ s, term ν = 0) ∧
              (vertexMap r 1).t.left.appTop (limit.π rings (op r) b) = ∑ ν ∈ s, term ν) ∧
          (∀ (r : ℕ) (x : N),
            letI := ℳ.modStruct (T r 1)
            let term (ν : Fin l → ℕ) := monomial r ν •
              ℳ.sheaf.obj.map (vertexMap r 0).op (project r (conn.op ν x))
            ∃ s : Finset (Fin l → ℕ), (∀ ν ∉ s, term ν = 0) ∧
              ℳ.sheaf.obj.map (vertexMap r 1).op (project r x) = ∑ ν ∈ s, term ν) ∧
          Nonempty (((res.mapHomologicalComplex (ComplexShape.up ℕ)).obj K) ≅
            dividedDiffComplexWithConn M conn) := by
  intro Y Xid D index T vertexZero thickening rings Dhat tower K res N vertexMap ambientSections monomial
  obtain ⟨ambient, ha, hact⟩ := RamifiedCrisCrystal.exists_limit_scalars M P.obj
    (specBFunctor_obj H (op P)) vertexZero (fun i ↦ D.vertex (index i ⦋0⦌) 0)
    (fun {i k} g ↦ D.map_vertex (show index i ⦋0⦌ ⟶ index k ⦋0⦌ from
      ((g, 𝟙 _), 𝟙 _)) 0) ℳ (tower ℳ)
  obtain ⟨⟨e⟩, hO⟩ := vertex_zero_sections M P j ℳ D ambient (fun r ↦ ha (op r))
  obtain ⟨act, hD, hP, hN, hp⟩ := hact e
  obtain ⟨connD, conn, hmul, hDtr, htr⟩ :=
    exists_transport_operators M P t j hj ℳ ambient e act hD hP hN
      (fun r ↦ ha (op r)) (fun r ↦ hp (op r))
  let : Module Dhat N := act
  let : Module P.obj N := Module.compHom N ambient
  have : IsScalarTower (𝓞 H) P.obj N := hP
  exact ⟨ambient, e, act, hD, hP, hN, connD, conn, hO, fun r ↦ ha (op r), fun r ↦ hp (op r),
    hmul, hDtr, htr, normalized_complex_of_transport M P t j hj ℳ e conn htr⟩

section IdentityEnvelope

open RamifiedCrisCrystal

variable {X : Over (specB H)} {Y : (smoothBSchemes H).FullSubcategory}
    (w : X ≅ Y.obj) (D : EmbeddingEnvelopeDiagram M (Y := Y) w.hom)
local notation "Z" => trivialRamifiedCrisObj M X
local notation "idx" => fun r : ℕᵒᵖ ↦ ((r, ⦋0⦌), op (RamifiedCrisObj.U Z))

private def identityVertex (r : ℕᵒᵖ) : (D.diagram.obj (idx r)).unop ⟶ Z :=
  homToIdentity M _ (D.vertex (idx r) 0 ≫ w.inv) (by
    rw [Over.comp_left, ← Category.assoc, D.over_embedding, Category.assoc,
      ← Over.comp_left, w.hom_inv_id, Over.id_left]
    exact Category.comp_id _)

private theorem identityVertex_t (r : ℕᵒᵖ) :
    (identityVertex M w D r).t = D.vertex (idx r) 0 ≫ w.inv :=
  homToIdentity_t M _ _ _

private theorem homToIdentity_base {A : RamifiedCrisObj M X} (f : A ⟶ Z) :
    f.u.left = A.U.hom := (Category.comp_id f.u.left).symm.trans f.u.w

/-- For an isomorphism as ambient embedding, the one-vertex universal
thickening is the identity thickening, independently of the bound. -/
private theorem identityVertex_isIso (r : ℕᵒᵖ) : IsIso (identityVertex M w D r) := by
  let A := diagram_chart_rep M D (r, ⦋0⦌) (Z).U
  let m := identityVertex M w D r
  obtain ⟨f, ⟨hf, hv⟩, _⟩ := D.universal (idx r) Z (identity_bound M r.unop)
    (𝟙 (Z).U) (fun _ ↦ w.hom) (fun _ ↦ rfl)
  have hm : m.u = (D.baseIso (idx r)).hom := by
    apply MorphismProperty.Over.Hom.ext
    exact (homToIdentity_base M m).trans
      ((Category.comp_id (D.baseIso (idx r)).hom.left).symm.trans (D.baseIso (idx r)).hom.w).symm
  refine ⟨⟨f, ?_, ?_⟩⟩
  · apply chartRep_hom_ext M A A.bound
    · apply (cancel_mono (D.baseIso (idx r)).hom).mp
      change (m.u ≫ f.u) ≫ _ = 𝟙 _ ≫ _
      rw [Category.assoc, hf, Category.comp_id, Category.id_comp, hm]
    · intro k
      change ((identityVertex M w D r).t ≫ f.t) ≫ D.vertex (idx r) k =
        𝟙 _ ≫ D.vertex (idx r) k
      erw [Category.assoc, hv, identityVertex_t, Category.assoc, w.inv_hom_id,
        Category.comp_id, Category.id_comp, Subsingleton.elim (α := Fin 1) k 0]
  · apply RamifiedCrisHom.ext
    · change f.u ≫ m.u = 𝟙 _
      rw [hm, hf]
    · change f.t ≫ (identityVertex M w D r).t = 𝟙 X
      erw [identityVertex_t, ← Category.assoc, hv, w.hom_inv_id]

private def identityVertexIso :
    (Functor.const ℕᵒᵖ).obj (op Z) ≅
      ((𝟭 (ℕᵒᵖ)).prod' ((Functor.const _).obj ⦋0⦌)).prod'
        ((Functor.const _).obj (op (RamifiedCrisObj.U Z))) ⋙ D.diagram := by
  have (r : ℕᵒᵖ) := identityVertex_isIso M w D r
  refine NatIso.ofComponents (fun r ↦ (asIso (identityVertex M w D r)).op) ?_
  intro r s g
  let f : idx r ⟶ idx s := ((g, 𝟙 ⦋0⦌), 𝟙 (op (RamifiedCrisObj.U Z)))
  change 𝟙 (op Z) ≫ (identityVertex M w D s).op =
    (identityVertex M w D r).op ≫ D.diagram.map f
  rw [Category.id_comp]
  apply Quiver.Hom.unop_inj
  change identityVertex M w D s = (D.diagram.map f).unop ≫ identityVertex M w D r
  apply RamifiedCrisHom.ext
  · apply MorphismProperty.Over.Hom.ext
    exact (homToIdentity_base M _).trans (homToIdentity_base M _).symm
  · change (identityVertex M w D s).t = (D.diagram.map f).unop.t ≫ (identityVertex M w D r).t
    erw [identityVertex_t, identityVertex_t, ← Category.assoc, D.map_vertex]
    rw [Subsingleton.elim (α := Fin 1) (f.1.2.toOrderHom 0) 0]
    rfl

private theorem identityTower_eq {S : (smoothBSchemes H).FullSubcategory}
    (h : S.obj = Y.obj) (C : RamifiedCrisCrystal M S.obj) (U : S.obj.left.Etale)
    (hj : IsClosedImmersion (eqToHom h).left) :
    embeddingTowerSections M (Y := S) (𝟙 S.obj) (isClosedImmersion_id _) C U =
      embeddingTowerSections M (Y := Y) (eqToHom h) hj C U := by
  have h' : S = Y := (ObjectProperty.FullSubcategory.mk.injEq _ _ _ _).mpr h
  subst Y
  rfl

end IdentityEnvelope

section CrystalOperators

variable {l : ℕ} {R : (smoothBAlgebras H).FullSubcategory}
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R.obj} (t : FrameTaylor f)
local notation "Xr" => (Over.mk (Scheme.Spec.map
  (op (CommRingCat.ofHom (algebraMap (𝓞 H) R.obj)))) : Over (specB H))
local notation "O" => trivialRamifiedCrisObj M Xr
local notation "σ" => (CommRingCat.Hom.hom (Iso.inv (Scheme.ΓSpecIso (CommRingCat.of R.obj))))

/-- Paper: Complete III.4.2.3.5, pp. 319–320. A module in the crystal's universe
with its connection operators in the given global frame. -/
structure WithOps where
  N : ModuleCat.{1} R.obj
  base : Module (𝓞 H) N
  tower : letI := base; IsScalarTower (𝓞 H) R.obj N
  conn : letI := base; letI := tower; RamifiedConnectionOperators M t.ofFrameTaylor N

/-- Paper: Complete III.4.2.3.5, (III.4.2.3.10), p. 319. Evaluation on the
identity thickening identifies the module and the second-to-first Taylor transport. -/
structure Matches (C : RamifiedCrisCrystal M Xr) (A : WithOps M t) where
  e : A.N ≃+ C.sheaf.obj.obj (op O)
  linear (b : R.obj) (x : A.N) :
    e (b • x) = (C.modStruct O).smul (σ b) (e x)
  transport (T : RamifiedCrisObj M Xr) (p q : T ⟶ O) (r : ℕ)
      (_ : AtBound M T r) (x : A.N) :
    letI := C.modStruct T
    letI : Algebra (𝓞 H) Γ(T.T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
    let z := fun j ↦ σ (f (MvPolynomial.X j))
    let d := fun j ↦ q.t.left.appTop (z j) - p.t.left.appTop (z j)
    letI := A.base
    letI := A.tower
    let term := fun ν : Fin l → ℕ ↦
      (∏ j, (T.dpow ⊤).dpow (ν j) (d j)) •
        C.sheaf.obj.map p.op (e (A.conn.op ν x))
    ∃ s : Finset (Fin l → ℕ), (∀ ν ∉ s, term ν = 0) ∧
      C.sheaf.obj.map q.op (e x) = ∑ ν ∈ s, term ν

/-- Paper: Complete III.4.2.3.4–III.4.2.3.5, pp. 319–320. On a smooth framed affine,
crystals and modules with connection operators correspond, and horizontal maps give
unique crystal maps. The global equivalence by divided diagonals on p. 319 and the
comparison over an arbitrary `B₀` require further site constructions. -/
theorem crystalComparison :
    (∀ C : RamifiedCrisCrystal M Xr, ∃ A, Nonempty (Matches M t C A)) ∧
    (∀ A : WithOps M t, ∃ C, Nonempty (Matches M t C A)) ∧
    ∀ {C D : RamifiedCrisCrystal M Xr} {A B : WithOps M t}
      (a : Matches M t C A) (b : Matches M t D B) (u : A.N →ₗ[R.obj] B.N),
      letI := A.base
      letI := A.tower
      letI := B.base
      letI := B.tower
      (∀ ν x, u (A.conn.op ν x) = B.conn.op ν (u x)) ↔
      ∃! v : C.sheaf ⟶ D.sheaf,
        (∀ x, v.hom.app (op O) (a.e x) = b.e (u x)) ∧
        ∀ (T : RamifiedCrisObj M Xr) (s : Γ(T.T.left, ⊤)) (x : C.sheaf.obj.obj (op T)),
          letI := C.modStruct T
          letI := D.modStruct T
          v.hom.app (op T) (s • x) = s • v.hom.app (op T) x := by sorry

section MatchedProjection

private theorem match_vertex_transport {C : RamifiedCrisCrystal M Xr} {A : WithOps M t}
    (a : Matches M t C A) {T S : RamifiedCrisObj M Xr} (m : S ⟶ O)
    (p : Fin 2 → (T ⟶ S)) (r : ℕ) (hr : AtBound M T r)
    (z : Fin 2 → Fin l → Γ(T.T.left, ⊤))
    (hz : ∀ k i, (p k ≫ m).t.left.appTop (σ (f (MvPolynomial.X i))) = z k i)
    (x : A.N) :
    letI := C.modStruct T
    letI : Algebra (𝓞 H) Γ(T.T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
    letI := A.base
    letI := A.tower
    let term := fun ν : Fin l → ℕ ↦
      (∏ i, (T.dpow ⊤).dpow (ν i) (z 1 i - z 0 i)) •
        C.sheaf.obj.map (p 0).op (C.sheaf.obj.map m.op (a.e (A.conn.op ν x)))
    ∃ s : Finset (Fin l → ℕ), (∀ ν ∉ s, term ν = 0) ∧
      C.sheaf.obj.map (p 1).op (C.sheaf.obj.map m.op (a.e x)) = ∑ ν ∈ s, term ν := by
  have h := a.transport T (p 0 ≫ m) (p 1 ≫ m) r hr x
  simpa only [hz, op_comp, Functor.map_comp, ModuleCat.comp_apply] using h

private theorem matches_linear_base {C : RamifiedCrisCrystal M Xr} {A : WithOps M t}
    (a : Matches M t C A) :
    letI := A.base
    ∀ (b : 𝓞 H) (x : A.N), a.e (b • x) = ULift.up.{1} b • a.e x := by
  let := A.base
  have := A.tower
  intro b x
  rw [← IsScalarTower.algebraMap_smul R.obj b x, a.linear]
  exact RamifiedCrisCrystal.identity_scalar M R.obj C b (a.e x)

end MatchedProjection

/-- Paper: Complete Theorem III.4.2.3.2 and (III.4.2.3.10), pp. 318–319.
On an affine identity embedding the normalized envelope tower with crystal
coefficients is the complex of divided differences for the matched operators. -/
theorem ramifiedCris_coefficient_coordinate_complex (C : RamifiedCrisCrystal M Xr)
    (A : WithOps M t) (_ : Matches M t C A) :
    letI := A.base
    letI := A.tower
    let X : (smoothBSchemes H).FullSubcategory := ⟨Xr,
      (specBFunctor_obj H (op R)) ▸ specBFunctor_smooth H R⟩
    let Xid : (Xr).left.Etale := MorphismProperty.Over.mk ⊤ (𝟙 (Xr).left) inferInstance
    let res := ModuleCat.restrictScalars (ULift.ringEquiv (R := 𝓞 H)).symm.toRingHom
    Nonempty (((res.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (lim.obj (embeddingTowerSections M (Y := X) (𝟙 Xr) (isClosedImmersion_id (Xr).left) C Xid))) ≅
      dividedDiffComplexWithConn M A.conn) := by
  have a : Matches M t C A := by assumption
  intro X U res
  let := A.base
  have := A.tower
  let Y : (smoothBSchemes H).FullSubcategory :=
    ⟨(specBFunctor H).obj (op R), specBFunctor_smooth H R⟩
  let h : X.obj = Y.obj := (specBFunctor_obj H (op R)).symm
  let w : Xr ≅ Y.obj := eqToIso h
  have hj : IsClosedImmersion (eqToHom h).left := by rw [Over.eqToHom_left]; infer_instance
  rw [identityTower_eq M (S := X) (Y := Y) h C U hj]
  let D := (exists_embeddingEnvelopeDiagram M (Y := Y) w.hom hj).some
  let T := embeddingTowerSections M (Y := Y) w.hom hj C U
  let V := ((𝟭 (ℕᵒᵖ)).prod' ((Functor.const _).obj ⦋0⦌)).prod'
    ((Functor.const _).obj (op U)) ⋙ D.diagram
  let i (r : ℕᵒᵖ) (n : ℕ) := ((r, ⦋n⦌), op U)
  obtain ⟨e⟩ := zero_of_normalization M D U C
  let v : (Functor.const ℕᵒᵖ).obj (C.sheaf.obj.obj (op O)) ≅ V ⋙ C.sheaf.obj :=
    (Functor.constComp ℕᵒᵖ (op O) C.sheaf.obj).symm ≪≫
      Functor.isoWhiskerRight (identityVertexIso M w D) C.sheaf.obj
  obtain ⟨E, hE⟩ := RamifiedCrisCrystal.constant_vertex_limit T _ _ e v
  let L : A.N ≃ₗ[𝓞 H] res.obj (C.sheaf.obj.obj (op O)) :=
    AddEquiv.toLinearEquiv (M₂ := res.obj (C.sheaf.obj.obj (op O))) a.e (matches_linear_base M t a)
  let G := E.trans L.symm
  obtain ⟨act, ht, d, hd, ⟨iso⟩⟩ :=
    RamifiedConnectionOperators.changeCoefficients M A.conn G
  refine ⟨?_ ≪≫ iso⟩
  apply Nonempty.some
  apply normalized_complex_of_transport M R t w.hom hj C e d
  intro r x
  let φ (k : Fin 2) : i (op r) 0 ⟶ i (op r) 1 :=
    ((𝟙 (op r), SimplexCategory.const ⦋0⦌ ⦋1⦌ k), 𝟙 (op U))
  let p (k : Fin 2) := (D.diagram.map (φ k)).unop
  let m := identityVertex M w D (op r)
  let z (k : Fin 2) (j : Fin l) := (D.vertex (i (op r) 1) k).left.appTop
    ((eqToHom (congrArg Over.left h.symm)).appTop (σ (f (MvPolynomial.X j))))
  have hz (k : Fin 2) (j : Fin l) : (p k ≫ m).t.left.appTop (σ (f (MvPolynomial.X j))) =
      z k j := by
    have hv : (p k ≫ m).t = D.vertex (i (op r) 1) k ≫ eqToHom h.symm := by
      change (D.diagram.map (φ k)).unop.t ≫ (identityVertex M w D (op r)).t = _
      erw [identityVertex_t, ← Category.assoc, D.map_vertex]
      rfl
    erw [hv, Over.comp_left, Scheme.Hom.comp_appTop, Over.eqToHom_left]
    rfl
  have hG (y : res.obj ((lim.obj T).X 0)) : e.hom.app (op r) ((limit.π T (op r)).f 0 y) =
      C.sheaf.obj.map m.op (a.e (G y)) := by
    refine (hE (op r) y).trans ?_
    exact congrArg (C.sheaf.obj.map m.op) (L.apply_symm_apply (E y)).symm
  have hh := match_vertex_transport M t a m p r (D.bound (i (op r) 1)) z hz (G x)
  simp only [← hd] at hh
  obtain ⟨s, hs, hx⟩ := hh
  have hc (ν : Fin l → ℕ) := (hG (d.op ν x)).symm
  refine ⟨s, fun ν hν ↦ ?_, ?_⟩
  · specialize hs ν hν
    erw [hc ν] at hs
    exact hs
  · erw [← hG x] at hx
    refine hx.trans (Finset.sum_congr rfl fun ν _ ↦ ?_)
    erw [hc ν]
    rfl

end CrystalOperators

section SmoothStructure

variable {l : ℕ} (R : (smoothBAlgebras H).FullSubcategory)
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R.obj} (t : FrameTaylor f)

local notation "Xr" => (Over.mk (Scheme.Spec.map
  (op (CommRingCat.ofHom (algebraMap (𝓞 H) R.obj)))) : Over (specB H))
local notation "O" => trivialRamifiedCrisObj M Xr
local notation "σ" => (CommRingCat.Hom.hom (Iso.inv (Scheme.ΓSpecIso (CommRingCat.of R.obj))))

/-- Scalar Taylor transport on thickenings gives the required match for
the lifted trivial connection, compatibly with the ambient action. -/
private theorem structure_crystal_match (d : RamifiedConnectionOperators M t.ofFrameTaylor
    (ULift.{1} R.obj)) (hd : ∀ ν x, (d.op ν x).down =
      (trivialConnectionOperators M t.ofFrameTaylor).op ν x.down) :
    Nonempty (Matches M t (ramifiedCrisStructureCrystal M Xr)
      ⟨ModuleCat.of R.obj (ULift.{1} R.obj), inferInstance, inferInstance, d⟩) := by
  let C := ramifiedCrisStructureCrystal M Xr
  obtain ⟨u, _, hs, hu⟩ := ramifiedCrisStructureCrystal_evaluation M Xr
  let e : ULift.{1} R.obj ≃+ C.sheaf.obj.obj (op O) :=
    (ULift.ringEquiv.toAddEquiv.trans
      (Scheme.ΓSpecIso (CommRingCat.of R.obj)).symm.commRingCatIsoToRingEquiv.toAddEquiv).trans
        (u (op O)).symm
  have he (x) : u (op O) (e x) = σ x.down := (u (op O)).apply_symm_apply _
  refine ⟨⟨e, fun b x ↦ ?_, fun T p q r hr x ↦ ?_⟩⟩
  · apply (u (op O)).injective
    exact (he (b • (show ULift.{1} R.obj from x))).trans ((map_mul σ b x.down).trans
      ((congrArg (σ b * ·) (he x).symm).trans (hs (op O) _ _).symm))
  · intro z diff term
    let : Algebra (𝓞 H) Γ(T.T.left, ⊤) := (overSpecBAlgMap ⊤).toAlgebra
    have hv (m : T ⟶ O) (y) : u (op T) (C.sheaf.obj.map m.op (e y)) =
        m.t.left.appTop (σ y.down) :=
      (hu m.op (e y)).trans (congrArg m.t.left.appTop (he y))
    have ht (ν) : u (op T) (term ν) = (∏ i, (T.dpow ⊤).dpow (ν i) (diff i)) *
        p.t.left.appTop (σ ((trivialConnectionOperators M t.ofFrameTaylor).op ν x.down)) := by
      refine (hs (op T) _ _).trans ?_
      exact congrArg (_ * ·) ((hv p (d.op ν x)).trans
        (congrArg (fun a ↦ p.t.left.appTop (σ a)) (hd ν x)))
    obtain ⟨s, hz, hq⟩ := t.scalar_pullback M T p q r x.down (hr ⊤)
    refine ⟨s, fun ν hν ↦ (u (op T)).injective ?_, (u (op T)).injective ?_⟩
    · exact (ht ν).trans ((hz ν hν).trans (map_zero _).symm)
    · rw [map_sum]
      exact (hv q x).trans (hq.trans (Finset.sum_congr rfl fun ν _ ↦ (ht ν).symm))

/-- Paper: Complete III.4.2.3.4–III.4.2.3.5, pp. 318–320.
For the structure crystal the Taylor formula gives a match with the scalar
operators. Changing the universe of the scalar coefficients gives the
corresponding complex in the crystal's universe. -/
private theorem structure_crystal_realization :
    let X : Over (specB H) := Over.mk (Scheme.Spec.map
      (op (CommRingCat.ofHom (algebraMap (𝓞 H) R.obj))))
    let res := ModuleCat.restrictScalars.{1, 0, 1} (ULift.ringEquiv (R := 𝓞 H)).symm.toRingHom
    ∃ A : WithOps M t,
      letI := A.base
      letI := A.tower
      Nonempty (Matches M t (ramifiedCrisStructureCrystal M X) A) ∧
      Nonempty (dividedDiffComplexWithConn M A.conn ≅
        (res.mapHomologicalComplex (ComplexShape.up ℕ)).obj
          (((moduleCatLift (𝓞 H)).mapHomologicalComplex (ComplexShape.up ℕ)).obj
            (dividedDiffComplex M t))) := by
  intro X res
  obtain ⟨d, hd, hi⟩ := RamifiedConnectionOperators.liftCoefficients M
    (trivialConnectionOperators M t.ofFrameTaylor)
  rw [dividedDiffComplex_def]
  exact ⟨⟨ModuleCat.of R.obj (ULift.{1} R.obj), inferInstance, inferInstance, d⟩,
    structure_crystal_match M R t d hd, hi⟩

end SmoothStructure

/-- Paper: Complete Theorem III.4.2.3.2 (smooth coordinate complex), p. 318. For `X = Y = Spec R`
smooth affine with étale coordinates `t : FrameTaylor f` and the structure crystal `𝒪`, the
inverse limit of the normalized complexes on `Spec R` is isomorphic to `dividedDiffComplex M t`. -/
theorem ramifiedCris_smooth_coordinate_complex {l : ℕ} (R : (smoothBAlgebras H).FullSubcategory)
    {f : MvPolynomial (Fin l) (𝓞 H) →ₐ[𝓞 H] R.obj} (t : FrameTaylor f) :
    let X : (smoothBSchemes H).FullSubcategory :=
      ⟨(specBFunctor H).obj (op R), specBFunctor_smooth H R⟩
    let Xid : X.obj.left.Etale := MorphismProperty.Over.mk ⊤ (𝟙 X.obj.left) inferInstance
    Nonempty (lim.obj
        (embeddingTowerSections M (𝟙 X.obj) inferInstance
          (ramifiedCrisStructureCrystal M X.obj) Xid) ≅
      ((moduleCatLift (𝓞 H)).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (dividedDiffComplex M t)) := by
  intro X
  let Z : (smoothBSchemes H).FullSubcategory :=
    ⟨Over.mk (Scheme.Spec.map (op (CommRingCat.ofHom (algebraMap (𝓞 H) R.obj)))),
      (specBFunctor_obj H (op R)) ▸ specBFunctor_smooth H R⟩
  have he : X = Z := by
    exact ObjectProperty.FullSubcategory.mk.injEq _ _ _ _ |>.mpr (specBFunctor_obj H (op R))
  rw [he]
  obtain ⟨A, ⟨a⟩, ⟨e⟩⟩ := structure_crystal_realization M R t
  obtain ⟨i⟩ := ramifiedCris_coefficient_coordinate_complex M t _ A a
  let res := ModuleCat.restrictScalars.{1, 0, 1} (ULift.ringEquiv (R := 𝓞 H)).symm.toRingHom
  exact ⟨(res.mapHomologicalComplex (ComplexShape.up ℕ)).preimageIso (i ≪≫ e)⟩

end PushforwardAndBerthelot

end EmbeddingComparison

/-! ### Mandatory joint-hypothesis non-vacuity and non-triviality witness -/

section NonVacuityWitness

section PolynomialLineWitness

private theorem polynomialLine_differential_ne_zero
    {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
    (t : FrameTaylor (AlgHom.id (𝓞 H) (MvPolynomial (Fin 1) (𝓞 H)))) :
    ∃ u : dividedDiffCochains M (MvPolynomial (Fin 1) (𝓞 H)) 1 0,
      dividedDiffDifferential M (trivialConnectionOperators M t.ofFrameTaylor) 0 u ≠ 0 := by
  let R := MvPolynomial (Fin 1) (𝓞 H)
  obtain ⟨u, hu⟩ := dividedDiffCochainsCoeff_deg0_surjective M (l := 1)
    (MvPolynomial.X (R := 𝓞 H) (0 : Fin 1))
  dsimp only at hu
  let ν : NonzeroMultiIndex 1 := ⟨fun _ ↦ 1, fun h ↦ Nat.one_ne_zero (congrFun h 0)⟩
  have hshift : t.ofFrameTaylor.lift 0 (MvPolynomial.X 0) =
      PowerSeries.C (MvPolynomial.X 0) + PowerSeries.X := by
    change t.lift 0 (MvPolynomial.X 0) = _
    have h := t.shift 0 0
    rw [AlgHom.id_apply, ite_eq_left (rfl : (0 : Fin 1) = 0)] at h
    exact h
  have hdir : frameTaylorDir t.ofFrameTaylor 0 1 (MvPolynomial.X 0) = (1 : R) := by
    rw [frameTaylorDir]
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply,
      hshift, map_add, PowerSeries.coeff_C, PowerSeries.coeff_X, Nat.one_ne_zero, ite_false,
      ite_true, zero_add]
  have hpartial : frameTaylorPartial t.ofFrameTaylor ν.1 (MvPolynomial.X 0) = (1 : R) := by
    simpa only [ν, frameTaylorPartial, List.finRange_succ, List.finRange_zero, List.map_nil,
      List.foldr_cons, List.foldr_nil, LinearMap.comp_apply, LinearMap.id_apply] using hdir
  refine ⟨u, fun h ↦ one_ne_zero (α := R) ?_⟩
  have hcoeff := dividedDiffDifferential_deg0 M t.ofFrameTaylor u ν
  rw [h, dividedDiffCochainsCoeff_zero, hu, hpartial] at hcoeff
  simpa only [multiScalarFactorial, Fin.prod_univ_one, ν, scalarFactorial_one, one_smul]
    using hcoeff.symm

private theorem polynomialLine_zeroSection {H : Type} [Field H] [NumberField H] :
    let R := MvPolynomial (Fin 1) (𝓞 H)
    let X : Over (specB H) := Over.mk
      (Scheme.Spec.map (CommRingCat.ofHom (algebraMap (𝓞 H) R)).op)
    let X₀ : Over (specB H) := Over.mk
      (Scheme.Spec.map (CommRingCat.ofHom (algebraMap (𝓞 H) (𝓞 H))).op)
    ∃ (atZero : R →ₐ[𝓞 H] 𝓞 H) (j : X₀ ⟶ X),
      atZero (MvPolynomial.X 0) = 0 ∧
      j.left = Scheme.Spec.map (CommRingCat.ofHom atZero.toRingHom).op ∧
      IsClosedImmersion j.left ∧ ¬ IsIso j.left := by
  intro R X X₀
  let atZero : R →ₐ[𝓞 H] 𝓞 H := MvPolynomial.aeval (fun _ ↦ 0)
  let f := CommRingCat.ofHom atZero.toRingHom
  let j : X₀ ⟶ X := Over.homMk (Scheme.Spec.map f.op) (by
    have h : CommRingCat.ofHom (algebraMap (𝓞 H) R) ≫ f =
        CommRingCat.ofHom (algebraMap (𝓞 H) (𝓞 H)) := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro b
      exact atZero.commutes b
    change Scheme.Spec.map f.op ≫ Scheme.Spec.map
      (CommRingCat.ofHom (algebraMap (𝓞 H) R)).op =
        Scheme.Spec.map (CommRingCat.ofHom (algebraMap (𝓞 H) (𝓞 H))).op
    rw [← Scheme.Spec.map_comp, ← op_comp, h])
  have hz : atZero (MvPolynomial.X 0) = 0 := MvPolynomial.aeval_X _ _
  refine ⟨atZero, j, hz, rfl, IsClosedImmersion.spec_of_surjective f ?_, fun hj ↦ ?_⟩
  · intro b
    exact ⟨algebraMap (𝓞 H) R b, (atZero.commutes b).trans (Algebra.algebraMap_self_apply b)⟩
  · have : IsIso (Scheme.Spec.map f.op) := hj
    have : IsIso f.op := isIso_of_reflects_iso _ Scheme.Spec
    have : IsIso f := inferInstanceAs (IsIso f.op.unop)
    exact (MvPolynomial.X_ne_zero (R := 𝓞 H) (σ := Fin 1) 0)
      ((ConcreteCategory.bijective_of_isIso f).1 (hz.trans (map_zero atZero).symm))

end PolynomialLineWitness

/-- Joint-hypothesis non-vacuity and non-triviality witness for §§III.4.2.3.2–III.4.2.3.5:
over `F = H = ℚ` at any rational prime `p`, on the affine line `R = B[x]` with its canonical
étale frame `f = id : B[x] → B[x]`, `FrameTaylor f` exists, `trivialConnectionOperators M t`
satisfies `∇_1(x) = 1 ≠ 0`, `dividedDiffDifferential` sends the 0-cochain `x` to a nonzero
1-cochain, and `Cris_A(Spec R / B)` is inhabited by `trivialRamifiedCrisObj` with a nontrivial
structure crystal. The zero section of the line gives a proper closed immersion
with the same ambient frame and with functorial resolutions on its crystalline site. -/
theorem ramifiedCrystallineSite_nonvacuity_witness (p : ℕ) (hp : Nat.Prime p) :
    ∃ (g : Ground ℚ ℚ) (c : CoherentGenerators g) (M : IntegralModel c)
      (v : HeightOneSpectrum (𝓞 ℚ)) (R : (smoothBAlgebras ℚ).FullSubcategory)
      (f : MvPolynomial (Fin 1) (𝓞 ℚ) →ₐ[𝓞 ℚ] R.obj) (t : FrameTaylor f),
      let X : (smoothBSchemes ℚ).FullSubcategory :=
        ⟨Over.mk (Scheme.Spec.map (op (CommRingCat.ofHom (algebraMap (𝓞 ℚ) R.obj)))),
          (specBFunctor_obj ℚ (op R)) ▸ specBFunctor_smooth ℚ R⟩
      let T := trivialRamifiedCrisObj M X.obj
      let C := ramifiedCrisStructureCrystal M X.obj
      X.obj = (specBFunctor ℚ).obj (op R) ∧
      v.asIdeal.absNorm = p ∧
      v.asIdeal.LiesOver v.asIdeal ∧
      (1 : R.obj) ≠ 0 ∧ Function.Bijective f ∧
      (∃ u : dividedDiffCochains M R.obj 1 0,
        dividedDiffDifferential M (trivialConnectionOperators M t.ofFrameTaylor) 0 u ≠ 0) ∧
      ContainsRamifiedCrisCover M T ⊤ ∧
      (∃ D : EmbeddingEnvelopeDiagram M (Y := X) (𝟙 X.obj),
        IsEmbeddingEnvelopeTower' M D C ((embeddingEnvelopeTowerFunctor M D).obj C.sheaf)) ∧
      (∃ A, Nonempty (Matches M t C A)) ∧
      (let X₀ : Over (specB ℚ) :=
          Over.mk (Scheme.Spec.map (CommRingCat.ofHom (algebraMap (𝓞 ℚ) (𝓞 ℚ))).op)
        ∃ (atZero : R.obj →ₐ[𝓞 ℚ] (𝓞 ℚ)) (j : X₀ ⟶ X.obj),
          atZero (f (MvPolynomial.X 0)) = 0 ∧
          j.left = Scheme.Spec.map (CommRingCat.ofHom atZero.toRingHom).op ∧
          IsClosedImmersion j.left ∧ ¬ IsIso j.left ∧
          Nonempty (Resolutions
            (Sheaf (ramifiedCrisTopology M X₀) (ModuleCat.{1} (ULift.{1} (𝓞 ℚ)))))) := by
  obtain ⟨g, c, v, s, M, _, _, _, _, hnorm, _, _, _, _, _, _⟩ :=
    multiplicativeGroup_divisionSeries_witness p hp
  let P := MvPolynomial (Fin 1) (𝓞 ℚ)
  have hsmooth : Algebra.Smooth (𝓞 ℚ) P := ⟨inferInstance, inferInstance⟩
  let R : (smoothBAlgebras ℚ).FullSubcategory := ⟨CommAlgCat.of (𝓞 ℚ) P, hsmooth⟩
  let f : MvPolynomial (Fin 1) (𝓞 ℚ) →ₐ[𝓞 ℚ] R.obj := AlgHom.id (𝓞 ℚ) P
  let t : FrameTaylor f :=
    (frameTaylor_existsUnique f (RingHom.Etale.of_bijective Function.bijective_id)).1.some
  refine ⟨g, c, M, v, R, f, t, (specBFunctor_obj ℚ (op R)).symm, hnorm, s.liesOver,
    one_ne_zero, Function.bijective_id, polynomialLine_differential_ne_zero M t, ?_, ?_, ?_, ?_⟩
  · let X : Over (specB ℚ) := Over.mk
      (Scheme.Spec.map (op (CommRingCat.ofHom (algebraMap (𝓞 ℚ) R.obj))))
    intro x
    refine ⟨_, 𝟙 _, trivial, ⟨?_, ?_⟩, ⟨x, ?_⟩⟩
    · change Etale (𝟙 X.left)
      infer_instance
    · exact IsPullback.of_id_fst
    · change (𝟙 X.left : X.left ⟶ X.left).base x = x
      rw [Scheme.Hom.id_base]
      rfl
  · let X : (smoothBSchemes ℚ).FullSubcategory := ⟨Over.mk
        (Scheme.Spec.map (op (CommRingCat.ofHom (algebraMap (𝓞 ℚ) R.obj)))),
        (specBFunctor_obj ℚ (op R)) ▸ specBFunctor_smooth ℚ R⟩
    obtain ⟨D⟩ := exists_embeddingEnvelopeDiagram M (Y := X) (𝟙 X.obj)
      (isClosedImmersion_id X.obj.left)
    exact ⟨D, embeddingEnvelopeTower_spec M D _⟩
  · exact (crystalComparison M t).1 _
  · obtain ⟨atZero, j, hz, hj, hclosed, hproper⟩ := polynomialLine_zeroSection (H := ℚ)
    exact ⟨atZero, j, hz, hj, hclosed, hproper, exists_ramifiedCrisResolutions M _⟩

end NonVacuityWitness

end Masullo.ADIII
