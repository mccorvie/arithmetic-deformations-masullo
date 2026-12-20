module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-! Complete §III.4.5.3.1, (III.4.5.3.1), pp. 348–349. The décalage `η_a` of Berthelot--Ogus
and Bhatt--Morrow--Scholze, in the generality of a `Λ`-linear abelian category (so that it
applies to complexes of sheaves of `V`-modules on the small étale site of a formal scheme),
together with the derived operation `Lη_a`.

As in `Masullo.ADII.Hab.decalage` (Part I, §I.3.1.3) the degree-`i` term is written under the
trivialization by `a^i`: it is the subobject `{z ∈ K^i : d z ∈ a K^{i+1}}` of `K^i`, realized as
the pullback of `a • 𝟙 : K^{i+1} ⟶ K^{i+1}` along `d`, and the differential is `z ↦ d z / a`.
The hypothesis that `a • 𝟙` is a monomorphism on every term is the categorical form of the
regularity assumption of (III.4.5.3.1). -/

public section

noncomputable section

namespace Masullo.ADIII

open CategoryTheory Limits

section SheafDecalage

variable {Λ : Type*} [CommRing Λ]
variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [Linear Λ 𝒜]

/-- Paper: Complete §III.4.5.3.1, (III.4.5.3.1), p. 348. The degree-`i` term of `η_a K` under the
trivialization by `a^i`: the pullback of `a • 𝟙 : K^{i+1} ⟶ K^{i+1}` along `d^i`, i.e. the
subobject of cochains `z` with `d z` divisible by `a`, remembering the quotient `d z / a`. -/
@[expose] def decalageCycles (a : Λ) (K : CochainComplex 𝒜 ℤ) (i : ℤ) : 𝒜 :=
  pullback (K.d i (i + 1)) (a • 𝟙 (K.X (i + 1)))

/-- Characterizing equation for `decalageCycles`. -/
theorem decalageCycles_def (a : Λ) (K : CochainComplex 𝒜 ℤ) (i : ℤ) :
    decalageCycles a K i = pullback (K.d i (i + 1)) (a • 𝟙 (K.X (i + 1))) := by rfl

/-- Paper: Complete §III.4.5.3.1, p. 348. The cochain `z` underlying an element of `(η_a K)^i`. -/
@[expose] def decalageι (a : Λ) (K : CochainComplex 𝒜 ℤ) (i : ℤ) :
    decalageCycles a K i ⟶ K.X i :=
  pullback.fst _ _

/-- Paper: Complete §III.4.5.3.1, p. 348. The divided differential `z ↦ d z / a`. -/
@[expose] def decalageDiv (a : Λ) (K : CochainComplex 𝒜 ℤ) (i : ℤ) :
    decalageCycles a K i ⟶ K.X (i + 1) :=
  pullback.snd _ _

/-- Paper: Complete §III.4.5.3.1, p. 348. Characterizing identity `a · (d z / a) = d z`. -/
theorem smul_decalageDiv (a : Λ) (K : CochainComplex 𝒜 ℤ) (i : ℤ) :
    a • decalageDiv a K i = decalageι a K i ≫ K.d i (i + 1) := by
  have h := pullback.condition (f := K.d i (i + 1)) (g := a • 𝟙 (K.X (i + 1)))
  rw [Linear.comp_smul, Category.comp_id] at h
  exact h.symm

/-- The subobject inclusion of `(η_a K)^i` in `K^i` is a monomorphism as soon as `a` is
regular on `K^{i+1}`. -/
instance instMonoDecalageι (a : Λ) (K : CochainComplex 𝒜 ℤ) (i : ℤ)
    [Mono (a • 𝟙 (K.X (i + 1)))] : Mono (decalageι a K i) :=
  pullback.fst_of_mono

/-- Extensionality for maps into `(η_a K)^i`: a map is determined by the underlying cochain
and its divided differential. -/
theorem decalage_hom_ext {a : Λ} {K : CochainComplex 𝒜 ℤ} {i : ℤ} {W : 𝒜}
    {u v : W ⟶ decalageCycles a K i}
    (h₁ : u ≫ decalageι a K i = v ≫ decalageι a K i)
    (h₂ : u ≫ decalageDiv a K i = v ≫ decalageDiv a K i) : u = v :=
  pullback.hom_ext h₁ h₂

section Differential

/-- The divided differential lands in the cocycles: `d (d z / a) = 0`. -/
theorem decalageDiv_comp_d (a : Λ) (K : CochainComplex 𝒜 ℤ) (hK : ∀ i : ℤ, Mono (a • 𝟙 (K.X i))) (i : ℤ) :
    decalageDiv a K i ≫ K.d (i + 1) (i + 1 + 1) = 0 := by
  have hm := hK (i + 1 + 1)
  rw [← cancel_mono (a • 𝟙 (K.X (i + 1 + 1)))]
  rw [Linear.comp_smul, Category.comp_id, zero_comp, ← Linear.smul_comp, smul_decalageDiv,
    Category.assoc, K.d_comp_d, comp_zero]

/-- Paper: Complete §III.4.5.3.1, p. 348. The differential of `η_a K` under the trivialization
by `a^i`: the divided differential `z ↦ d z / a`, which again has differential divisible by `a`
(indeed zero). -/
@[expose] def decalageD (a : Λ) (K : CochainComplex 𝒜 ℤ) (hK : ∀ i : ℤ, Mono (a • 𝟙 (K.X i))) (i : ℤ) : decalageCycles a K i ⟶ decalageCycles a K (i + 1) :=
  pullback.lift (decalageDiv a K i) 0
    (by rw [decalageDiv_comp_d a K hK i, zero_comp])

/-- The underlying cochain of `d z` in `η_a K` is `d z / a`. -/
theorem decalageD_comp_ι (a : Λ) (K : CochainComplex 𝒜 ℤ) (hK : ∀ i : ℤ, Mono (a • 𝟙 (K.X i))) (i : ℤ) :
    decalageD a K hK i ≫ decalageι a K (i + 1) = decalageDiv a K i :=
  pullback.lift_fst _ _ _

/-- The divided differential of `d z` in `η_a K` vanishes. -/
theorem decalageD_comp_div (a : Λ) (K : CochainComplex 𝒜 ℤ) (hK : ∀ i : ℤ, Mono (a • 𝟙 (K.X i))) (i : ℤ) :
    decalageD a K hK i ≫ decalageDiv a K (i + 1) = 0 :=
  pullback.lift_snd _ _ _

/-- The differential of `η_a K` squares to zero. -/
theorem decalageD_comp_decalageD (a : Λ) (K : CochainComplex 𝒜 ℤ) (hK : ∀ i : ℤ, Mono (a • 𝟙 (K.X i))) (i : ℤ) :
    decalageD a K hK i ≫ decalageD a K hK (i + 1) = 0 := by
  apply decalage_hom_ext
  · rw [Category.assoc, decalageD_comp_ι a K hK (i + 1), decalageD_comp_div a K hK i, zero_comp]
  · rw [Category.assoc, decalageD_comp_div a K hK (i + 1), comp_zero, zero_comp]

/-- Paper: Complete §III.4.5.3.1, (III.4.5.3.1), p. 348. The décalage `η_a K` of a complex on
which `a` is regular termwise, written under the trivialization by `a^i`. -/
@[expose] def decalageComplex (a : Λ) (K : CochainComplex 𝒜 ℤ) (hK : ∀ i : ℤ, Mono (a • 𝟙 (K.X i))) : CochainComplex 𝒜 ℤ :=
  CochainComplex.of (fun i ↦ decalageCycles a K i) (fun i ↦ decalageD a K hK i)
    (fun i ↦ decalageD_comp_decalageD a K hK i)

/-- The terms of `η_a K`. -/
theorem decalageComplex_X (a : Λ) (K : CochainComplex 𝒜 ℤ) (hK : ∀ i : ℤ, Mono (a • 𝟙 (K.X i))) (i : ℤ) :
    (decalageComplex a K hK).X i = decalageCycles a K i := by rfl

/-- The differential of `η_a K`. -/
theorem decalageComplex_d (a : Λ) (K : CochainComplex 𝒜 ℤ) (hK : ∀ i : ℤ, Mono (a • 𝟙 (K.X i))) (i : ℤ) :
    (decalageComplex a K hK).d i (i + 1) = decalageD a K hK i := by
  apply CochainComplex.of_d

end Differential

section Functoriality

variable (a : Λ) {K L : CochainComplex 𝒜 ℤ}

/-- Paper: Complete §III.4.5.3.1, p. 348. Degreewise action of `η_a` on a map of complexes. -/
@[expose] def decalageMapCycles (f : K ⟶ L) (i : ℤ) :
    decalageCycles a K i ⟶ decalageCycles a L i :=
  pullback.lift (decalageι a K i ≫ f.f i) (decalageDiv a K i ≫ f.f (i + 1)) (by
    rw [Category.assoc, f.comm i (i + 1), ← Category.assoc, ← smul_decalageDiv,
      Linear.comp_smul, Category.comp_id, Linear.smul_comp])

/-- The cochain underlying `η_a(f) z` is `f z`. -/
theorem decalageMapCycles_comp_ι (f : K ⟶ L) (i : ℤ) :
    decalageMapCycles a f i ≫ decalageι a L i = decalageι a K i ≫ f.f i :=
  pullback.lift_fst _ _ _

/-- The divided differential of `η_a(f) z` is `f (d z / a)`. -/
theorem decalageMapCycles_comp_div (f : K ⟶ L) (i : ℤ) :
    decalageMapCycles a f i ≫ decalageDiv a L i = decalageDiv a K i ≫ f.f (i + 1) :=
  pullback.lift_snd _ _ _

/-- The commutation square of `η_a(f)` with the divided differentials. -/
theorem decalageMap_comm (a : Λ) {K L : CochainComplex 𝒜 ℤ} (hK : ∀ i : ℤ, Mono (a • 𝟙 (K.X i))) (hL : ∀ i : ℤ, Mono (a • 𝟙 (L.X i)))
    (f : K ⟶ L) (i : ℤ) :
    decalageMapCycles a f i ≫ decalageD a L hL i =
      decalageD a K hK i ≫ decalageMapCycles a f (i + 1) := by
  apply decalage_hom_ext
  · rw [Category.assoc, Category.assoc, decalageD_comp_ι a L hL i,
      decalageMapCycles_comp_ι a f (i + 1), ← Category.assoc, decalageD_comp_ι a K hK i,
      decalageMapCycles_comp_div a f i]
  · rw [Category.assoc, Category.assoc, decalageD_comp_div a L hL i, comp_zero,
      decalageMapCycles_comp_div a f (i + 1), ← Category.assoc, decalageD_comp_div a K hK i,
      zero_comp]

/-- Paper: Complete §III.4.5.3.1, p. 348. `η_a` on morphisms of termwise `a`-regular complexes. -/
@[expose] def decalageMap (a : Λ) {K L : CochainComplex 𝒜 ℤ} (hK : ∀ i : ℤ, Mono (a • 𝟙 (K.X i))) (hL : ∀ i : ℤ, Mono (a • 𝟙 (L.X i)))
    (f : K ⟶ L) : decalageComplex a K hK ⟶ decalageComplex a L hL :=
  CochainComplex.ofHom (fun i ↦ decalageMapCycles a f i) (fun i ↦ by
    rw [decalageComplex_d, decalageComplex_d]
    exact (decalageMap_comm a hK hL f i).symm)

/-- The cochains underlying `η_a(f)` in degree `i`. -/
theorem decalageMap_f (a : Λ) {K L : CochainComplex 𝒜 ℤ} (hK : ∀ i : ℤ, Mono (a • 𝟙 (K.X i))) (hL : ∀ i : ℤ, Mono (a • 𝟙 (L.X i)))
    (f : K ⟶ L) (i : ℤ) :
    (decalageMap a hK hL f).f i = decalageMapCycles a f i := by
  rfl

end Functoriality

/-- Paper: Complete §III.4.5.3.1, p. 348. The derived décalage `Lη_a`, recorded as a relation
between objects of the derived category: `L ≃ Lη_a K` when `K` is represented by a termwise
`a`-regular complex `M` and `L` by `η_a M`. As for `Masullo.ADII.Hab.IsLEta` of Part I, derived
functors are unique only up to isomorphism, so the operation is recorded by a relation. -/
def IsLDecalage [HasDerivedCategory 𝒜] (a : Λ) (K L : DerivedCategory 𝒜) : Prop :=
  ∃ (M : CochainComplex 𝒜 ℤ) (hM : ∀ i : ℤ, Mono (a • 𝟙 (M.X i))),
    Nonempty (DerivedCategory.Q.obj M ≅ K) ∧
    Nonempty (DerivedCategory.Q.obj (decalageComplex a M hM) ≅ L)

/-- Characterizing equation for `IsLDecalage`. -/
theorem isLDecalage_def [HasDerivedCategory 𝒜] (a : Λ) (K L : DerivedCategory 𝒜) :
    IsLDecalage a K L ↔
      ∃ (M : CochainComplex 𝒜 ℤ) (hM : ∀ i : ℤ, Mono (a • 𝟙 (M.X i))),
        Nonempty (DerivedCategory.Q.obj M ≅ K) ∧
        Nonempty (DerivedCategory.Q.obj (decalageComplex a M hM) ≅ L) := by rfl

/-- Paper: Complete §III.4.5.3.1, p. 348. A functor `L : D(𝒜) ⥤ D(𝒜)` **computes** `Lη_a` on
termwise `a`-regular cochain models: it comes with isomorphisms
`L (Q K) ≅ Q (η_a K)` for every such model `K`, natural for **all maps of cochain complexes**
`f : K ⟶ K'` between two regular models, `L (Q f) ≫ e K' = e K ≫ Q (η_a f)`. The relation
`IsLDecalage` only records objects; this records the action on the images of cochain maps, which is
what the functorial sheaf comparison of Theorem III.4.5.3.1 uses. -/
def computesEta [HasDerivedCategory 𝒜] (a : Λ) (L : DerivedCategory 𝒜 ⥤ DerivedCategory 𝒜) :
    Prop :=
  ∃ e : ∀ (K : CochainComplex 𝒜 ℤ) (hK : ∀ i : ℤ, Mono (a • 𝟙 (K.X i))),
      L.obj (DerivedCategory.Q.obj K) ≅ DerivedCategory.Q.obj (decalageComplex a K hK),
    ∀ {K K' : CochainComplex 𝒜 ℤ} (h : ∀ i : ℤ, Mono (a • 𝟙 (K.X i)))
      (h' : ∀ i : ℤ, Mono (a • 𝟙 (K'.X i))) (f : K ⟶ K'),
      L.map (DerivedCategory.Q.map f) ≫ (e K' h').hom =
        (e K h).hom ≫ DerivedCategory.Q.map (decalageMap a h h' f)

/-- Characterizing equation for `computesEta`. -/
theorem computesEta_def [HasDerivedCategory 𝒜] (a : Λ) (L : DerivedCategory 𝒜 ⥤ DerivedCategory 𝒜) :
    computesEta a L ↔
      ∃ e : ∀ (K : CochainComplex 𝒜 ℤ) (hK : ∀ i : ℤ, Mono (a • 𝟙 (K.X i))),
          L.obj (DerivedCategory.Q.obj K) ≅ DerivedCategory.Q.obj (decalageComplex a K hK),
        ∀ {K K' : CochainComplex 𝒜 ℤ} (h : ∀ i : ℤ, Mono (a • 𝟙 (K.X i)))
          (h' : ∀ i : ℤ, Mono (a • 𝟙 (K'.X i))) (f : K ⟶ K'),
          L.map (DerivedCategory.Q.map f) ≫ (e K' h').hom =
            (e K h).hom ≫ DerivedCategory.Q.map (decalageMap a h h' f) := by
  rfl

/-- Paper: Complete §III.4.5.3.1, p. 348. `η_a` preserves quasi-isomorphisms between termwise
`a`-regular **nonnegative** complexes, as printed. Only the regularity of `a` on the terms is
assumed, not that `a` is a non-zero-divisor of `Λ`: for `Λ = ℤ × ℤ` acting on `ℤ`-modules through the
first projection, `(2, 0)` is regular on the terms but kills `(0, 1)` in the ring. This is the
preservation of a *given* quasi-isomorphism; the independence of `Lη_a K` of the chosen resolution
is `isLDecalage_unique`. -/
theorem decalageMap_quasiIso (a : Λ) {K L : CochainComplex 𝒜 ℤ}
    [K.IsStrictlyGE 0] [L.IsStrictlyGE 0]
    (hK : ∀ i : ℤ, Mono (a • 𝟙 (K.X i))) (hL : ∀ i : ℤ, Mono (a • 𝟙 (L.X i)))
    (f : K ⟶ L) [QuasiIso f] : QuasiIso (decalageMap a hK hL f) := by sorry

/-- Paper: Complete §III.4.5.3.1, p. 348. `Lη_a` is well defined on isomorphism classes: two
termwise `a`-regular models of the same object give isomorphic `η_a`, for `a` a non-zero-divisor
of `Λ`. The models may be unbounded here, so this is a separate extension of the printed
preservation statement `decalageMap_quasiIso`, which concerns nonnegative complexes; the hypothesis
`ha` belongs to this extension only. -/
theorem isLDecalage_unique [HasDerivedCategory 𝒜] (a : Λ) (ha : IsSMulRegular Λ a)
    {K L L' : DerivedCategory 𝒜}
    (h : IsLDecalage a K L) (h' : IsLDecalage a K L') : Nonempty (L ≅ L') := by sorry

section DcSwpOne

private theorem dcSwp_isIso_decalageι (K : CochainComplex 𝒜 ℤ) (i : ℤ) :
    IsIso (decalageι (1 : Λ) K i) := by
  have : IsIso ((1 : Λ) • 𝟙 (K.X (i + 1))) := by rw [one_smul]; infer_instance
  unfold decalageι
  exact pullback_fst_iso_of_right_iso (K.d i (i + 1)) ((1 : Λ) • 𝟙 (K.X (i + 1)))

end DcSwpOne

/-- Paper: Complete §III.4.5.3.1, p. 348. `η_1 = 1`: the décalage at a unit scalar is the
identity operation. -/
theorem isLDecalage_one [HasDerivedCategory 𝒜] (K : DerivedCategory 𝒜) :
    IsLDecalage (1 : Λ) K K := by
  have hM : ∀ (M : CochainComplex 𝒜 ℤ) (i : ℤ), Mono ((1 : Λ) • 𝟙 (M.X i)) := fun M i => by
    rw [one_smul]; infer_instance
  refine ⟨(DerivedCategory.Q).objPreimage K, hM _, ⟨(DerivedCategory.Q).objObjPreimageIso K⟩, ?_⟩
  refine ⟨DerivedCategory.Q.mapIso ?_ ≪≫ (DerivedCategory.Q).objObjPreimageIso K⟩
  refine HomologicalComplex.Hom.isoOfComponents
    (fun i => @asIso _ _ ((decalageComplex 1 _ (hM _)).X i) _ (decalageι 1 _ i)
      (dcSwp_isIso_decalageι _ i)) ?_
  intro i j hij
  obtain rfl : j = i + 1 := hij.symm
  have h := smul_decalageDiv (1 : Λ) ((DerivedCategory.Q).objPreimage K) i
  rw [one_smul] at h
  rw [decalageComplex_d]
  exact h.symm.trans (decalageD_comp_ι 1 _ (hM _) i).symm

section DcSwpComp

variable (a b : Λ) (K : CochainComplex 𝒜 ℤ)

private theorem dcSwp_key (ha : ∀ i : ℤ, Mono (a • 𝟙 (K.X i))) (hb' : ∀ i : ℤ, Mono (b • 𝟙 ((decalageComplex a K ha).X i))) (i : ℤ) :
    decalageι b (decalageComplex a K ha) i ≫ decalageDiv a K i =
      b • (decalageDiv b (decalageComplex a K ha) i ≫ decalageι a K (i + 1)) := by
  have h := smul_decalageDiv b (decalageComplex a K ha) i
  rw [decalageComplex_d] at h
  calc decalageι b (decalageComplex a K ha) i ≫ decalageDiv a K i
      = decalageι b (decalageComplex a K ha) i ≫ (decalageD a K ha i ≫ decalageι a K (i + 1)) := by
        exact congrArg (fun f => decalageι b (decalageComplex a K ha) i ≫ f)
          (decalageD_comp_ι a K ha i).symm
    _ = (decalageι b (decalageComplex a K ha) i ≫ decalageD a K ha i) ≫ decalageι a K (i + 1) :=
        (Category.assoc _ _ _).symm
    _ = (b • decalageDiv b (decalageComplex a K ha) i) ≫ decalageι a K (i + 1) :=
        congrArg (fun f => f ≫ decalageι a K (i + 1)) h.symm
    _ = _ := Linear.smul_comp _ _ _ _ _ _


private theorem dcSwp_phi_cond (ha : ∀ i : ℤ, Mono (a • 𝟙 (K.X i))) (hab : ∀ i : ℤ, Mono ((a * b) • 𝟙 (K.X i))) (hb' : ∀ i : ℤ, Mono (b • 𝟙 ((decalageComplex a K ha).X i))) (i : ℤ) :
    (decalageι b (decalageComplex a K ha) i ≫ decalageι a K i) ≫ K.d i (i + 1) =
      (decalageDiv b (decalageComplex a K ha) i ≫ decalageι a K (i + 1)) ≫
        ((a * b) • 𝟙 (K.X (i + 1))) := by
  have h1 := smul_decalageDiv a K i
  have h2 := dcSwp_key a b K ha hb' i
  calc (decalageι b (decalageComplex a K ha) i ≫ decalageι a K i) ≫ K.d i (i + 1)
      = decalageι b (decalageComplex a K ha) i ≫ (decalageι a K i ≫ K.d i (i + 1)) :=
        Category.assoc _ _ _
    _ = decalageι b (decalageComplex a K ha) i ≫ (a • decalageDiv a K i) :=
        congrArg (fun f => decalageι b (decalageComplex a K ha) i ≫ f) h1.symm
    _ = a • (decalageι b (decalageComplex a K ha) i ≫ decalageDiv a K i) :=
        Linear.comp_smul _ _ _ _ _ _
    _ = a • (b • (decalageDiv b (decalageComplex a K ha) i ≫ decalageι a K (i + 1))) :=
        congrArg (fun f => a • f) h2
    _ = _ := by
        rw [smul_smul, Linear.comp_smul, Category.comp_id]


private theorem dcSwp_comp_smul_id {X Y : 𝒜} (f : X ⟶ Y) (r : Λ) : f ≫ (r • 𝟙 Y) = r • f := by
  rw [Linear.comp_smul, Category.comp_id]

private def dcSwp_phi (ha : ∀ i : ℤ, Mono (a • 𝟙 (K.X i))) (hab : ∀ i : ℤ, Mono ((a * b) • 𝟙 (K.X i))) (hb' : ∀ i : ℤ, Mono (b • 𝟙 ((decalageComplex a K ha).X i))) (i : ℤ) :
    decalageCycles b (decalageComplex a K ha) i ⟶ decalageCycles (a * b) K i :=
  pullback.lift (decalageι b (decalageComplex a K ha) i ≫ decalageι a K i)
    (decalageDiv b (decalageComplex a K ha) i ≫ decalageι a K (i + 1))
    (dcSwp_phi_cond a b K ha hab hb' i)

private theorem dcSwp_phi_ι (ha : ∀ i : ℤ, Mono (a • 𝟙 (K.X i))) (hab : ∀ i : ℤ, Mono ((a * b) • 𝟙 (K.X i))) (hb' : ∀ i : ℤ, Mono (b • 𝟙 ((decalageComplex a K ha).X i))) (i : ℤ) :
    dcSwp_phi a b K ha hab hb' i ≫ decalageι (a * b) K i =
      decalageι b (decalageComplex a K ha) i ≫ decalageι a K i :=
  pullback.lift_fst _ _ _

private theorem dcSwp_phi_div (ha : ∀ i : ℤ, Mono (a • 𝟙 (K.X i))) (hab : ∀ i : ℤ, Mono ((a * b) • 𝟙 (K.X i))) (hb' : ∀ i : ℤ, Mono (b • 𝟙 ((decalageComplex a K ha).X i))) (i : ℤ) :
    dcSwp_phi a b K ha hab hb' i ≫ decalageDiv (a * b) K i =
      decalageDiv b (decalageComplex a K ha) i ≫ decalageι a K (i + 1) :=
  pullback.lift_snd _ _ _

private def dcSwp_u1 (i : ℤ) : decalageCycles (a * b) K i ⟶ decalageCycles a K i :=
  pullback.lift (decalageι (a * b) K i) (b • decalageDiv (a * b) K i) (by
    have h := smul_decalageDiv (a * b) K i
    rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, mul_comm b a]
    exact h.symm)

private theorem dcSwp_u1_ι (i : ℤ) :
    dcSwp_u1 a b K i ≫ decalageι a K i = decalageι (a * b) K i :=
  pullback.lift_fst _ _ _

private theorem dcSwp_u1_div (i : ℤ) :
    dcSwp_u1 a b K i ≫ decalageDiv a K i = b • decalageDiv (a * b) K i :=
  pullback.lift_snd _ _ _

private def dcSwp_u2 (hab : ∀ i : ℤ, Mono ((a * b) • 𝟙 (K.X i))) (i : ℤ) : decalageCycles (a * b) K i ⟶ decalageCycles a K (i + 1) :=
  pullback.lift (decalageDiv (a * b) K i) 0 (by
    rw [decalageDiv_comp_d (a * b) K hab i, zero_comp])


private theorem dcSwp_u2_ι (hab : ∀ i : ℤ, Mono ((a * b) • 𝟙 (K.X i))) (i : ℤ) :
    dcSwp_u2 a b K hab i ≫ decalageι a K (i + 1) = decalageDiv (a * b) K i :=
  pullback.lift_fst _ _ _

private theorem dcSwp_u2_div (hab : ∀ i : ℤ, Mono ((a * b) • 𝟙 (K.X i))) (i : ℤ) :
    dcSwp_u2 a b K hab i ≫ decalageDiv a K (i + 1) = 0 :=
  pullback.lift_snd _ _ _

private theorem dcSwp_psi_cond (ha : ∀ i : ℤ, Mono (a • 𝟙 (K.X i))) (hab : ∀ i : ℤ, Mono ((a * b) • 𝟙 (K.X i))) (i : ℤ) :
    dcSwp_u1 a b K i ≫ (decalageComplex a K ha).d i (i + 1) =
      dcSwp_u2 a b K hab i ≫ (b • 𝟙 ((decalageComplex a K ha).X (i + 1))) := by
  have e := decalageComplex_d a K ha i
  refine (congrArg (fun f => dcSwp_u1 a b K i ≫ f) e).trans ?_
  apply decalage_hom_ext
  · calc (dcSwp_u1 a b K i ≫ decalageD a K ha i) ≫ decalageι a K (i + 1)
        = dcSwp_u1 a b K i ≫ (decalageD a K ha i ≫ decalageι a K (i + 1)) := Category.assoc _ _ _
      _ = dcSwp_u1 a b K i ≫ decalageDiv a K i :=
          congrArg (fun f => dcSwp_u1 a b K i ≫ f) (decalageD_comp_ι a K ha i)
      _ = b • decalageDiv (a * b) K i := dcSwp_u1_div a b K i
      _ = b • (dcSwp_u2 a b K hab i ≫ decalageι a K (i + 1)) :=
          congrArg (fun f => b • f) (dcSwp_u2_ι a b K hab i).symm
      _ = (b • dcSwp_u2 a b K hab i) ≫ decalageι a K (i + 1) :=
          (Linear.smul_comp _ _ _ _ _ _).symm
      _ = _ := congrArg (fun f => f ≫ decalageι a K (i + 1))
          (dcSwp_comp_smul_id (dcSwp_u2 a b K hab i) b).symm
  · calc (dcSwp_u1 a b K i ≫ decalageD a K ha i) ≫ decalageDiv a K (i + 1)
        = dcSwp_u1 a b K i ≫ (decalageD a K ha i ≫ decalageDiv a K (i + 1)) := Category.assoc _ _ _
      _ = 0 := by
          rw [congrArg (fun f => dcSwp_u1 a b K i ≫ f) (decalageD_comp_div a K ha i), comp_zero]
      _ = (b • dcSwp_u2 a b K hab i) ≫ decalageDiv a K (i + 1) := by
          rw [Linear.smul_comp, dcSwp_u2_div, smul_zero]
      _ = _ := congrArg (fun f => f ≫ decalageDiv a K (i + 1))
          (dcSwp_comp_smul_id (dcSwp_u2 a b K hab i) b).symm


private def dcSwp_psi (ha : ∀ i : ℤ, Mono (a • 𝟙 (K.X i))) (hab : ∀ i : ℤ, Mono ((a * b) • 𝟙 (K.X i))) (i : ℤ) :
    decalageCycles (a * b) K i ⟶ decalageCycles b (decalageComplex a K ha) i :=
  pullback.lift (dcSwp_u1 a b K i) (dcSwp_u2 a b K hab i) (dcSwp_psi_cond a b K ha hab i)

private theorem dcSwp_psi_ι (ha : ∀ i : ℤ, Mono (a • 𝟙 (K.X i))) (hab : ∀ i : ℤ, Mono ((a * b) • 𝟙 (K.X i))) (i : ℤ) :
    dcSwp_psi a b K ha hab i ≫ decalageι b (decalageComplex a K ha) i = dcSwp_u1 a b K i :=
  pullback.lift_fst _ _ _

private theorem dcSwp_psi_div (ha : ∀ i : ℤ, Mono (a • 𝟙 (K.X i))) (hab : ∀ i : ℤ, Mono ((a * b) • 𝟙 (K.X i))) (i : ℤ) :
    dcSwp_psi a b K ha hab i ≫ decalageDiv b (decalageComplex a K ha) i = dcSwp_u2 a b K hab i :=
  pullback.lift_snd _ _ _

private theorem dcSwp_div_div (ha : ∀ i : ℤ, Mono (a • 𝟙 (K.X i))) (hab : ∀ i : ℤ, Mono ((a * b) • 𝟙 (K.X i))) (hb' : ∀ i : ℤ, Mono (b • 𝟙 ((decalageComplex a K ha).X i))) (i : ℤ) :
    decalageDiv b (decalageComplex a K ha) i ≫ decalageDiv a K (i + 1) = 0 := by
  have hm := hab (i + 1 + 1)
  rw [← cancel_mono ((a * b) • 𝟙 (K.X (i + 1 + 1)))]
  have h1 := smul_decalageDiv a K (i + 1)
  have h2 := dcSwp_key a b K ha hb' i
  have h3 := decalageDiv_comp_d a K ha i
  calc (decalageDiv b (decalageComplex a K ha) i ≫ decalageDiv a K (i + 1)) ≫
        ((a * b) • 𝟙 (K.X (i + 1 + 1)))
      = (a * b) • (decalageDiv b (decalageComplex a K ha) i ≫ decalageDiv a K (i + 1)) :=
        dcSwp_comp_smul_id _ _
    _ = b • (a • (decalageDiv b (decalageComplex a K ha) i ≫ decalageDiv a K (i + 1))) := by
        rw [smul_smul, mul_comm]
    _ = b • (decalageDiv b (decalageComplex a K ha) i ≫ (a • decalageDiv a K (i + 1))) :=
        congrArg (fun f => b • f) (Linear.comp_smul _ _ _ _ _ _).symm
    _ = b • (decalageDiv b (decalageComplex a K ha) i ≫
          (decalageι a K (i + 1) ≫ K.d (i + 1) (i + 1 + 1))) :=
        congrArg (fun f => b • (decalageDiv b (decalageComplex a K ha) i ≫ f)) h1
    _ = b • ((decalageDiv b (decalageComplex a K ha) i ≫ decalageι a K (i + 1)) ≫
          K.d (i + 1) (i + 1 + 1)) := congrArg (fun f => b • f) (Category.assoc _ _ _).symm
    _ = (b • (decalageDiv b (decalageComplex a K ha) i ≫ decalageι a K (i + 1))) ≫
          K.d (i + 1) (i + 1 + 1) := (Linear.smul_comp _ _ _ _ _ _).symm
    _ = (decalageι b (decalageComplex a K ha) i ≫ decalageDiv a K i) ≫ K.d (i + 1) (i + 1 + 1) :=
        congrArg (fun f => f ≫ K.d (i + 1) (i + 1 + 1)) h2.symm
    _ = decalageι b (decalageComplex a K ha) i ≫
          (decalageDiv a K i ≫ K.d (i + 1) (i + 1 + 1)) := Category.assoc _ _ _
    _ = decalageι b (decalageComplex a K ha) i ≫ 0 :=
        congrArg (fun f => decalageι b (decalageComplex a K ha) i ≫ f) h3
    _ = 0 ≫ ((a * b) • 𝟙 (K.X (i + 1 + 1))) := by rw [comp_zero, zero_comp]

private theorem dcSwp_psi_phi (ha : ∀ i : ℤ, Mono (a • 𝟙 (K.X i))) (hab : ∀ i : ℤ, Mono ((a * b) • 𝟙 (K.X i))) (hb' : ∀ i : ℤ, Mono (b • 𝟙 ((decalageComplex a K ha).X i))) (i : ℤ) :
    dcSwp_psi a b K ha hab i ≫ dcSwp_phi a b K ha hab hb' i = 𝟙 _ := by
  apply decalage_hom_ext
  · calc (dcSwp_psi a b K ha hab i ≫ dcSwp_phi a b K ha hab hb' i) ≫ decalageι (a * b) K i
        = dcSwp_psi a b K ha hab i ≫ (dcSwp_phi a b K ha hab hb' i ≫ decalageι (a * b) K i) :=
          Category.assoc _ _ _
      _ = dcSwp_psi a b K ha hab i ≫
            (decalageι b (decalageComplex a K ha) i ≫ decalageι a K i) :=
          congrArg (fun f => dcSwp_psi a b K ha hab i ≫ f) (dcSwp_phi_ι a b K ha hab hb' i)
      _ = (dcSwp_psi a b K ha hab i ≫ decalageι b (decalageComplex a K ha) i) ≫
            decalageι a K i := (Category.assoc _ _ _).symm
      _ = dcSwp_u1 a b K i ≫ decalageι a K i :=
          congrArg (fun f => f ≫ decalageι a K i) (dcSwp_psi_ι a b K ha hab i)
      _ = decalageι (a * b) K i := dcSwp_u1_ι a b K i
      _ = 𝟙 _ ≫ decalageι (a * b) K i := (Category.id_comp _).symm
  · calc (dcSwp_psi a b K ha hab i ≫ dcSwp_phi a b K ha hab hb' i) ≫ decalageDiv (a * b) K i
        = dcSwp_psi a b K ha hab i ≫ (dcSwp_phi a b K ha hab hb' i ≫ decalageDiv (a * b) K i) :=
          Category.assoc _ _ _
      _ = dcSwp_psi a b K ha hab i ≫
            (decalageDiv b (decalageComplex a K ha) i ≫ decalageι a K (i + 1)) :=
          congrArg (fun f => dcSwp_psi a b K ha hab i ≫ f) (dcSwp_phi_div a b K ha hab hb' i)
      _ = (dcSwp_psi a b K ha hab i ≫ decalageDiv b (decalageComplex a K ha) i) ≫
            decalageι a K (i + 1) := (Category.assoc _ _ _).symm
      _ = dcSwp_u2 a b K hab i ≫ decalageι a K (i + 1) :=
          congrArg (fun f => f ≫ decalageι a K (i + 1)) (dcSwp_psi_div a b K ha hab i)
      _ = decalageDiv (a * b) K i := dcSwp_u2_ι a b K hab i
      _ = 𝟙 _ ≫ decalageDiv (a * b) K i := (Category.id_comp _).symm


private theorem dcSwp_phi_u1 (ha : ∀ i : ℤ, Mono (a • 𝟙 (K.X i))) (hab : ∀ i : ℤ, Mono ((a * b) • 𝟙 (K.X i))) (hb' : ∀ i : ℤ, Mono (b • 𝟙 ((decalageComplex a K ha).X i))) (i : ℤ) :
    dcSwp_phi a b K ha hab hb' i ≫ dcSwp_u1 a b K i =
      decalageι b (decalageComplex a K ha) i := by
  refine decalage_hom_ext (a := a) (K := K) (i := i) ?_ ?_
  · calc (dcSwp_phi a b K ha hab hb' i ≫ dcSwp_u1 a b K i) ≫ decalageι a K i
        = dcSwp_phi a b K ha hab hb' i ≫ (dcSwp_u1 a b K i ≫ decalageι a K i) :=
          Category.assoc _ _ _
      _ = dcSwp_phi a b K ha hab hb' i ≫ decalageι (a * b) K i :=
          congrArg (fun f => dcSwp_phi a b K ha hab hb' i ≫ f) (dcSwp_u1_ι a b K i)
      _ = decalageι b (decalageComplex a K ha) i ≫ decalageι a K i :=
          dcSwp_phi_ι a b K ha hab hb' i
  · calc (dcSwp_phi a b K ha hab hb' i ≫ dcSwp_u1 a b K i) ≫ decalageDiv a K i
        = dcSwp_phi a b K ha hab hb' i ≫ (dcSwp_u1 a b K i ≫ decalageDiv a K i) :=
          Category.assoc _ _ _
      _ = dcSwp_phi a b K ha hab hb' i ≫ (b • decalageDiv (a * b) K i) :=
          congrArg (fun f => dcSwp_phi a b K ha hab hb' i ≫ f) (dcSwp_u1_div a b K i)
      _ = b • (dcSwp_phi a b K ha hab hb' i ≫ decalageDiv (a * b) K i) :=
          Linear.comp_smul _ _ _ _ _ _
      _ = b • (decalageDiv b (decalageComplex a K ha) i ≫ decalageι a K (i + 1)) :=
          congrArg (fun f => b • f) (dcSwp_phi_div a b K ha hab hb' i)
      _ = _ := (dcSwp_key a b K ha hb' i).symm

private theorem dcSwp_phi_u2 (ha : ∀ i : ℤ, Mono (a • 𝟙 (K.X i))) (hab : ∀ i : ℤ, Mono ((a * b) • 𝟙 (K.X i))) (hb' : ∀ i : ℤ, Mono (b • 𝟙 ((decalageComplex a K ha).X i))) (i : ℤ) :
    dcSwp_phi a b K ha hab hb' i ≫ dcSwp_u2 a b K hab i =
      decalageDiv b (decalageComplex a K ha) i := by
  refine decalage_hom_ext (a := a) (K := K) (i := i + 1) ?_ ?_
  · calc (dcSwp_phi a b K ha hab hb' i ≫ dcSwp_u2 a b K hab i) ≫ decalageι a K (i + 1)
        = dcSwp_phi a b K ha hab hb' i ≫ (dcSwp_u2 a b K hab i ≫ decalageι a K (i + 1)) :=
          Category.assoc _ _ _
      _ = dcSwp_phi a b K ha hab hb' i ≫ decalageDiv (a * b) K i :=
          congrArg (fun f => dcSwp_phi a b K ha hab hb' i ≫ f) (dcSwp_u2_ι a b K hab i)
      _ = decalageDiv b (decalageComplex a K ha) i ≫ decalageι a K (i + 1) :=
          dcSwp_phi_div a b K ha hab hb' i
  · calc (dcSwp_phi a b K ha hab hb' i ≫ dcSwp_u2 a b K hab i) ≫ decalageDiv a K (i + 1)
        = dcSwp_phi a b K ha hab hb' i ≫ (dcSwp_u2 a b K hab i ≫ decalageDiv a K (i + 1)) :=
          Category.assoc _ _ _
      _ = dcSwp_phi a b K ha hab hb' i ≫ 0 :=
          congrArg (fun f => dcSwp_phi a b K ha hab hb' i ≫ f) (dcSwp_u2_div a b K hab i)
      _ = 0 := comp_zero
      _ = _ := (dcSwp_div_div a b K ha hab hb' i).symm

private theorem dcSwp_phi_psi (ha : ∀ i : ℤ, Mono (a • 𝟙 (K.X i))) (hab : ∀ i : ℤ, Mono ((a * b) • 𝟙 (K.X i))) (hb' : ∀ i : ℤ, Mono (b • 𝟙 ((decalageComplex a K ha).X i))) (i : ℤ) :
    dcSwp_phi a b K ha hab hb' i ≫ dcSwp_psi a b K ha hab i = 𝟙 _ := by
  apply decalage_hom_ext
  · exact ((Category.assoc _ _ _).trans
      (congrArg (fun f => dcSwp_phi a b K ha hab hb' i ≫ f) (dcSwp_psi_ι a b K ha hab i))).trans
      ((dcSwp_phi_u1 a b K ha hab hb' i).trans (Category.id_comp _).symm)
  · exact ((Category.assoc _ _ _).trans
      (congrArg (fun f => dcSwp_phi a b K ha hab hb' i ≫ f) (dcSwp_psi_div a b K ha hab i))).trans
      ((dcSwp_phi_u2 a b K ha hab hb' i).trans (Category.id_comp _).symm)


private theorem dcSwp_phi_comm (ha : ∀ i : ℤ, Mono (a • 𝟙 (K.X i))) (hab : ∀ i : ℤ, Mono ((a * b) • 𝟙 (K.X i))) (hb' : ∀ i : ℤ, Mono (b • 𝟙 ((decalageComplex a K ha).X i))) (i : ℤ) :
    (decalageComplex b (decalageComplex a K ha) hb').d i (i + 1) ≫
        dcSwp_phi a b K ha hab hb' (i + 1) =
      dcSwp_phi a b K ha hab hb' i ≫ (decalageComplex (a * b) K hab).d i (i + 1) := by
  rw [decalageComplex_d, decalageComplex_d]
  apply decalage_hom_ext
  · -- underlying cochains
    have e1 : decalageD b (decalageComplex a K ha) hb' i ≫
        decalageι b (decalageComplex a K ha) (i + 1) =
        decalageDiv b (decalageComplex a K ha) i := decalageD_comp_ι b _ hb' i
    have e2 := decalageD_comp_ι (a * b) K hab i
    calc (decalageD b (decalageComplex a K ha) hb' i ≫ dcSwp_phi a b K ha hab hb' (i + 1)) ≫
          decalageι (a * b) K (i + 1)
        = decalageD b (decalageComplex a K ha) hb' i ≫
          (dcSwp_phi a b K ha hab hb' (i + 1) ≫ decalageι (a * b) K (i + 1)) :=
          Category.assoc _ _ _
      _ = decalageD b (decalageComplex a K ha) hb' i ≫
          (decalageι b (decalageComplex a K ha) (i + 1) ≫ decalageι a K (i + 1)) :=
          congrArg (fun f => decalageD b (decalageComplex a K ha) hb' i ≫ f)
            (dcSwp_phi_ι a b K ha hab hb' (i + 1))
      _ = (decalageD b (decalageComplex a K ha) hb' i ≫
          decalageι b (decalageComplex a K ha) (i + 1)) ≫ decalageι a K (i + 1) :=
          (Category.assoc _ _ _).symm
      _ = decalageDiv b (decalageComplex a K ha) i ≫ decalageι a K (i + 1) :=
          congrArg (fun f => f ≫ decalageι a K (i + 1)) e1
      _ = dcSwp_phi a b K ha hab hb' i ≫ decalageDiv (a * b) K i :=
          (dcSwp_phi_div a b K ha hab hb' i).symm
      _ = dcSwp_phi a b K ha hab hb' i ≫ (decalageD (a * b) K hab i ≫
          decalageι (a * b) K (i + 1)) :=
          congrArg (fun f => dcSwp_phi a b K ha hab hb' i ≫ f) e2.symm
      _ = _ := (Category.assoc _ _ _).symm
  · have e1 := decalageD_comp_div b (decalageComplex a K ha) hb' i
    have e2 := decalageD_comp_div (a * b) K hab i
    calc (decalageD b (decalageComplex a K ha) hb' i ≫ dcSwp_phi a b K ha hab hb' (i + 1)) ≫
          decalageDiv (a * b) K (i + 1)
        = decalageD b (decalageComplex a K ha) hb' i ≫
          (dcSwp_phi a b K ha hab hb' (i + 1) ≫ decalageDiv (a * b) K (i + 1)) :=
          Category.assoc _ _ _
      _ = decalageD b (decalageComplex a K ha) hb' i ≫
          (decalageDiv b (decalageComplex a K ha) (i + 1) ≫ decalageι a K (i + 1 + 1)) :=
          congrArg (fun f => decalageD b (decalageComplex a K ha) hb' i ≫ f)
            (dcSwp_phi_div a b K ha hab hb' (i + 1))
      _ = (decalageD b (decalageComplex a K ha) hb' i ≫
          decalageDiv b (decalageComplex a K ha) (i + 1)) ≫ decalageι a K (i + 1 + 1) :=
          (Category.assoc _ _ _).symm
      _ = 0 ≫ decalageι a K (i + 1 + 1) :=
          congrArg (fun f => f ≫ decalageι a K (i + 1 + 1)) e1
      _ = 0 := zero_comp
      _ = dcSwp_phi a b K ha hab hb' i ≫ 0 := comp_zero.symm
      _ = dcSwp_phi a b K ha hab hb' i ≫ (decalageD (a * b) K hab i ≫
          decalageDiv (a * b) K (i + 1)) :=
          congrArg (fun f => dcSwp_phi a b K ha hab hb' i ≫ f) e2.symm
      _ = _ := (Category.assoc _ _ _).symm

end DcSwpComp

/-- Paper: Complete §III.4.5.3.1, (III.4.5.3.1), p. 348. `η_b η_a = η_{ab}` on a **single common
regular model**: if `a`, `a b` are regular on every term of `K` and `b` is regular on every term
of `η_a K`, then `η_b (η_a K) ≅ η_{ab} K`. The three regularity hypotheses are the termwise
regularity of the printed (III.4.5.3.1); the composition law is not true on the level of
independent models (for `K = [ℤ →² ℤ]`, `a = 2`, `b = 0` the zero complex represents `Lη_a K` and
is `b`-regular, while `H¹(K) = ℤ/2`). -/
theorem decalageComplex_comp_iso (a b : Λ) (K : CochainComplex 𝒜 ℤ)
    (ha : ∀ i : ℤ, Mono (a • 𝟙 (K.X i))) (hab : ∀ i : ℤ, Mono ((a * b) • 𝟙 (K.X i)))
    (hb' : ∀ i : ℤ, Mono (b • 𝟙 ((decalageComplex a K ha).X i))) :
    Nonempty (decalageComplex b (decalageComplex a K ha) hb' ≅ decalageComplex (a * b) K hab) :=
  ⟨HomologicalComplex.Hom.isoOfComponents
    (fun i => ⟨dcSwp_phi a b K ha hab hb' i, dcSwp_psi a b K ha hab i,
      dcSwp_phi_psi a b K ha hab hb' i, dcSwp_psi_phi a b K ha hab hb' i⟩)
    (fun i j hij => by
      obtain rfl : j = i + 1 := hij.symm
      exact (dcSwp_phi_comm a b K ha hab hb' i).symm)⟩

/-- Paper: Complete §III.4.5.3.1, p. 348. `η_b η_a = η_{ab}` for the derived décalage, when a
common regular model exists: if `M` represents `K`, is `a`- and `a b`-regular termwise, and `η_a M`
is `b`-regular termwise, then `P ≃ η_b η_a M` witnesses `P ≃ Lη_{ab} K`. For the printed
applications one takes nonnegative torsion-free complexes over `V`. -/
theorem isLDecalage_mul [HasDerivedCategory 𝒜] (a b : Λ) {K P : DerivedCategory 𝒜}
    (M : CochainComplex 𝒜 ℤ) (ha : ∀ i : ℤ, Mono (a • 𝟙 (M.X i)))
    (hab : ∀ i : ℤ, Mono ((a * b) • 𝟙 (M.X i)))
    (hb' : ∀ i : ℤ, Mono (b • 𝟙 ((decalageComplex a M ha).X i)))
    (hK : Nonempty (DerivedCategory.Q.obj M ≅ K))
    (hP : Nonempty (DerivedCategory.Q.obj (decalageComplex b (decalageComplex a M ha) hb') ≅ P)) :
    IsLDecalage (a * b) K P := by
  obtain ⟨e⟩ := decalageComplex_comp_iso a b M ha hab hb'
  exact ⟨M, hab, hK, ⟨(DerivedCategory.Q.mapIso e.symm) ≪≫ hP.some⟩⟩

/-- Paper: Complete §III.4.5.3.1, p. 348 (`[BO, §8]`, `[BMS1, Lemma 6.4]`). The cohomology of
`η_a K` in degree `i` is the quotient `H^i(K)/H^i(K)[a]` (under the trivialization by `a^i`).
This is the quotient formula only. The length rule "a cyclic group of length `t` becomes one of
length `max(t - b, 0)`" needs a uniformizer `ϖ` and is a statement about the valuation of `a`: for
`a = ϖ^b` over a DVR it turns `V/ϖ^t` into `V/ϖ^{max(t-b,0)}`; for `a = ϖ²` (`b = 2`) the length
`3` becomes `1`, not `2`.
Proof reference: Bhatt--Morrow--Scholze, *Integral p-adic Hodge theory*, Lemma 6.4. -/
theorem decalage_cohomology_quotient [HasDerivedCategory 𝒜] (a : Λ) (K : DerivedCategory 𝒜)
    (L : DerivedCategory 𝒜) (h : IsLDecalage a K L) (i : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor 𝒜 i).obj L ≅
      cokernel (kernel.ι (a • 𝟙 ((DerivedCategory.homologyFunctor 𝒜 i).obj K)))) := by
  sorry

end SheafDecalage


/-! ### Joint non-vacuity witness for `η`, `decalageMap` and `IsLDecalage` -/

section DecalageWitness

attribute [local instance] HasDerivedCategory.standard

/-- The ℕ-indexed complex `ℤ →⁴ ℤ → 0 → ⋯` in degrees `0, 1`. -/
@[expose] def quadrupleComplexNat : CochainComplex (ModuleCat.{0} ℤ) ℕ :=
  CochainComplex.of
    (fun n : ℕ ↦ match n with
      | 0 => ModuleCat.of ℤ ℤ
      | 1 => ModuleCat.of ℤ ℤ
      | _ + 2 => ModuleCat.of ℤ PUnit)
    (fun n ↦ match n with
      | 0 => ModuleCat.ofHom ((4 : ℤ) • LinearMap.id)
      | _ + 1 => 0)
    (fun n ↦ match n with
      | 0 => comp_zero
      | _ + 1 => zero_comp)

/-- Paper: Complete §III.4.5.3.1, p. 348. The complex `K = [ℤ →⁴ ℤ]` in degrees `0, 1`
(`H⁰ = 0`, `H¹ = ℤ/4`), as a `ℤ`-indexed complex of abelian groups. -/
@[expose] def quadrupleComplex : CochainComplex (ModuleCat.{0} ℤ) ℤ :=
  (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} ℤ)).obj quadrupleComplexNat

/-- Characterizing equation for `quadrupleComplex`. -/
theorem quadrupleComplex_def :
    quadrupleComplex =
      (ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} ℤ)).obj quadrupleComplexNat := by
  rfl

/-- Paper: Complete §III.4.5.3.1, (III.4.5.3.1), p. 348. Joint witness for `η`, `decalageMap` and
`IsLDecalage`: for `K = [ℤ →⁴ ℤ]`, `a = 2` and `f = 3 • 𝟙 K`, `K` is termwise `2`-regular,
`Q K` is related to `Q(η_2 K)` by `IsLDecalage 2`, and `Lη_2(f)` is nonzero (`H¹` goes from `ℤ/4`
to `ℤ/2` and the induced endomorphism of `H¹(η_2 K) = ℤ/2` is multiplication by `3`, nonzero). -/
theorem decalage_witness :
    ∃ hK : ∀ i : ℤ, Mono ((2 : ℤ) • 𝟙 (quadrupleComplex.X i)),
      IsLDecalage (2 : ℤ) (DerivedCategory.Q.obj quadrupleComplex)
        (DerivedCategory.Q.obj (decalageComplex (2 : ℤ) quadrupleComplex hK)) ∧
      DerivedCategory.Q.map
        (decalageMap (2 : ℤ) hK hK ((3 : ℤ) • 𝟙 quadrupleComplex)) ≠ 0 := by
  sorry

/-- Paper: Complete §III.4.5.3.1, p. 348. Functor witness for `computesEta`: over `ℤ` there is a
functor computing `Lη_2` on cochain maps, and its value on `3 • 𝟙` of `K = [ℤ →⁴ ℤ]` is nonzero
(multiplication by `3` on `H¹(η_2 K) = ℤ/2`). -/
theorem etaWitness :
    ∃ L : DerivedCategory (ModuleCat.{0} ℤ) ⥤ DerivedCategory (ModuleCat.{0} ℤ),
      computesEta (2 : ℤ) L ∧
      L.map (DerivedCategory.Q.map ((3 : ℤ) • 𝟙 quadrupleComplex)) ≠ 0 := by
  sorry

end DecalageWitness

end Masullo.ADIII
