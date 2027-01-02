module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.TwistedAffineDescent_Limit
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-!
# Derived limits and the cofibre of a scalar

Complete, Theorem II.3.8.2.1, display (II.3.8.2.3), p. 208.

Let `S = R / (d)` with `d` a nonzerodivisor. The derived extension of scalars along `R → S` is the
cofibre of `d`, so it commutes with derived limits over any index category. We prove the form of
this statement which keeps track of the maps. For a map of complexes `c` killed by `d`, let
`coneDesc` be the map from the mapping cone of `d` induced by `c`. If `u : K ⟶ lim M` and
`v : N ⟶ lim L` compute derived limits, and `f : K ⟶ N` lies over `c : M ⟶ L`, then `coneDesc f` is
a quasi-isomorphism as soon as `coneDesc c` is one (`coneDesc_quasiIso`). The square is a strict
square of complexes, so no choice of a map in the derived category enters.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.ProjectionDescent

open CategoryTheory CategoryTheory.Limits CochainComplex CochainComplex.HomComplex
open Masullo.Foundations.PrismaticSite Masullo.Foundations.PrismaticSite.SectionModels
open Masullo.Roos

universe u

local notation "emb" => ComplexShape.embeddingUpNat
local notation:max "mc" F:arg => CategoryTheory.Functor.mapHomologicalComplex F (ComplexShape.up ℕ)
local notation:max "mz" F:arg => CategoryTheory.Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

section Cone

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]

/-- The map from the mapping cone of an endomorphism `δ` induced by a map killed by `δ`. -/
@[expose] def coneDesc {K L : CochainComplex C ℤ} (δ : K ⟶ K) (c : K ⟶ L) (h : δ ≫ c = 0) :
    mappingCone δ ⟶ L :=
  mappingCone.desc δ 0 c (by rw [δ_zero, h, Cochain.ofHom_zero])

/-- Two maps from a mapping cone agree if they agree on the two pieces. -/
private theorem cone_ext {K M L : CochainComplex C ℤ} {δ : K ⟶ M} {a b : mappingCone δ ⟶ L}
    (h₁ : ∀ p q : ℤ, ∀ h : p + (-1) = q, (mappingCone.inl δ).v p q h ≫ a.f q =
      (mappingCone.inl δ).v p q h ≫ b.f q)
    (h₂ : mappingCone.inr δ ≫ a = mappingCone.inr δ ≫ b) : a = b := by
  ext n
  rw [mappingCone.ext_from_iff δ (n + 1) n rfl]
  exact ⟨h₁ _ _ _, HomologicalComplex.congr_hom h₂ n⟩

private theorem inl_coneDesc {K L : CochainComplex C ℤ} (δ : K ⟶ K) (c : K ⟶ L) (h : δ ≫ c = 0)
    (p q : ℤ) (hp : p + (-1) = q) : (mappingCone.inl δ).v p q hp ≫ (coneDesc δ c h).f q = 0 :=
  (mappingCone.inl_v_desc_f _ _ _ _ p q hp).trans (Cochain.zero_v _ _ _)

private theorem inr_coneDesc {K L : CochainComplex C ℤ} (δ : K ⟶ K) (c : K ⟶ L) (h : δ ≫ c = 0) :
    mappingCone.inr δ ≫ coneDesc δ c h = c :=
  mappingCone.inr_desc _ _ _ _

/-- Postcomposition with a map of complexes. -/
theorem coneDesc_comp {K L L' : CochainComplex C ℤ} (δ : K ⟶ K) (c : K ⟶ L) (h : δ ≫ c = 0)
    (e : L ⟶ L') : coneDesc δ c h ≫ e = coneDesc δ (c ≫ e) (by rw [reassoc_of% h, zero_comp]) := by
  refine cone_ext (fun p q hp => ?_) ?_
  · rw [HomologicalComplex.comp_f, ← Category.assoc, inl_coneDesc, inl_coneDesc, zero_comp]
  · rw [← Category.assoc, inr_coneDesc, inr_coneDesc]

/-- The cofibre of the first map of a short exact sequence is the third term. -/
theorem coneDesc_exact {K L : CochainComplex C ℤ} (δ : K ⟶ K) (c : K ⟶ L) (h : δ ≫ c = 0)
    (hS : (ShortComplex.mk δ c h).ShortExact) : QuasiIso (coneDesc δ c h) := by
  have e : coneDesc δ c h = mappingCone.descShortComplex (ShortComplex.mk δ c h) := by
    refine cone_ext (fun p q hp => ?_) ?_
    · exact (inl_coneDesc δ c h p q hp).trans
        (mappingCone.inl_v_descShortComplex_f (ShortComplex.mk δ c h) p q hp).symm
    · exact (inr_coneDesc δ c h).trans
        (mappingCone.inr_descShortComplex (ShortComplex.mk δ c h)).symm
  rw [e]
  exact mappingCone.quasiIso_descShortComplex hS

/-- Precomposition with the map of cones given by a map commuting with the endomorphisms. -/
theorem map_coneDesc {K M L : CochainComplex C ℤ} (δ : K ⟶ K) (ε : M ⟶ M) (a : K ⟶ M)
    (ha : δ ≫ a = a ≫ ε) (c : M ⟶ L) (h : ε ≫ c = 0) :
    mappingCone.map δ ε a a ha ≫ coneDesc ε c h =
      coneDesc δ (a ≫ c) (by rw [reassoc_of% ha, h, comp_zero]) := by
  refine cone_ext (fun p q hp => ?_) ?_
  · rw [inl_coneDesc, HomologicalComplex.comp_f, mappingCone.map, ← Category.assoc,
      mappingCone.inl_v_desc_f, Cochain.zero_cochain_comp_v, Cochain.ofHom_v, Category.assoc,
      inl_coneDesc, comp_zero]
  · rw [inr_coneDesc, mappingCone.map, ← Category.assoc, mappingCone.inr_desc, Category.assoc,
      inr_coneDesc]

private theorem inl_functor (E : C ⥤ D) [E.Additive] {K M : CochainComplex C ℤ} (δ : K ⟶ M) (q : ℤ)
    (hp : q + 1 + (-1) = q) : (mappingCone.inl ((mz E).map δ)).v (q + 1) q hp ≫
        (mappingCone.mapHomologicalComplexIso δ E).inv.f q =
        E.map ((mappingCone.inl δ).v (q + 1) q hp) := by
  change _ ≫ (mappingCone.mapHomologicalComplexXIso δ E q).inv = _
  simp [mappingCone.mapHomologicalComplexXIso, mappingCone.mapHomologicalComplexXIso']

private theorem inr_functor (E : C ⥤ D) [E.Additive] {K M : CochainComplex C ℤ} (δ : K ⟶ M) :
    mappingCone.inr ((mz E).map δ) ≫ (mappingCone.mapHomologicalComplexIso δ E).inv =
      (mz E).map (mappingCone.inr δ) := by
  rw [← mappingCone.map_inr, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- An additive functor carries `coneDesc` to `coneDesc`. -/
theorem coneDesc_functor (E : C ⥤ D) [E.Additive] {K L : CochainComplex C ℤ} (δ : K ⟶ K)
    (c : K ⟶ L) (h : δ ≫ c = 0) :
    (mz E).map (coneDesc δ c h) = (mappingCone.mapHomologicalComplexIso δ E).hom ≫
      coneDesc ((mz E).map δ) ((mz E).map c) (by rw [← Functor.map_comp, h, Functor.map_zero]) := by
  rw [← Iso.inv_comp_eq]
  refine cone_ext (fun p q hp => ?_) ?_
  · obtain rfl : q + 1 = p := by lia
    rw [inl_coneDesc, HomologicalComplex.comp_f, ← Category.assoc, inl_functor]
    exact (E.map_comp _ _).symm.trans
      ((congrArg E.map (inl_coneDesc δ c h _ _ hp)).trans (E.map_zero _ _))
  · rw [inr_coneDesc, ← Category.assoc, inr_functor, ← Functor.map_comp, inr_coneDesc]

private theorem inl_map {K M : CochainComplex C ℤ} (δ : K ⟶ K) (ε : M ⟶ M) (a : K ⟶ M)
    (ha : δ ≫ a = a ≫ ε) (p q : ℤ) (hp : p + (-1) = q) :
    (mappingCone.inl δ).v p q hp ≫ (mappingCone.map δ ε a a ha).f q =
      a.f p ≫ (mappingCone.inl ε).v p q hp := by
  rw [mappingCone.map, mappingCone.inl_v_desc_f, Cochain.zero_cochain_comp_v, Cochain.ofHom_v]

private theorem inr_map {K M : CochainComplex C ℤ} (δ : K ⟶ K) (ε : M ⟶ M) (a : K ⟶ M)
    (ha : δ ≫ a = a ≫ ε) :
    mappingCone.inr δ ≫ mappingCone.map δ ε a a ha = a ≫ mappingCone.inr ε :=
  mappingCone.inr_desc _ _ _ _

/-- An additive functor carries maps of cones to maps of cones. -/
theorem coneMap_functor (E : C ⥤ D) [E.Additive] {K M : CochainComplex C ℤ} (δ : K ⟶ K)
    (ε : M ⟶ M) (a : K ⟶ M) (ha : δ ≫ a = a ≫ ε) :
    (mz E).map (mappingCone.map δ ε a a ha) ≫ (mappingCone.mapHomologicalComplexIso ε E).hom =
      (mappingCone.mapHomologicalComplexIso δ E).hom ≫
        mappingCone.map ((mz E).map δ) ((mz E).map ε) ((mz E).map a) ((mz E).map a)
          (by rw [← Functor.map_comp, ha, Functor.map_comp]) := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  refine cone_ext (fun p q hp => ?_) ?_
  · obtain rfl : q + 1 = p := by lia
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ← Category.assoc, inl_functor,
      ← Category.assoc, inl_map, Category.assoc, inl_functor]
    exact (E.map_comp _ _).symm.trans ((congrArg E.map (inl_map δ ε a ha _ _ hp)).trans
      (E.map_comp _ _))
  · rw [← Category.assoc, ← Category.assoc, inr_map, inr_functor, Category.assoc, inr_functor,
      ← Functor.map_comp, ← Functor.map_comp, inr_map]

private theorem isZero_cone {K M : CochainComplex C ℤ} (φ : K ⟶ M) (p : ℤ)
    (hK : IsZero (K.X (p + 1))) (hM : IsZero (M.X p)) : IsZero ((mappingCone φ).X p) := by
  rw [IsZero.iff_id_eq_zero, ← mappingCone.id_X φ p (p + 1) rfl,
    hK.eq_of_tgt ((mappingCone.fst φ).1.v p (p + 1) rfl) 0,
    hM.eq_of_tgt ((mappingCone.snd φ).v p p (add_zero p)) 0, zero_comp, zero_comp, add_zero]

section Triangle
attribute [local instance] HasDerivedCategory.standard

/-- A quasi-isomorphism commuting with the endomorphisms induces one on the cones. -/
theorem coneMap_quasiIso {K M : CochainComplex C ℤ} (δ : K ⟶ K) (ε : M ⟶ M) (a : K ⟶ M)
    (ha : δ ≫ a = a ≫ ε) [QuasiIso a] : QuasiIso (mappingCone.map δ ε a a ha) := by
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  exact Pretriangulated.isIso₃_of_isIso₁₂
    (DerivedCategory.Q.mapTriangle.map (mappingCone.triangleMap δ ε a a ha))
    (DerivedCategory.mappingCone_triangle_distinguished δ)
    (DerivedCategory.mappingCone_triangle_distinguished ε)
    (inferInstanceAs (IsIso (DerivedCategory.Q.map a)))
    (inferInstanceAs (IsIso (DerivedCategory.Q.map a)))

end Triangle

end Cone

section Acyclic

variable (R : Type u) [CommRing R] {J : Type (u + 1)} [SmallCategory J]

/-- Modules over a small ring, over its lift to the universe of the diagrams. -/
@[expose] def liftRing : ModuleCat.{u + 1} R ⥤ ModuleCat.{u + 1} (ULift.{u + 1} R) :=
  ModuleCat.restrictScalars.{u + 1} (ULift.ringEquiv.{u, u + 1} (R := R)).toRingHom

instance liftRing_additive : (liftRing R).Additive :=
  inferInstanceAs (ModuleCat.restrictScalars.{u + 1} _).Additive

instance liftRing_equivalence : (liftRing R).IsEquivalence :=
  ModuleCat.restrictScalars_isEquivalence_of_ringEquiv _

variable {R}

/-- The terms used to compute derived limits of diagrams over a small ring. -/
@[expose] def LimitAcyclic (G : J ⥤ ModuleCat.{u + 1} R) : Prop := RoAcyclic (G ⋙ liftRing R)

/-- An injective diagram is acyclic for the limit. -/
theorem limitAcyclic_of_injective (G : J ⥤ ModuleCat.{u + 1} R) [Injective G] :
    LimitAcyclic G := by
  have h : Injective ((lowerDiagEquiv R J).inverse.obj G) :=
    (lowerDiagEquiv R J).toAdjunction.map_injective G inferInstance
  exact @roAcyclic_of_injective _ _ _ _ ((lowerDiagEquiv R J).inverse.obj G) h

/-- Acyclicity for the limit does not depend on the ring of coefficients. -/
theorem limitAcyclic_restrict {S : Type u} [CommRing S] (σ : R →+* S)
    (G : J ⥤ ModuleCat.{u + 1} S) (h : LimitAcyclic G) :
    LimitAcyclic ((resDiagFunctor σ).obj G) := by
  let G₁ := G ⋙ liftRing S
  let G₂ := (resDiagFunctor σ).obj G ⋙ liftRing R
  have e (n : ℕ) (x : Cochains G₁ n) (y : Cochains G₂ n) (hxy : ∀ τ, x τ = y τ)
      (τ : Fin (n + 2) ⥤ J) : dₗ G₁ n x τ = dₗ G₂ n y τ := by
    obtain rfl : x = y := funext hxy
    exact (dₗ_apply G₁ n x τ).trans (dₗ_apply G₂ n x τ).symm
  intro p y hy
  obtain ⟨c, hc⟩ := h p (show Cochains G₁ (p + 1) from y) (funext fun τ =>
    (e _ _ y (fun _ => rfl) τ).trans (congrFun hy τ))
  exact ⟨c, funext fun τ => (e _ c _ (fun _ => rfl) τ).symm.trans (congrFun hc τ)⟩

end Acyclic

section Model

variable {R : Type u} [CommRing R] {J : Type (u + 1)} [SmallCategory J]

/-- Limit-acyclicity passes to mapping cones. -/
theorem limitAcyclic_cone {F G : CochainComplex (J ⥤ ModuleCat.{u + 1} R) ℤ} (φ : F ⟶ G)
    (hF : ∀ q, LimitAcyclic (F.X q)) (hG : ∀ q, LimitAcyclic (G.X q)) (q : ℤ) :
    LimitAcyclic ((mappingCone φ).X q) := by
  let W := (Functor.whiskeringRight J _ _).obj (liftRing R)
  exact roAcyclic_of_iso
    ((HomologicalComplex.eval _ _ q).mapIso (mappingCone.mapHomologicalComplexIso φ W))
    (roAcyclic_mappingCone_X ((mz W).map φ) q (hF _) (hG _))

/-- The limit preserves quasi-isomorphisms between bounded below complexes of acyclic diagrams,
with coefficients in a small ring. -/
theorem limit_quasiIso {F G : CochainComplex (J ⥤ ModuleCat.{u + 1} R) ℤ} (φ : F ⟶ G)
    [QuasiIso φ] (b : ℤ)
    (hF₀ : ∀ q < b, IsZero (F.X q)) (hG₀ : ∀ q < b, IsZero (G.X q))
    (hF : ∀ q, LimitAcyclic (F.X q)) (hG : ∀ q, LimitAcyclic (G.X q)) :
    QuasiIso ((mz (lim : (J ⥤ ModuleCat.{u + 1} R) ⥤ ModuleCat.{u + 1} R)).map φ) := by
  let W := (Functor.whiskeringRight J _ _).obj (liftRing R)
  have hc : (mappingCone ((mz W).map φ)).Acyclic :=
    (quasiIso_iff_acyclic_mappingCone _).mp inferInstance
  have h : QuasiIso ((mz lim).map ((mz W).map φ)) := by
    rw [quasiIso_iff_acyclic_mappingCone]
    intro q
    exact (lim_acyclic (mappingCone ((mz W).map φ)) (b - 1)
      (fun q hq => isZero_mappingCone_X _ q (W.map_isZero (hF₀ _ (by lia)))
        (W.map_isZero (hG₀ _ (by lia)))) hc
      (fun q => roAcyclic_mappingCone_X _ q (hF _) (hG _)) q).of_iso
        (mappingCone.mapHomologicalComplexIso _ lim)
  rw [← HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ (liftRing R)]
  let θ := NatIso.mapHomologicalComplex (preservesLimitNatIso (J := J) (liftRing R)) (.up ℤ)
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (θ.app F) (θ.app G)
    (θ.hom.naturality φ).symm)).mpr h

/-- For Complete Theorem II.3.8.2.1, p. 208. A map from a complex to the limit of a complex of
diagrams computes the derived limit if it becomes a quasi-isomorphism after passing to a bounded
below resolution by limit-acyclic diagrams. -/
@[expose] def ComputesLimit {K : CochainComplex (ModuleCat.{u + 1} R) ℤ}
    {M : CochainComplex (J ⥤ ModuleCat.{u + 1} R) ℤ}
    (u : K ⟶ (mz (lim : (J ⥤ ModuleCat.{u + 1} R) ⥤ ModuleCat.{u + 1} R)).obj M) : Prop :=
  ∃ (I : CochainComplex (J ⥤ ModuleCat.{u + 1} R) ℤ) (i : M ⟶ I) (b : ℤ), QuasiIso i ∧
    (∀ q < b, IsZero (I.X q)) ∧ (∀ q, LimitAcyclic (I.X q)) ∧ QuasiIso (u ≫ (mz lim).map i)

/-- A map which computes a derived limit after a map of the source which is a quasi-isomorphism. -/
theorem ComputesLimit.comp {K K' : CochainComplex (ModuleCat.{u + 1} R) ℤ}
    {M : CochainComplex (J ⥤ ModuleCat.{u + 1} R) ℤ}
    {u : K ⟶ (mz (lim : (J ⥤ ModuleCat.{u + 1} R) ⥤ ModuleCat.{u + 1} R)).obj M}
    (h : ComputesLimit u) (e : K' ⟶ K) [QuasiIso e] :
    ComputesLimit (e ≫ u) := by
  obtain ⟨I, i, b, hi, hb, hI, hu⟩ := h
  exact ⟨I, i, b, hi, hb, hI, by rw [Category.assoc]; infer_instance⟩

section Derived
attribute [local instance] HasDerivedCategory.standard

/-- A map of complexes over a quasi-isomorphism of complexes of diagrams is a quasi-isomorphism if
both sides compute derived limits. -/
theorem ComputesLimit.quasiIso {K N : CochainComplex (ModuleCat.{u + 1} R) ℤ}
    {M L : CochainComplex (J ⥤ ModuleCat.{u + 1} R) ℤ}
    {u : K ⟶ (mz (lim : (J ⥤ ModuleCat.{u + 1} R) ⥤ ModuleCat.{u + 1} R)).obj M}
    {v : N ⟶ (mz lim).obj L}
    (hu : ComputesLimit u) (hv : ComputesLimit v) (c : M ⟶ L) [QuasiIso c] (f : K ⟶ N)
    (h : u ≫ (mz lim).map c = f ≫ v) : QuasiIso f := by
  obtain ⟨I, i, b, hi, hb, hI, hu⟩ := hu
  obtain ⟨I', i', b', hi', hb', hI', hv⟩ := hv
  have : I'.IsStrictlyGE b' := (I'.isStrictlyGE_iff b').mpr hb'
  obtain ⟨E, e, he, hE, hE'⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective I' b'
  have : E.IsKInjective := isKInjective_of_injective E b'
  -- Lift the map to the injective resolution along the first resolution, up to homotopy.
  let κ := DerivedCategory.quotientCompQhIso (J ⥤ ModuleCat.{u + 1} R)
  have hκ {A B : CochainComplex (J ⥤ ModuleCat.{u + 1} R) ℤ} (a : A ⟶ B) :
      DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map a) ≫ κ.hom.app B =
        κ.hom.app A ≫ DerivedCategory.Q.map a := κ.hom.naturality a
  obtain ⟨h₀, hh₀⟩ := (IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient _ _).obj I) E).surjective (κ.hom.app I ≫
      inv (DerivedCategory.Q.map i) ≫ DerivedCategory.Q.map (c ≫ i' ≫ e) ≫ κ.inv.app E)
  obtain ⟨t, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective h₀
  have ht₀ : DerivedCategory.Q.map t =
      inv (DerivedCategory.Q.map i) ≫ DerivedCategory.Q.map (c ≫ i' ≫ e) := by
    rw [← cancel_epi (κ.hom.app I), ← hκ, hh₀, Category.assoc, Category.assoc, Category.assoc,
      Iso.inv_hom_id_app]
    exact congrArg (κ.hom.app I ≫ _ ≫ ·) (Category.comp_id _)
  have ht : DerivedCategory.Q.map (i ≫ t) = DerivedCategory.Q.map (c ≫ i' ≫ e) := by
    rw [Functor.map_comp, ht₀, IsIso.hom_inv_id_assoc]
  have hom : Nonempty (Homotopy (i ≫ t) (c ≫ i' ≫ e)) :=
    ⟨HomotopyCategory.homotopyOfEq _ _
      ((IsKInjective.Qh_map_bijective ((HomotopyCategory.quotient _ _).obj M) E).injective
        ((cancel_mono (κ.hom.app E)).mp ((hκ _).trans ((congrArg _ ht).trans (hκ _).symm))))⟩
  obtain ⟨hom⟩ := hom
  have qt : QuasiIso t := by
    have : QuasiIso (i ≫ t) := by
      rw [← DerivedCategory.isIso_Q_map_iff_quasiIso, ht,
        DerivedCategory.isIso_Q_map_iff_quasiIso]
      infer_instance
    exact quasiIso_of_comp_left i t
  have hEz (q : ℤ) (hq : q < b') : IsZero (E.X q) := E.isZero_of_isStrictlyGE b' q hq
  have hEa (q : ℤ) : LimitAcyclic (E.X q) := limitAcyclic_of_injective _
  have q₁ : QuasiIso ((mz (lim : (J ⥤ ModuleCat.{u + 1} R) ⥤ ModuleCat.{u + 1} R)).map t) :=
    limit_quasiIso t (min b b') (fun q hq => hb q (by lia)) (fun q hq => hEz q (by lia)) hI hEa
  have q₂ : QuasiIso ((mz (lim : (J ⥤ ModuleCat.{u + 1} R) ⥤ ModuleCat.{u + 1} R)).map e) :=
    limit_quasiIso e b' hb' hEz hI' hEa
  have H := (Functor.mapHomotopy lim hom).compLeft u
  have q₃ : QuasiIso (f ≫ (v ≫ (mz lim).map i') ≫ (mz lim).map e) := by
    have e₁ : f ≫ (v ≫ (mz lim).map i') ≫ (mz lim).map e = u ≫ (mz lim).map (c ≫ i' ≫ e) := by
      rw [Functor.map_comp, Functor.map_comp, reassoc_of% h, Category.assoc]
    have e₂ : QuasiIso (u ≫ (mz lim).map (i ≫ t)) := by
      rw [Functor.map_comp, ← Category.assoc]
      infer_instance
    rw [e₁, ← DerivedCategory.isIso_Q_map_iff_quasiIso, ← DerivedCategory.Q_map_eq_of_homotopy _ H,
      DerivedCategory.isIso_Q_map_iff_quasiIso]
    exact e₂
  exact quasiIso_of_comp_right f ((v ≫ (mz lim).map i') ≫ (mz lim).map e)

end Derived

instance lim_linear : (lim : (J ⥤ ModuleCat.{u + 1} R) ⥤ ModuleCat.{u + 1} R).Linear R where
  map_smul f r := by
    refine limit.hom_ext fun j => ?_
    rw [lim_map, limMap_π, NatTrans.app_smul, Linear.comp_smul, Linear.smul_comp, lim_map, limMap_π]

variable (r : R)

/-- Multiplication by a scalar is natural. -/
theorem scalar_natural {A : Type*} [Category* A] [Abelian A] [Linear R A]
    {K M : CochainComplex A ℤ} (a : K ⟶ M) : (r • 𝟙 K) ≫ a = a ≫ (r • 𝟙 M) := by
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

private theorem scalar_lim (M : CochainComplex (J ⥤ ModuleCat.{u + 1} R) ℤ) :
    (mz (lim : (J ⥤ ModuleCat.{u + 1} R) ⥤ ModuleCat.{u + 1} R)).map (r • 𝟙 M) = r • 𝟙 _ := by
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]

/-- The map from the cofibre of a scalar to the limit of the cofibres. -/
@[expose] def coneLimit {K : CochainComplex (ModuleCat.{u + 1} R) ℤ}
    {M : CochainComplex (J ⥤ ModuleCat.{u + 1} R) ℤ}
    (u : K ⟶ (mz (lim : (J ⥤ ModuleCat.{u + 1} R) ⥤ ModuleCat.{u + 1} R)).obj M) :
    mappingCone (r • 𝟙 K) ⟶ (mz lim).obj (mappingCone (r • 𝟙 M)) :=
  mappingCone.map (r • 𝟙 K) ((mz lim).map (r • 𝟙 M)) u u
    (by rw [scalar_lim, scalar_natural]) ≫ (mappingCone.mapHomologicalComplexIso _ lim).inv

/-- Cofibres of a scalar commute with derived limits. -/
theorem ComputesLimit.cone {K : CochainComplex (ModuleCat.{u + 1} R) ℤ}
    {M : CochainComplex (J ⥤ ModuleCat.{u + 1} R) ℤ}
    {u : K ⟶ (mz (lim : (J ⥤ ModuleCat.{u + 1} R) ⥤ ModuleCat.{u + 1} R)).obj M}
    (h : ComputesLimit u) :
    ComputesLimit (coneLimit r u) := by
  obtain ⟨I, i, b, hi, hb, hI, hu⟩ := h
  refine ⟨mappingCone (r • 𝟙 I), mappingCone.map _ _ i i (scalar_natural r i), b - 1,
    coneMap_quasiIso _ _ _ _, fun q hq => isZero_cone (r • 𝟙 I) q (hb _ (by lia)) (hb _ (by lia)),
    limitAcyclic_cone _ hI hI, ?_⟩
  have e : coneLimit r u ≫ (mz lim).map (mappingCone.map _ _ i i (scalar_natural r i)) =
      mappingCone.map (r • 𝟙 K) ((mz lim).map (r • 𝟙 I)) (u ≫ (mz lim).map i)
        (u ≫ (mz lim).map i) (by rw [scalar_lim, scalar_natural]) ≫
          (mappingCone.mapHomologicalComplexIso _ lim).inv := by
    rw [Iso.eq_comp_inv, Category.assoc, coneMap_functor, coneLimit, Category.assoc,
      Iso.inv_hom_id_assoc]
    exact (mappingCone.map_comp _ _ _ _ _ _ _ _ _).symm
  rw [e]
  have := coneMap_quasiIso (r • 𝟙 K) ((mz lim).map (r • 𝟙 I)) (u ≫ (mz lim).map i)
    (by rw [scalar_lim, scalar_natural])
  infer_instance

/-- For Complete Theorem II.3.8.2.1, display (II.3.8.2.3), p. 208. The cofibre form of the
statement that extension of scalars along the quotient by a principal ideal commutes with derived
limits: a comparison which is an isomorphism over every index is one on derived limits. The square
`h` is a square of complexes. -/
theorem coneDesc_quasiIso {K N : CochainComplex (ModuleCat.{u + 1} R) ℤ}
    {M L : CochainComplex (J ⥤ ModuleCat.{u + 1} R) ℤ}
    {u : K ⟶ (mz (lim : (J ⥤ ModuleCat.{u + 1} R) ⥤ ModuleCat.{u + 1} R)).obj M}
    {v : N ⟶ (mz lim).obj L}
    (hu : ComputesLimit u) (hv : ComputesLimit v) (c : M ⟶ L) (f : K ⟶ N)
    (h : u ≫ (mz lim).map c = f ≫ v) (hc : (r • 𝟙 M) ≫ c = 0) (hf : (r • 𝟙 K) ≫ f = 0)
    [QuasiIso (coneDesc (r • 𝟙 M) c hc)] : QuasiIso (coneDesc (r • 𝟙 K) f hf) := by
  refine (hu.cone r).quasiIso hv (coneDesc _ c hc) _ ?_
  rw [coneDesc_functor, coneLimit, Category.assoc, Iso.inv_hom_id_assoc, map_coneDesc,
    coneDesc_comp]
  congr 1

end Model

end Masullo.ADIV.PrimeComparison.ProjectionDescent
