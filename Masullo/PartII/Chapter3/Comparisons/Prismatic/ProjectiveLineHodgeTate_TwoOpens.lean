module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.ProjectiveLineHodgeTate_Acyclic
public import StacksFrontier.Topology.Sheaves.Cohomology.CechDerived.DerivedDeltaFunctor
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Cohomology of sheaves of modules over an object

This file collects the facts about the derived sections of sheaves of modules which are used for
the cohomology of a union of two charts: injective sheaves restrict surjectively along
monomorphisms, and a short exact sequence `0 → F → G → Q → 0` has a connecting map from sections of
`Q` to first cohomology of `F`, which vanishes exactly on the sections which lift to `G`.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.LineCohomology

open CategoryTheory CategoryTheory.Limits Opposite

universe u

variable {D : Type (u + 1)} [SmallCategory D] {J : GrothendieckTopology D}
  {S : Type u} [CommRing S]

section Injective

private def freePresheaf (S : Type u) [CommRing S] (V : D) : Dᵒᵖ ⥤ ModuleCat.{u + 1} S where
  obj Z := ModuleCat.of S ((Z.unop ⟶ V) →₀ S)
  map g := ModuleCat.ofHom (Finsupp.lmapDomain S S fun h => g.unop ≫ h)
  map_id Z := by
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext fun h s => ?_
    exact (Finsupp.mapDomain_single).trans (congrArg (Finsupp.single · s) (Category.id_comp h))
  map_comp g g' := by
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext fun h s => ?_
    refine (Finsupp.mapDomain_single).trans ?_
    refine Eq.trans ?_ (congrArg (Finsupp.mapDomain _) Finsupp.mapDomain_single).symm
    exact (congrArg (Finsupp.single · s) (Category.assoc _ _ _)).trans Finsupp.mapDomain_single.symm

private def freeMap {V V' : D} (a : V ⟶ V') : freePresheaf S V ⟶ freePresheaf S V' where
  app Z := ModuleCat.ofHom (Finsupp.lmapDomain S S fun h => h ≫ a)
  naturality Z Z' g := by
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext fun h s => ?_
    refine (congrArg (Finsupp.mapDomain _) Finsupp.mapDomain_single).trans
      (Finsupp.mapDomain_single.trans ?_)
    refine Eq.trans ?_ (congrArg (Finsupp.mapDomain _) Finsupp.mapDomain_single).symm
    exact (congrArg (Finsupp.single · s) (Category.assoc _ _ _)).trans Finsupp.mapDomain_single.symm

private theorem freeMap_mono {V V' : D} (a : V ⟶ V') [Mono a] : Mono (freeMap (S := S) a) := by
  have (Z : Dᵒᵖ) : Mono ((freeMap (S := S) a).app Z) :=
    (ModuleCat.mono_iff_injective _).mpr
      (Finsupp.mapDomain_injective fun _ _ h => (cancel_mono a).mp h)
  exact NatTrans.mono_of_mono_app _

private def freeSection {V : D} {G : Dᵒᵖ ⥤ ModuleCat.{u + 1} S} (x : G.obj (op V)) :
    freePresheaf S V ⟶ G where
  app Z := ModuleCat.ofHom (Finsupp.lsum S fun h => LinearMap.toSpanSingleton S _ (G.map h.op x))
  naturality Z Z' g := by
    apply ModuleCat.hom_ext
    refine Finsupp.lhom_ext fun h s => ?_
    change Finsupp.lsum S (fun h : Z'.unop ⟶ V => LinearMap.toSpanSingleton S _ (G.map h.op x))
        (Finsupp.mapDomain (fun h => g.unop ≫ h) (Finsupp.single h s)) =
      G.map g (Finsupp.lsum S (fun h : Z.unop ⟶ V => LinearMap.toSpanSingleton S _ (G.map h.op x))
        (Finsupp.single h s))
    rw [Finsupp.mapDomain_single, Finsupp.lsum_single, Finsupp.lsum_single,
      LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply, map_smul]
    exact congrArg (s • ·) (ConcreteCategory.congr_hom (G.map_comp h.op g) x)

private theorem freeSection_id {V : D} {G : Dᵒᵖ ⥤ ModuleCat.{u + 1} S} (x : G.obj (op V)) :
    (freeSection x).app (op V) (Finsupp.single (𝟙 V) 1) = x := by
  change Finsupp.lsum S (fun h : V ⟶ V => LinearMap.toSpanSingleton S _ (G.map h.op x))
    (Finsupp.single (𝟙 V) 1) = x
  rw [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul]
  exact ConcreteCategory.congr_hom (G.map_id (op V)) x

/-- Sections of an injective sheaf of modules extend along monomorphisms. -/
theorem injective_restrict_surjective {V V' : D} (a : V ⟶ V') [Mono a]
    (I : Sheaf J (ModuleCat.{u + 1} S)) [Injective I] :
    Function.Surjective (I.obj.map a.op) := by
  intro x
  let adj := sheafificationAdjunction J (ModuleCat.{u + 1} S)
  have := freeMap_mono (S := S) a
  let m := (presheafToSheaf J (ModuleCat.{u + 1} S)).map (freeMap (S := S) a)
  let φ : freePresheaf S V ⟶ I.obj := freeSection x
  let ψ := Injective.factorThru ((adj.homEquiv _ _).symm φ) m
  let χ : freePresheaf S V' ⟶ I.obj := adj.homEquiv _ _ ψ
  have h : freeMap a ≫ χ = φ := by
    rw [← adj.homEquiv_naturality_left, Injective.comp_factorThru, Equiv.apply_symm_apply]
  refine ⟨χ.app (op V') (Finsupp.single (𝟙 V') 1), ?_⟩
  refine (ConcreteCategory.congr_hom (χ.naturality a.op) _).symm.trans ?_
  refine Eq.trans ?_ (freeSection_id x)
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h (op V)) (Finsupp.single (𝟙 V) 1)
  refine Eq.trans (congrArg (χ.app (op V)) ?_) h'
  refine (Finsupp.mapDomain_single).trans (Eq.trans ?_ Finsupp.mapDomain_single.symm)
  exact congrArg (Finsupp.single · 1) ((Category.comp_id a).trans (Category.id_comp a).symm)

end Injective

section DerivedConnecting

variable {A : Type*} [Category* A] [Abelian A] [EnoughInjectives A] {R : Type*} [Ring R]
  (G : A ⥤ ModuleCat R) [G.Additive] [PreservesFiniteLimits G] {T : ShortComplex A}

/-- The connecting map from the values of a left exact functor to its first derived functor. -/
private def derivedConnecting (hT : T.ShortExact) : G.obj T.X₃ ⟶ (G.rightDerived 1).obj T.X₁ :=
  G.rightDerivedZeroIsoSelf.inv.app T.X₃ ≫
    (Stacks.Cohomology.CechDelta.rightDerivedDeltaFunctor G).δ hT 0

/- In the next lemmas the connecting map is a variable `c`, equal to `derivedConnecting G hT`. This
keeps the kernel from unfolding the connecting map when the lemmas are specialized. -/
private theorem derivedConnecting_natural (hT : T.ShortExact) {T' : ShortComplex A}
    (hT' : T'.ShortExact) {c : G.obj T.X₃ ⟶ (G.rightDerived 1).obj T.X₁}
    (hc : c = derivedConnecting G hT) {c' : G.obj T'.X₃ ⟶ (G.rightDerived 1).obj T'.X₁}
    (hc' : c' = derivedConnecting G hT') (φ : T ⟶ T') (q : G.obj T.X₃) :
    c' (G.map φ.τ₃ q) = (G.rightDerived 1).map φ.τ₁ (c q) := by
  subst hc hc'
  let E := Stacks.Cohomology.CechDelta.rightDerivedDeltaFunctor G
  have h₁ := G.rightDerivedZeroIsoSelf.inv.naturality φ.τ₃
  have h₂ : (G.rightDerived 0).map φ.τ₃ ≫ E.δ hT' 0 =
    E.δ hT 0 ≫ (G.rightDerived 1).map φ.τ₁ := E.δ_naturality hT hT' φ 0
  exact (congrArg (E.δ hT' 0) (ConcreteCategory.congr_hom h₁ q)).trans
    (ConcreteCategory.congr_hom h₂ _)

private theorem derivedConnecting_eq_zero (hT : T.ShortExact)
    {c : G.obj T.X₃ ⟶ (G.rightDerived 1).obj T.X₁} (hc : c = derivedConnecting G hT)
    (q : G.obj T.X₃) : c q = 0 ↔ ∃ b : G.obj T.X₂, G.map T.g b = q := by
  subst hc
  let E := Stacks.Cohomology.CechDelta.rightDerivedDeltaFunctor G
  have h₁ (b : G.obj T.X₂) := ConcreteCategory.congr_hom
    (G.rightDerivedZeroIsoSelf.inv.naturality T.g) b
  have he := (ShortComplex.moduleCat_exact_iff _).mp (E.exact_δ₁ hT 0)
  have hz (c) : E.δ hT 0 ((E.functor 0).map T.g c) = 0 :=
    ConcreteCategory.congr_hom (E.map_g_δ hT 0) c
  constructor
  · intro h
    obtain ⟨c, hc⟩ := he _ h
    obtain ⟨b, rfl⟩ := (G.rightDerivedZeroIsoSelf.symm.app T.X₂).toLinearEquiv.surjective c
    exact ⟨b, (G.rightDerivedZeroIsoSelf.symm.app T.X₃).toLinearEquiv.injective
      ((h₁ b).trans hc)⟩
  · rintro ⟨b, rfl⟩
    exact (congrArg (E.δ hT 0) (h₁ b)).trans (hz _)

private theorem derivedConnecting_surjective (hT : T.ShortExact)
    (h : IsZero ((G.rightDerived 1).obj T.X₂)) : Function.Surjective (derivedConnecting G hT) := by
  let E := Stacks.Cohomology.CechDelta.rightDerivedDeltaFunctor G
  intro c
  have he := (ShortComplex.moduleCat_exact_iff _).mp (E.exact_δ₂ hT 0)
  have := ModuleCat.isZero_iff_subsingleton.mp h
  obtain ⟨q, hq⟩ := he c (this.elim (α := (G.rightDerived 1).obj T.X₂) _ _)
  obtain ⟨b, rfl⟩ := (G.rightDerivedZeroIsoSelf.symm.app T.X₃).toLinearEquiv.surjective q
  exact ⟨b, hq⟩

end DerivedConnecting

section Connecting

variable (V : D)

/-- The cohomology over an object of a sheaf of modules. -/
@[expose] def cohomologyAt (F : Sheaf J (ModuleCat.{u + 1} S)) (n : ℕ) : ModuleCat.{u + 1} S :=
  ((sectionsAt J S V).rightDerived n).obj F

/-- Degree zero cohomology is the module of sections. -/
def cohomologyAtZero (F : Sheaf J (ModuleCat.{u + 1} S)) :
    F.obj.obj (op V) ≅ cohomologyAt V F 0 :=
  (sectionsAt J S V).rightDerivedZeroIsoSelf.symm.app F

variable {T : ShortComplex (Sheaf J (ModuleCat.{u + 1} S))}

/-- The connecting map from sections to first cohomology of a short exact sequence. -/
def connecting (hT : T.ShortExact) : T.X₃.obj.obj (op V) ⟶ cohomologyAt V T.X₁ 1 :=
  derivedConnecting (sectionsAt J S V) hT

private theorem connecting_def (hT : T.ShortExact) :
    connecting V hT = derivedConnecting (sectionsAt J S V) hT := rfl

private theorem sectionsAt_map {F G : Sheaf J (ModuleCat.{u + 1} S)} (φ : F ⟶ G)
    (x : F.obj.obj (op V)) : (sectionsAt J S V).map φ x = φ.hom.app (op V) x := rfl

theorem connecting_natural (hT : T.ShortExact)
    {T' : ShortComplex (Sheaf J (ModuleCat.{u + 1} S))} (hT' : T'.ShortExact) (φ : T ⟶ T')
    (q : T.X₃.obj.obj (op V)) :
    connecting V hT' (φ.τ₃.hom.app (op V) q) =
      ((sectionsAt J S V).rightDerived 1).map φ.τ₁ (connecting V hT q) :=
  (congrArg (connecting V hT') (sectionsAt_map V φ.τ₃ q).symm).trans
    (derivedConnecting_natural (sectionsAt J S V) hT hT' (connecting_def V hT)
      (connecting_def V hT') φ q)

/-- A section has trivial connecting image exactly when it lifts. -/
theorem connecting_eq_zero (hT : T.ShortExact) (q : T.X₃.obj.obj (op V)) :
    connecting V hT q = 0 ↔ ∃ b : T.X₂.obj.obj (op V), T.g.hom.app (op V) b = q :=
  (derivedConnecting_eq_zero (sectionsAt J S V) hT (connecting_def V hT) q).trans
    (exists_congr fun b => Eq.congr_left (sectionsAt_map V T.g b))

/-- If the middle term has no first cohomology, the connecting map is surjective. -/
theorem connecting_surjective (hT : T.ShortExact) (h : IsZero (cohomologyAt V T.X₂ 1)) :
    Function.Surjective (connecting V hT) :=
  derivedConnecting_surjective (sectionsAt J S V) hT h

/-- The connecting map in higher degrees is an isomorphism if the middle term is acyclic. -/
theorem cohomologyAt_shift (hT : T.ShortExact) (n : ℕ)
    (h₁ : IsZero (cohomologyAt V T.X₂ (n + 1))) (h₂ : IsZero (cohomologyAt V T.X₂ (n + 2))) :
    Nonempty (cohomologyAt V T.X₃ (n + 1) ≅ cohomologyAt V T.X₁ (n + 2)) := by
  let E := Stacks.Cohomology.CechDelta.rightDerivedDeltaFunctor (sectionsAt J S V)
  let d : cohomologyAt V T.X₃ (n + 1) ⟶ cohomologyAt V T.X₁ (n + 2) := E.δ hT (n + 1)
  have hm : Mono d :=
    (ShortComplex.exact_iff_mono _ (h₁.eq_of_src _ _)).mp (E.exact_δ₁ hT (n + 1))
  have he : Epi d :=
    (ShortComplex.exact_iff_epi _ (h₂.eq_of_tgt _ _)).mp (E.exact_δ₂ hT (n + 1))
  have : IsIso d := isIso_of_mono_of_epi d
  exact ⟨asIso d⟩

theorem cohomologyAt_injective (I : Sheaf J (ModuleCat.{u + 1} S)) [Injective I] (n : ℕ) :
    IsZero (cohomologyAt V I (n + 1)) :=
  (sectionsAt J S V).isZero_rightDerived_obj_injective_succ n I

/-- The connecting map is the classical right derived delta functor boundary. -/
theorem connecting_formula (hT : T.ShortExact) :
    connecting V hT =
      (sectionsAt J S V).rightDerivedZeroIsoSelf.inv.app T.X₃ ≫
        (Stacks.Cohomology.CechDelta.rightDerivedDeltaFunctor (sectionsAt J S V)).δ hT 0 := by
  rfl

end Connecting

end Masullo.ADIV.PrimeComparison.LineCohomology
