module

public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.Shrink

/-!
# Small subcomplexes with the same homology

Paper: Complete Theorem II.3.7.1.2, p. 202 (setup). The prismatic site is large, so its cochains lie
one universe above the scheme. Close a small family of elements under the module operations, the
differential and a choice of primitives. This gives a small subcomplex. The inclusion is a
quasi-isomorphism as soon as the family represents all homology classes.
-/

public section
noncomputable section

namespace Masullo.ADIV.SmallModel

open CategoryTheory

universe u v w

section Criterion

variable {R : Type u} [Ring R]

private theorem short_quasiIso {S S' : ShortComplex (ModuleCat.{v} R)} (φ : S ⟶ S')
    (hi : ∀ x : S.X₂, S.g.hom x = 0 → ∀ y : S'.X₁, S'.f.hom y = φ.τ₂.hom x →
      ∃ z : S.X₁, S.f.hom z = x)
    (hs : ∀ y : S'.X₂, S'.g.hom y = 0 → ∃ (x : S.X₂) (z : S'.X₁), S.g.hom x = 0 ∧
      φ.τ₂.hom x + S'.f.hom z = y) : ShortComplex.QuasiIso φ := by
  let γ : ShortComplex.LeftHomologyMapData φ S.moduleCatLeftHomologyData
    S'.moduleCatLeftHomologyData := default
  let κ : LinearMap.ker S.g.hom →ₗ[R] LinearMap.ker S'.g.hom := γ.φK.hom
  have hk (x : LinearMap.ker S.g.hom) : (κ x).val = φ.τ₂.hom x.val :=
    ConcreteCategory.congr_hom γ.commi (show S.moduleCatLeftHomologyData.K from x)
  have hp (x : LinearMap.ker S.g.hom) : γ.φH.hom (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (κ x) :=
    ConcreteCategory.congr_hom γ.commπ (show S.moduleCatLeftHomologyData.K from x)
  refine γ.quasiIso_iff.mpr ((ConcreteCategory.isIso_iff_bijective _).mpr ⟨?_, ?_⟩)
  · refine (injective_iff_map_eq_zero γ.φH.hom).mpr fun c hc => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [hp] at hc
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp hc
    obtain ⟨z, hz⟩ := hi x.val x.property y ((congrArg Subtype.val hy).trans (hk x))
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨z, Subtype.ext hz⟩
  · intro c
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨x, z, hx, hxz⟩ := hs y.val y.property
    refine ⟨Submodule.Quotient.mk ⟨x, hx⟩, (hp ⟨x, hx⟩).trans ?_⟩
    refine (Submodule.Quotient.eq _).mpr ⟨-z, Subtype.ext ?_⟩
    change S'.f.hom (-z) = (κ ⟨x, hx⟩).val - y.val
    rw [hk, ← hxz, map_neg]
    abel

variable {ι : Type w} {c : ComplexShape ι} {K L : HomologicalComplex (ModuleCat.{v} R) c}

/-- A map of complexes of modules is a quasi-isomorphism if it lifts boundaries and represents
all cycles up to boundaries. -/
theorem quasiIso_of_lifts (f : K ⟶ L)
    (hi : ∀ (j : ι) (x : K.X j), (K.d j (c.next j)).hom x = 0 → ∀ y : L.X (c.prev j),
      (L.d (c.prev j) j).hom y = (f.f j).hom x → ∃ z, (K.d (c.prev j) j).hom z = x)
    (hs : ∀ (j : ι) (y : L.X j), (L.d j (c.next j)).hom y = 0 →
      ∃ (x : K.X j) (z : L.X (c.prev j)), (K.d j (c.next j)).hom x = 0 ∧
        (f.f j).hom x + (L.d (c.prev j) j).hom z = y) : QuasiIso f :=
  ⟨fun j => (quasiIsoAt_iff' f _ j _ rfl rfl).mpr (short_quasiIso _ (hi j) (hs j))⟩

/-- Every homology class is represented by a cycle, and two cycles with the same class differ by
a boundary. -/
theorem exists_representatives (K : HomologicalComplex (ModuleCat.{v} R) c) (j : ι) :
    ∃ r : K.homology j → K.X j, (∀ a, (K.d j (c.next j)).hom (r a) = 0) ∧
      ∀ y : K.X j, (K.d j (c.next j)).hom y = 0 → ∃ (a : K.homology j) (z : K.X (c.prev j)),
        r a + (K.d (c.prev j) j).hom z = y := by
  let S := K.sc j
  let e := S.moduleCatHomologyIso
  have hq : Function.Surjective (Submodule.Quotient.mk (p := LinearMap.range S.moduleCatToCycles)) :=
    Submodule.Quotient.mk_surjective _
  refine ⟨fun a => (Function.surjInv hq (e.hom.hom a)).val,
    fun a => (Function.surjInv hq (e.hom.hom a)).property, fun y hy => ?_⟩
  let a : K.homology j := e.inv.hom (Submodule.Quotient.mk ⟨y, hy⟩)
  have ha : Submodule.Quotient.mk (p := LinearMap.range S.moduleCatToCycles)
      (Function.surjInv hq (e.hom.hom a)) = Submodule.Quotient.mk ⟨y, hy⟩ :=
    (Function.surjInv_eq hq _).trans
      (ConcreteCategory.congr_hom e.inv_hom_id (Submodule.Quotient.mk ⟨y, hy⟩))
  obtain ⟨z, hz⟩ := (Submodule.Quotient.eq _).mp ha.symm
  refine ⟨a, z, ?_⟩
  have hz' : (K.d (c.prev j) j).hom z =
      y - (show K.X j from (Function.surjInv hq (e.hom.hom a)).val) := congrArg Subtype.val hz
  rw [hz']
  exact add_sub_cancel _ _

end Criterion

section Closure

variable {R : Type u} [Ring R] {ι : Type} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat.{v} R) c) {G : ι → Type u} (g : ∀ i, G i → K.X i)

/-- Expressions in given generators, with the module operations, the differentials and a symbol
for a primitive. -/
inductive Term (R : Type u) {ι : Type} (G : ι → Type u) : ι → Type u
  | gen (i : ι) (x : G i) : Term R G i
  | zero (i : ι) : Term R G i
  | add {i : ι} (s t : Term R G i) : Term R G i
  | smul {i : ι} (r : R) (t : Term R G i) : Term R G i
  | d (i j : ι) (t : Term R G i) : Term R G j
  | prim (i j : ι) (t : Term R G j) : Term R G i

open Classical in
/-- The value of an expression. A primitive is chosen where one exists. -/
@[expose] def Term.eval : {i : ι} → Term R G i → K.X i
  | _, .gen i x => g i x
  | _, .zero _ => 0
  | _, .add s t => s.eval + t.eval
  | _, .smul r t => r • t.eval
  | _, .d i j t => (K.d i j).hom t.eval
  | _, .prim i j t => if h : ∃ y, (K.d i j).hom y = t.eval then h.choose else 0

/-- The closure of the generators in one degree. -/
@[expose] def closure (i : ι) : Submodule R (K.X i) where
  carrier := Set.range (Term.eval K g (i := i))
  add_mem' := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact ⟨.add s t, rfl⟩
  zero_mem' := ⟨.zero i, rfl⟩
  smul_mem' := by
    rintro r _ ⟨t, rfl⟩
    exact ⟨.smul r t, rfl⟩

theorem gen_mem (i : ι) (x : G i) : g i x ∈ closure K g i := ⟨.gen i x, rfl⟩

theorem d_mem (i j : ι) (x : K.X i) (hx : x ∈ closure K g i) :
    (K.d i j).hom x ∈ closure K g j := by
  obtain ⟨t, rfl⟩ := hx
  exact ⟨.d i j t, rfl⟩

theorem prim_mem (i j : ι) (x : K.X j) (hx : x ∈ closure K g j)
    (h : ∃ y, (K.d i j).hom y = x) : ∃ y ∈ closure K g i, (K.d i j).hom y = x := by
  obtain ⟨t, rfl⟩ := hx
  refine ⟨_, ⟨.prim i j t, rfl⟩, ?_⟩
  rw [Term.eval, dite_eq_left h]
  exact h.choose_spec

instance closure_small (i : ι) : Small.{u} (closure K g i) :=
  inferInstanceAs (Small.{u} (Set.range (Term.eval K g (i := i))))

/-- The closure as a complex of small modules. -/
@[expose] def smallComplex : HomologicalComplex (ModuleCat.{u} R) c where
  X i := ModuleCat.of R (Shrink.{u} (closure K g i))
  d i j := ModuleCat.ofHom ((Shrink.linearEquiv.{u} R (closure K g j)).symm.toLinearMap ∘ₗ
    (K.d i j).hom.restrict (d_mem K g i j) ∘ₗ
      (Shrink.linearEquiv.{u} R (closure K g i)).toLinearMap)
  shape i j h := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    refine (Shrink.linearEquiv.{u} R (closure K g j)).injective ?_
    refine ((LinearEquiv.apply_symm_apply _ _).trans (Subtype.ext ?_)).trans (map_zero _).symm
    exact congrArg (fun f : K.X i ⟶ K.X j => f.hom _) (K.shape i j h)
  d_comp_d' i j k _ _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    refine (Shrink.linearEquiv.{u} R (closure K g k)).injective ?_
    refine ((LinearEquiv.apply_symm_apply _ _).trans (Subtype.ext ?_)).trans (map_zero _).symm
    change (K.d j k).hom ((Shrink.linearEquiv.{u} R (closure K g j)
      ((Shrink.linearEquiv.{u} R (closure K g j)).symm _)).val) = 0
    rw [LinearEquiv.apply_symm_apply]
    exact ConcreteCategory.congr_hom (K.d_comp_d i j k) _

end Closure

section Inclusion

variable {R : Type u} [Ring R] {ι : Type} {c : ComplexShape ι}
  (K : HomologicalComplex (ModuleCat.{u+1} R) c) {G : ι → Type u} (g : ∀ i, G i → K.X i)

/-- The inclusion of the closure in one degree. -/
@[expose] def inclusionAt (i : ι) : ULift.{u+1} (Shrink.{u} (closure K g i)) →ₗ[R] K.X i :=
  (closure K g i).subtype ∘ₗ (Shrink.linearEquiv.{u} R (closure K g i)).toLinearMap ∘ₗ
    ULift.moduleEquiv.toLinearMap

/-- The inclusion of the closure, after lifting the small modules. -/
@[expose] def inclusion :
    ((ModuleCat.uliftFunctor.{u+1,u} R).mapHomologicalComplex c).obj (smallComplex K g) ⟶ K where
  f i := ModuleCat.ofHom (inclusionAt K g i)
  comm' i j _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun
      (x : ULift.{u+1} (Shrink.{u} (closure K g i))) => ?_)
    exact (congrArg Subtype.val ((Shrink.linearEquiv.{u} R (closure K g j)).apply_symm_apply
      ((K.d i j).hom.restrict (d_mem K g i j) (Shrink.linearEquiv.{u} R (closure K g i) x.down)))).symm

theorem inclusion_apply (i : ι) (x : ULift.{u+1} (Shrink.{u} (closure K g i))) :
    ((inclusion K g).f i).hom x = (Shrink.linearEquiv.{u} R (closure K g i) x.down).val := rfl

theorem inclusion_injective (i : ι) : Function.Injective ((inclusion K g).f i).hom :=
  fun (_x _y : ULift.{u+1} (Shrink.{u} (closure K g i))) h => ULift.ext ((Shrink.linearEquiv.{u} R (closure K g i)).injective (Subtype.ext h))

/-- Every element of the closure comes from the small complex. -/
theorem inclusion_surj (i : ι) {x : K.X i} (hx : x ∈ closure K g i) :
    ∃ y, ((inclusion K g).f i).hom y = x :=
  ⟨ULift.up ((Shrink.linearEquiv.{u} R (closure K g i)).symm ⟨x, hx⟩),
    congrArg Subtype.val ((Shrink.linearEquiv.{u} R (closure K g i)).apply_symm_apply ⟨x, hx⟩)⟩

theorem inclusion_mem (i : ι) (x : ULift.{u+1} (Shrink.{u} (closure K g i))) :
    ((inclusion K g).f i).hom x ∈ closure K g i := Subtype.property _

/-- The inclusion of the closure is a quasi-isomorphism if the generators represent all cycles. -/
theorem inclusion_quasiIso (h : ∀ (i : ι) (y : K.X i), (K.d i (c.next i)).hom y = 0 →
    ∃ x ∈ closure K g i, ∃ z : K.X (c.prev i), (K.d i (c.next i)).hom x = 0 ∧
      x + (K.d (c.prev i) i).hom z = y) : QuasiIso (inclusion K g) := by
  have comm (i j : ι) (x) : ((inclusion K g).f j).hom
      ((((ModuleCat.uliftFunctor.{u+1,u} R).mapHomologicalComplex c).obj
        (smallComplex K g)).d i j x) = (K.d i j).hom (((inclusion K g).f i).hom x) :=
    (ConcreteCategory.congr_hom ((inclusion K g).comm i j) x).symm
  refine quasiIso_of_lifts _ (fun j x _ y hy => ?_) fun j y hy => ?_
  · obtain ⟨z, hz, hz'⟩ := prim_mem K g (c.prev j) j _ (inclusion_mem K g j x) ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := inclusion_surj K g _ hz
    exact ⟨z, inclusion_injective K g j ((comm _ _ z).trans hz')⟩
  · obtain ⟨x, hx, z, hdx, hxz⟩ := h j y hy
    obtain ⟨x, rfl⟩ := inclusion_surj K g _ hx
    exact ⟨x, z, inclusion_injective K g _ ((comm _ _ x).trans (hdx.trans (map_zero _).symm)), hxz⟩

end Inclusion

/-- A complex of large modules whose homology is small is quasi-isomorphic to a complex of small
modules, by an inclusion of complexes. -/
theorem exists_small_complex {R : Type u} [Ring R] {ι : Type} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{u+1} R) c) (hK : ∀ i, Small.{u} (K.homology i)) :
    ∃ (K₀ : HomologicalComplex (ModuleCat.{u} R) c)
      (f : ((ModuleCat.uliftFunctor.{u+1,u} R).mapHomologicalComplex c).obj K₀ ⟶ K),
      QuasiIso f ∧ ∀ i, Function.Injective (f.f i).hom := by
  choose r hr hr' using exists_representatives K
  let g (i : ι) (x : Shrink.{u} (K.homology i)) : K.X i := r i ((equivShrink _).symm x)
  refine ⟨smallComplex K g, inclusion K g, inclusion_quasiIso K g fun i y hy => ?_,
    inclusion_injective K g⟩
  obtain ⟨a, z, hz⟩ := hr' i y hy
  refine ⟨r i a, ?_, z, hr i a, hz⟩
  have ha : g i (equivShrink _ a) = r i a := congrArg (r i) (Equiv.symm_apply_apply _ _)
  exact ha ▸ gen_mem K g i _

end Masullo.ADIV.SmallModel
