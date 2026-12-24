module

public import Masullo.PartI.Chapter3.Periods.Analytic.ProperFormalAnalytification_Neighbourhood

/-!
# Affine domains over a scheme

The two types of chart have the same mapping property, up to a finite
list of functions required to be integral. The empty list describes an
entire analytified affine scheme.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.Analytification

open TauCeti CategoryTheory CategoryTheory.Limits TopologicalSpace
open PreAdicSpace

open Huber ValuationSpectrum
open AlgebraicGeometry (Scheme Spec)
open scoped NormedField Valued

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- A representation of an affine algebra with finitely many integral functions. -/
structure Domain (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    (A : Type) [CommRing A] [Algebra K A] where
  space : AdicSpace.{0}
  d : ℕ
  z : Fin d → A
  fn : ∀ {B : Test}, (B.space ⟶ space) → (A →+* B.R)
  inj : ∀ {B : Test}, Function.Injective (fn (B := B))
  res : ∀ {B C : Test} (u : C.space ⟶ B.space) (v : B.space ⟶ space),
    fn (u ≫ v) = (Test.pull u).toRingHom.comp (fn v)
  over : ∀ {B : Test} (u : B.space ⟶ space), OverField (K := K) B (fn u)
  bound : ∀ {B : Test} (u : B.space ⟶ space) (i : Fin d), fn u (z i) ∈ B.pair.plus
  lift : ∀ {B : Test} (φ : A →+* B.R), OverField (K := K) B φ →
    (∀ i, φ (z i) ∈ B.pair.plus) → ∃ u : B.space ⟶ space, fn u = φ

variable {A : Type} [CommRing A] [Algebra K A]

namespace Presentation

variable (P : Presentation K A)

/-- The whole analytified affine scheme. -/
@[expose] def unbounded : Domain K A where
  space := P.affine
  d := 0
  z := Fin.elim0
  fn := P.functions
  inj := fun h => P.functions_injective h
  res := P.functions_comp
  over := P.functions_over
  bound := fun _ i => i.elim0
  lift := fun φ h _ => (P.universal φ h).exists

/-- Transport the bounded mapping property to the formal generic affinoid. -/
@[expose] def integral {X : AdicSpace.{0}} (e : (P.chart 0).space ≅ X) : Domain K A where
  space := X
  d := P.d
  z := P.coord 0
  fn := fun u => P.eval 0 (u ≫ e.inv)
  inj := fun h => (cancel_mono e.inv).mp (P.eval_injective 0 h)
  res := fun u v => by rw [Category.assoc, P.eval_comp]
  over := fun u => P.eval_over 0 (u ≫ e.inv)
  bound := fun u => P.eval_bounded 0 (u ≫ e.inv)
  lift := by
    intro B φ h hb
    obtain ⟨u, hu, _⟩ := P.represents 0 φ h hb
    exact ⟨u ≫ e.hom, by rw [Category.assoc, e.hom_inv_id, Category.comp_id, hu]⟩

end Presentation

variable {Y : Scheme.{0}} {p : Y ⟶ Spec (CommRingCat.of 𝒪[K])}

/-- A domain in an affine open of the generic locus of the model. -/
structure Window {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    {Y : Scheme.{0}} (p : Y ⟶ Spec (CommRingCat.of 𝒪[K])) where
  A : Type
  [ring : CommRing A]
  [alg : Algebra K A]
  j : Spec (CommRingCat.of A) ⟶ Y
  [opened : AlgebraicGeometry.IsOpenImmersion j]
  base_eq : j ≫ p = sp ((algebraMap K A).comp (𝒪[K]).subtype)
  D : Domain K A

attribute [instance] Window.ring Window.alg Window.opened

namespace Window

variable (U : Window p) {B : Test}

/-- The analytic patch retains the scheme map on every test affinoid. -/
@[expose] def patch : Patch Y where
  X := U.D.space.obj
  adic := U.D.space.property
  alg := fun u => sp (U.D.fn (ObjectProperty.homMk u)) ≫ U.j
  inj := by
    intro B u v h
    have he := U.D.inj (sp_inj ((cancel_mono U.j).mp h))
    exact congrArg (fun a : B.space ⟶ U.D.space => a.hom) he
  res := by
    intro B C u v
    change sp (U.D.fn ((ObjectProperty.homMk u : C.space ⟶ B.space) ≫
      ObjectProperty.homMk v)) ≫ U.j = _
    rw [U.D.res, sp_comp, Category.assoc]
    rfl

theorem base_map (u : B.space.obj ⟶ U.patch.X) :
    ∃ c : Pair.Hom (base K) B.pair, U.patch.alg u ≫ p = sp (c.toRingHom.comp (𝒪[K]).subtype) := by
  let v : B.space ⟶ U.D.space := ObjectProperty.homMk u
  obtain ⟨c, hc⟩ := U.D.over v
  refine ⟨c, ?_⟩
  change (sp (U.D.fn v) ≫ U.j) ≫ p = _
  rw [Category.assoc, U.base_eq, ← sp_comp]
  exact congrArg sp (RingHom.ext fun a => hc a.val)

theorem over_of_eq (φ : U.A →+* B.R) (c : Pair.Hom (base K) B.pair)
    (e : (sp φ ≫ U.j) ≫ p = sp (c.toRingHom.comp (𝒪[K]).subtype)) :
    OverField (K := K) B φ := by
  rw [Category.assoc, U.base_eq, ← sp_comp] at e
  have he : φ.comp (algebraMap K U.A) = c.toRingHom := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors 𝒪[K])
    exact sp_inj e
  exact ⟨c, DFunLike.congr_fun he⟩

/-- Lift a field point satisfying the inequalities to a test neighbourhood.
The restriction to the scalar field is recovered from the map over the base. -/
theorem near (x : B.space.obj) (a : Spec (CommRingCat.of B.R) ⟶ Y)
    (c : Pair.Hom (base K) B.pair) (ha : a ≫ p = sp (c.toRingHom.comp (𝒪[K]).subtype))
    {F : Type} [Field F] (ρ : B.R →+* F) (w : Spv F)
    (hw : comap ρ w = (B.valuations x).val)
    (t : U.A →+* F) (e : sp ρ ≫ a = sp t ≫ U.j)
    (hz : ∀ i, w.toValuativeRel.vle (t (U.D.z i)) 1) :
    ∃ (C : Test) (u : C.space ⟶ B.space) (v : C.space.obj ⟶ U.patch.X),
      IsOpenImmersion u.hom ∧ x ∈ Set.range u.hom.base ∧
      sp (Test.pull u).toRingHom ≫ a = U.patch.alg v := by
  obtain ⟨C, u, hu, hx, φ, hφ, h⟩ := liftNear x a U.j ρ w hw t e U.D.z hz
  have hc : OverField (K := K) C φ := by
    apply U.over_of_eq φ ((Test.pull u).comp c)
    rw [hφ, Category.assoc, ha, Pair.Hom.toRingHom_comp, RingHom.comp_assoc, ← sp_comp]
  obtain ⟨v, hv⟩ := U.D.lift φ hc h
  refine ⟨C, u, v.hom, hu, hx, ?_⟩
  change _ = sp (U.D.fn v) ≫ U.j
  rw [hv, hφ]

private theorem near_of_match {C : Test} (a : Spec (CommRingCat.of B.R) ⟶ Y)
    (c : Pair.Hom (base K) B.pair) (ha : a ≫ p = sp (c.toRingHom.comp (𝒪[K]).subtype))
    (f : C.space ⟶ B.space) (g : C.space.obj ⟶ U.patch.X)
    (he : sp (Test.pull f).toRingHom ≫ a = U.patch.alg g) (y : C.space.obj) :
    ∃ (L : Test) (u : L.space ⟶ B.space) (v : L.space.obj ⟶ U.patch.X),
      IsOpenImmersion u.hom ∧ f.hom.base y ∈ Set.range u.hom.base ∧
      sp (Test.pull u).toRingHom ≫ a = U.patch.alg v := by
  let v := (C.valuations y).val
  let ρ := algebraMap C.R v.supp.ResidueField
  let w := ofValuation (residueFieldValuation v)
  have hw : comap ρ w = v := comap_algebraMap_residueField_ofValuation v
  let b : C.space ⟶ U.D.space := ObjectProperty.homMk g
  apply U.near _ a c ha (ρ.comp (Test.pull f).toRingHom) w _
    (ρ.comp (U.D.fn b))
  · rw [sp_comp, Category.assoc, he, sp_comp, Category.assoc]
    rfl
  · intro i
    have hi := ((mem_spa_iff _ _).mp (C.valuations y).property).2 _ (U.D.bound b i)
    change v.toValuativeRel.vle _ _ at hi
    rw [← hw, comap_vle, map_one] at hi
    exact hi
  · rw [comap_comp, Function.comp_apply, hw, Test.valuations_apply, Pair.Hom.spaComap_val]

/-- Coincidence on a test implies membership in the open overlap. -/
theorem recognizes (V : Window p) : U.patch.Recognizes V.patch := by
  rintro B a b h _ ⟨x, rfl⟩
  obtain ⟨T, u, hu, hx, _⟩ :=
    Local.near U.patch.adic isOpen_univ (Set.mem_univ (a.base x))
  obtain ⟨C, r, f, _, ⟨y, hy⟩, he⟩ := Local.refineAt B.space.property a u (x := x) hx
  obtain ⟨c, hc⟩ := U.base_map u
  let g : C.space ⟶ T.space := ObjectProperty.homMk f
  have h' : sp (Test.pull g).toRingHom ≫ U.patch.alg u = V.patch.alg (r ≫ b) := by
    have h₁ := U.patch.res f u
    rw [← he, U.patch.res, h, ← V.patch.res] at h₁
    exact h₁.symm
  obtain ⟨L, k, v, hk, ⟨z, hz⟩, hv⟩ := V.near_of_match _ c hc g _ h' y
  apply U.patch.mem_shared V.patch (k.hom ≫ u) v
  · apply Patch.Along.of_eq
    rw [Category.comp_id, U.patch.res]
    exact hv
  · refine ⟨z, ?_⟩
    rw [comp_base_apply, hz]
    change (f ≫ u).base y = _
    rw [← he, comp_base_apply, hy]

end Window

end Masullo.Foundations.PrismaticSite.Analytification
