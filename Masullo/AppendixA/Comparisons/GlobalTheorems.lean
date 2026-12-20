module

public import Masullo.AppendixA.Comparisons.ChartPresentations
public import Masullo.GeneralBases.Sec6
public import StacksFrontier.AlgebraicGeometry.Crystalline.BigSite.TrivialDividedPowers
import Masullo.AppendixA.Comparisons.GlobalTheorems_Imports

/-! Complete, Appendix A.

ADI v1, §6.1, pp. 82–84 (TeX lines 5761–5940): Theorem 6.1.7 (`thm:qcomparisonisomorphisms`)
with its proofs, Example 6.1.1 (two specializations on the affine line), Lemma 6.1.8
(`lem:i46-perfect-p-completion`) and Proposition 6.1.9 (`prop:properqpadiccomparison`).
Definitions 6.1.1–6.1.3 and Lemmas 6.1.4–6.1.6 are in `Sec6a`, `Sec6b` and `Sec6c`, whose headers
record the conventions used here (`D_p`, derived `p`-completion with its `D_p`-action
`DPCompletion`, the interfaces `QSite`, `DeltaSite`, `QCrysComplex`, the system `QSystem` and the
comparison conditions).

Displays: (6.1.5) `eq:qcompspecial`, (6.1.6) `eq:qcompaway`, (6.1.7) `eq:qcompprime`,
(6.1.8) `eq:qcompordinarycrys`, (6.1.9) `eq:qcompsitepadic`, (6.1.10) `eq:qcomppresentationpadic`,
(6.1.11) `eq:i46-line-specializations`, (6.1.12) `eq:i46-perfect-p-completion`, (6.1.13)
`eq:i46-proper-p-comparison`.

Conventions and deviations (whole file).
* Isomorphisms of complexes of sheaves on `(X₀)_ét` are encoded on presheaves of sections (see the
  header of `Sec6c`). The coefficient rings of (6.1.5), (6.1.6) and (6.1.7) are `ℤ`, `S_m[1/m!]` and
  `D_p` (`integralSpecial`, `awaySheaf`, `primeRoof`).
* Naturality (Theorem 6.1.7(i)) is stated jointly for one sheaf pullback `D : Action` of `𝒦`
  (Definition 5.9.1) and, for every prime, one selected `q`-crystalline system (`QSystem`,
  `Selected`) with its pullbacks, in `qcomp_natural`.
* The ordinary naturality squares (`OrdinarySquares`, `Sec5u`) use chosen chart identifications, not
  the components of the sheaf comparison. The localized squares (`AwaySquares`) are pinned to the
  sheaf comparison `awaySheaf` of (6.1.6): their chart identifications are the components of its
  data (`awayPinned`). The pullbacks `v` of the prismatic complexes are pinned on affines by the
  graph comparison, as the pullbacks `u` of the `q`-crystalline complexes are (`PrismSelected`,
  part of `prismSquares`). -/

public section
noncomputable section
namespace Masullo.ADI.Comparison

open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.ADII (h qInt)
open Masullo.ADI Masullo.ADI.AffineDiagram Masullo.ADI.Globalization Masullo.ADI.Primewise
open CochainComplex.DerivedExtensionScalars (totalDerivedExtensionScalars)
open Masullo.ADII.Higher.IAlgebra (IsHomotopyLimitCone)
attribute [local instance] HasDerivedCategory.standard
local notation "S" => Polynomial ℤ
local notation "Sh" => AdicCompletion (Ideal.span (Set.singleton h)) S
local notation "Dp[" p "]" => AdicCompletion (phIdeal p S) S
local notation "P[" n "]" => MvPolynomial (Fin n) S

section Away

/-- Paper: Complete Theorem A.6.1.7(i), p. 565, display (A.6.1.8). Derived reduction modulo `hᵐ` preserves
identities. -/
theorem derivedRedMap_id (m : ℕ+) (L : CochainComplex (ModuleCat.{0} Sh) ℤ) :
    derivedRedMap m (𝟙 L) = 𝟙 _ :=
  CochainComplex.mappingCone.map_id _

/-- Paper: Complete Theorem A.6.1.7(i), p. 565, display (A.6.1.8). Derived reduction modulo `hᵐ` preserves
composition. -/
theorem derivedRedMap_comp (m : ℕ+) {L L' L'' : CochainComplex (ModuleCat.{0} Sh) ℤ}
    (φ : L ⟶ L') (ψ : L' ⟶ L'') :
    derivedRedMap m (φ ≫ ψ) = derivedRedMap m φ ≫ derivedRedMap m ψ :=
  CochainComplex.mappingCone.map_comp _ _ _ _ _ _ _ _ _

/-- Paper: Complete Theorem A.6.1.7(i), p. 565, display (A.6.1.8). The derived reduction `L ↦ L ⊗^L_Ŝ S_m`
(the cone of `hᵐ`, `derivedRed`) as an endofunctor of complexes of `Ŝ`-modules. -/
@[expose] def derivedRedF (m : ℕ+) :
    CochainComplex (ModuleCat.{0} Sh) ℤ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ where
  obj := derivedRed m
  map := derivedRedMap m
  map_id := derivedRedMap_id m
  map_comp := derivedRedMap_comp m

/-- Paper: Complete Theorem A.6.1.7(i), p. 565 ("Brackets `[1/m!]` mean extension of scalars to the
localization in which `m!` is invertible"). The functor `L ↦ L[1/m!]` on complexes of `Ŝ`-modules,
regarded again over `Ŝ`. -/
@[expose] def locSh (m : ℕ+) :
    CochainComplex (ModuleCat.{0} Sh) ℤ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ :=
  (ModuleCat.extendScalars.{0, 0, 0}
      (algebraMap Sh (Localization.Away (((m : ℕ).factorial : ℕ) : Sh))) ⋙
    ModuleCat.restrictScalars
      (algebraMap Sh (Localization.Away (((m : ℕ).factorial : ℕ) : Sh)))).mapHomologicalComplex
    (.up ℤ)

/-- Paper: Complete Theorem A.6.1.7(i), p. 565, display (A.6.1.8). The functor `D ↦ D[1/m!]` from `ℕ`-indexed
complexes of `S_m`-modules (such as the de Rham complex `D_m(R) = Ω^•_{R_m/S_m}`, `dComplex`) to
`ℤ`-indexed complexes of `Ŝ`-modules, through `S_m → S_m[1/m!]` (`SmLoc`). -/
@[expose] def awayForms (m : ℕ+) :
    CochainComplex (ModuleCat.{0} (Sm m)) ℕ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ :=
  extZ m ⋙ (ModuleCat.extendScalars.{0, 0, 0} (algebraMap (Sm m) (SmLoc m))).mapHomologicalComplex
      (.up ℤ) ⋙
    (ModuleCat.restrictScalars ((algebraMap (Sm m) (SmLoc m)).comp (shToSm m))).mapHomologicalComplex
      (.up ℤ)

/-- Paper: Complete Theorem A.6.1.7(i), p. 565, display (A.6.1.8). Restriction of scalars of
`ℤ`-indexed complexes of `S_m[1/m!]`-modules to `Ŝ`, through `Ŝ → S_m → S_m[1/m!]`. -/
@[expose] def awayRes (m : ℕ+) :
    CochainComplex (ModuleCat.{0} (SmLoc m)) ℤ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ :=
  (ModuleCat.restrictScalars ((algebraMap (Sm m) (SmLoc m)).comp (shToSm m))).mapHomologicalComplex
    (.up ℤ)

/-- Paper: Complete Theorem A.6.1.7(i), p. 565, display (A.6.1.8). The termwise reduction
`L ↦ S_m[1/m!] ⊗_Ŝ L`, regarded again over `Ŝ` (it computes `(L ⊗^L_Ŝ S_m)[1/m!]` when `L` is termwise
`h`-torsion-free). -/
@[expose] def awayRed (m : ℕ+) :
    CochainComplex (ModuleCat.{0} Sh) ℤ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ :=
  extShZ m ⋙ (ModuleCat.extendScalars.{0, 0, 0} (algebraMap (Sm m) (SmLoc m))).mapHomologicalComplex
      (.up ℤ) ⋙ awayRes m

private def rf4_unitNat (m : ℕ+) :
    𝟭 (ModuleCat.{0} Sh) ⟶ ModuleCat.extendScalars.{0, 0, 0} (shToSm m) ⋙
      ModuleCat.extendScalars.{0, 0, 0} (algebraMap (Sm m) (SmLoc m)) ⋙
      ModuleCat.restrictScalars ((algebraMap (Sm m) (SmLoc m)).comp (shToSm m)) :=
  { app := fun M ↦
      (ModuleCat.extendRestrictScalarsAdj (shToSm m)).unit.app M ≫
        (ModuleCat.restrictScalars (shToSm m)).map
          ((ModuleCat.extendRestrictScalarsAdj (algebraMap (Sm m) (SmLoc m))).unit.app
            ((ModuleCat.extendScalars (shToSm m)).obj M)) ≫
        (ModuleCat.restrictScalarsComp'App (shToSm m) (algebraMap (Sm m) (SmLoc m))
          ((algebraMap (Sm m) (SmLoc m)).comp (shToSm m)) rfl _).inv
    naturality := by
      intro M N f
      ext x
      rfl }

/-- Paper: Complete Theorem A.6.1.7(i), p. 565, display (A.6.1.8). The unit `L → S_m[1/m!] ⊗_Ŝ L`,
`x ↦ 1 ⊗ x`, termwise. -/
def awayUnit (m : ℕ+) (L : CochainComplex (ModuleCat.{0} Sh) ℤ) : L ⟶ (awayRed m).obj L :=
  (NatTrans.mapHomologicalComplex (rf4_unitNat m) (.up ℤ)).app L

private theorem rf4_shToSm_hpow (m : ℕ+) : shToSm m (hSh ^ (m : ℕ)) = 0 := by
  rw [hSh, ← map_pow, shToSm_algebraMap]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)

/-- Paper: Complete Theorem A.6.1.7(i), p. 565, display (A.6.1.8). Multiplication by `hᵐ` is killed by
the unit `L → S_m[1/m!] ⊗_Ŝ L`, since `hᵐ = 0` in `S_m`. -/
theorem awayUnit_zero (m : ℕ+) (L : CochainComplex (ModuleCat.{0} Sh) ℤ) :
    ((hSh ^ (m : ℕ)) • 𝟙 L) ≫ awayUnit m L = 0 := by
  ext n x
  rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f_apply]
  change (awayUnit m L).f n (hSh ^ (m : ℕ) • x) = 0
  rw [map_smul]
  have key : ∀ y : ((awayRed m).obj L).X n, hSh ^ (m : ℕ) • y = 0 := fun y ↦ by
    erw [ModuleCat.restrictScalars.smul_def]
    rw [RingHom.comp_apply, rf4_shToSm_hpow, map_zero, zero_smul]
    rfl
  exact key _

/-- Paper: Complete Theorem A.6.1.7(i), p. 565, display (A.6.1.8). The comparison from the derived
reduction (the cone of `hᵐ`, `derivedRed`) to the termwise reduction `S_m[1/m!] ⊗_Ŝ L`: the map
`cone(hᵐ) → S_m[1/m!] ⊗_Ŝ L` that is the unit on the second summand and zero on the shifted one. It
is a quasi-isomorphism for termwise `h`-torsion-free `L`. -/
@[expose] def awayRedMap (m : ℕ+) (L : CochainComplex (ModuleCat.{0} Sh) ℤ) :
    derivedRed m L ⟶ (awayRed m).obj L :=
  CochainComplex.mappingCone.desc _ 0 (awayUnit m L) (by rw [awayUnit_zero]; simp)

/-- Paper: Complete Theorem A.6.1.7(i), p. 565, display (A.6.1.8). On the second summand
`inr : L → cone(hᵐ)` the comparison `awayRedMap` is the unit. -/
theorem inr_awayRedMap (m : ℕ+) (L : CochainComplex (ModuleCat.{0} Sh) ℤ) :
    CochainComplex.mappingCone.inr ((hSh ^ (m : ℕ)) • 𝟙 L) ≫ awayRedMap m L = awayUnit m L := by
  exact CochainComplex.mappingCone.inr_desc _ _ _ _

/-- Paper: Complete Theorem A.6.1.7(i), p. 565, display (A.6.1.8). The unit `L → L[1/m!]` of the
functor `locSh` (extension of scalars along `Ŝ → Ŝ[1/m!]` followed by restriction). -/
@[expose] def locShUnit (m : ℕ+) (L : CochainComplex (ModuleCat.{0} Sh) ℤ) : L ⟶ (locSh m).obj L :=
  (NatTrans.mapHomologicalComplex
    (ModuleCat.extendRestrictScalarsAdj
      (algebraMap Sh (Localization.Away (((m : ℕ).factorial : ℕ) : Sh)))).unit (.up ℤ)).app L

end Away

section NaturalitySquares

variable {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)}

/-- Paper: Complete Theorem A.6.1.7(i), p. 565, display (A.6.1.8), with the proof, p. 82 ("ordinary
evaluation on the polynomial graphs identified `𝒬_m[1/m!]` with the ordinary relative de Rham
complex `D_m(R)[1/m!]` compatibly with the affine diagram. By sheafifying, we obtain (6.1.6)").
The chart identifications `e` of `(RΓ(U₀, 𝒦_X)/hᵐ)[1/m!]` with `Ω^•_{R/S}/hᵐ [1/m!]` are the components
of the sheaf comparison of `awaySheaf` (with its data made explicit): the data of `awaySheaf` (a
termwise `h`-torsion-free strict presheaf `T`, complexes `Ω` and `J` of sheaves of
`S_m[1/m!]`-modules with `Ω` having the localized relative de Rham complexes `α` as values on the
basis of charts, and `ι : Ω → J` a quasi-isomorphism into a K-injective complex) together with a strict
roof `T ← Z₁ → RΓ(−, 𝒦_X)` over `Ŝ` and a strict roof `T ⊗_Ŝ S_m[1/m!] ← Z₂ → RΓ(−, J)` over
`S_m[1/m!]`, such that for every chart `c` the identification `e c` closes the diagram: the derived
reduction of `Z₁(c)` maps to the termwise reduction of `T(c)` (`awayRedMap`) and, through `Z₂(c)`, to
`RΓ(c, J)`, and this composite equals the one through `RΓ(c, 𝒦_X)`, `e c`, `α_c⁻¹` and `ι_c`
(all arrows stated without inverses of quasi-isomorphisms, by the existence of the mediating map `s`
into `Z₂(c)`; the unit `locShUnit` of the localization `[1/m!]` accounts for the target of `e c`
being `Ŝ[1/m!]`-linear). -/
@[expose] def awayPinned (M : GlobalModel f) (m : ℕ+)
    (e : ∀ c : EtaleChartOver f,
      DerivedCategory.Q.obj ((locSh m).obj (derivedRed m (sectionsCx M.I c.fibreObj))) ≅
        DerivedCategory.Q.obj ((awayForms m).obj (dComplex m c.R))) : Prop :=
  let Z := EtaleSite.thickening f 0
  let E := (ModuleCat.extendScalars.{0, 0, 0}
      (algebraMap (Sm m) (SmLoc m))).mapHomologicalComplex (.up ℤ)
  ∃ (T Z₁ : Z.Etaleᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ)
    (l₁ : Z₁ ⟶ T) (r₁ : Z₁ ⟶ secFunctor Sh M.I)
    (Ω J : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{0} (SmLoc m))) ℤ) (ι : Ω ⟶ J)
    (α : (basisFibre f).op ⋙ secFunctor (SmLoc m) Ω ≅ basisAff f ⋙ dFunctor m ⋙ extZ m ⋙ E)
    (Z₂ : Z.Etaleᵒᵖ ⥤ CochainComplex (ModuleCat.{0} (SmLoc m)) ℤ)
    (l₂ : Z₂ ⟶ T ⋙ extShZ m ⋙ E) (r₂ : Z₂ ⟶ secFunctor (SmLoc m) J),
    (∀ V, QuasiIso (l₁.app V) ∧ QuasiIso (r₁.app V)) ∧
    (∀ V, QuasiIso (l₂.app V) ∧ QuasiIso (r₂.app V)) ∧
    (∀ c n, Function.Injective (fun x : (T.obj c).X n ↦ hSh • x)) ∧
    QuasiIso ι ∧ J.IsKInjective ∧
    ∀ c : EtaleChartOver f,
      ∃ s : DerivedCategory.Q.obj (derivedRed m (Z₁.obj (op c.fibreObj))) ⟶
          DerivedCategory.Q.obj ((awayRes m).obj (Z₂.obj (op c.fibreObj))),
        s ≫ DerivedCategory.Q.map ((awayRes m).map (l₂.app (op c.fibreObj))) =
          DerivedCategory.Q.map (derivedRedMap m (l₁.app (op c.fibreObj))) ≫
            DerivedCategory.Q.map (awayRedMap m (T.obj (op c.fibreObj))) ∧
        s ≫ DerivedCategory.Q.map ((awayRes m).map (r₂.app (op c.fibreObj))) =
          DerivedCategory.Q.map (derivedRedMap m (r₁.app (op c.fibreObj))) ≫
            DerivedCategory.Q.map (locShUnit m (derivedRed m (sectionsCx M.I c.fibreObj))) ≫
            (e c).hom ≫
            DerivedCategory.Q.map ((awayRes m).map
              (α.inv.app (op c) ≫ (secMap (SmLoc m) ι).app (op c.fibreObj)))

/-- Paper: Complete Theorem A.6.1.7(i), p. 565, display (A.6.1.8). The pinned chart identifications
exhibit the sheaf comparison of `awaySheaf`: the data of `awayPinned` contain that of `awaySheaf`. -/
theorem awayPinned.awaySheaf {M : GlobalModel f} {m : ℕ+}
    {e : ∀ c : EtaleChartOver f,
      DerivedCategory.Q.obj ((locSh m).obj (derivedRed m (sectionsCx M.I c.fibreObj))) ≅
        DerivedCategory.Q.obj ((awayForms m).obj (dComplex m c.R))}
    (H : awayPinned M m e) : awaySheaf M m := by
  obtain ⟨T, Z₁, l₁, r₁, Ω, J, ι, α, Z₂, l₂, r₂, h₁, h₂, hT, hι, hJ, -⟩ := H
  exact ⟨T, Ω, J, ι, ⟨Z₁, l₁, r₁, h₁⟩, hT, ⟨α⟩, hι, hJ, ⟨Z₂, l₂, r₂, h₂⟩⟩

/-- Paper: Complete Theorem A.6.1.7(i), p. 565, display (A.6.1.8), proof p. 82 ("By sheafifying, we
obtain (6.1.6)"). Non-vacuity of `awayPinned`: every model `M` of `𝒦_X` and every `m ≥ 1` admit chart
identifications pinned to the sheaf comparison of `awaySheaf`. -/
theorem awayPinned_nonempty (M : GlobalModel f) (m : ℕ+) :
    ∃ e, awayPinned M m e := by
  sorry

/-- Paper: Complete Theorem A.6.1.7(i), p. 565 ("natural for `S`-morphisms of smooth schemes"), for (A.6.1.8).
The pullbacks `θ_a` of an `Action` reduce modulo `hᵐ`, after inverting `m!`, to the de Rham pullbacks
`D_m(φ)` of maps of charts: there are chart identifications
`(RΓ(U₀, 𝒦_X)/hᵐ)[1/m!] ≃ Ω^•_{R/S}/hᵐ [1/m!]` which are the components of the sheaf comparison
of `awaySheaf` (`awayPinned`), under which `θ_a` along every map of charts `φ` lying over `a` is
`D_m(φ)[1/m!]` (`dMap`). The analogue of `OrdinarySquares` at precision `hᵐ`.
Deviation: the squares are stated on charts after restriction of scalars to `Ŝ`; the sheaf-level
comparison over `S_m[1/m!]` is `awaySheaf`, whose data pin the chart identifications (`awayPinned`). -/
@[expose] def AwaySquares (D : Action) (m : ℕ+) : Prop :=
  ∃ e : ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)) (hf : Smooth f) (c : EtaleChartOver f),
      DerivedCategory.Q.obj ((locSh m).obj (derivedRed m (sectionsCx (D.M f hf).I c.fibreObj))) ≅
        DerivedCategory.Q.obj ((awayForms m).obj (dComplex m c.R)),
    (∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)) (hf : Smooth f),
      awayPinned (D.M f hf) m (e f hf)) ∧
    ∀ {X Y : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of S)} {g : Y ⟶ Spec (CommRingCat.of S)}
      (a : X ⟶ Y) (ha : a ≫ g = f) (hf : Smooth f) (hg : Smooth g)
      (c : EtaleChartOver g) (d : EtaleChartOver f) (φ : c.R →ₐ[S] d.R),
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ c.map = d.map ≫ a →
      let t := Spec.map (CommRingCat.ofHom (fibreHom φ))
      ∃ ht, DerivedCategory.Q.map ((locSh m).map
          (derivedRedMap m (D.θ a ha hf hg c.fibreObj d.fibreObj t ht))) ≫ (e f hf d).hom =
        (e g hg c).hom ≫ DerivedCategory.Q.map ((awayForms m).map (dMap m φ))

end NaturalitySquares

section SpecialFibreHelpers

open CochainComplex CochainComplex.mappingCone
open Masullo.ADII.Descent (reductionProjection parameter_reduction_zero reduction_shortExact)
open scoped TensorProduct ChangeOfRings

local notation "U₀" => (ModuleCat.restrictScalars (Int.castRingHom Sh))
local notation "E₀" => (ModuleCat.extendScalars Masullo.ADII.completedBaseAug)
local notation "Ind" => (ModuleCat.extendScalars (Int.castRingHom Sh))

/-- The coefficient shift gives an additive left inverse to multiplication by the parameter. -/
private theorem sw341_01_parameter_retract :
    ∃ retract : Sh →+ Sh, ∀ x, retract (hSh * x) = x := by
  obtain ⟨e₀, he₀⟩ := completion_base
  let e : Sh ≃+* PowerSeries ℤ := e₀
  have he : e hSh = PowerSeries.X := he₀
  let shift : PowerSeries ℤ →+ PowerSeries ℤ :=
    { toFun := fun x ↦ PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) x
      map_zero' := by
        ext n
        simp only [PowerSeries.coeff_mk, map_zero]
      map_add' := by
        intro x y
        ext n
        simp only [PowerSeries.coeff_mk, map_add] }
  refine ⟨e.symm.toAddMonoidHom.comp (shift.comp e.toAddMonoidHom), fun x ↦ e.injective ?_⟩
  change e (e.symm (shift (e (hSh * x)))) = e x
  rw [RingEquiv.apply_symm_apply, map_mul, he]
  ext n
  change PowerSeries.coeff n
    (PowerSeries.mk fun k ↦ PowerSeries.coeff (k + 1) (PowerSeries.X * e x)) = _
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul]

/-- Multiplication by the parameter on an induced module has a left inverse over ℤ. -/
private theorem sw341_01_induced_regular (M : ModuleCat.{0} ℤ) :
    IsSMulRegular ((Ind).obj M) hSh := by
  obtain ⟨retract, hRetract⟩ := sw341_01_parameter_retract
  let A := (U₀).obj (ModuleCat.of Sh Sh)
  let retractLinear : A →ₗ[ℤ] A :=
    { toFun := fun x ↦ retract x
      map_add' := retract.map_add
      map_smul' := fun n x => by
        let x₀ : Sh := x
        change retract ((n : Sh) * x₀) = (n : Sh) * retract x₀
        simpa only [zsmul_eq_mul] using map_zsmul retract n x₀ }
  let mulParam : A →ₗ[ℤ] A :=
    { toFun := fun x ↦ hSh * (show Sh from x)
      map_add' := fun x y ↦ mul_add hSh (show Sh from x) (show Sh from y)
      map_smul' := fun n x => by
        let x₀ : Sh := x
        change hSh * ((n : Sh) * x₀) = (n : Sh) * (hSh * x₀)
        exact mul_left_comm _ _ _ }
  have hleft (z : A ⊗[ℤ] M) : retractLinear.rTensor M (mulParam.rTensor M z) = z := by
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
      exact congrArg (fun z : A ↦ z ⊗ₜ[ℤ] y) (hRetract x)
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hb (z : A ⊗[ℤ] M) : mulParam.rTensor M z = hSh • (show (Ind).obj M from z) := by
    induction z using TensorProduct.inductionOn with
    | tmul x y => rfl
    | add x y hx hy =>
      let x' : (Ind).obj M := x
      let y' : (Ind).obj M := y
      change mulParam.rTensor M (x + y) = hSh • (x' + y')
      rw [map_add, smul_add, hx, hy]
      rfl
  intro x y hxy
  have key : mulParam.rTensor M x = mulParam.rTensor M y := (hb x).trans (hxy.trans (hb y).symm)
  exact (hleft x).symm.trans ((congrArg (retractLinear.rTensor M) key).trans (hleft y))

section

variable {B : Type*} [Category* B]

local notation "Msh" => (ModuleCat Sh : Type 1)
local notation "Mz" => (ModuleCat ℤ : Type 1)

private def sw341_01_underlyingCx (B : Type*) [Category* B] :=
  ((Functor.whiskeringRight B Msh Mz).obj U₀).mapHomologicalComplex (.up ℤ)

private def sw341_01_extendCx (B : Type*) [Category* B] :=
  ((Functor.whiskeringRight B Msh Mz).obj E₀).mapHomologicalComplex (.up ℤ)

/-- Resolve a complex by the cone of the kernel of the scalar extension counit. -/
private theorem sw341_01_resolve (K : CochainComplex (B ⥤ Msh) ℤ) :
    ∃ (T : CochainComplex (B ⥤ Msh) ℤ) (q : T ⟶ K), QuasiIso q ∧
      ∀ b n, IsSMulRegular ((T.X n).obj b) hSh := by
  let counit := (ModuleCat.extendRestrictScalarsAdj (Int.castRingHom Sh)).counit
  let ε := NatTrans.mapHomologicalComplex
    ((Functor.whiskeringRight B Msh Msh).map counit) (.up ℤ)
  let a := ε.app K
  let F : CochainComplex (B ⥤ Msh) ℤ :=
    (((Functor.whiskeringRight B Msh Msh).obj (U₀ ⋙ Ind)).mapHomologicalComplex (.up ℤ)).obj K
  have hF (n : ℤ) (b : B) : IsSMulRegular ((F.X n).obj b) hSh := sw341_01_induced_regular _
  have hepi : Epi a := by
    apply HomologicalComplex.epi_of_epi_f
    intro n
    apply (NatTrans.epi_iff_epi_app _).2
    intro b
    apply (ModuleCat.epi_iff_surjective _).2
    intro x
    exact ⟨(1 : Sh) ⊗ₜ[ℤ,Int.castRingHom Sh] x,
      ModuleCat.extendRestrictScalarsAdj_counit_app_apply_one_tmul _ _ x⟩
  let seq := ShortComplex.mk (kernel.ι a) a (kernel.condition a)
  have hs : seq.ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel a)
      mono_f := inferInstance
      epi_g := hepi }
  refine ⟨mappingCone (kernel.ι a), descShortComplex seq, quasiIso_descShortComplex hs, ?_⟩
  have hker (n : ℤ) (b : B) : IsSMulRegular (((kernel a).X n).obj b) hSh := by
    let j := ((kernel.ι a).f n).app b
    have hmono : Mono j :=
      inferInstanceAs (Mono (((HomologicalComplex.eval _ _ n ⋙ (evaluation B Msh).obj b)).map (kernel.ι a)))
    have hj := (ModuleCat.mono_iff_injective j).1 hmono
    intro x y hxy
    apply hj
    apply hF n b
    simpa only [map_smul] using congrArg (fun z ↦ j z) hxy
  intro b n x y hxy
  let φ := kernel.ι a
  let u := ((fst φ).val.v n (n + 1) rfl).app b
  let v := ((snd φ).v n n (add_zero n)).app b
  have hu : u x = u y := hker _ _ (by simpa only [map_smul] using congrArg (fun z ↦ u z) hxy)
  have hv : v x = v y := hF _ _ (by simpa only [map_smul] using congrArg (fun z ↦ v z) hxy)
  have h1 := congrArg (fun g ↦ g.app b)
    (show (fst φ).val.v n (n + 1) rfl ≫ (inl φ).v (n + 1) n (by omega) +
        (snd φ).v n n (add_zero n) ≫ (inr φ).f n = 𝟙 _ from by
      apply ext_to φ n (n + 1) rfl <;> simp)
  have he (z : ((mappingCone φ).X n).obj b) :
      ((inl φ).v (n + 1) n (by omega)).app b (u z) + ((inr φ).f n).app b (v z) = z :=
    ConcreteCategory.congr_hom h1 z
  rw [← he x, ← he y, hu, hv]

/-- Compare the parameter cone with the termwise quotient on regular terms. -/
private theorem sw341_01_termwiseReduction (T : CochainComplex (B ⥤ Msh) ℤ)
    (hT : ∀ b n, IsSMulRegular ((T.X n).obj b) hSh) :
    ∃ (r : mappingCone ((sw341_01_underlyingCx B).map (hSh • 𝟙 T)) ⟶
      (sw341_01_extendCx B).obj T), QuasiIso r := by
  let r := (NatTrans.mapHomologicalComplex
    ((Functor.whiskeringRight B Msh Mz).map reductionProjection) (.up ℤ)).app T
  have hzero : (sw341_01_underlyingCx B).map (hSh • 𝟙 T) ≫ r = 0 := by
    ext n b x
    exact ConcreteCategory.congr_hom (parameter_reduction_zero ((T.X n).obj b)) x
  let seq := ShortComplex.mk ((sw341_01_underlyingCx B).map (hSh • 𝟙 T)) r hzero
  have hseq : seq.ShortExact := by
    apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro n
    let degreeSeq := seq.map (HomologicalComplex.eval _ _ n)
    have h (b : B) : (degreeSeq.map ((evaluation _ _).obj b)).ShortExact :=
      reduction_shortExact ((T.X n).obj b) (hT b n)
    exact ShortComplex.shortExact_of_app degreeSeq h
  exact ⟨descShortComplex seq, quasiIso_descShortComplex hseq⟩

end

end SpecialFibreHelpers

section Comparisons

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S))

open CochainComplex CochainComplex.mappingCone in
/-- Paper: Complete Theorem A.6.1.7(i), p. 565, `thm:qcomparisonisomorphisms`, display (ADI 6.1.5)
(`eq:qcompspecial`), TeX 5761–5773; proof p. 82 ("`m = 1` gives (6.1.5)"). For `X` smooth over `S`
and every model `M` of `𝒦_X`, `𝒦_X ⊗^L_Ŝ ℤ ≃ Ω^•_{X₀/ℤ}` as complexes of sheaves of abelian groups
on `(X₀)_ét` (`integralSpecial`: on presheaves of sections, over `ℤ`). -/
theorem qcomp_special (_hf : Smooth f) (M : GlobalModel f) : integralSpecial M := by
  let Z := Masullo.ADI.EtaleSite.thickening f 0
  let B := Z.Etaleᵒᵖ
  let P := sheafToPresheaf Z.smallEtaleTopology (ModuleCat.{0} Sh)
  let PC := P.mapHomologicalComplex (.up ℤ)
  let U := (Functor.whiskeringRight B (ModuleCat.{0} Sh) (ModuleCat.{0} ℤ)).obj
    (ModuleCat.restrictScalars (Int.castRingHom Sh))
  let UC := U.mapHomologicalComplex (.up ℤ)
  let K := PC.obj M.I
  obtain ⟨Ω, t, ht, ⟨i⟩⟩ := M.fibre
  let J := mappingCone t
  have hki : M.I.IsKInjective := M.global.1
  have hJ : J.IsKInjective :=
    (isKInjective_two_out_of_three_of_distTriang (K := M.I) (L := M.I) (M := J)
      _ _ _ (HomotopyCategory.mappingCone_triangleh_distinguished t)).2.2 hki hki
  obtain ⟨j, hj, -⟩ := CochainComplex.exists_quasiIso_of_isKInjective_of_iso
    (Ω.complex.extend ComplexShape.embeddingUpNat) J i.symm
  obtain ⟨T, q, hq, hT⟩ := sw341_01_resolve K
  obtain ⟨l, hl⟩ := sw341_01_termwiseReduction T hT
  have ht' : PC.map t = hSh • 𝟙 K := by
    ext n b x
    exact ht n b.unop x
  have hq' : (hSh • 𝟙 T) ≫ q = q ≫ PC.map t := by
    rw [ht', Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  let v₁ := mappingCone.map (hSh • 𝟙 T) (PC.map t) q q hq'
  have hv₁ : QuasiIso v₁ := by
    let := hq
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
    exact CategoryTheory.Pretriangulated.isIso₃_of_isIso₁₂
      (DerivedCategory.Q.mapTriangle.map (mappingCone.triangleMap _ _ q q hq'))
      (DerivedCategory.mappingCone_triangle_distinguished _) (DerivedCategory.mappingCone_triangle_distinguished _)
      (inferInstanceAs (IsIso (DerivedCategory.Q.map q))) (inferInstanceAs (IsIso (DerivedCategory.Q.map q)))
  let r := (mapHomologicalComplexIso _ U).inv ≫
    UC.map (v₁ ≫ (mapHomologicalComplexIso t P).inv)
  have hr : QuasiIso r := by
    let := hv₁
    have hU : U.PreservesHomology := by infer_instance
    dsimp only [r]
    infer_instance
  have hhq := (HomologicalComplex.quasiIso_iff_evaluation q).1 hq
  have hhl := (HomologicalComplex.quasiIso_iff_evaluation l).1 hl
  have hhr := (HomologicalComplex.quasiIso_iff_evaluation r).1 hr
  exact ⟨Ω, J, j, T.asFunctor, hj, hJ,
    ⟨T.asFunctor, 𝟙 _, HomologicalComplex.complexOfFunctorsToFunctorToComplex.map q,
      fun b ↦ ⟨inferInstance, hhq b⟩⟩, hT,
    ⟨_, HomologicalComplex.complexOfFunctorsToFunctorToComplex.map l,
      HomologicalComplex.complexOfFunctorsToFunctorToComplex.map r, fun b ↦ ⟨hhl b, hhr b⟩⟩⟩

/-- Paper: Complete Theorem A.6.1.7(i), p. 565, display (A.6.1.8) (`eq:qcompaway`); proof p. 82 ("ordinary
evaluation on the polynomial graphs identified `𝒬_m[1/m!]` with `D_m(R)[1/m!]` compatibly with
the affine diagram. By sheafifying, we obtain (6.1.6)"). For `X` smooth over `S`, every model `M` of
`𝒦_X` and `m ≥ 1`, `(𝒦_X ⊗^L_Ŝ S_m)[1/m!] ≃ Ω^•_{X^{(m)}/S_m}[1/m!]` as complexes of sheaves of
`S_m[1/m!]`-modules (`awaySheaf`). -/
theorem qcomp_away (_hf : Smooth f) (M : GlobalModel f) (m : ℕ+) : awaySheaf M m := by
  obtain ⟨_, h⟩ := awayPinned_nonempty M m
  exact h.awaySheaf

variable (p : Nat.Primes)

/-- Paper: Complete Theorem A.6.1.7(i), p. 565, display (A.6.1.9) (`eq:qcompprime`); proof pp. 82–83. For `X`
smooth over `S`, a prime `p` and a coherent Kan model `K` (Proposition 4.2.12), there are a model `M`
of `𝒦_X` with the descent package of `K` (`Descent`, Proposition 5.8.19), a `q`-crystalline complex
`B` with chart identifications `Q` on the same complex, and a prismatic complex `Δ`, such that
* `(𝒦_X)^{∧,L}_p ≃ (i_p)_* qΩ_{𝔛_p/D_p}` with its stated pullbacks: the comparison is pinned on
  charts to the chart identifications of `M` and `Q` (`pinned`), and for the `D_p`-linear completion
  `L` it is a comparison of presheaves of complexes of `D_p`-modules (`primeRoof`);
* `(i_p)_* qΩ_{𝔛_p/D_p} ≃ (i_p)_* Δ_{𝔛_p^{(1)}/D_p}` in the derived category of sheaves of
  `D_p`-modules.
The model, the complexes and the comparisons are chosen jointly; naturality is `qcomp_natural`. -/
theorem qcomp_prime (_hf : Smooth f) {Ch : Choices} (K : KanModel Ch) (_H : Coherent K) :
    ∃ (M : GlobalModel f) (Q : QCrysComplex p f) (B : QSite p f) (Δ : DeltaSite p f),
      Descent M K ∧ pinned p M Q ∧ Q.I = B.I ∧
      Nonempty (DerivedCategory.Q.obj B.I ≅ DerivedCategory.Q.obj Δ.J) ∧
      ∀ L : DPCompletion p, ∃ e, primeRoof p L M B e := by
  sorry

end Comparisons

section Naturality

/-- Paper: Complete Theorem A.6.1.7(i), p. 565 ("the following isomorphisms of complexes of sheaves on
`(X₀)_ét` are natural for `S`-morphisms of smooth schemes. Here `m ≥ 1` and `p` is any prime"),
for all three formulas, with the proof, pp. 82–83. There is one sheaf pullback `D : Action` of `𝒦`
(Definition 5.9.1) such that
* its reductions modulo `h` are the ordinary de Rham pullbacks (`OrdinarySquares`) and its
  localized reductions modulo `hᵐ` are the relative de Rham pullbacks, under chart identifications
  that are the components of the sheaf comparison (6.1.6) (`AwaySquares`, pinned by `awayPinned`);
* (6.1.5) and (6.1.6) hold for its models (`integralSpecial`, `awaySheaf`);
* for every prime `p`, with the `D_p`-linear completion `L`, there is a selected `q`-crystalline
  system (`Selected`, Lemma 6.1.6) for which the first comparison of (6.1.7) carries the completed
  pullbacks of `𝒦` to the pullbacks of the system (`primeNat`), the second carries the pullbacks
  of the `q`-crystalline complexes to those of the prismatic complexes, whose pullbacks are pinned
  on affines by the graph comparison (`prismSquares`, including `PrismSelected`), and for
  every smooth `X` the comparison is pinned on charts (`pinned`), the two complexes are isomorphic
  as sheaf complexes, and the global comparisons of (6.1.9) hold (`globalPrime`). -/
theorem qcomp_natural :
    ∃ D : Action, OrdinarySquares D ∧ (∀ m : ℕ+, AwaySquares D m) ∧
      (∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)) (hf : Smooth f),
        integralSpecial (D.M f hf) ∧ ∀ m : ℕ+, awaySheaf (D.M f hf) m) ∧
      ∀ p : Nat.Primes, ∃ (L : DPCompletion p) (sys : QSystem p),
        Selected p sys ∧ primeNat p D L sys ∧ prismSquares p sys ∧
        ∀ {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S)) (hf : Smooth f),
          (∃ Q : QCrysComplex p f, Q.I = (sys.B f hf).I ∧ pinned p (D.M f hf) Q) ∧
          Nonempty (DerivedCategory.Q.obj (sys.B f hf).I ≅
            DerivedCategory.Q.obj (sys.Δ f hf).J) ∧
          globalPrime p (D.M f hf) L (sys.B f hf) (sys.Δ f hf) := by
  sorry

end Naturality

section Sections

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S))

/-- Paper: Complete Theorem A.6.1.7(ii), p. 565, display (A.6.1.10) (`eq:qcompordinarycrys`); proof p. 83 ("take
derived global sections in (6.1.5). They commute with the cone of multiplication by `h`"). For `X`
smooth over `S`, `C_q(X) ⊗^L_Ŝ ℤ ≃ RΓ((X₀/ℤ)_cris, 𝒪_cris)`, the crystalline cohomology over the
general base `ℤ` of [M] (`GlobalCris`, the formalization of [M] = Masullo, *Crystalline cohomology
over general bases*), obtained by taking global sections of (6.1.5): with the data of (6.1.5)
(ordinary forms `Ω`, their K-injective resolution `J`, an `h`-torsion-free model `T` of the sections
of `𝒦_X` and a strict roof `l`, `r` over `ℤ` from `V ↦ T(V) ⊗_Ŝ ℤ` to `V ↦ RΓ(V, Ω)`),
`C_q(X) ⊗^L_Ŝ ℤ` (`totalDerivedExtensionScalars` along `q ↦ 1`) is computed by `T(X₀) ⊗_Ŝ ℤ`, the
global sections of the roof identify it with `RΓ(X₀, Ω)`, and this is represented by a complex `L`
of abelian groups computing the crystalline sections of the structure crystal of the situation `H`
with base `Spec ℤ` (trivial divided powers) and `H.X ≅ X₀` ([M, Theorem 6.2.1 and Corollary 6.2.4]
for the identity embedding).
Deviation: the identifications at the two ends (with `C_q(X) ⊗^L_Ŝ ℤ` and with the crystalline
sections) are asserted to exist; the crystalline side lives in `D⁺` of abelian groups in universe 1
(`uliftFunctor`). -/
theorem qcomp_crys (_hf : Smooth f) (M : GlobalModel f) (H : GlobalCris.Situation.{0})
    (_hS : H.S = Crystalline.trivialDividedPowerScheme (Spec (CommRingCat.of ℤ)))
    (_hX : H.X ≅ EtaleSite.thickening f 0) :
    let F := (totalDerivedExtensionScalars.{0, 0, 0} ADII.completedBaseAug).functor
    let V := forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat ⋙ AddCommGrpCat.uliftFunctor.{1, 0}
    let Z := EtaleSite.thickening f 0
    let U := (ModuleCat.restrictScalars (Int.castRingHom Sh)).mapHomologicalComplex (.up ℤ)
    let E := (ModuleCat.extendScalars.{0, 0, 0} ADII.completedBaseAug).mapHomologicalComplex (.up ℤ)
    ∃ (Ω : EtaleSite.OrdinaryForms Z)
      (J : CochainComplex (Sheaf Z.smallEtaleTopology (ModuleCat.{0} Sh)) ℤ)
      (ι : Ω.complex.extend ComplexShape.embeddingUpNat ⟶ J)
      (T : Z.Etaleᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ)
      (W : Z.Etaleᵒᵖ ⥤ CochainComplex (ModuleCat.{0} ℤ) ℤ) (l : W ⟶ T ⋙ E)
      (r : W ⟶ secFunctor Sh J ⋙ U) (L : CochainComplex (ModuleCat.{0} ℤ) ℕ),
      QuasiIso ι ∧ J.IsKInjective ∧ common T (secFunctor Sh M.I) ∧
      (∀ c n, Function.Injective (fun x : (T.obj c).X n ↦ hSh • x)) ∧
      (∀ c, QuasiIso (l.app c) ∧ QuasiIso (r.app c)) ∧
      Nonempty (F.obj (DerivedCategory.Q.obj (Cq M)) ≅
        DerivedCategory.Q.obj ((T ⋙ E).obj (op (topEtale _)))) ∧
      Nonempty (DerivedCategory.Q.obj (L.extend ComplexShape.embeddingUpNat) ≅
        DerivedCategory.Q.obj ((secFunctor Sh J ⋙ U).obj (op (topEtale _)))) ∧
      Nonempty ((GlobalCris.toDerivedPlus _).obj ((V.mapHomologicalComplex _).obj L) ≅
        (GlobalCris.crystallineSections H).obj (GlobalCris.structureCrystal H)) := by
  sorry

/-- Paper: Complete Theorem A.6.1.7(ii), p. 565, display (A.6.1.11), first two terms, with Proposition 5.8.13 and
the proof, p. 83 ("use the isomorphism `R lim_{m,N} Rπ_* 𝒪^res_{m,N} ≃ 𝒦_X` of Proposition 5.8.13.
Derived sections commute with these limits"). For a choice of resolutions `D`, with the precision
levels `𝒪^res_{m,N}` along the cofinal diagonal (`diagPrecision`) resolved by K-injective complexes
`I_n`: their direct images to `(X₀)_ét`, on global sections, have a homotopy limit `L`, and
`RΓ(𝒫_X^prec, 𝒪^res) = A_q(X) ≃ L ≃ RΓ(X₀, 𝒦_X)` (the latter lifted to universe 1 by `hatCx`). The
derived `p`-completions of these isomorphisms are the first two isomorphisms of (6.1.9). -/
@[expose] def siteTerms (D : Resolved f) : Prop :=
  letI := resDirect_additive D.F
  let Z := HomologicalComplex.single (Sheaf (resTopology D.F) (ModuleCat.{1} ShU))
    (ComplexShape.up ℤ) 0
  let Pd := (resDirect D.F).mapHomologicalComplex (ComplexShape.up ℤ)
  let T := diagPrecision.op ⋙ precLevels D.F D.O ⋙ Z
  let U := HomologicalComplex.quasiIso (ModuleCat.{1} ShU) (.up ℤ)
  let V := (sheafSections (EtaleSite.thickening f 0).smallEtaleTopology
    (ModuleCat.{1} ShU)).obj (op (topEtale _))
  ∃ (I : ℕᵒᵖ ⥤ CochainComplex (Sheaf (resTopology D.F) (ModuleCat.{1} ShU)) ℤ) (r : T ⟶ I)
    (L : CochainComplex (ModuleCat.{1} ShU) ℤ)
    (c : (Functor.const ℕᵒᵖ).obj L ⟶ I ⋙ Pd ⋙ V.mapHomologicalComplex (.up ℤ)),
    (∀ n, QuasiIso (r.app n) ∧ (I.obj n).IsKInjective) ∧ IsHomotopyLimitCone U c ∧
    Nonempty (DerivedCategory.Q.obj (Aq D.F D.I) ≅ DerivedCategory.Q.obj L) ∧
    Nonempty (DerivedCategory.Q.obj L ≅ DerivedCategory.Q.obj
      ((secFunctor ShU ((hatCx _).obj D.M.I)).obj (op (topEtale _))))

/-- Paper: Complete Theorem A.6.1.7(ii), p. 565 ("On the resolution site the pullbacks are the maps obtained by
transport along its comparison with `𝒦_X`"), and the proof, p. 83 ("the pullback for `a : X → Y` is
the composite of its comparison for `Y`, the pullback on `C_q`, and the inverse comparison for
`X`"). The transported pullback `e_Y ∘ pull ∘ e_X⁻¹`. -/
@[expose] def transportPull {C : Type*} [Category* C] {A A' B B' : C} (eY : A ≅ B) (pull : B ⟶ B')
    (eX : A' ≅ B') : A ⟶ A' :=
  eY.hom ≫ pull ≫ eX.inv

/-- Paper: Complete Theorem A.6.1.7(ii), proof, p. 565 ("Successive composites cancel the intermediate
comparison"). Transported pullbacks compose: the intermediate comparison cancels. -/
theorem transportPull_comp {C : Type*} [Category* C] {A A' A'' B B' B'' : C} (eZ : A ≅ B)
    (pb : B ⟶ B') (eY : A' ≅ B') (pa : B' ⟶ B'') (eX : A'' ≅ B'') :
    transportPull eZ pb eY ≫ transportPull eY pa eX = transportPull eZ (pb ≫ pa) eX := by
  simp only [transportPull, Category.assoc, Iso.inv_hom_id_assoc]

variable (p : Nat.Primes)

/-- Paper: Complete Theorem A.6.1.7(ii), p. 565, display (A.6.1.11) (`eq:qcompsitepadic`), TeX 5787–5801; proof
p. 83. For `X` smooth over `S`, choices of resolutions exist, and for each of them the site terms are
identified with `C_q(X)` (`siteTerms`, whose derived `p`-completions are the first two isomorphisms
of (6.1.9)), and for the `D_p`-linear completion `L` there are a `q`-crystalline complex and a
prismatic complex with `C_q(X)^{∧,L}_p ≃ RΓ_{q-cris}(𝔛_p/D_p) ≃ RΓ_Δ(𝔛_p^{(1)}/D_p)` in `D(D_p)`
for the model `D.M` of the resolution (`globalPrime`). Pullbacks on the site terms are transported
(`transportPull`).
Deviation: derived `p`-completion is formalized over `Ŝ` in universe 0 only; the completions of the
universe-1 isomorphisms of `siteTerms` are not restated. -/
theorem qcomp_site_padic (_hf : Smooth f) :
    Nonempty (Resolved f) ∧ ∀ D : Resolved f, siteTerms f D ∧
      ∀ L : DPCompletion p, ∃ (B : QSite p f) (Δ : DeltaSite p f), globalPrime p D.M L B Δ := by
  sorry

/-- Paper: Complete Theorem A.6.1.7(iii), p. 565, display (A.6.1.12) (`eq:qcomppresentationpadic`); proof p. 83.
For an affine `X = Spec R` (an étale chart `c` mapping isomorphically to `X`) with étale coordinates
`g` and a presentation `T` of the chart with section `j_f : q-Ω^•_{R,g} → Ω^∧_{qD(v)}`:
* `c_f`, the derived `p`-completion of `j_f⁻¹`, is an isomorphism
  `(Ω^∧_{qD(v)})^{∧,L}_p ≃ (q-Ω^•_{R,g})^{∧,L}_p` (stated for `j_f` itself);
* `(q-Ω^•_{R,g})^{∧,L}_p ≃ C_q(Spec R)^{∧,L}_p ≃ RΓ_{q-cris}(𝔛_p/D_p)`: since `c` covers `X`, the
  restriction maps from global sections to the sections over the chart are isomorphisms for `𝒦_X`
  and for `Q`, so the chart identifications of `M` and `Q` compute the global terms.
Deviation: `T` is any `FramedPresentation` of the chart (the standard étale presentations of
Proposition 3.3.14, p. 18, are a special case, `StandardEtale.comparison`). The compatibility with affine
pullbacks and coordinate changes ("These identifications respect the affine pullbacks and the
changes of étale coordinates") is `QCrysComplex.chart_map` (`qSite_chart`); the flag-site variant is
`qcomp_flag`. -/
theorem qcomp_presentation (M : GlobalModel f) (Q : QCrysComplex p f) (c : EtaleChartOver f)
    (_hc : IsIso c.map) (T : FramedPresentation c.chart) :
    IsIso ((pCompletionD p).map (overHat.map T.j)) ∧
      IsIso (DerivedCategory.Q.map ((secFunctor Sh M.I).map (toTop c.fibreObj).op)) ∧
      IsIso (DerivedCategory.Q.map
        ((resDp p).map ((secFunctor Dp[p] Q.I).map (toTop c.fibreObj).op))) := by
  have : IsIso (overHat.map T.j) := T.isIso_j
  obtain ⟨⟨g, hg1, hg2⟩⟩ : IsIso c.fibreTo :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := MorphismProperty.isomorphisms Scheme) c.isPullback_fibreTo _hc
  have : IsIso (toTop c.fibreObj) := by
    refine ⟨⟨MorphismProperty.Over.homMk g hg2 trivial, ?_, ?_⟩⟩
    · exact MorphismProperty.Over.Hom.ext hg1
    · exact MorphismProperty.Over.Hom.ext hg2
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- Paper: Complete Theorem A.6.1.7(iii), p. 565 ("Equivalently we may begin with `RΓ(𝒫_I, 𝒟_I)^{∧,L}_p`, where
`I` indexes a family of presentations with distinguished presentation `f`"), and the proof, p. 83
("For the flag site, apply Propositions 5.4.4 and 5.5.7 before completing at `p`"). For a family of
presentations `D` with distinguished framed presentation `D.framed` (section `j_f`), the completed
flag complex `RΓ(𝒫_I, 𝒟_I)^{∧,L}_p` is identified both with `(Ω^∧_{qD(v)})^{∧,L}_p` (`e`) and with
`(q-Ω^•_{R,g})^{∧,L}_p` (`b`), compatibly with the completed section: `b ≫ (j_f)^∧ = e`. So the
first arrow of the flag version of (6.1.10) is the inverse of the completed section. -/
@[expose] def flagged {R : Type} [CommRing R] [Algebra S R] {I : Type} (D : FlagFamily R I) : Prop :=
  let A := DerivedCategory.Q.obj
    ((altComplex (flagCoeffSh D.toFlagData)).extend ComplexShape.embeddingUpNat)
  let F := pCompletionD p
  ∃ (e : F.obj A ≅ F.obj (overHat.obj D.framed.complex))
    (b : F.obj A ≅ F.obj (overHat.obj D.chart.complex)),
    b.hom ≫ F.map (overHat.map D.framed.j) = e.hom

/-- Paper: Complete Theorem A.6.1.7(iii), p. 565, flag version of display (A.6.1.12); proof p. 83. Every family of
presentations with chosen equations is `flagged` at its distinguished presentation. -/
theorem qcomp_flag {R : Type} [CommRing R] [Algebra S R] {I : Type} (D : FlagFamily R I) :
    flagged p D := by
  obtain ⟨e0⟩ := (flagCoeffAlexander D).2.1
  let K := (Masullo.ADII.ToricPresentation.hCompletion.mapHomologicalComplex (.up ℕ)).obj
    D.chart.complex
  let eK : ((ModuleCat.uliftFunctor.{0, 0} Sh).mapHomologicalComplex (.up ℕ)).obj K ≅ K :=
    HomologicalComplex.Hom.isoOfComponents
      (fun _ ↦
        { hom := ModuleCat.ofHom
            { toFun := ULift.down, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
          inv := ModuleCat.ofHom
            { toFun := ULift.up, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
          hom_inv_id := rfl
          inv_hom_id := rfl })
      (fun _ _ _ ↦ rfl)
  let e1 : overHatU.{0}.obj D.chart.complex ≅ overHat.obj D.chart.complex :=
    DerivedCategory.Q.mapIso
      ((ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{0} Sh)).mapIso eK)
  let b := (pCompletionD p).mapIso (e0 ≪≫ e1)
  have : IsIso (overHat.map D.framed.j) := D.framed.isIso_j
  exact ⟨b ≪≫ asIso ((pCompletionD p).map (overHat.map D.framed.j)), b, rfl⟩

section Sec6FlagHelpers

private theorem sec6_hCompletion_of_isIso :
    IsIso (Masullo.ADII.ToricPresentation.hCompletion.map
      (ModuleCat.ofHom (AdicCompletion.of (Ideal.span (Set.singleton h)) S))) := by
  let Ih : Ideal S := Ideal.span (Set.singleton h)
  have hfg : Ih.FG := Submodule.fg_span_singleton h
  have hcomp : IsAdicComplete Ih Sh := AdicCompletion.isAdicComplete hfg
  have hbij : Function.Bijective (AdicCompletion.of Ih Sh) :=
    AdicCompletion.of_bijective_iff.mpr hcomp
  rw [ConcreteCategory.isIso_iff_bijective]
  have heq : (Masullo.ADII.ToricPresentation.hCompletion.map
      (ModuleCat.ofHom (AdicCompletion.of Ih S)) : Sh → AdicCompletion Ih Sh) =
      (AdicCompletion.of Ih Sh : Sh → AdicCompletion Ih Sh) := by
    funext x
    obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective Ih S x
    apply AdicCompletion.ext
    intro n
    change Submodule.Quotient.mk (AdicCompletion.of Ih S (a.val n)) =
      Submodule.Quotient.mk (AdicCompletion.mk Ih S a)
    rw [Submodule.Quotient.eq, AdicCompletion.pow_smul_top_eq_ker_eval hfg, LinearMap.mem_ker,
      map_sub, AdicCompletion.eval_of]
    exact sub_self _
  rw [heq]
  exact hbij

private theorem sec6_single_retract_chart0 :
    ∃ (i : DerivedCategory.Q.obj
          ((HomologicalComplex.single (ModuleCat.{0} Sh) (.up ℤ) 0).obj (ModuleCat.of Sh Sh)) ⟶
        overHat.obj (Graph.identityChart 0).complex)
      (r : overHat.obj (Graph.identityChart 0).complex ⟶
        DerivedCategory.Q.obj
          ((HomologicalComplex.single (ModuleCat.{0} Sh) (.up ℤ) 0).obj (ModuleCat.of Sh Sh))),
      i ≫ r = 𝟙 _ := by
  let Ih : Ideal S := Ideal.span (Set.singleton h)
  let A := AdicCompletion (hIdeal P[0]) P[0]
  let e0 : P[0] ≃ₐ[S] S := MvPolynomial.isEmptyAlgEquiv S (Fin 0)
  have hle : hIdeal P[0] ≤ Ih.comap e0.toAlgHom := by
    rw [hIdeal, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    change e0 (algebraMap S P[0] h) ∈ Ih
    rw [e0.commutes]
    exact Ideal.subset_span rfl
  let toSh : A →ₗ[S] Sh := (AdicCompletion.mapₐ e0.toAlgHom hle).toLinearMap
  let S0 : CochainComplex (ModuleCat.{0} S) ℕ :=
    (HomologicalComplex.single (ModuleCat.{0} S) (.up ℕ) 0).obj (ModuleCat.of S S)
  let Sh0 : CochainComplex (ModuleCat.{0} S) ℕ :=
    (HomologicalComplex.single (ModuleCat.{0} S) (.up ℕ) 0).obj (ModuleCat.of S Sh)
  let G0 := (Graph.identityChart 0).complex
  have hG0_zero : ∀ n : ℕ, n ≠ 0 → IsZero (G0.X n) := by
    intro n hn
    cases n with
    | zero => exact (hn rfl).elim
    | succ k =>
      rw [ModuleCat.isZero_iff_subsingleton]
      change Subsingleton ((Fin (k + 1) ↪o Fin 0) → A)
      have : IsEmpty (Fin (k + 1) ↪o Fin 0) := ⟨fun f ↦ Fin.elim0 (f 0)⟩
      infer_instance
  let i0 : ModuleCat.of S S ⟶ G0.X 0 :=
    ModuleCat.ofHom
      { toFun := fun s _ ↦ algebraMap S A s
        map_add' := fun x y ↦ by funext _; exact map_add _ x y
        map_smul' := fun r x ↦ by
          funext _
          change algebraMap S A (r * x) = r • algebraMap S A x
          rw [map_mul, Algebra.smul_def] }
  let p0 : G0.X 0 ⟶ ModuleCat.of S Sh :=
    ModuleCat.ofHom
      { toFun := fun ω ↦ toSh (ω (RelEmbedding.refl _))
        map_add' := fun x y ↦ map_add toSh _ _
        map_smul' := fun r x ↦ map_smul toSh r _ }
  let iC : S0 ⟶ G0 :=
    { f := fun n ↦
        if hn : n = 0 then
          eqToHom (by subst hn; rfl) ≫
            (HomologicalComplex.singleObjXSelf (.up ℕ) 0 (ModuleCat.of S S)).hom ≫
            i0 ≫ eqToHom (by subst hn; rfl)
        else 0
      comm' := fun m n hmn ↦ by
        by_cases hn : n = 0
        · subst hn
          simp only [ComplexShape.up_Rel] at hmn
          omega
        · exact (hG0_zero n hn).eq_of_tgt _ _ }
  let pC : G0 ⟶ Sh0 :=
    { f := fun n ↦
        if hn : n = 0 then
          eqToHom (by subst hn; rfl) ≫ p0 ≫
            (HomologicalComplex.singleObjXSelf (.up ℕ) 0 (ModuleCat.of S Sh)).inv ≫
            eqToHom (by subst hn; rfl)
        else 0
      comm' := fun m n hmn ↦ by
        by_cases hn : n = 0
        · subst hn
          simp only [ComplexShape.up_Rel] at hmn
          omega
        · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn).eq_of_tgt _ _ }
  have hcomp : iC ≫ pC = (HomologicalComplex.single (ModuleCat.{0} S) (.up ℕ) 0).map
      (ModuleCat.ofHom (AdicCompletion.of Ih S)) := by
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn
      simp only [HomologicalComplex.comp_f, iC, pC, ↓reduceDIte, eqToHom_refl, Category.comp_id,
        Category.id_comp, HomologicalComplex.single_map_f_self, Category.assoc]
      congr 1
      rw [← Category.assoc]
      have hip : i0 ≫ p0 = ModuleCat.ofHom (AdicCompletion.of Ih S) := by
        refine ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_)
        exact AlgHom.commutes (AdicCompletion.mapₐ e0.toAlgHom hle) s
      rw [hip]
    · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn).eq_of_tgt _ _
  let H := Masullo.ADII.ToricPresentation.hCompletion
  have hiso0 : IsIso (H.map (ModuleCat.ofHom (AdicCompletion.of Ih S))) :=
    sec6_hCompletion_of_isIso
  let HC := H.mapHomologicalComplex (.up ℕ)
  let H0 := (HC.obj S0).extend ComplexShape.embeddingUpNat
  let T0 := (HomologicalComplex.single (ModuleCat.{0} Sh) (.up ℤ) 0).obj (ModuleCat.of Sh Sh)
  have hH0_zero : ∀ k : ℤ, k ≠ 0 → IsZero (H0.X k) := by
    intro k hk
    by_cases hkn : ∃ n : ℕ, ComplexShape.embeddingUpNat.f n = k
    · obtain ⟨n, rfl⟩ := hkn
      have hn : n ≠ 0 := fun h0 ↦ hk (by subst h0; rfl)
      have hz : IsZero (S0.X n) := HomologicalComplex.isZero_single_obj_X _ _ _ _ hn
      exact (H.map_isZero hz).of_iso
        (((HC.obj S0).extendXIso ComplexShape.embeddingUpNat rfl))
    · exact (HC.obj S0).isZero_extend_X ComplexShape.embeddingUpNat k (fun n hn ↦ hkn ⟨n, hn⟩)
  let e0X : T0.X 0 ≅ H0.X 0 :=
    HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ModuleCat.of Sh Sh) ≪≫
      H.mapIso (HomologicalComplex.singleObjXSelf (.up ℕ) 0 (ModuleCat.of S S)).symm ≪≫
      ((HC.obj S0).extendXIso ComplexShape.embeddingUpNat rfl).symm
  let eT : T0 ≅ H0 :=
    HomologicalComplex.Hom.isoOfComponents
      (fun k ↦
        if hk : k = 0 then
          eqToIso (by subst hk; rfl) ≪≫ e0X ≪≫ eqToIso (by subst hk; rfl)
        else
          (HomologicalComplex.isZero_single_obj_X _ _ _ _ hk).iso (hH0_zero k hk))
      (fun j k hjk ↦ by
        by_cases hj : j = 0
        · subst hj
          have hk : k ≠ 0 := by
            intro h0
            subst h0
            simp only [ComplexShape.up_Rel, zero_add, one_ne_zero] at hjk
          exact (hH0_zero k hk).eq_of_tgt _ _
        · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hj).eq_of_src _ _)
  let eC : HC.obj S0 ≅ HC.obj Sh0 := by
    let φ := HC.map (iC ≫ pC)
    have hcompIso : ∀ n : ℕ, IsIso (φ.f n) := by
      intro n
      change IsIso ((HC.map (iC ≫ pC)).f n)
      rw [hcomp]
      by_cases hn : n = 0
      · subst hn
        have heq : (HC.map ((HomologicalComplex.single (ModuleCat.{0} S) (.up ℕ) 0).map
            (ModuleCat.ofHom (AdicCompletion.of Ih S)))).f 0 =
            H.map (HomologicalComplex.singleObjXSelf (.up ℕ) 0 (ModuleCat.of S S)).hom ≫
              H.map (ModuleCat.ofHom (AdicCompletion.of Ih S)) ≫
              H.map (HomologicalComplex.singleObjXSelf (.up ℕ) 0 (ModuleCat.of S Sh)).inv := by
          change H.map (((HomologicalComplex.single (ModuleCat.{0} S) (.up ℕ) 0).map
            (ModuleCat.ofHom (AdicCompletion.of Ih S))).f 0) = _
          rw [HomologicalComplex.single_map_f_self, H.map_comp, H.map_comp]
        rw [heq]
        infer_instance
      · have h1 : IsZero (H.obj (S0.X n)) :=
          H.map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn)
        have h2 : IsZero (H.obj (Sh0.X n)) :=
          H.map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn)
        exact ⟨⟨0, h1.eq_of_src _ _, h2.eq_of_src _ _⟩⟩
    exact HomologicalComplex.Hom.isoOfComponents
      (fun n ↦ @asIso _ _ _ _ (φ.f n) (hcompIso n))
      (fun i j _ ↦ φ.comm i j)
  have heC_hom : eC.hom = HC.map (iC ≫ pC) := rfl
  let eOver : overHat.obj S0 ≅ overHat.obj Sh0 :=
    DerivedCategory.Q.mapIso ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso eC)
  have heOver_hom : eOver.hom = overHat.map (iC ≫ pC) := rfl
  let eTOver : DerivedCategory.Q.obj T0 ≅ overHat.obj S0 := DerivedCategory.Q.mapIso eT
  refine ⟨eTOver.hom ≫ overHat.map iC,
    overHat.map pC ≫ eOver.inv ≫ eTOver.inv, ?_⟩
  calc
    (eTOver.hom ≫ overHat.map iC) ≫ overHat.map pC ≫ eOver.inv ≫ eTOver.inv =
      eTOver.hom ≫ (overHat.map iC ≫ overHat.map pC) ≫ eOver.inv ≫ eTOver.inv := by
        simp only [Category.assoc]
    _ = eTOver.hom ≫ (eOver.hom ≫ eOver.inv) ≫ eTOver.inv := by
        rw [← overHat.map_comp, ← heOver_hom, Category.assoc]
    _ = 𝟙 _ := by rw [Iso.hom_inv_id, Category.id_comp, Iso.hom_inv_id]

private theorem sec6_chart0_pCompletion_ne_zero (p : Nat.Primes) :
    ¬ IsZero ((pCompletionD p).obj (overHat.obj (Graph.identityChart 0).complex)) := by
  intro hz
  obtain ⟨i, r, hir⟩ := sec6_single_retract_chart0
  have hz' : IsZero ((pCompletionD p).obj (DerivedCategory.Q.obj
      ((HomologicalComplex.single (ModuleCat.{0} Sh) (.up ℤ) 0).obj (ModuleCat.of Sh Sh)))) := by
    rw [IsZero.iff_id_eq_zero] at hz ⊢
    calc
      𝟙 _ = (pCompletionD p).map i ≫ 𝟙 _ ≫ (pCompletionD p).map r := by
            rw [Category.id_comp, ← CategoryTheory.Functor.map_comp, hir,
              CategoryTheory.Functor.map_id]
      _ = (pCompletionD p).map i ≫ 0 ≫ (pCompletionD p).map r := by rw [hz]
      _ = 0 := by rw [Limits.zero_comp, Limits.comp_zero]
  exact (completion_witness p).1 (hz'.of_iso ((pCompletionDIso p).app _).symm)

private theorem sec6_line_pCompletion_ne_zero (p : Nat.Primes) {d : ℕ} (g : Chart S P[1] d) :
    ¬ IsZero ((pCompletionD p).obj (overHat.obj g.complex)) := by
  intro hz
  let Y : AffineChart := ⟨CommAlgCat.of S P[0], 0, Graph.identityChart 0⟩
  let X : AffineChart := ⟨CommAlgCat.of S P[1], 1, Graph.identityChart 1⟩
  let ι : P[0] →ₐ[S] P[1] := MvPolynomial.rename Fin.elim0
  let ρ : P[1] →ₐ[S] P[0] := MvPolynomial.aeval (fun _ ↦ (0 : P[0]))
  have hρι : ρ.comp ι = AlgHom.id S P[0] := by
    ext x
    exact Fin.elim0 x
  have hcomp : AffineChart.map (X := Y) (Y := X) ι ≫ AffineChart.map (X := X) (Y := Y) ρ =
      𝟙 Y.object :=
    (AffineChart.map_comp (X := Y) (Y := X) (Z := Y) ι ρ).symm.trans
      (by rw [hρι, AffineChart.map_id])
  let eCh : X.object ≅ overHat.obj g.complex :=
    @asIso _ _ _ _ (AffineChart.change (R := CommAlgCat.of S P[1]) (Graph.identityChart 1) g)
      (AffineChart.change_isIso (R := CommAlgCat.of S P[1]) (Graph.identityChart 1) g)
  have hz1 : IsZero ((pCompletionD p).obj X.object) :=
    hz.of_iso ((pCompletionD p).mapIso eCh)
  have hz0 : IsZero ((pCompletionD p).obj Y.object) := by
    rw [IsZero.iff_id_eq_zero] at hz1 ⊢
    calc
      𝟙 _ = (pCompletionD p).map (AffineChart.map (X := Y) (Y := X) ι) ≫ 𝟙 _ ≫
              (pCompletionD p).map (AffineChart.map (X := X) (Y := Y) ρ) := by
            rw [Category.id_comp, ← CategoryTheory.Functor.map_comp, hcomp,
              CategoryTheory.Functor.map_id]
      _ = (pCompletionD p).map (AffineChart.map (X := Y) (Y := X) ι) ≫ 0 ≫
              (pCompletionD p).map (AffineChart.map (X := X) (Y := Y) ρ) := by rw [hz1]
      _ = 0 := by rw [Limits.zero_comp, Limits.comp_zero]
  exact sec6_chart0_pCompletion_ne_zero p hz0

end Sec6FlagHelpers

/-- Paper: Complete Theorem A.6.1.7(iii), p. 565, flag version of display (A.6.1.12). Non-vacuity of `flagged`: on
the two-index family over the line of Proposition 5.5.7 (whose completed flag coefficients are
nonzero on a sequence using both labels) the condition holds, and the completed `q`-de Rham complex
of the distinguished chart is nonzero. -/
theorem flagged_witness :
    ∃ D : FlagFamily P[1] Bool, flagged p D ∧
      Nontrivial ((flagCoeffHat D.toFlagData).obj ⟨1, ![false, true]⟩) ∧
      ¬ IsZero ((pCompletionD p).obj (overHat.obj D.chart.complex)) := by
  obtain ⟨D, _, _, _, hnt⟩ := flagFamily_witness
  exact ⟨D, qcomp_flag p D, hnt, sec6_line_pCompletion_ne_zero p D.chart⟩

end Sections

section Line

variable (p : Nat.Primes)

/-- Paper: Complete Example A.6.1.8, p. 567, display (A.6.1.13) (`eq:i46-line-specializations`). On the affine
line `X = Spec S[T]` with its standard coordinate: `d_q(T^p) = [p]_q T^{p-1} dT` (the Jackson
derivative of the identity chart in the completed ring); `[p]_q ≡ p` in `D_p/(h)`, so the reduction
is the ordinary `p T^{p-1} dT`; `[p]_q ≡ 0` in `D_p/(d_p)`, so `T^p` is a cocycle there; and the
Frobenius `φ̄ : D_p/(h) → D_p/(d_p)` relates them: it is induced by `φ` (which descends because
`φ(h) = h d_p`) and carries the coefficient `p` of the ordinary differential to `p`, which is nonzero in
`D_p/(d_p)` (the ring `ℤ_p[ζ_p]`), so the two specializations are genuinely different. -/
theorem line_specializations :
    let H := AdicCompletion (hIdeal P[1]) P[1]
    (Graph.identityChart 1).jackson 0 (algebraMap P[1] H (MvPolynomial.X 0 ^ p.val)) =
        algebraMap S H (qInt p.val) * algebraMap P[1] H (MvPolynomial.X 0 ^ (p.val - 1)) ∧
      Ideal.Quotient.mk (Ideal.span {algebraMap S Dp[p] h}) (algebraMap S Dp[p] (qInt p.val)) =
        (p.val : Dp[p] ⧸ Ideal.span {algebraMap S Dp[p] h}) ∧
      Ideal.Quotient.mk (Ideal.span {algebraMap S Dp[p] (qInt p.val)})
        (algebraMap S Dp[p] (qInt p.val)) = 0 ∧
      frobBar p (Ideal.Quotient.mk _ (p.val : Dp[p])) =
        (p.val : Dp[p] ⧸ Ideal.span {algebraMap S Dp[p] (qInt p.val)}) ∧
      (p.val : Dp[p] ⧸ Ideal.span {algebraMap S Dp[p] (qInt p.val)}) ≠ 0 := by
  dsimp only
  have : Fact p.val.Prime := ⟨p.property⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · let g := Graph.identityChart 1
    have hcoord : g.coord 0 = algebraMap P[1] (AdicCompletion (hIdeal P[1]) P[1]) (MvPolynomial.X 0) := by
      rw [Chart.coord, Graph.identityChart_map]
      rfl
    have hsc : g.scaling 0 (g.coord 0) =
        algebraMap S (AdicCompletion (hIdeal P[1]) P[1]) Polynomial.X * g.coord 0 := by
      simpa only [↓reduceIte] using (g.scaling_spec 0).2.2.2 0
    have hp1 : p.val - 1 + 1 = p.val := Nat.sub_add_cancel p.property.one_lt.le
    refine (g.existsUnique_difference 0
        (algebraMap P[1] (AdicCompletion (hIdeal P[1]) P[1]) (MvPolynomial.X 0 ^ p.val))).unique
      (g.jackson_spec 0 _) ?_
    rw [map_pow, map_pow, ← hcoord, map_pow, hsc, mul_pow, ← sub_one_mul]
    have hpow : g.coord 0 * g.coord 0 ^ (p.val - 1) = g.coord 0 ^ p.val := by
      rw [← pow_succ', hp1]
    have hq : algebraMap S (AdicCompletion (hIdeal P[1]) P[1]) h *
          algebraMap S (AdicCompletion (hIdeal P[1]) P[1]) (qInt p.val) =
        algebraMap S (AdicCompletion (hIdeal P[1]) P[1]) Polynomial.X ^ p.val - 1 := by
      rw [← map_mul, h_mul_qInt p, Masullo.ADII.h, add_sub_cancel, map_sub, map_pow, map_one]
    calc
      algebraMap S (AdicCompletion (hIdeal P[1]) P[1]) h * g.coord 0 *
          (algebraMap S (AdicCompletion (hIdeal P[1]) P[1]) (qInt p.val) * g.coord 0 ^ (p.val - 1)) =
        (algebraMap S (AdicCompletion (hIdeal P[1]) P[1]) h *
            algebraMap S (AdicCompletion (hIdeal P[1]) P[1]) (qInt p.val)) *
          (g.coord 0 * g.coord 0 ^ (p.val - 1)) := by ring
      _ = (algebraMap S (AdicCompletion (hIdeal P[1]) P[1]) Polynomial.X ^ p.val - 1) *
            g.coord 0 ^ p.val := by rw [hq, hpow]
  · have hX : Ideal.Quotient.mk (Ideal.span {algebraMap S Dp[p] h})
        (algebraMap S Dp[p] Polynomial.X) = 1 := by
      rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk (Ideal.span {algebraMap S Dp[p] h})),
        ← map_one (algebraMap S Dp[p]), ← map_sub, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [Masullo.ADII.qInt_eq_sum, map_sum, map_sum]
    simp only [map_pow, hX, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  · rw [map_natCast, map_natCast]
  · intro hp0
    have hmem : (p.val : Dp[p]) ∈ Ideal.span {algebraMap S Dp[p] (qInt p.val)} :=
      Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_natCast]; exact hp0)
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hmem
    obtain ⟨e, he⟩ := exists_apEquiv_adic p
    have heu : toAp p (qInt p.val) * e u = (p.val : PowerSeries (PadicInt p.val)) := by
      have := congrArg e hu.symm
      simpa only [map_mul, map_natCast, he] using this
    have hc0 : PowerSeries.constantCoeff (e u) = 1 := by
      have hc := congrArg PowerSeries.constantCoeff heu
      simp only [map_mul, toAp_qInt_constantCoeff, map_natCast] at hc
      have hpne : (p.val : PadicInt p.val) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
      exact mul_left_cancel₀ hpne (hc.trans (mul_one _).symm)
    have : CharP (PowerSeries (ZMod p.val)) p.val :=
      ⟨fun n ↦ by
        have hC : (n : PowerSeries (ZMod p.val)) = PowerSeries.C (n : ZMod p.val) := by
          rw [map_natCast]
        rw [hC]
        constructor
        · intro h0
          have := congrArg PowerSeries.constantCoeff h0
          rw [PowerSeries.constantCoeff_C, map_zero, ZMod.natCast_eq_zero_iff] at this
          exact this
        · intro hdvd
          rw [(ZMod.natCast_eq_zero_iff n p.val).mpr hdvd, map_zero]⟩
    let φ : PowerSeries (PadicInt p.val) →+* PowerSeries (ZMod p.val) :=
      PowerSeries.map (PadicInt.toZMod (p := p.val))
    have hφ0 : φ (toAp p (qInt p.val)) * φ (e u) = 0 := by
      rw [← map_mul, heu, map_natCast]
      exact CharP.cast_eq_zero (PowerSeries (ZMod p.val)) p.val
    have hφu : φ (e u) ≠ 0 := by
      intro h0
      have h1 := congrArg (PowerSeries.coeff 0) h0
      rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff, hc0, map_one,
        map_zero] at h1
      exact one_ne_zero h1
    have hφd : φ (toAp p (qInt p.val)) ≠ 0 := by
      intro h0
      have hmul : PowerSeries.X * φ (toAp p (qInt p.val)) =
          (PowerSeries.X : PowerSeries (ZMod p.val)) ^ p.val := by
        have h1 : toAp p h * toAp p (qInt p.val) = (1 + PowerSeries.X) ^ p.val - 1 := by
          rw [← map_mul, h_mul_qInt p, map_sub, map_pow, map_add, map_one, toAp_h]
        have h2 := congrArg φ h1
        rw [map_mul, toAp_h, PowerSeries.map_X, map_sub, map_pow, map_add, map_one,
          PowerSeries.map_X, add_pow_char, one_pow, add_sub_cancel_left] at h2
        exact h2
      rw [h0, mul_zero] at hmul
      have h1 := congrArg (PowerSeries.coeff p.val) hmul.symm
      rw [PowerSeries.coeff_X_pow_self, map_zero] at h1
      exact one_ne_zero h1
    exact (mul_eq_zero.mp hφ0).elim hφd hφu

end Line

section Perfect

variable (p : Nat.Primes)

section Sec6PerfectHelpers

private theorem sec6_dpComplete_of_iso (p : Nat.Primes)
    {Y Y' : DerivedCategory (ModuleCat.{0} Dp[p])} (e : Y ≅ Y') (hY : DpComplete p Y) :
    DpComplete p Y' := by
  intro W hW
  have := hY W hW
  exact ⟨fun f g ↦ by
    have hfg : f ≫ e.inv = g ≫ e.inv := Subsingleton.elim _ _
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using congrArg (· ≫ e.hom) hfg⟩

private theorem sec6_dpComplete_of_isZero (p : Nat.Primes)
    {Y : DerivedCategory (ModuleCat.{0} Dp[p])} (hY : IsZero Y) : DpComplete p Y :=
  fun _ _ ↦ ⟨fun _ _ ↦ hY.eq_of_tgt _ _⟩

private theorem sec6_dpComplete_of_retract (p : Nat.Primes)
    {Y Z : DerivedCategory (ModuleCat.{0} Dp[p])} (i : Y ⟶ Z) (r : Z ⟶ Y) (hir : i ≫ r = 𝟙 Y)
    (hZ : DpComplete p Z) : DpComplete p Y := by
  intro W hW
  have := hZ W hW
  exact ⟨fun f g ↦ by
    have hfg : f ≫ i = g ≫ i := Subsingleton.elim _ _
    simpa only [Category.assoc, hir, Category.comp_id] using congrArg (· ≫ r) hfg⟩

private theorem sec6_dpComplete_shift (p : Nat.Primes)
    {Y : DerivedCategory (ModuleCat.{0} Dp[p])} (n : ℤ) (hY : DpComplete p Y) :
    DpComplete p (Y⟦n⟧) := by
  intro W hW
  let Shf := shiftFunctor (DerivedCategory (ModuleCat.{0} Dp[p])) (-n)
  have hW' : IsIso (p.val • 𝟙 (W⟦-n⟧)) := by
    have heq : Shf.map (p.val • 𝟙 W) = p.val • 𝟙 (W⟦-n⟧) := by
      rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]
    rw [← heq]
    infer_instance
  have := hY (W⟦-n⟧) hW'
  let e : (Y⟦n⟧)⟦-n⟧ ≅ Y :=
    (shiftFunctorAdd' (DerivedCategory (ModuleCat.{0} Dp[p])) n (-n) 0 (add_neg_cancel n)).symm.app Y ≪≫
      (shiftFunctorZero (DerivedCategory (ModuleCat.{0} Dp[p])) ℤ).app Y
  refine ⟨fun f g ↦ ?_⟩
  have h1 : Shf.map f ≫ e.hom = Shf.map g ≫ e.hom := Subsingleton.elim _ _
  have h2 : Shf.map f = Shf.map g := by
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using congrArg (· ≫ e.inv) h1
  exact Shf.map_injective h2

private theorem sec6_dpComplete_of_distTriang (p : Nat.Primes)
    (T : Pretriangulated.Triangle (DerivedCategory (ModuleCat.{0} Dp[p])))
    (hT : T ∈ distTriang _) (h1 : DpComplete p T.obj₁) (h3 : DpComplete p T.obj₃) :
    DpComplete p T.obj₂ := by
  intro W hW
  have := h1 W hW
  have := h3 W hW
  refine ⟨fun f g ↦ ?_⟩
  have hsub : (f - g) ≫ T.mor₂ = 0 := Subsingleton.elim _ _
  obtain ⟨u, hu⟩ := Pretriangulated.Triangle.coyoneda_exact₂ T hT (f - g) hsub
  have hu0 : u = 0 := Subsingleton.elim _ _
  rw [hu0, Limits.zero_comp] at hu
  exact sub_eq_zero.mp hu.symm.symm

private theorem sec6_dpComplete_single_self (p : Nat.Primes) (n : ℤ) :
    DpComplete p (DerivedCategory.Q.obj
      ((HomologicalComplex.single (ModuleCat.{0} Dp[p]) (.up ℤ) n).obj (ModuleCat.of Dp[p] Dp[p]))) := by
  let S0 := (HomologicalComplex.single (ModuleCat.{0} Dp[p]) (.up ℤ) 0).obj (ModuleCat.of Dp[p] Dp[p])
  let Sn := (HomologicalComplex.single (ModuleCat.{0} Dp[p]) (.up ℤ) n).obj (ModuleCat.of Dp[p] Dp[p])
  have h0 : DpComplete p (DerivedCategory.Q.obj S0) := (dpComplete_witness p).1
  have hshift : DpComplete p ((DerivedCategory.Q.obj S0)⟦-n⟧) := sec6_dpComplete_shift p (-n) h0
  let e1 : (DerivedCategory.Q.obj S0)⟦-n⟧ ≅ DerivedCategory.Q.obj (S0⟦-n⟧) :=
    (DerivedCategory.Q.commShiftIso (-n)).symm.app S0
  let e2 : S0⟦-n⟧ ≅ Sn :=
    HomologicalComplex.Hom.isoOfComponents
      (fun k ↦
        if hk : k = n then
          eqToIso (by subst k; change S0.X (n + -n) = S0.X 0; rw [add_neg_cancel]) ≪≫
            HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ModuleCat.of Dp[p] Dp[p]) ≪≫
            (HomologicalComplex.singleObjXSelf (.up ℤ) n (ModuleCat.of Dp[p] Dp[p])).symm ≪≫
            eqToIso (by subst k; rfl)
        else
          have hkn : k + -n ≠ 0 := by omega
          (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (ModuleCat.of Dp[p] Dp[p]) (k + -n) hkn).iso
            (HomologicalComplex.isZero_single_obj_X (.up ℤ) n (ModuleCat.of Dp[p] Dp[p]) k hk))
      (fun j k hjk ↦ by
        by_cases hj : j = n
        · have hk : k ≠ n := by simp only [ComplexShape.up_Rel] at hjk; omega
          exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) n (ModuleCat.of Dp[p] Dp[p]) k hk).eq_of_tgt _ _
        · have hjn : j + -n ≠ 0 := by omega
          exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (ModuleCat.of Dp[p] Dp[p]) (j + -n) hjn).eq_of_src _ _)
  exact sec6_dpComplete_of_iso p (e1 ≪≫ DerivedCategory.Q.mapIso e2) hshift

private theorem sec6_dpComplete_biprod (p : Nat.Primes)
    {Y₁ Y₂ : DerivedCategory (ModuleCat.{0} Dp[p])}
    (h1 : DpComplete p Y₁) (h2 : DpComplete p Y₂) : DpComplete p (Y₁ ⊞ Y₂) := by
  intro W hW
  have := h1 W hW
  have := h2 W hW
  refine ⟨fun f g ↦ biprod.hom_ext _ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

private theorem sec6_extendScalars_additive (p : Nat.Primes) :
    (ModuleCat.extendScalars.{0, 0, 0} (shToDp p)).Additive := by
  have : (ModuleCat.extendScalars.{0, 0, 0} (shToDp p)).IsLeftAdjoint :=
    (ModuleCat.extendRestrictScalarsAdj (shToDp p)).isLeftAdjoint
  have : PreservesBinaryBiproducts (ModuleCat.extendScalars.{0, 0, 0} (shToDp p)) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  exact Functor.additive_of_preservesBinaryBiproducts _

private def sec6_extSelfIso (p : Nat.Primes) :
    (ModuleCat.extendScalars.{0, 0, 0} (shToDp p)).obj (ModuleCat.of Sh Sh) ≅
      ModuleCat.of Dp[p] Dp[p] := by
  letI : Algebra Sh Dp[p] := (shToDp p).toAlgebra
  exact LinearEquiv.toModuleIso (TensorProduct.AlgebraTensorModule.rid Sh Dp[p] Dp[p])

private theorem sec6_dpComplete_single_fin (p : Nat.Primes) (n : ℤ) :
    ∀ k : ℕ, DpComplete p (DerivedCategory.Q.obj
      ((HomologicalComplex.single (ModuleCat.{0} Dp[p]) (.up ℤ) n).obj
        ((ModuleCat.extendScalars (shToDp p)).obj (ModuleCat.of Sh (Fin k → Sh)))))
  | 0 => by
    have hz : IsZero (ModuleCat.of Sh (Fin 0 → Sh)) := by
      rw [ModuleCat.isZero_iff_subsingleton]; infer_instance
    exact sec6_dpComplete_of_isZero p
      (DerivedCategory.Q.map_isZero ((HomologicalComplex.single _ (.up ℤ) n).map_isZero
        ((ModuleCat.extendScalars (shToDp p)).map_isZero hz)))
  | k + 1 => by
    have : (ModuleCat.extendScalars.{0, 0, 0} (shToDp p)).Additive := sec6_extendScalars_additive p
    let F := ModuleCat.extendScalars.{0, 0, 0} (shToDp p) ⋙
      HomologicalComplex.single (ModuleCat.{0} Dp[p]) (.up ℤ) n ⋙ DerivedCategory.Q
    have : F.Additive := inferInstance
    let A := ModuleCat.of Sh Sh
    let B := ModuleCat.of Sh (Fin k → Sh)
    let C := ModuleCat.of Sh (Fin (k + 1) → Sh)
    let eMod : A ⊞ B ≅ C :=
      (ModuleCat.biprodIsoProd A B) ≪≫
        LinearEquiv.toModuleIso
          { toFun := fun ⟨a, f⟩ ↦ Fin.cons a f
            invFun := fun g ↦ (g 0, Fin.tail g)
            left_inv := fun ⟨a, f⟩ ↦ Prod.ext rfl (by funext i; rfl)
            right_inv := fun g ↦ Fin.cons_self_tail g
            map_add' := fun ⟨a₁, f₁⟩ ⟨a₂, f₂⟩ ↦ by
              funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
            map_smul' := fun r ⟨a, f⟩ ↦ by
              funext i; refine Fin.cases rfl (fun _ ↦ rfl) i }
    have hA : DpComplete p (F.obj A) :=
      sec6_dpComplete_of_iso p
        ((HomologicalComplex.single (ModuleCat.{0} Dp[p]) (.up ℤ) n ⋙ DerivedCategory.Q).mapIso
          (sec6_extSelfIso p)).symm
        (sec6_dpComplete_single_self p n)
    have hbp : DpComplete p (F.obj A ⊞ F.obj B) :=
      sec6_dpComplete_biprod p hA (sec6_dpComplete_single_fin p n k)
    let eBiprod : F.obj A ⊞ F.obj B ≅ F.obj (A ⊞ B) :=
      { hom := biprod.desc (F.map biprod.inl) (F.map biprod.inr)
        inv := biprod.lift (F.map biprod.fst) (F.map biprod.snd)
        hom_inv_id := by
          refine biprod.hom_ext' _ _ ?_ ?_
          · refine biprod.hom_ext _ _ ?_ ?_
            · simp only [Category.assoc, biprod.inl_desc_assoc, biprod.lift_fst,
                ← CategoryTheory.Functor.map_comp, biprod.inl_fst, CategoryTheory.Functor.map_id,
                Category.id_comp]
            · simp only [Category.assoc, biprod.inl_desc_assoc, biprod.lift_snd,
                ← CategoryTheory.Functor.map_comp, biprod.inl_snd, Functor.map_zero,
                Category.id_comp]
          · refine biprod.hom_ext _ _ ?_ ?_
            · simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_fst,
                ← CategoryTheory.Functor.map_comp, biprod.inr_fst, Functor.map_zero,
                Category.id_comp]
            · simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_snd,
                ← CategoryTheory.Functor.map_comp, biprod.inr_snd, CategoryTheory.Functor.map_id,
                Category.id_comp]
        inv_hom_id := by
          rw [biprod.lift_desc, ← CategoryTheory.Functor.map_comp,
            ← CategoryTheory.Functor.map_comp, ← Functor.map_add, biprod.total,
            CategoryTheory.Functor.map_id] }
    exact sec6_dpComplete_of_iso p (eBiprod ≪≫ F.mapIso eMod) hbp

private theorem sec6_dpComplete_single_proj (p : Nat.Primes) (n : ℤ) (M : ModuleCat.{0} Sh)
    (hfin : Module.Finite Sh M) (hproj : Module.Projective Sh M) :
    DpComplete p (DerivedCategory.Q.obj
      ((HomologicalComplex.single (ModuleCat.{0} Dp[p]) (.up ℤ) n).obj
        ((ModuleCat.extendScalars (shToDp p)).obj M))) := by
  obtain ⟨k, v, hv⟩ := Module.Finite.exists_fin (R := Sh) (M := M)
  let π : (Fin k → Sh) →ₗ[Sh] M := Fintype.linearCombination Sh v
  have hπ : Function.Surjective π := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hv]
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  let F := ModuleCat.extendScalars (shToDp p) ⋙
    HomologicalComplex.single (ModuleCat.{0} Dp[p]) (.up ℤ) n ⋙ DerivedCategory.Q
  have hcomp : ModuleCat.ofHom s ≫ ModuleCat.ofHom π = 𝟙 M :=
    ModuleCat.hom_ext hs
  exact sec6_dpComplete_of_retract p (F.map (ModuleCat.ofHom s)) (F.map (ModuleCat.ofHom π))
    (by rw [← CategoryTheory.Functor.map_comp, hcomp, CategoryTheory.Functor.map_id]; rfl)
    (sec6_dpComplete_single_fin p n k)

private theorem sec6_dpComplete_bounded (p : Nat.Primes) :
    ∀ (m : ℕ) (a : ℤ) (K : CochainComplex (ModuleCat.{0} Dp[p]) ℤ),
      K.IsStrictlyGE a → K.IsStrictlyLE (a + m) →
      (∀ n, DpComplete p (DerivedCategory.Q.obj
        ((HomologicalComplex.single (ModuleCat.{0} Dp[p]) (.up ℤ) n).obj (K.X n)))) →
      DpComplete p (DerivedCategory.Q.obj K)
  | 0, a, K, ha, hb, hK => by
    have hKzero : ∀ n : ℤ, n ≠ a → IsZero (K.X n) := by
      intro n hn
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · exact CochainComplex.isZero_of_isStrictlyGE K a n hlt
      · exact CochainComplex.isZero_of_isStrictlyLE K (a + (0 : ℕ)) n (by omega)
    let e : (HomologicalComplex.single (ModuleCat.{0} Dp[p]) (.up ℤ) a).obj (K.X a) ≅ K :=
      HomologicalComplex.Hom.isoOfComponents
        (fun n ↦
          if hn : n = a then
            eqToIso (by subst n; rfl) ≪≫
              HomologicalComplex.singleObjXSelf (.up ℤ) a (K.X a) ≪≫
              eqToIso (by subst n; rfl)
          else
            (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn).iso (hKzero n hn))
        (fun i j hij ↦ by
          by_cases hi : i = a
          · have hj : j ≠ a := by simp only [ComplexShape.up_Rel] at hij; omega
            exact (hKzero j hj).eq_of_tgt _ _
          · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi).eq_of_src _ _)
    exact sec6_dpComplete_of_iso p (DerivedCategory.Q.mapIso e) (hK a)
  | m + 1, a, K, ha, hb, hK => by
    let Z0 : ModuleCat.{0} Dp[p] := ModuleCat.of Dp[p] PUnit
    have hZ0 : IsZero Z0 := by rw [ModuleCat.isZero_iff_subsingleton]; infer_instance
    let K' : CochainComplex (ModuleCat.{0} Dp[p]) ℤ :=
      { X := fun n ↦ if a + 1 ≤ n then K.X n else Z0
        d := fun i j ↦
          if hi : a + 1 ≤ i then
            if hj : a + 1 ≤ j then eqToHom (by simp only [hi, ↓reduceIte]) ≫ K.d i j ≫
              eqToHom (by simp only [hj, ↓reduceIte])
            else 0
          else 0
        shape := fun i j hij ↦ by
          by_cases hi : a + 1 ≤ i
          · by_cases hj : a + 1 ≤ j
            · simp only [hi, hj, ↓reduceDIte, K.shape i j hij, Limits.zero_comp, Limits.comp_zero]
            · simp only [hi, hj, ↓reduceDIte]
          · simp only [hi, ↓reduceDIte]
        d_comp_d' := fun i j k hij hjk ↦ by
          by_cases hi : a + 1 ≤ i
          · have hj : a + 1 ≤ j := by simp only [ComplexShape.up_Rel] at hij; omega
            have hk : a + 1 ≤ k := by simp only [ComplexShape.up_Rel] at hjk; omega
            simp only [hi, hj, hk, ↓reduceDIte, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
              Category.id_comp, K.d_comp_d_assoc, Limits.zero_comp, Limits.comp_zero]
          · simp only [hi, ↓reduceDIte, Limits.zero_comp] }
    let ι : K' ⟶ K :=
      { f := fun n ↦ if hn : a + 1 ≤ n then eqToHom (by simp only [K', hn, ↓reduceIte]) else 0
        comm' := fun i j hij ↦ by
          by_cases hi : a + 1 ≤ i
          · have hj : a + 1 ≤ j := by simp only [ComplexShape.up_Rel] at hij; omega
            simp only [K', hi, hj, ↓reduceDIte, Category.assoc, eqToHom_trans, eqToHom_refl,
              Category.comp_id]
          · simp only [K', hi, ↓reduceDIte, Limits.zero_comp] }
    let Sa := (HomologicalComplex.single (ModuleCat.{0} Dp[p]) (.up ℤ) a).obj (K.X a)
    let π : K ⟶ Sa :=
      { f := fun n ↦
          if hn : n = a then
            eqToHom (by subst n; rfl) ≫
              (HomologicalComplex.singleObjXSelf (.up ℤ) a (K.X a)).inv ≫
              eqToHom (by subst n; rfl)
          else 0
        comm' := fun i j hij ↦ by
          by_cases hj : j = a
          · have hlt : i < a := by simp only [ComplexShape.up_Rel] at hij; omega
            exact (CochainComplex.isZero_of_isStrictlyGE K a i hlt).eq_of_src _ _
          · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hj).eq_of_tgt _ _ }
    have hzero : ι ≫ π = 0 := by
      refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
      by_cases hn : n = a
      · have hnot : ¬ a + 1 ≤ n := by omega
        change (if h : a + 1 ≤ n then _ else 0) ≫ π.f n = 0
        simp only [hnot, ↓reduceDIte, Limits.zero_comp]
      · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn).eq_of_tgt _ _
    let Ssc : ShortComplex (CochainComplex (ModuleCat.{0} Dp[p]) ℤ) := ShortComplex.mk ι π hzero
    have hSES : Ssc.ShortExact := by
      refine HomologicalComplex.shortExact_of_degreewise_shortExact Ssc fun n ↦ ?_
      by_cases hge : a + 1 ≤ n
      · have hne : n ≠ a := by omega
        refine (ShortComplex.Splitting.mk
          (r := eqToHom (by
            simp only [Ssc, ShortComplex.map_X₁, ShortComplex.map_X₂, HomologicalComplex.eval_obj,
              K', hge, ↓reduceIte]))
          (s := 0) ?_ ?_ ?_).shortExact
        · change (if hn : a + 1 ≤ n then eqToHom _ else 0) ≫ eqToHom _ = 𝟙 _
          simp only [hge, ↓reduceDIte, eqToHom_trans, eqToHom_refl]
        · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) a (K.X a) n hne).eq_of_src _ _
        · change eqToHom _ ≫ (if hn : a + 1 ≤ n then eqToHom _ else 0) +
              (if hn : n = a then _ else 0) ≫ 0 = 𝟙 _
          simp only [hge, ↓reduceDIte, eqToHom_trans, eqToHom_refl, Limits.comp_zero, add_zero]
      · by_cases heq : n = a
        · subst n
          refine (ShortComplex.Splitting.mk (r := 0)
            (s := (HomologicalComplex.singleObjXSelf (.up ℤ) a (K.X a)).hom) ?_ ?_ ?_).shortExact
          · exact (hZ0.of_iso (eqToIso (by
              simp only [Ssc, ShortComplex.map_X₁, HomologicalComplex.eval_obj, K', hge,
                ↓reduceIte]))).eq_of_src _ _
          · change (HomologicalComplex.singleObjXSelf (.up ℤ) a (K.X a)).hom ≫
                (if hn : a = a then _ else 0) = 𝟙 _
            simp only [↓reduceDIte, eqToHom_refl, Category.comp_id, Category.id_comp, Iso.hom_inv_id]
          · simp only [Ssc, ShortComplex.map_f, ShortComplex.map_g, HomologicalComplex.eval_map,
              ι, π, Limits.zero_comp, zero_add, ↓reduceDIte, eqToHom_refl, Category.comp_id,
              Category.id_comp, Iso.inv_hom_id]
        · have hlt : n < a := by omega
          refine (ShortComplex.Splitting.mk (r := 0) (s := 0) ?_ ?_ ?_).shortExact
          · exact (hZ0.of_iso (eqToIso (by
              simp only [Ssc, ShortComplex.map_X₁, HomologicalComplex.eval_obj, K', hge,
                ↓reduceIte]))).eq_of_src _ _
          · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) a (K.X a) n heq).eq_of_src _ _
          · exact (CochainComplex.isZero_of_isStrictlyGE K a n hlt).eq_of_src _ _
    have hK'ge : K'.IsStrictlyGE (a + 1) :=
      (CochainComplex.isStrictlyGE_iff K' (a + 1)).mpr fun n hn ↦
        hZ0.of_iso (eqToIso (by
          have hnot : ¬ a + 1 ≤ n := by omega
          simp only [K', hnot, ↓reduceIte]))
    have hK'le : K'.IsStrictlyLE ((a + 1) + m) := by
      refine (CochainComplex.isStrictlyLE_iff K' ((a + 1) + m)).mpr fun n hn ↦ ?_
      by_cases hge : a + 1 ≤ n
      · exact (CochainComplex.isZero_of_isStrictlyLE K (a + ↑(m + 1)) n (by omega)).of_iso
          (eqToIso (by simp only [K', hge, ↓reduceIte])).symm
      · exact hZ0.of_iso (eqToIso (by simp only [K', hge, ↓reduceIte]))
    have hK'terms : ∀ n, DpComplete p (DerivedCategory.Q.obj
        ((HomologicalComplex.single (ModuleCat.{0} Dp[p]) (.up ℤ) n).obj (K'.X n))) := by
      intro n
      by_cases hge : a + 1 ≤ n
      · exact sec6_dpComplete_of_iso p
          ((HomologicalComplex.single _ (.up ℤ) n ⋙ DerivedCategory.Q).mapIso
            (eqToIso (by simp only [K', hge, ↓reduceIte])).symm)
          (hK n)
      · exact sec6_dpComplete_of_isZero p
          ((HomologicalComplex.single _ (.up ℤ) n ⋙ DerivedCategory.Q).map_isZero
            (hZ0.of_iso (eqToIso (by simp only [K', hge, ↓reduceIte]))))
    have hK'comp : DpComplete p (DerivedCategory.Q.obj K') :=
      sec6_dpComplete_bounded p m (a + 1) K' hK'ge hK'le hK'terms
    exact sec6_dpComplete_of_distTriang p (DerivedCategory.triangleOfSES hSES)
      (DerivedCategory.triangleOfSES_distinguished hSES) hK'comp (hK a)

private theorem sec6_isIso_u_of_dpComplete (p : Nat.Primes) (L : DPCompletion p)
    (X : DerivedCategory (ModuleCat.{0} Sh))
    (hX : DpComplete p ((totalDerivedExtensionScalars.{0, 0, 0} (shToDp p)).functor.obj X)) :
    IsIso (L.u.app X) := by
  obtain ⟨hFcomp, hbij⟩ := L.spec X
  obtain ⟨v, hv⟩ := (hbij _ hX).2 (𝟙 _)
  dsimp only at hv
  refine ⟨⟨v, hv, ?_⟩⟩
  apply (hbij _ hFcomp).1
  change L.u.app X ≫ (v ≫ L.u.app X) = L.u.app X ≫ 𝟙 _
  rw [← Category.assoc, hv, Category.id_comp, Category.comp_id]

private theorem sec6_dpComplete_of_perfect (p : Nat.Primes)
    (P : CochainComplex (ModuleCat.{0} Sh) ℤ) (a b : ℤ)
    (ha : P.IsStrictlyGE a) (hb : P.IsStrictlyLE b)
    (hP : ∀ n, Module.Finite Sh (P.X n) ∧ Module.Projective Sh (P.X n)) :
    DpComplete p ((totalDerivedExtensionScalars.{0, 0, 0} (shToDp p)).functor.obj
      (DerivedCategory.Q.obj P)) := by
  let D := totalDerivedExtensionScalars.{0, 0, 0} (shToDp p)
  let F := ModuleCat.extendScalars.{0, 0, 0} (shToDp p)
  have hflatP : ∀ n, Module.Flat Sh (P.X n) := fun n ↦
    letI := (hP n).2
    Module.Flat.of_projective
  have hKFlat : P.KFlat := CochainComplex.KFlat.kFlat_of_flat.{0, 0} P b
  have : IsIso (D.comparison.app P) := D.comparison_isIso_of_kFlat P hKFlat
  let K : CochainComplex (ModuleCat.{0} Dp[p]) ℤ := (F.mapHomologicalComplex (.up ℤ)).obj P
  refine sec6_dpComplete_of_iso p (asIso (D.comparison.app P)).symm ?_
  by_cases hab : a ≤ b
  · let m : ℕ := (b - a).toNat
    have hm : a + (m : ℤ) = b := by omega
    have hKge : K.IsStrictlyGE a :=
      (CochainComplex.isStrictlyGE_iff K a).mpr fun n hn ↦
        F.map_isZero (CochainComplex.isZero_of_isStrictlyGE P a n hn)
    have hKle : K.IsStrictlyLE (a + (m : ℤ)) :=
      (CochainComplex.isStrictlyLE_iff K (a + (m : ℤ))).mpr fun n hn ↦
        F.map_isZero (CochainComplex.isZero_of_isStrictlyLE P b n (by omega))
    exact sec6_dpComplete_bounded p m a K hKge hKle
      (fun n ↦ sec6_dpComplete_single_proj p n (P.X n) (hP n).1 (hP n).2)
  · have hKzero : IsZero K := by
      rw [IsZero.iff_id_eq_zero]
      refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
      by_cases hna : n < a
      · exact (F.map_isZero (CochainComplex.isZero_of_isStrictlyGE P a n hna)).eq_of_src _ _
      · exact (F.map_isZero (CochainComplex.isZero_of_isStrictlyLE P b n (by omega))).eq_of_src _ _
    exact sec6_dpComplete_of_isZero p (DerivedCategory.Q.map_isZero hKzero)

private theorem sec6_sh_p_reg (p : Nat.Primes) (a : ℕ) :
    Function.Injective (fun x : Sh ↦ ((p.val : Sh) ^ (a + 1)) * x) := by
  obtain ⟨eSh0, _⟩ := completion_base
  let eSh : Sh ≃+* PowerSeries ℤ := eSh0
  let m : ℕ := p.val ^ (a + 1)
  intro x y hxy
  apply eSh.injective
  have hxy' : (m : Sh) * x = (m : Sh) * y := by
    simpa only [m, Nat.cast_pow] using hxy
  have h1 : (m : PowerSeries ℤ) * eSh x = (m : PowerSeries ℤ) * eSh y := by
    have := congrArg eSh hxy'
    rwa [map_mul, map_natCast, map_mul, map_natCast] at this
  have hmne : (m : PowerSeries ℤ) ≠ 0 := by
    intro h0
    have hc := congrArg PowerSeries.constantCoeff h0
    rw [map_natCast, map_zero, Nat.cast_eq_zero] at hc
    exact pow_ne_zero (a + 1) p.property.ne_zero hc
  exact mul_left_cancel₀ hmne h1

private theorem sec6_milnor_pStage_single_iso (p : Nat.Primes) :
    let S0 := (HomologicalComplex.single (ModuleCat.{0} Sh) (.up ℤ) 0).obj (ModuleCat.of Sh Sh)
    let Ip : Ideal Sh := Ideal.span {(p.val : Sh)}
    Nonempty (DerivedCategory.Q.obj ((pCompletion p).obj S0) ≅
      DerivedCategory.Q.obj ((HomologicalComplex.single (ModuleCat.{0} Sh) (.up ℤ) 0).obj
        (ModuleCat.of Sh (AdicCompletion Ip Sh)))) := by
  let S0 : CochainComplex (ModuleCat.{0} Sh) ℤ :=
    (HomologicalComplex.single (ModuleCat.{0} Sh) (.up ℤ) 0).obj (ModuleCat.of Sh Sh)
  let Ip : Ideal Sh := Ideal.span {(p.val : Sh)}
  let Q (a : ℕ) : ModuleCat.{0} Sh :=
    ModuleCat.of Sh (Sh ⧸ (Ip ^ (a + 1) • ⊤ : Submodule Sh Sh))
  let qProj (a : ℕ) : ModuleCat.of Sh Sh ⟶ Q a :=
    ModuleCat.ofHom (Submodule.mkQ (Ip ^ (a + 1) • ⊤ : Submodule Sh Sh))
  let qStep (a : ℕ) : Q (a + 1) ⟶ Q a :=
    ModuleCat.ofHom (Submodule.factor
      (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ (a + 1)))))
  have hqStep_epi : ∀ a : ℕ, Epi (qStep a) := fun a ↦
    (ModuleCat.epi_iff_surjective _).mpr
      (Submodule.factor_surjective
        (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ (a + 1)))))
  let QT : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ :=
    Functor.ofOpSequence qStep ⋙ HomologicalComplex.single (ModuleCat.{0} Sh) (.up ℤ) 0
  let eQT (a : ℕ) : (QT.obj (Opposite.op a)).X 0 ≅ Q a :=
    HomologicalComplex.singleObjXSelf (.up ℤ) 0 (Q a)
  have hQT_step : ∀ a : ℕ, QT.map (homOfLE (Nat.le_succ a)).op =
      (HomologicalComplex.single (ModuleCat.{0} Sh) (.up ℤ) 0).map (qStep a) := by
    intro a
    change (HomologicalComplex.single (ModuleCat.{0} Sh) (.up ℤ) 0).map
      ((Functor.ofOpSequence qStep).map (homOfLE (Nat.le_succ a)).op) = _
    rw [Functor.ofOpSequence_map_homOfLE_succ]
    rfl
  have hQT_epi : ∀ n : ℕ, Epi (QT.map (homOfLE (Nat.le_succ n)).op) := by
    intro n
    refine HomologicalComplex.epi_of_epi_f _ fun k ↦ ?_
    by_cases hk : k = 0
    · subst hk
      have hcomp : (QT.map (homOfLE (Nat.le_succ n)).op).f 0 =
          (eQT (n + 1)).hom ≫ qStep n ≫ (eQT n).inv := by
        rw [hQT_step n]
        exact HomologicalComplex.single_map_f_self (.up ℤ) 0 (qStep n)
      rw [hcomp]
      refine ⟨fun {Z} g₁ g₂ h ↦ ?_⟩
      simp only [Category.assoc] at h
      have h1 := (cancel_epi (eQT (n + 1)).hom).mp h
      have : Epi (qStep n) := hqStep_epi n
      have h2 := (cancel_epi (qStep n)).mp h1
      exact (cancel_epi (eQT n).inv).mp h2
    · have hz : IsZero ((QT.obj (Opposite.op n)).X k) :=
        HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (Q n) k hk
      exact ⟨fun _ _ _ ↦ hz.eq_of_src _ _⟩
  let Ssc (a : ℕ) : ShortComplex (CochainComplex (ModuleCat.{0} Sh) ℤ) :=
    ShortComplex.mk (((p.val : Sh) ^ (a + 1)) • 𝟙 S0)
      ((HomologicalComplex.single (ModuleCat.{0} Sh) (.up ℤ) 0).map (qProj a))
      (by
        rw [Linear.smul_comp, Category.id_comp]
        refine HomologicalComplex.hom_ext _ _ fun k ↦ ?_
        by_cases hk : k = 0
        · subst hk
          change ((p.val : Sh) ^ (a + 1)) •
            (((HomologicalComplex.single (ModuleCat.{0} Sh) (.up ℤ) 0).map (qProj a)).f 0) = 0
          rw [HomologicalComplex.single_map_f_self, ← Linear.comp_smul, ← Linear.smul_comp]
          have h0 : ((p.val : Sh) ^ (a + 1)) • qProj a = 0 := by
            refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
            rw [ModuleCat.hom_smul, ModuleCat.hom_zero, LinearMap.smul_apply, LinearMap.zero_apply]
            change ((p.val : Sh) ^ (a + 1)) • Submodule.Quotient.mk x = 0
            rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
            rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]
            exact Ideal.mul_mem_right x _ (Ideal.subset_span rfl)
          rw [h0, Limits.zero_comp, Limits.comp_zero]
        · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hk).eq_of_tgt _ _)
  have hSsc_exact : ∀ a : ℕ, (Ssc a).ShortExact := by
    intro a
    refine HomologicalComplex.shortExact_of_degreewise_shortExact (Ssc a) fun k ↦ ?_
    by_cases hk : k = 0
    · subst hk
      let e0 := HomologicalComplex.singleObjXSelf (V := ModuleCat.{0} Sh) (.up ℤ) 0
      let Smod : ShortComplex (ModuleCat.{0} Sh) :=
        ShortComplex.mk
          (((p.val : Sh) ^ (a + 1)) • 𝟙 (ModuleCat.of Sh Sh))
          (qProj a)
          (by
            refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
            change Submodule.Quotient.mk (((p.val : Sh) ^ (a + 1)) • x) = 0
            rw [Submodule.Quotient.mk_eq_zero, smul_eq_mul, Ideal.mul_top,
              Ideal.span_singleton_pow]
            exact Ideal.mul_mem_right x _ (Ideal.subset_span rfl))
      have hSmod : Smod.ShortExact :=
        { exact := by
            rw [ShortComplex.moduleCat_exact_iff]
            intro x hx
            change Submodule.Quotient.mk x = 0 at hx
            rw [Submodule.Quotient.mk_eq_zero, smul_eq_mul, Ideal.mul_top,
              Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx
            obtain ⟨y, rfl⟩ := hx
            exact ⟨y, rfl⟩
          mono_f := (ModuleCat.mono_iff_injective _).mpr (sec6_sh_p_reg p a)
          epi_g := (ModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective _) }
      let isoSC : Smod ≅ (Ssc a).map (HomologicalComplex.eval (ModuleCat.{0} Sh) (.up ℤ) 0) :=
        ShortComplex.isoMk (e0 (ModuleCat.of Sh Sh)).symm (e0 (ModuleCat.of Sh Sh)).symm
          (e0 (Q a)).symm
          (by
            change (((p.val : Sh) ^ (a + 1)) • 𝟙 (ModuleCat.of Sh Sh)) ≫
                (e0 (ModuleCat.of Sh Sh)).inv =
              (e0 (ModuleCat.of Sh Sh)).inv ≫ (((p.val : Sh) ^ (a + 1)) • 𝟙 _)
            simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id])
          (by
            change qProj a ≫ (e0 (Q a)).inv =
              (e0 (ModuleCat.of Sh Sh)).inv ≫
                ((HomologicalComplex.single (ModuleCat.{0} Sh) (.up ℤ) 0).map (qProj a)).f 0
            rw [HomologicalComplex.single_map_f_self, Iso.inv_hom_id_assoc])
      exact ShortComplex.shortExact_of_iso isoSC hSmod
    · have hz1 : IsZero (S0.X k) := HomologicalComplex.isZero_single_obj_X _ _ _ _ hk
      have hz3 : IsZero (((HomologicalComplex.single (ModuleCat.{0} Sh) (.up ℤ) 0).obj (Q a)).X k) :=
        HomologicalComplex.isZero_single_obj_X _ _ _ _ hk
      exact (ShortComplex.Splitting.mk (r := 0) (s := 0) (hz1.eq_of_src _ _)
        (hz3.eq_of_src _ _) (hz1.eq_of_src _ _)).shortExact
  let T : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{0} Sh) ℤ := (Functor.ofOpSequence (pStep p)).flip.obj S0
  have hT_step : ∀ a : ℕ, T.map (homOfLE (Nat.le_succ a)).op = (pStep p a).app S0 := fun a ↦ by
    change ((Functor.ofOpSequence (pStep p)).map (homOfLE (Nat.le_succ a)).op).app S0 = _
    rw [Functor.ofOpSequence_map_homOfLE_succ]
  let αStep (a : ℕ) : Ssc (a + 1) ⟶ Ssc a :=
    { τ₁ := (p.val : Sh) • 𝟙 S0
      τ₂ := 𝟙 S0
      τ₃ := (HomologicalComplex.single (ModuleCat.{0} Sh) (.up ℤ) 0).map (qStep a)
      comm₁₂ := (pStep_comm p a S0).symm
      comm₂₃ := by
        rw [Category.id_comp, ← CategoryTheory.Functor.map_comp]
        congr 1 }
  let α : T ⟶ QT :=
    NatTrans.ofOpSequence (F := T) (G := QT)
      (fun a ↦ CochainComplex.mappingCone.descShortComplex (Ssc a))
      (fun a ↦ by
        rw [hT_step a, hQT_step a]
        exact CochainComplex.mappingCone.descShortComplex_naturality (αStep a))
  have hα_qis : ∀ a : ℕ, QuasiIso (α.app (Opposite.op a)) := fun a ↦
    CochainComplex.mappingCone.quasiIso_descShortComplex (hSsc_exact a)
  have hmilnor_qis : QuasiIso (CountableMilnorTower.countableMilnorFunctor.map α) :=
    CountableMilnorTower.map_quasiIso_and_milnor_triangle.1 α hα_qis
  let A_pt : ModuleCat.{0} Sh := ModuleCat.of Sh (AdicCompletion Ip Sh)
  let s : Cone QT :=
    { pt := (HomologicalComplex.single (ModuleCat.{0} Sh) (.up ℤ) 0).obj A_pt
      π := NatTrans.ofOpSequence
        (F := (Functor.const ℕᵒᵖ).obj
          ((HomologicalComplex.single (ModuleCat.{0} Sh) (.up ℤ) 0).obj A_pt))
        (G := QT)
        (fun a ↦ (HomologicalComplex.single (ModuleCat.{0} Sh) (.up ℤ) 0).map
          (ModuleCat.ofHom (AdicCompletion.eval Ip Sh (a + 1))))
        (fun a ↦ by
          rw [hQT_step a]
          have hid : ((Functor.const ℕᵒᵖ).obj
              ((HomologicalComplex.single (ModuleCat.{0} Sh) (.up ℤ) 0).obj A_pt)).map
              (homOfLE (Nat.le_succ a)).op = 𝟙 _ := rfl
          rw [hid, Category.id_comp]
          have hmod : ModuleCat.ofHom (AdicCompletion.eval Ip Sh (a + 1)) =
              ModuleCat.ofHom (AdicCompletion.eval Ip Sh (a + 1 + 1)) ≫ qStep a := by
            refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
            exact (x.property (Nat.le_succ (a + 1))).symm
          exact (congrArg (HomologicalComplex.single (ModuleCat.{0} Sh) (.up ℤ) 0).map hmod).trans
            (CategoryTheory.Functor.map_comp _ _ _)) }
  have hs : IsLimit s := by
    refine
      { lift := fun t ↦
          { f := fun k ↦
              if hk : k = 0 then
                let g0 (a : ℕ) : t.pt.X 0 →ₗ[Sh] (Sh ⧸ (Ip ^ (a + 1) • ⊤ : Submodule Sh Sh)) :=
                  ((t.π.app (Opposite.op a)).f 0 ≫ (eQT a).hom).hom
                let lift0 : t.pt.X 0 →ₗ[Sh] AdicCompletion Ip Sh :=
                  { toFun := fun x ↦
                      ⟨fun n ↦
                          match n with
                          | 0 => 0
                          | a + 1 => g0 a x,
                        fun {m n} hmn ↦ by
                          cases m with
                          | zero =>
                            have : Subsingleton (Sh ⧸ (Ip ^ 0 • ⊤ : Submodule Sh Sh)) := by
                              rw [pow_zero, one_smul]
                              infer_instance
                            exact Subsingleton.elim _ _
                          | succ a =>
                            cases n with
                            | zero => omega
                            | succ b =>
                              have hab : a ≤ b := Nat.le_of_succ_le_succ hmn
                              have hw : (t.π.app (Opposite.op b)).f 0 ≫
                                  (QT.map (homOfLE hab).op).f 0 =
                                  (t.π.app (Opposite.op a)).f 0 := by
                                have htw := congrArg (fun φ ↦ φ.f 0) (t.w (homOfLE hab).op)
                                simpa only [HomologicalComplex.comp_f] using htw
                              have hmap : ∀ {a b : ℕ} (hab : a ≤ b),
                                  (QT.map (homOfLE hab).op).f 0 ≫ (eQT a).hom =
                                  (eQT b).hom ≫
                                    ModuleCat.ofHom (Submodule.factor
                                      (Submodule.smul_mono_left (Ideal.pow_le_pow_right
                                        (Nat.succ_le_succ hab)))) := by
                                intro a b hab
                                induction hab with
                                | refl =>
                                  have hid : (homOfLE (le_refl a)).op = 𝟙 (Opposite.op a) := rfl
                                  rw [hid, CategoryTheory.Functor.map_id,
                                    HomologicalComplex.id_f, Category.id_comp]
                                  refine (Category.comp_id _).symm.trans ?_
                                  congr 1
                                  refine ModuleCat.hom_ext (LinearMap.ext fun y ↦ ?_)
                                  obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective _ y
                                  rfl
                                | @step b hab ih =>
                                  have hcomp' : (homOfLE (Nat.le_succ_of_le hab)).op =
                                      (homOfLE (Nat.le_succ b)).op ≫ (homOfLE hab).op := rfl
                                  rw [hcomp', CategoryTheory.Functor.map_comp,
                                    HomologicalComplex.comp_f]
                                  have hstep : (QT.map (homOfLE (Nat.le_succ b)).op).f 0 ≫
                                      (eQT b).hom = (eQT (b + 1)).hom ≫ qStep b := by
                                    have h1 : (QT.map (homOfLE (Nat.le_succ b)).op).f 0 =
                                        (eQT (b + 1)).hom ≫ qStep b ≫ (eQT b).inv := by
                                      rw [hQT_step b]
                                      exact HomologicalComplex.single_map_f_self (.up ℤ) 0 (qStep b)
                                    rw [h1, Category.assoc, Category.assoc, Iso.inv_hom_id,
                                      Category.comp_id]
                                  rw [Category.assoc, ih, ← Category.assoc, hstep, Category.assoc]
                                  congr 1
                                  refine ModuleCat.hom_ext (LinearMap.ext fun y ↦ ?_)
                                  obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective _ y
                                  rfl
                              change Submodule.factor _ (g0 b x) = g0 a x
                              dsimp only [g0]
                              have hcomb : (t.π.app (Opposite.op b)).f 0 ≫
                                  (eQT b).hom ≫
                                  ModuleCat.ofHom (Submodule.factor
                                    (Submodule.smul_mono_left (Ideal.pow_le_pow_right
                                      (Nat.succ_le_succ hab)))) =
                                  (t.π.app (Opposite.op a)).f 0 ≫ (eQT a).hom := by
                                rw [← hmap hab, ← Category.assoc, hw]
                              exact congrArg (fun φ ↦ φ.hom x) hcomb⟩
                    map_add' := fun x y ↦ AdicCompletion.ext fun n ↦ by
                      cases n with
                      | zero =>
                        have : Subsingleton (Sh ⧸ (Ip ^ 0 • ⊤ : Submodule Sh Sh)) := by
                          rw [pow_zero, one_smul]; infer_instance
                        exact Subsingleton.elim _ _
                      | succ a => exact map_add (g0 a) x y
                    map_smul' := fun r x ↦ AdicCompletion.ext fun n ↦ by
                      cases n with
                      | zero =>
                        have : Subsingleton (Sh ⧸ (Ip ^ 0 • ⊤ : Submodule Sh Sh)) := by
                          rw [pow_zero, one_smul]; infer_instance
                        exact Subsingleton.elim _ _
                      | succ a => exact map_smul (g0 a) r x }
                eqToHom (by subst hk; rfl) ≫ ModuleCat.ofHom lift0 ≫
                  (HomologicalComplex.singleObjXSelf (.up ℤ) 0 A_pt).inv ≫
                  eqToHom (by subst hk; rfl)
              else 0
            comm' := fun i j hij ↦ by
              by_cases hj : j = 0
              · subst hj
                have hi : i ≠ 0 := by simp only [ComplexShape.up_Rel] at hij; omega
                simp only [hi, ↓reduceDIte, Limits.zero_comp]
                have hzero_d : ∀ a : ℕ, t.pt.d i 0 ≫ (t.π.app (Opposite.op a)).f 0 = 0 := by
                  intro a
                  have hc : (t.π.app (Opposite.op a)).f i ≫ (QT.obj (Opposite.op a)).d i 0 =
                      t.pt.d i 0 ≫ (t.π.app (Opposite.op a)).f 0 :=
                    (t.π.app (Opposite.op a)).comm i 0
                  have hzi : IsZero ((QT.obj (Opposite.op a)).X i) :=
                    HomologicalComplex.isZero_single_obj_X _ _ _ _ hi
                  rw [← hc, hzi.eq_of_tgt ((t.π.app (Opposite.op a)).f i) 0, Limits.zero_comp]
                symm
                simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
                rw [← Category.assoc]
                suffices h : t.pt.d i 0 ≫ ModuleCat.ofHom _ = 0 by rw [h, Limits.zero_comp]
                refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ AdicCompletion.ext fun n ↦ ?_)
                cases n with
                | zero => rfl
                | succ a =>
                  have := congrArg (fun φ ↦ (φ ≫ (eQT a).hom).hom x) (hzero_d a)
                  rw [Category.assoc, Limits.zero_comp] at this
                  exact this
              · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hj).eq_of_tgt _ _ }
        fac := fun t ⟨a⟩ ↦ by
          refine HomologicalComplex.hom_ext _ _ fun k ↦ ?_
          by_cases hk : k = 0
          · subst hk
            simp only [HomologicalComplex.comp_f, ↓reduceDIte, eqToHom_refl, Category.id_comp,
              Category.comp_id]
            change ModuleCat.ofHom _ ≫
                (HomologicalComplex.singleObjXSelf (.up ℤ) 0 A_pt).inv ≫
                ((HomologicalComplex.single (ModuleCat.{0} Sh) (.up ℤ) 0).map
                  (ModuleCat.ofHom (AdicCompletion.eval Ip Sh (a + 1)))).f 0 =
              (t.π.app (Opposite.op a)).f 0
            rw [HomologicalComplex.single_map_f_self, Iso.inv_hom_id_assoc]
            rw [← Category.assoc]
            refine (cancel_mono (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (Q a)).hom).mp ?_
            rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
            refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
            rfl
          · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hk).eq_of_tgt _ _
        uniq := fun t m hm ↦ by
          refine HomologicalComplex.hom_ext _ _ fun k ↦ ?_
          by_cases hk : k = 0
          · subst hk
            refine (cancel_mono (HomologicalComplex.singleObjXSelf (.up ℤ) 0 A_pt).hom).mp ?_
            simp only [↓reduceDIte, eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc,
              Iso.inv_hom_id]
            refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ AdicCompletion.ext fun n ↦ ?_)
            cases n with
            | zero =>
              have : Subsingleton (Sh ⧸ (Ip ^ 0 • ⊤ : Submodule Sh Sh)) := by
                rw [pow_zero, one_smul]; infer_instance
              exact Subsingleton.elim _ _
            | succ a =>
              have hma := congrArg (fun φ ↦ (φ.f 0 ≫ (eQT a).hom).hom x) (hm (Opposite.op a))
              change AdicCompletion.eval Ip Sh (a + 1)
                  (((m.f 0 ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) 0 A_pt).hom).hom) x) =
                ((t.π.app (Opposite.op a)).f 0 ≫ (eQT a).hom).hom x
              rw [← hma]
              change _ = ((m.f 0 ≫ ((HomologicalComplex.single _ (.up ℤ) 0).map
                (ModuleCat.ofHom (AdicCompletion.eval Ip Sh (a + 1)))).f 0 ≫
                (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (Q a)).hom).hom) x
              simp only [HomologicalComplex.single_map_f_self, Category.assoc]
              rfl
          · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hk).eq_of_tgt _ _ }
  have haug_qis : QuasiIso (CountableMilnorTower.TowerAugmentation.augmentationMap
      (CountableMilnorTower.TowerAugmentation.ofCone s)) :=
    CountableMilnorTower.quasiIso_augmentationMap_ofCone s hs
  have hmilnor_iso : IsIso (DerivedCategory.Q.map
      (CountableMilnorTower.countableMilnorFunctor.map α)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (C := ModuleCat.{0} Sh) _).mpr hmilnor_qis
  have haug_iso : IsIso (DerivedCategory.Q.map
      (CountableMilnorTower.TowerAugmentation.augmentationMap
        (CountableMilnorTower.TowerAugmentation.ofCone s))) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (C := ModuleCat.{0} Sh) _).mpr haug_qis
  exact ⟨@asIso _ _ _ _ _ hmilnor_iso ≪≫ (@asIso _ _ _ _ _ haug_iso).symm⟩

private theorem sec6_shToDp_flat_via_L (p : Nat.Primes) (L : DPCompletion p) :
    (shToDp p).Flat := by
  let S0 : CochainComplex (ModuleCat.{0} Sh) ℤ :=
    (HomologicalComplex.single (ModuleCat.{0} Sh) (.up ℤ) 0).obj (ModuleCat.of Sh Sh)
  let D := totalDerivedExtensionScalars.{0, 0, 0} (shToDp p)
  let F := ModuleCat.extendScalars.{0, 0, 0} (shToDp p)
  let R := ModuleCat.restrictScalars.{0, 0, 0} (shToDp p)
  have hS0ge : S0.IsStrictlyGE 0 :=
    (CochainComplex.isStrictlyGE_iff S0 0).mpr fun n hn ↦
      HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (ModuleCat.of Sh Sh) n (by omega)
  have hS0le : S0.IsStrictlyLE 0 :=
    (CochainComplex.isStrictlyLE_iff S0 0).mpr fun n hn ↦
      HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (ModuleCat.of Sh Sh) n (by omega)
  have hS0P : ∀ n, Module.Finite Sh (S0.X n) ∧ Module.Projective Sh (S0.X n) := by
    intro n
    by_cases hn : n = 0
    · subst n
      let e := (HomologicalComplex.singleObjXSelf (.up ℤ) 0
        (ModuleCat.of Sh Sh)).toLinearEquiv
      exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm⟩
    · have hz := ModuleCat.isZero_iff_subsingleton.mp
        (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0
          (ModuleCat.of Sh Sh) n hn)
      exact ⟨inferInstance, inferInstance⟩
  have hcomp0 : DpComplete p (D.functor.obj (DerivedCategory.Q.obj S0)) :=
    sec6_dpComplete_of_perfect p S0 0 0 hS0ge hS0le hS0P
  have : IsIso (L.u.app (DerivedCategory.Q.obj S0)) :=
    sec6_isIso_u_of_dpComplete p L (DerivedCategory.Q.obj S0) hcomp0
  have hflat0 : ∀ n, Module.Flat Sh (S0.X n) := fun n ↦
    letI := (hS0P n).2
    Module.Flat.of_projective
  have hKFlat0 : S0.KFlat := CochainComplex.KFlat.kFlat_of_flat.{0, 0} S0 0
  have : IsIso (D.comparison.app S0) := D.comparison_isIso_of_kFlat S0 hKFlat0
  let eExt : F.obj (ModuleCat.of Sh Sh) ≅ ModuleCat.of Dp[p] Dp[p] := sec6_extSelfIso p
  let eFS0 : (F.mapHomologicalComplex (.up ℤ)).obj S0 ≅
      (HomologicalComplex.single (ModuleCat.{0} Dp[p]) (.up ℤ) 0).obj (ModuleCat.of Dp[p] Dp[p]) :=
    HomologicalComplex.Hom.isoOfComponents
      (fun k ↦
        if hk : k = 0 then
          eqToIso (by subst k; rfl) ≪≫
            F.mapIso (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ModuleCat.of Sh Sh)) ≪≫
            eExt ≪≫
            (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ModuleCat.of Dp[p] Dp[p])).symm ≪≫
            eqToIso (by subst k; rfl)
        else
          (F.map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hk)).iso
            (HomologicalComplex.isZero_single_obj_X _ _ _ _ hk))
      (fun i j hij ↦ by
        by_cases hj : j = 0
        · have hi : i ≠ 0 := by simp only [ComplexShape.up_Rel] at hij; omega
          exact (F.map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hi)).eq_of_src _ _
        · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ hj).eq_of_tgt _ _)
  let eLF : L.F.obj (DerivedCategory.Q.obj S0) ≅
      DerivedCategory.Q.obj ((HomologicalComplex.single (ModuleCat.{0} Dp[p]) (.up ℤ) 0).obj
        (ModuleCat.of Dp[p] Dp[p])) :=
    (asIso (L.u.app (DerivedCategory.Q.obj S0))).symm ≪≫
      asIso (D.comparison.app S0) ≪≫ DerivedCategory.Q.mapIso eFS0
  obtain ⟨eMil⟩ := sec6_milnor_pStage_single_iso p
  let Ip : Ideal Sh := Ideal.span {(p.val : Sh)}
  let eRes : R.mapDerivedCategory.obj (DerivedCategory.Q.obj
        ((HomologicalComplex.single (ModuleCat.{0} Dp[p]) (.up ℤ) 0).obj (ModuleCat.of Dp[p] Dp[p]))) ≅
      DerivedCategory.Q.obj ((HomologicalComplex.single (ModuleCat.{0} Sh) (.up ℤ) 0).obj
        (ModuleCat.of Sh (AdicCompletion Ip Sh))) :=
    R.mapDerivedCategory.mapIso eLF.symm ≪≫
      L.res.app (DerivedCategory.Q.obj S0) ≪≫
      (pCompletionDIso p).app S0 ≪≫ eMil
  let H0 := DerivedCategory.homologyFunctor (ModuleCat.{0} Sh) 0
  let eQ : DerivedCategory.Q.obj ((R.mapHomologicalComplex (.up ℤ)).obj
        ((HomologicalComplex.single (ModuleCat.{0} Dp[p]) (.up ℤ) 0).obj (ModuleCat.of Dp[p] Dp[p]))) ≅
      R.mapDerivedCategory.obj (DerivedCategory.Q.obj
        ((HomologicalComplex.single (ModuleCat.{0} Dp[p]) (.up ℤ) 0).obj (ModuleCat.of Dp[p] Dp[p]))) :=
    (R.mapDerivedCategoryFactors).symm.app _
  let eRDp : ((R.mapHomologicalComplex (.up ℤ)).obj
        ((HomologicalComplex.single (ModuleCat.{0} Dp[p]) (.up ℤ) 0).obj (ModuleCat.of Dp[p] Dp[p]))).homology 0 ≅
      R.obj (ModuleCat.of Dp[p] Dp[p]) :=
    (((HomologicalComplex.single (ModuleCat.{0} Dp[p]) (.up ℤ) 0).obj
      (ModuleCat.of Dp[p] Dp[p])).sc 0).mapHomologyIso R ≪≫
      R.mapIso (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 (ModuleCat.of Dp[p] Dp[p]))
  let eAdic : ((HomologicalComplex.single (ModuleCat.{0} Sh) (.up ℤ) 0).obj
        (ModuleCat.of Sh (AdicCompletion Ip Sh))).homology 0 ≅
      ModuleCat.of Sh (AdicCompletion Ip Sh) :=
    HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 (ModuleCat.of Sh (AdicCompletion Ip Sh))
  let eMod : R.obj (ModuleCat.of Dp[p] Dp[p]) ≅ ModuleCat.of Sh (AdicCompletion Ip Sh) :=
    eRDp.symm ≪≫
      ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} Sh) 0).app _).symm ≪≫
      H0.mapIso (eQ ≪≫ eRes) ≪≫
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} Sh) 0).app _ ≪≫ eAdic
  obtain ⟨eSh, _⟩ := completion_base
  have : IsNoetherianRing Sh := isNoetherianRing_of_ringEquiv (PowerSeries ℤ) eSh.symm
  have hflatAdic : Module.Flat Sh (AdicCompletion Ip Sh) := AdicCompletion.flat_of_isNoetherian Ip
  let : Algebra Sh Dp[p] := (shToDp p).toAlgebra
  have hflatDp : Module.Flat Sh Dp[p] := Module.Flat.of_linearEquiv eMod.toLinearEquiv
  exact RingHom.flat_algebraMap_iff.mpr hflatDp

private theorem sec6_isIso_comparison (p : Nat.Primes) (L : DPCompletion p)
    (K : CochainComplex (ModuleCat.{0} Sh) ℤ) :
    IsIso ((totalDerivedExtensionScalars.{0, 0, 0} (shToDp p)).comparison.app K) := by
  let D := totalDerivedExtensionScalars.{0, 0, 0} (shToDp p)
  let F := ModuleCat.extendScalars.{0, 0, 0} (shToDp p)
  have hflat : (shToDp p).Flat := sec6_shToDp_flat_via_L p L
  have : F.Additive := sec6_extendScalars_additive p
  have : PreservesFiniteLimits F := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hflat
  have : F.PreservesHomology := Functor.preservesHomologyOfExact F
  obtain ⟨P, q, hK, _, hq, _⟩ := CochainComplex.KFlat.exists_kFlat_resolution K
  have : IsIso (D.comparison.app P) := D.comparison_isIso_of_kFlat P hK
  have hqF : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map q) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology q F
  have hmap : IsIso ((CochainComplex.DerivedExtensionScalars.extensionOfScalarsComplexGeneral
      (shToDp p)).map q) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (C := ModuleCat.{0} Dp[p]) _).mpr hqF
  have hQmap : IsIso ((DerivedCategory.Q ⋙ D.functor).map q) := by
    have : IsIso (DerivedCategory.Q.map q) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso (C := ModuleCat.{0} Sh) _).mpr hq
    exact D.functor.map_isIso (DerivedCategory.Q.map q)
  have hcomp : IsIso ((DerivedCategory.Q ⋙ D.functor).map q ≫ D.comparison.app K) := by
    rw [D.comparison.naturality q]
    exact IsIso.comp_isIso
  exact IsIso.of_isIso_comp_left ((DerivedCategory.Q ⋙ D.functor).map q) _

end Sec6PerfectHelpers

/-- Flatness of the completion map `Ŝ → D_p` for any `p`-completion datum. -/
theorem shToDp_flat_of_dpCompletion (L : DPCompletion p) :
    (shToDp p).Flat :=
  sec6_shToDp_flat_via_L p L

/-- Paper: Complete Lemma A.6.1.9, p. 567, `lem:i46-perfect-p-completion`, display (A.6.1.14), TeX 5912–5923. For a
perfect complex `C` over `Ŝ` (quasi-isomorphic to a bounded complex `P` of finite projective
`Ŝ`-modules), the comparison `C ⊗^L_Ŝ D_p → C^{∧,L}_p` with extension of scalars (the universal arrow
`L.u` of the `D_p`-linear completion) is an isomorphism in `D(D_p)`, and
`H^j(C^{∧,L}_p) ≅ H^j(C) ⊗_Ŝ D_p` as `D_p`-modules. -/
theorem perfect_pCompletion (L : DPCompletion p) (C P : CochainComplex (ModuleCat.{0} Sh) ℤ)
    (a b : ℤ) (_ha : P.IsStrictlyGE a) (_hb : P.IsStrictlyLE b)
    (_hP : ∀ n, Module.Finite Sh (P.X n) ∧ Module.Projective Sh (P.X n))
    (_e : DerivedCategory.Q.obj P ≅ DerivedCategory.Q.obj C) :
    IsIso (L.u.app (DerivedCategory.Q.obj C)) ∧
      ∀ j : ℤ, Nonempty (((DerivedCategory.homologyFunctor _ j).obj
        (L.F.obj (DerivedCategory.Q.obj C))) ≅
          (ModuleCat.extendScalars (shToDp p)).obj (C.homology j)) := by
  let D := totalDerivedExtensionScalars.{0, 0, 0} (shToDp p)
  let F := ModuleCat.extendScalars.{0, 0, 0} (shToDp p)
  have hflat : (shToDp p).Flat := sec6_shToDp_flat_via_L p L
  have : PreservesFiniteLimits F := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hflat
  have : F.PreservesHomology := Functor.preservesHomologyOfExact F
  have hcompP : DpComplete p (D.functor.obj (DerivedCategory.Q.obj P)) :=
    sec6_dpComplete_of_perfect p P a b _ha _hb _hP
  have hcompC : DpComplete p (D.functor.obj (DerivedCategory.Q.obj C)) :=
    sec6_dpComplete_of_iso p (D.functor.mapIso _e) hcompP
  have huC : IsIso (L.u.app (DerivedCategory.Q.obj C)) :=
    sec6_isIso_u_of_dpComplete p L (DerivedCategory.Q.obj C) hcompC
  refine ⟨huC, fun j ↦ ?_⟩
  have : IsIso (D.comparison.app C) := sec6_isIso_comparison p L C
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} Dp[p]) j
  exact ⟨H.mapIso ((asIso (L.u.app (DerivedCategory.Q.obj C))).symm ≪≫
      asIso (D.comparison.app C)) ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} Dp[p]) j).app
      ((F.mapHomologicalComplex (.up ℤ)).obj C) ≪≫
    (C.sc j).mapHomologyIso F⟩

section Sec6ProperHelpers

private theorem sec6_injectiveResolution {C : Type*} [Category* C] [Abelian C]
    [EnoughInjectives C] (L : CochainComplex C ℤ) [L.IsStrictlyGE 0] :
    ∃ (I : CochainComplex C ℤ) (r : L ⟶ I), QuasiIso r ∧ I.IsKInjective := by
  let K : CochainComplex.Plus C := ⟨L, 0, inferInstance⟩
  obtain ⟨J, _, r, hr⟩ := CochainComplex.Plus.exists_quasiIso_injective K 0
  exact ⟨_, r.hom, hr, inferInstanceAs
    (CochainComplex.IsKInjective (((InjectiveObject.ι C).mapHomologicalComplex (.up ℤ)).obj J.obj))⟩

end Sec6ProperHelpers

variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of S))

/-- Paper: Complete Proposition A.6.1.10, p. 568, `prop:properqpadiccomparison`, display (ADI 6.1.13), TeX 5924–5938.
For `X` proper and smooth over `S`, a prime `p`, a model `M` of `𝒦_X` and the `D_p`-linear
completion `L`: the comparison `C_q(X) ⊗^L_Ŝ D_p → C_q(X)^{∧,L}_p` is an isomorphism, and there are
a `q`-crystalline and a prismatic complex with
`C_q(X)^{∧,L}_p ≃ RΓ_{q-cris}(𝔛_p/D_p) ≃ RΓ_Δ(𝔛_p^{(1)}/D_p)` in `D(D_p)` (`globalPrime`), so
`C_q(X) ⊗^L_Ŝ D_p ≃ RΓ_{q-cris}(𝔛_p/D_p) ≃ RΓ_Δ(𝔛_p^{(1)}/D_p)`; the degree-`j` groups on the right
are `H_q^j(X) ⊗_Ŝ D_p`. -/
theorem proper_padic (_hf : Smooth f) (_hp : IsProper f) (M : GlobalModel f)
    (L : DPCompletion p) :
    ∃ (B : QSite p f) (Δ : DeltaSite p f), globalPrime p M L B Δ ∧
      IsIso (L.u.app (DerivedCategory.Q.obj (Cq M))) ∧
      ∀ j : ℤ,
        Nonempty (((secFunctor Dp[p] B.I).obj (op (topEtale _))).homology j ≅
          (ModuleCat.extendScalars (shToDp p)).obj (Hq M j)) ∧
        Nonempty (((secFunctor Dp[p] Δ.J).obj (op (topEtale _))).homology j ≅
          (ModuleCat.extendScalars (shToDp p)).obj (Hq M j)) := by
  obtain ⟨⟨Z₀⟩, hsite⟩ := qcomp_site_padic f p _hf
  obtain ⟨d⟩ := exists_resolutionData _hf Z₀.F M
  obtain ⟨O, hO⟩ := exists_precisionStructure _hf Z₀.F M d
  obtain ⟨I, r, hr, hI⟩ :=
    sec6_injectiveResolution ((HomologicalComplex.single _ (.up ℤ) 0).obj O)
  let ZM : Resolved f :=
    ⟨M, Z₀.F, d, O, I, r, ⟨hO, precisionBound_of_structure _hf d O hO, hr, hI⟩⟩
  obtain ⟨B, Δ, hGP⟩ := (hsite ZM).2 L
  obtain ⟨⟨P, a, b, ha, hb, hP, ⟨eP⟩⟩, _⟩ := properqFinite f _hf _hp M
  obtain ⟨hu, hH⟩ := perfect_pCompletion p L (Cq M) P a b ha hb hP eP
  refine ⟨B, Δ, hGP, hu, fun j ↦ ?_⟩
  obtain ⟨⟨eB⟩, ⟨eΔ⟩⟩ := hGP
  obtain ⟨hHj⟩ := hH j
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} Dp[p]) j
  exact
    ⟨⟨((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} Dp[p]) j).app
        ((secFunctor Dp[p] B.I).obj (op (topEtale _)))).symm ≪≫ H.mapIso eB.symm ≪≫ hHj⟩,
     ⟨((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} Dp[p]) j).app
        ((secFunctor Dp[p] Δ.J).obj (op (topEtale _)))).symm ≪≫
        H.mapIso (eB ≪≫ eΔ).symm ≪≫ hHj⟩⟩

end Perfect

section Sec6BaseWitnessHelpers

private theorem sec6_pdFromZero {A B : Type*} [CommRing A] [CommRing B]
    {I : Ideal A} {J : Ideal B} (γ : DividedPowers I) (δ : DividedPowers J)
    (f : A →+* B) (h : I = ⊥) : γ.IsDPMorphism δ f := by
  refine DividedPowers.IsDPMorphism.on_span _ _ (h.trans Ideal.span_empty.symm) ?_ ?_
  · exact fun x hx ↦ (Set.notMem_empty x hx).elim
  · intro n x hx
    exact (Set.notMem_empty x hx).elim

private def sec6_intBase : GlobalCris.Situation.{0} :=
  ⟨Crystalline.trivialDividedPowerScheme (Spec (CommRingCat.of ℤ)),
    Spec (CommRingCat.of ℤ), 𝟙 _, fun V U h ↦ by
      let X := Spec (CommRingCat.of ℤ)
      let A := (Crystalline.trivialDividedPowerScheme X).dividedPowers.toDividedPowerRing (op V.1)
      let g := ((𝟙 X : X ⟶ X).appLE V.1 U.1 h).hom
      have hA : A.ideal = ⊥ := SheafOfModules.Submodule.bot_obj _ _
      have he : A.ideal.map g = ⊥ := (congrArg (Ideal.map g) hA).trans Ideal.map_bot
      let δ : DividedPowers (A.ideal.map g) := he.symm ▸ dividedPowersBot _
      change A.dividedPowers.Extends g
      exact ⟨δ, sec6_pdFromZero _ _ g hA⟩⟩

private theorem sec6_specInt_iso_thickening0 :
    Nonempty (Spec (CommRingCat.of ℤ) ≅
      EtaleSite.thickening (𝟙 (Spec (CommRingCat.of S))) 0) := by
  let f := 𝟙 (Spec (CommRingCat.of S))
  let e1 : pullback f (EtaleSite.base 0) ≅ Spec (CommRingCat.of (S ⧸ (hIdeal S) ^ (0 + 1))) :=
    { hom := pullback.snd f (EtaleSite.base 0)
      inv := pullback.lift (EtaleSite.base 0) (𝟙 _)
        (by simp only [f, Category.comp_id, Category.id_comp])
      hom_inv_id := pullback.hom_ext
        (by
          rw [Category.assoc, pullback.lift_fst, Category.id_comp]
          exact (pullback.condition (f := f) (g := EtaleSite.base 0)).symm.trans
            (Category.comp_id _))
        (by rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp])
      inv_hom_id := pullback.lift_snd _ _ _ }
  let ev : S →+* ℤ := Polynomial.evalRingHom 1
  have hsurj : Function.Surjective ev := fun z ↦ ⟨Polynomial.C z, Polynomial.eval_C⟩
  have hker : RingHom.ker ev = (hIdeal S) ^ (0 + 1) := by
    ext q
    rw [RingHom.mem_ker, zero_add, pow_one, hIdeal, Algebra.algebraMap_self_apply,
      Ideal.mem_span_singleton, ADII.h]
    change Polynomial.IsRoot q 1 ↔ Polynomial.X - 1 ∣ q
    rw [← map_one Polynomial.C, Polynomial.dvd_iff_isRoot]
  let eRing : (S ⧸ (hIdeal S) ^ (0 + 1)) ≃+* ℤ :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  exact ⟨Scheme.Spec.mapIso eRing.toCommRingCatIso.op ≪≫ e1.symm⟩

end Sec6BaseWitnessHelpers

section Witness

variable (p : Nat.Primes)

/-- Paper: ADI Definitions 6.1.2–6.1.3 through Proposition 6.1.9, pp. 80–84. Joint non-vacuity witness
on the identity of `Spec S` (proper and smooth): a model `M` of `𝒦`, `q`-crystalline and prismatic
complexes `B`, `Δ`, a GB situation `H` over `Spec ℤ` with trivial divided powers and `H.X ≅ X₀`, the
`D_p`-linear completion `L`, a perfect representative `P` of `C_q` (Ŝ in degree `0`), a choice of
resolutions for `M` with its site terms (`siteTerms`), with `H_q^0 ≠ 0`, nonzero `L(C_q)`,
`RΓ_{q-cris}` and `RΓ_Δ`, and the conditions `globalPrime`, `integralSpecial` and `awaySheaf` at
`m = 2` (where `2` is inverted) holding jointly. -/
theorem base_joint :
    let f := 𝟙 (Spec (CommRingCat.of S))
    ∃ (_hf : Smooth f) (_hp : IsProper f) (M : GlobalModel f) (B : QSite p f) (Δ : DeltaSite p f)
      (H : GlobalCris.Situation.{0}) (L : DPCompletion p)
      (P : CochainComplex (ModuleCat.{0} Sh) ℤ) (a b : ℤ),
      H.S = Crystalline.trivialDividedPowerScheme (Spec (CommRingCat.of ℤ)) ∧
      Nonempty (H.X ≅ EtaleSite.thickening f 0) ∧ P.IsStrictlyGE a ∧ P.IsStrictlyLE b ∧
      (∀ n, Module.Finite Sh (P.X n) ∧ Module.Projective Sh (P.X n)) ∧
      Nonempty (DerivedCategory.Q.obj P ≅ DerivedCategory.Q.obj (Cq M)) ∧
      Nontrivial (Hq M 0) ∧ ¬ IsZero (L.F.obj (DerivedCategory.Q.obj (Cq M))) ∧
      ¬ IsZero (DerivedCategory.Q.obj ((secFunctor Dp[p] B.I).obj (op (topEtale _)))) ∧
      ¬ IsZero (DerivedCategory.Q.obj ((secFunctor Dp[p] Δ.J).obj (op (topEtale _)))) ∧
      globalPrime p M L B Δ ∧ integralSpecial M ∧ awaySheaf M 2 ∧
      ∃ Dr : Resolved f, Dr.M = M ∧ siteTerms f Dr := by
  dsimp only
  let f := 𝟙 (Spec (CommRingCat.of S))
  have hf : Smooth f := inferInstance
  have hp : IsProper f := inferInstance
  obtain ⟨⟨Dr⟩, hDr⟩ := qcomp_site_padic f p hf
  let M := Dr.M
  obtain ⟨hSite, hGPAll⟩ := hDr Dr
  obtain ⟨L⟩ := exists_dpCompletion p
  obtain ⟨B, Δ, hGP⟩ := hGPAll L
  obtain ⟨⟨P, a, b, ha, hb, hP, ⟨eP⟩⟩, _⟩ := properqFinite f hf hp M
  let eAlg : S ≃ₐ[S] P[0] := (MvPolynomial.isEmptyAlgEquiv S (Fin 0)).symm
  have hIsoMap : IsIso (Spec.map (CommRingCat.ofHom (algebraMap S P[0]))) := by
    have heq : (algebraMap S P[0] : S →+* P[0]) = eAlg.toRingHom :=
      RingHom.ext fun x ↦ (eAlg.commutes x).symm
    rw [heq]
    exact (Scheme.Spec.mapIso eAlg.toRingEquiv.toCommRingCatIso.op).isIso_hom
  have : Etale (Spec.map (CommRingCat.ofHom (algebraMap S P[0]))) := inferInstance
  let c : EtaleChartOver f :=
    ⟨CommAlgCat.of S P[0], 0, Graph.identityChart 0,
      Spec.map (CommRingCat.ofHom (algebraMap S P[0])), inferInstance, Category.comp_id _⟩
  obtain ⟨⟨g, hg1, hg2⟩⟩ : IsIso c.fibreTo :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := MorphismProperty.isomorphisms Scheme) c.isPullback_fibreTo hIsoMap
  let eTop : c.fibreObj ≅ topEtale (EtaleSite.thickening f 0) :=
    { hom := toTop c.fibreObj
      inv := MorphismProperty.Over.homMk g hg2 trivial
      hom_inv_id := MorphismProperty.Over.Hom.ext hg1
      inv_hom_id := MorphismProperty.Over.Hom.ext hg2 }
  let eCq : DerivedCategory.Q.obj (Cq M) ≅ overHat.obj (Graph.identityChart 0).complex :=
    (secFunctor Sh M.I ⋙ DerivedCategory.Q).mapIso eTop.op ≪≫ M.chartIso c
  have hNontriv : Nontrivial (Hq M 0) := by
    obtain ⟨i, r, hir⟩ := sec6_single_retract_chart0
    let S0 := (HomologicalComplex.single (ModuleCat.{0} Sh) (.up ℤ) 0).obj (ModuleCat.of Sh Sh)
    let H0 := DerivedCategory.homologyFunctor (ModuleCat.{0} Sh) 0
    let eS0 : ModuleCat.of Sh Sh ≅ H0.obj (DerivedCategory.Q.obj S0) :=
      (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 (ModuleCat.of Sh Sh)).symm ≪≫
        ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} Sh) 0).app S0).symm
    let eHq : H0.obj (DerivedCategory.Q.obj (Cq M)) ≅ Hq M 0 :=
      (DerivedCategory.homologyFunctorFactors (ModuleCat.{0} Sh) 0).app (Cq M)
    let j : ModuleCat.of Sh Sh ⟶ Hq M 0 := eS0.hom ≫ H0.map (i ≫ eCq.inv) ≫ eHq.hom
    let q : Hq M 0 ⟶ ModuleCat.of Sh Sh := eHq.inv ≫ H0.map (eCq.hom ≫ r) ≫ eS0.inv
    have hjq : j ≫ q = 𝟙 (ModuleCat.of Sh Sh) := by
      dsimp only [j, q]
      rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
        ← Category.assoc (H0.map (i ≫ eCq.inv)), ← CategoryTheory.Functor.map_comp,
        Category.assoc, Iso.inv_hom_id_assoc, hir, CategoryTheory.Functor.map_id, Category.id_comp,
        Iso.hom_inv_id]
    obtain ⟨eSh0, _⟩ := completion_base
    let eSh : Sh ≃+* PowerSeries ℤ := eSh0
    have h01 : (0 : Sh) ≠ (1 : Sh) := fun h ↦ by
      have h' := congrArg eSh h
      rw [map_zero, map_one] at h'
      exact zero_ne_one h'
    refine ⟨⟨j 0, j 1, fun h ↦ h01 ?_⟩⟩
    have hq := congrArg q h
    have h0 : q (j 0) = 0 := congrArg (fun φ : ModuleCat.of Sh Sh ⟶ ModuleCat.of Sh Sh ↦ φ 0) hjq
    have h1 : q (j 1) = 1 := congrArg (fun φ : ModuleCat.of Sh Sh ⟶ ModuleCat.of Sh Sh ↦ φ 1) hjq
    rw [← h0, ← h1, hq]
  have hLF : ¬ IsZero (L.F.obj (DerivedCategory.Q.obj (Cq M))) := by
    intro hz
    let Res := (ModuleCat.restrictScalars.{0, 0, 0} (shToDp p)).mapDerivedCategory
    have hz1 : IsZero ((pCompletionD p).obj (DerivedCategory.Q.obj (Cq M))) :=
      (Res.map_isZero hz).of_iso (L.res.app (DerivedCategory.Q.obj (Cq M))).symm
    exact sec6_chart0_pCompletion_ne_zero p (hz1.of_iso ((pCompletionD p).mapIso eCq).symm)
  obtain ⟨⟨eB⟩, ⟨eΔ⟩⟩ := hGP
  refine ⟨hf, hp, M, B, Δ, sec6_intBase, L, P, a, b, rfl, sec6_specInt_iso_thickening0,
    ha, hb, hP, ⟨eP⟩, hNontriv, hLF,
    fun hz ↦ hLF (hz.of_iso eB),
    fun hz ↦ hLF (hz.of_iso (eB ≪≫ eΔ)),
    ⟨⟨eB⟩, ⟨eΔ⟩⟩, qcomp_special f hf M, qcomp_away f hf M 2, ⟨Dr, rfl, hSite⟩⟩

/-- Paper: ADI Theorem 6.1.7 and Lemmas 6.1.4–6.1.6, pp. 81–83, and Example 6.1.1, p. 84. Joint
non-vacuity witness on the affine line `X = Spec S[x]`: a sheaf pullback `D` with its ordinary and
localized squares, a selected `q`-crystalline system with the naturality conditions `primeNat`,
`prismSquares` at `p`, a chart-pinned `q`-crystalline complex `Q` on the same complex, an étale
chart `c` covering `X` with a presentation `T` whose section `j_f` is nonzero, a coherent Kan model
`K` with the descent package for the model `M = D.M`, the comparison pinned on charts, the localized
comparison at `m = 2` with nonzero sides, and on the singleton string of the chart algebra (nonempty
special fibre) the projection of Lemma 6.1.4 with nonzero completed limit and nonzero
`q`-crystalline sections. -/
theorem chart_joint :
    let f := Spec.map (CommRingCat.ofHom (algebraMap S P[1]))
    ∃ (D : Action) (hf : Smooth f) (sys : QSystem p) (L : DPCompletion p) (Q : QCrysComplex p f)
      (c : EtaleChartOver f) (T : FramedPresentation c.chart) (Ch : Choices) (K : KanModel Ch),
      let M := D.M f hf
      let R := (basisAff f).obj (op c)
      IsIso c.map ∧ T.j ≠ 0 ∧ OrdinarySquares D ∧ (∀ m, AwaySquares D m) ∧
      Selected p sys ∧ primeNat p D L sys ∧ prismSquares p sys ∧ Q.I = (sys.B f hf).I ∧
      Nonempty (Coherent K) ∧ Descent M K ∧ pinned p M Q ∧ awaySheaf M 2 ∧
      ¬ IsZero (DerivedCategory.Q.obj ((awayForms 2).obj (dComplex 2 c.R))) ∧
      ¬ IsZero (DerivedCategory.Q.obj ((locSh 2).obj ((derivedRedF 2).obj (Cq M)))) ∧
      ∃ (hs : SpecialNonempty (last.obj (singleton R))) (e : _),
        PrimeTower p Ch (singleton R) hs e ∧
        ¬ IsZero (DerivedCategory.Q.obj ((pCompletion p).obj ((fiberLimit Ch).obj (singleton R)))) ∧
        ¬ IsZero (DerivedCategory.Q.obj ((secFunctor Dp[p] Q.I).obj (op c.fibreObj))) := by
  sorry

end Witness

end Masullo.ADI.Comparison
