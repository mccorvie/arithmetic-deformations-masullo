module

public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.LocalCoefficients
public import Masullo.PartI.Chapter3.HodgeTate.RationalComparison.Etale
public import Masullo.PartI.Chapter3.QDeRham.TaylorComparison.Functorial
public import Masullo.PartII.Chapter3.Comparisons.Interpolation
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import StacksFrontier.Algebra.Homology.Embedding.ExtendMap
import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.Spectral_Imports

/-! Complete, Part I, Chapter 3, §I.3.1.4, p. 81.

The Hodge–Tate spectral sequence of a smooth scheme of finite type over `ℤ` (Proposition
I.3.1.4.2), objectwise and as a spectral sequence of diagrams on smooth finite-type schemes. -/

public section
noncomputable section
namespace Masullo.ADII.Hab.PrimePower

open CategoryTheory Limits HomologicalComplex Masullo.ADII.Affine
open scoped TensorProduct ChangeOfRings Simplicial
local notation "S" => Polynomial ℤ
local notation "SmoothZ" => smoothRings.FullSubcategory
local notation "upN" => ComplexShape.embeddingUpNat
local notation "t[" c "]" => algebraMap S Habiro c

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

/-! ### Proposition I.3.1.4.2: the Hodge–Tate spectral sequence -/

section Spectral

open AlgebraicGeometry
local notation "L[" p "," n "," i "]" =>
  _root_.Masullo.ADIV.PrimeComparison.linePower (conormalLine p n) i
local notation "SchFT" => (ObjectProperty.FullSubcategory
  (fun Y : Descent.smoothSchemes.FullSubcategory => QuasiCompact (specZIsTerminal.from Y.obj)))

-- TODO(later): the second sentence of Proposition I.3.1.4.2 — the same spectral sequence for the
-- hypercohomology of `𝒪_{q,X}` on `Cris_q(X)` — is not formalized yet and remains unfinished. The
-- uncompleted `q`-crystalline site originates in Definition I.2.1.1.1 and §I.3.2 returns to it
-- and completes the sheaf; the only site-level sections in the library
-- (`Masullo.ADII.Site.derivedSections`) are over the `h`-adically completed scalars `Sh`, not over
-- `ℋ`, so they cannot supply this abutment. A comparison of Theorem I.2.3.3.1
-- (`1:thm:base-topologies`) with the uncompleted site is needed first.

/-- Paper: Complete Proposition I.3.1.4.2, p. 81, equation (I.3.1.4.7). The `E₂`-term
`H^i(X_O, Ω^j_{X_O/O}) ⊗_O L^{⊗(−j)}` of the Hodge–Tate spectral sequence of a scheme `Y`,
`Y_O = Y ×_{Spec ℤ} Spec O`. The hypercohomology of the relative de Rham forms of the
projection `Y_O → Spec O` is taken with the chosen injective resolution of
`resolvedHypercohomology`. -/
@[expose] def hodgeTateTerm (p : Nat.Primes) (n : ℕ) [NeZero n] (Y : Scheme.{0}) (i j : ℕ) :
    ModuleCat.{0} (localCycl p n) :=
  let O := localCycl p n
  let base := Spec.map (CommRingCat.ofHom (algebraMap ℤ O))
  let g := Limits.pullback.snd (specZIsTerminal.from Y) base
  let Ω := _root_.Masullo.ADIV.relativeDeRhamComplex g
  let forms := (CochainComplex.single₀ _).obj (Ω.X j)
  let H := (DerivedCategory.homologyFunctor (ModuleCat.{0} O) (i : ℤ)).obj
    (_root_.Masullo.ADIV.Interpolation.HodgeTateSpectral.resolvedHypercohomology g forms)
  ModuleCat.of O (H ⊗[O] L[p,n,-(j : ℤ)])

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. The abutment group
`H^d(C^et_ℋ(Y) ⊗ᴸ_ℋ O)`. The étale hypercohomology `C^et_ℋ(Y)` is the étale sections of the
**specified** completed affine diagram `C_ℋ` (`habiroCohomologyShifted`, the strict model
shifted by `−1`; the `+1` here undoes that shift, `habiroCohomologyShiftedRecovery`), and the
derived base change to `O` is taken **after** the étale sections. -/
@[expose] def hodgeTateTarget (p : Nat.Primes) (n : ℕ) [NeZero n]
    (Y : Descent.smoothSchemes.FullSubcategory) (d : ℕ) : ModuleCat.{0} (localCycl p n) :=
  (DerivedCategory.homologyFunctor (ModuleCat.{0} (localCycl p n)) (d : ℤ)).obj
    (localFibre p n ((Descent.etaleSections Y habiroCohomologyShifted)⟦(1 : ℤ)⟧))

/-- Paper: Complete Proposition I.3.1.4.2, p. 81, equation (I.3.1.4.7). The `E₂`-term is the
twisted form cohomology. -/
theorem hodgeTateTerm_def (p : Nat.Primes) (n : ℕ) [NeZero n] (Y : Scheme.{0}) (i j : ℕ) :
    hodgeTateTerm p n Y i j =
      (let O := localCycl p n
       let base := Spec.map (CommRingCat.ofHom (algebraMap ℤ O))
       let g := Limits.pullback.snd (specZIsTerminal.from Y) base
       let Ω := _root_.Masullo.ADIV.relativeDeRhamComplex g
       let forms := (CochainComplex.single₀ _).obj (Ω.X j)
       let H := (DerivedCategory.homologyFunctor (ModuleCat.{0} O) (i : ℤ)).obj
         (_root_.Masullo.ADIV.Interpolation.HodgeTateSpectral.resolvedHypercohomology g forms)
       ModuleCat.of O (H ⊗[O] L[p,n,-(j : ℤ)])) := by rfl

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. The abutment is the homology of the localized
fibre of the shifted étale sections of the specified completed diagram. -/
theorem hodgeTateTarget_def (p : Nat.Primes) (n : ℕ) [NeZero n]
    (Y : Descent.smoothSchemes.FullSubcategory) (d : ℕ) :
    hodgeTateTarget p n Y d =
      (DerivedCategory.homologyFunctor (ModuleCat.{0} (localCycl p n)) (d : ℤ)).obj
        (localFibre p n ((Descent.etaleSections Y habiroCohomologyShifted)⟦(1 : ℤ)⟧)) := by rfl

/-- Paper: Complete Proposition I.3.1.4.2, p. 81, equation (I.3.1.4.7). The first-quadrant
Hodge–Tate spectral sequence of a smooth scheme `X = Y` of finite type over `ℤ`:
`E_2^{i,j} = H^i(X_O, Ω^j_{X_O/O}) ⊗_O L^{⊗(−j)}` converges to
`H^{i+j}(C^et_ℋ(X) ⊗ᴸ_ℋ O)`, where `X_O = X ×_{Spec ℤ} Spec O`. The abutment is the étale
hypercohomology of the specified completed diagram `C_ℋ` followed by derived base change
(`hodgeTateTarget`), and the filtration of each abutment is finite with the displayed stable page
as associated graded. Finite type is the printed hypothesis: smoothness only gives local finite
type, and cohomology of quasi-coherent modules commutes with localization only for
quasi-compact schemes. -/
theorem hodgeTate_spectralSequence (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val)
    (Y : Descent.smoothSchemes.FullSubcategory)
    (hY : QuasiCompact (specZIsTerminal.from Y.obj)) :
    let O := localCycl p n
    ∃ E : SpectralSequence (ModuleCat.{0} O)
        (fun r => ComplexShape.spectralSequenceNat (r, 1 - r)) 2,
      (∀ i j : ℕ, Nonempty ((E.page 2).X (i, j) ≅ hodgeTateTerm p n Y.obj i j)) ∧
      ∀ d : ℕ, ∃ F : ℕ → Submodule O (hodgeTateTarget p n Y d), Antitone F ∧ F 0 = ⊤ ∧
        F (d+1) = ⊥ ∧
        ∀ i j : ℕ, i + j = d →
          Nonempty ((E.page (d+2)).X (i, j) ≅
            ModuleCat.of O (F i ⧸ (F (i+1)).comap (F i).subtype)) := by
  exact SpectralConstruction.objectwise_from_charts p n hn ⟨Y, hY⟩

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. The naturality of the spectral sequence: a
spectral sequence `E` in the abelian category of diagrams on the opposite of the category of
smooth finite-type schemes over `ℤ`, with second page `P` and a finite filtration of the abutment
`T d` whose stable-page quotients are the associated graded. The filtration `F` is a chain of
subobjects of the diagram `T d`, so every comparison commutes with all pullbacks. -/
@[expose] def NaturalHT (O : Type) [CommRing O]
    (P : ℕ → ℕ → (SchFTᵒᵖ ⥤ ModuleCat.{0} O)) (T : ℕ → (SchFTᵒᵖ ⥤ ModuleCat.{0} O)) : Prop :=
  ∃ E : E₂CohomologicalSpectralSequenceNat (SchFTᵒᵖ ⥤ ModuleCat.{0} O),
    (∀ i j, Nonempty ((E.page 2).X (i, j) ≅ P i j)) ∧
    ∀ d : ℕ, ∃ (F : ℕ → Subobject (T d)) (hF : Antitone F), F 0 = ⊤ ∧ F (d+1) = ⊥ ∧
      ∀ i j : ℕ, i + j = d →
        Nonempty ((E.page (d+2)).X (i, j) ≅
          cokernel (Subobject.ofLE _ _ (hF (Nat.le_succ i))))

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. Non-vacuity of `NaturalHT`: the zero (one-point)
diagrams carry the zero spectral sequence, so the predicate is satisfiable (its content lies in the
identifications of the pages with the actual diagrams). -/
theorem NaturalHT_zero (O : Type) [CommRing O] :
    NaturalHT O (fun _ _ => (Functor.const _).obj (ModuleCat.of O PUnit))
      (fun _ => (Functor.const _).obj (ModuleCat.of O PUnit)) := by
  let C := SchFTᵒᵖ ⥤ ModuleCat.{0} O
  let Z : C := (Functor.const _).obj (ModuleCat.of O PUnit)
  have hZ : IsZero Z :=
    Functor.isZero _ fun _ => ModuleCat.isZero_of_subsingleton (ModuleCat.of O PUnit)
  let c := fun r : ℤ => ComplexShape.spectralSequenceNat (r, 1 - r)
  have hX (r : ℤ) (pq : ℕ × ℕ) :
      IsZero ((HomologicalComplex.zero : HomologicalComplex C (c r)).X pq) :=
    (HomologicalComplex.eval C (c r) pq).map_isZero HomologicalComplex.isZero_zero
  let E : E₂CohomologicalSpectralSequenceNat C := {
    page _ _ := HomologicalComplex.zero
    iso r r' pq _ _ :=
      (ShortComplex.isZero_homology_of_isZero_X₂ _ (hX r pq)).iso (hX r' pq) }
  refine ⟨E, fun i j => ⟨(hX 2 (i, j)).iso hZ⟩, fun d => ?_⟩
  let : Subsingleton (Subobject Z) := Subobject.subsingleton_of_isZero hZ
  let F : ℕ → Subobject Z := fun _ => ⊤
  have hF : Antitone F := fun _ _ _ => le_rfl
  refine ⟨F, hF, rfl, Subsingleton.elim _ _, fun i j _ => ?_⟩
  have hsub : IsZero (F i : C) := IsZero.of_mono (F i).arrow hZ
  have hquot : IsZero (cokernel (Subobject.ofLE _ _ (hF (Nat.le_succ i)))) :=
    IsZero.of_epi (cokernel.π _) hsub
  exact ⟨(hX (d+2) (i, j)).iso hquot⟩

section PointHelpers

open Opposite Masullo.ADIV.Interpolation
open HodgeTateSpectral

private theorem resolutionH0 {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    [HasDerivedCategory D] (F : C ⥤ D) [F.PreservesZeroMorphisms] [PreservesFiniteLimits F]
    (M : C) (L : CochainComplex C ℕ) (t : (CochainComplex.single₀ C).obj M ⟶ L)
    [QuasiIso t] :
    Nonempty ((DerivedCategory.homologyFunctor D 0).obj
      (DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj (L.extend upN))) ≅ F.obj M) := by
  let K : CochainComplex D ℕ := (F.mapHomologicalComplex (.up ℕ)).obj L
  let H := HomologicalComplex.homologyFunctor D (.up ℤ) 0
  have ht : IsIso (homologyMap t 0) := (quasiIsoAt_iff_isIso_homologyMap t 0).mp inferInstance
  let e : K.cycles 0 ≅ F.obj (L.cycles 0) :=
    (K.sc 0).cyclesIsoKernel ≪≫ (PreservesKernel.iso F (L.sc 0).g).symm ≪≫
      F.mapIso (L.sc 0).cyclesIsoKernel.symm
  exact ⟨(DerivedCategory.homologyFunctorFactors D 0).app _ ≪≫
    H.mapIso (mapHomologicalComplexExtendIso F L upN).symm ≪≫
    K.extendHomologyIso upN (j := 0) (j' := 0) rfl ≪≫
    (CochainComplex.isoHomologyπ₀ K).symm ≪≫ e ≪≫
    F.mapIso (CochainComplex.isoHomologyπ₀ L ≪≫ (asIso (homologyMap t 0)).symm ≪≫
      singleObjHomologySelfIso (.up ℕ) 0 M)⟩

private theorem restrictRegularModule {T R : Type} [CommRing T] [CommRing R]
    (ψ : T →+* R) (hψ : Function.Bijective ψ) :
    Nonempty ((ModuleCat.restrictScalars ψ).obj (ModuleCat.of R R) ≅ ModuleCat.of T T) := by
  let e := RingEquiv.ofBijective ψ hψ
  let l : (ModuleCat.restrictScalars ψ).obj (ModuleCat.of R R) ≃ₗ[T] T :=
    { toFun := fun x => e.symm x
      invFun := fun a => e a
      map_add' := fun x y => map_add e.symm x y
      map_smul' := fun a x => by
        change e.symm (ψ a * (show R from x)) = a * e.symm (show R from x)
        rw [show ψ a = e a from rfl, map_mul, e.symm_apply_apply]
      left_inv := fun x => e.apply_symm_apply x
      right_inv := fun x => e.symm_apply_apply x }
  exact ⟨l.toModuleIso⟩

private theorem relativeZeroSections {T : Type} [CommRing T] {Y : Scheme.{0}}
    (g : Y ⟶ Spec (CommRingCat.of T)) [IsIso g] :
    let F := _root_.SheafOfModules.evaluation (formBaseRing g) (op ⊤) ⋙
      ModuleCat.restrictScalars (globalAction g)
    Nonempty (F.obj ((_root_.Masullo.ADIV.relativeDeRhamComplex g).X 0) ≅ ModuleCat.of T T) := by
  intro F
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{0} g.base
  let B := (TopCat.Sheaf.pullback CommRingCat.{0} g.base).obj (Spec (CommRingCat.of T)).sheaf
  let A := (Spec (CommRingCat.of T)).sheaf
  let φ := (adj.homEquiv A Y.sheaf).symm ⟨g.c⟩
  let h : (⊤ : Y.Opens) ≤ (TopologicalSpace.Opens.map g.base).obj ⊤ := fun _ _ => trivial
  let ψ := (φ.hom.app (op ⊤)).hom.comp (globalAction g)
  let e1 := (_root_.SheafOfModules.restrictScalars
    (AlgebraicGeometry.SheafOfModules.underlyingRingHom (φ := φ))).mapIso
      (Masullo.ADIV.deRhamAlgebras g).exteriorPieceIso_zero
  have hunit : adj.unit.app A ≫ (TopCat.Sheaf.pushforward CommRingCat.{0} g.base).map φ = ⟨g.c⟩ :=
    (adj.homEquiv_unit _ _ _).symm.trans ((adj.homEquiv _ _).apply_symm_apply _)
  have hc :
      (((TopCat.Sheaf.pushforward CommRingCat.{0} g.base).map φ).hom.app (op ⊤)).hom.comp
        ((adj.unit.app A).hom.app (op ⊤)).hom = (g.c.app (op ⊤)).hom :=
    congrArg (fun k => (k.hom.app (op ⊤)).hom) hunit
  have hnat := congrArg CommRingCat.Hom.hom (φ.hom.naturality (homOfLE h).op)
  have key' : (φ.hom.app (op ⊤)).hom.comp ((B.presheaf.map (homOfLE h).op).hom.comp
      (((TopCat.Sheaf.forget CommRingCat.{0} _).map (adj.unit.app A)).app (op ⊤)).hom) =
      (Y.presheaf.map (homOfLE h).op).hom.comp (g.c.app (op ⊤)).hom := by
    rw [← hc]
    ext x
    exact congrArg (fun k => k (((adj.unit.app A).hom.app (op ⊤)).hom x)) hnat
  have hh : (homOfLE h).op = 𝟙 (op (⊤ : Y.Opens)) := Subsingleton.elim _ _
  have hr : Y.presheaf.map (homOfLE h).op = 𝟙 (Γ(Y, ⊤)) :=
    (congrArg Y.presheaf.map hh).trans (Y.presheaf.map_id _)
  have key : ψ = (g.appTop.hom).comp (Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom := by
    apply RingHom.ext
    intro x
    let y := (Scheme.ΓSpecIso (CommRingCat.of T)).inv.hom x
    exact (congrArg (fun k => k y) key').trans
      (ConcreteCategory.congr_hom hr (g.appTop y))
  have hψ : Function.Bijective ψ := by
    rw [key]
    have : IsIso g.appTop := Scheme.Γ.map_isIso g.op
    exact (ConcreteCategory.bijective_of_isIso g.appTop).comp
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of T)).inv)
  obtain ⟨l⟩ := restrictRegularModule ψ hψ
  exact ⟨F.mapIso e1 ≪≫ l⟩

end PointHelpers

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. Non-vacuity of `hodgeTateTerm`: for the point
`Y = Spec ℤ` the term `E₂^{0,0} = H⁰(Spec O, 𝒪) ⊗ L^{⊗0}` is `O` itself. -/
theorem hodgeTateTerm_point (p : Nat.Primes) (n : ℕ) [NeZero n] :
    Nonempty (hodgeTateTerm p n (Spec (CommRingCat.of ℤ)) 0 0 ≅
      ModuleCat.of (localCycl p n) (localCycl p n)) := by
  rw [hodgeTateTerm_def]
  let O := localCycl p n
  let base := Spec.map (CommRingCat.ofHom (algebraMap ℤ O))
  let g := pullback.snd (specZIsTerminal.from (Spec (CommRingCat.of ℤ))) base
  have : IsIso (specZIsTerminal.from (Spec (CommRingCat.of ℤ))) :=
    isIso_of_isTerminal specZIsTerminal specZIsTerminal _
  have : IsIso g := inferInstanceAs (IsIso (pullback.snd _ base))
  let M := (_root_.Masullo.ADIV.relativeDeRhamComplex g).X 0
  let F := _root_.SheafOfModules.evaluation (Masullo.ADIV.Interpolation.formBaseRing g)
    (Opposite.op ⊤) ⋙ ModuleCat.restrictScalars
      (Masullo.ADIV.Interpolation.HodgeTateSpectral.globalAction g)
  have : F.PreservesZeroMorphisms := ⟨by intros; rfl⟩
  have : PreservesFiniteLimits F := inferInstanceAs (PreservesFiniteLimits (_ ⋙ _))
  let h := Masullo.ADIV.Interpolation.formResolution g ((CochainComplex.single₀ _).obj M)
  let t := h.choose_spec.2.choose
  have : QuasiIso t := h.choose_spec.2.choose_spec
  obtain ⟨a⟩ := resolutionH0 F M h.choose t
  obtain ⟨b⟩ := relativeZeroSections g
  let H := (DerivedCategory.homologyFunctor (ModuleCat.{0} O) 0).obj
    (Masullo.ADIV.Interpolation.HodgeTateSpectral.resolvedHypercohomology g
      ((CochainComplex.single₀ _).obj M))
  exact ⟨(TensorProduct.rid O H).toModuleIso ≪≫ a ≪≫ b⟩

/-- Paper: Complete Proposition I.3.1.4.2, p. 81, "natural spectral sequence". The Hodge–Tate
spectral sequence is a spectral sequence of diagrams on smooth finite-type schemes over `ℤ`:
there are diagrams `P i j`, `T d` of `O`-modules whose values on every `Y` are the twisted form
cohomology and the abutment of `hodgeTate_spectralSequence`, and `NaturalHT` holds for them.

TODO(development): the pullbacks of the diagrams `P` and `T` are not pinned to the geometric
pullbacks (pullback of forms and the pullback of `Descent.etaleSections`); only the objectwise
values are. The library has the functorial pullback of étale sections only over `Ŝ`
(`Masullo.ADII.Descent.global_pullbacks`), not over `ℋ`. Constructing the geometric functors
`P`, `T` and asserting `NaturalHT` for that specific pair is the remaining step. -/
theorem hodgeTate_spectralSequence_natural (p : Nat.Primes) (n : ℕ) [NeZero n] (hn : n = p.val) :
    ∃ (P : ℕ → ℕ → (SchFTᵒᵖ ⥤ ModuleCat.{0} (localCycl p n)))
      (T : ℕ → (SchFTᵒᵖ ⥤ ModuleCat.{0} (localCycl p n))),
      (∀ (i j : ℕ) (Y : SchFT), Nonempty ((P i j).obj (Opposite.op Y) ≅
        hodgeTateTerm p n Y.obj.obj i j)) ∧
      (∀ (d : ℕ) (Y : SchFT), Nonempty ((T d).obj (Opposite.op Y) ≅
        hodgeTateTarget p n Y.obj d)) ∧
      NaturalHT (localCycl p n) P T := by
  exact SpectralConstruction.natural_from_charts p n hn

end Spectral

end Masullo.ADII.Hab.PrimePower
