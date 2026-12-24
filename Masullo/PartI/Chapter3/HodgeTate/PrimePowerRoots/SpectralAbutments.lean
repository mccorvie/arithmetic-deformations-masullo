module

public import Masullo.PartI.Chapter3.HodgeTate.PrimePowerRoots.SpectralLocalization

/-! # The two abutments of the Hodge–Tate spectral sequence

Complete Proposition I.3.1.4.2, p. 81. Use the derived sections on affine opens
as a common abutment. The chart construction gives the second page and a finite
filtration. Transport it through the localized comparison maps of (I.2.3.1.3),
keeping the same filtration on opens for all choices of small-site models.
-/

noncomputable section
namespace Masullo.ADII.Hab.PrimePower.SpectralConstruction

open CategoryTheory Limits AlgebraicGeometry Opposite
open Masullo.Complete Masullo.Complete.Globalisation
open Masullo.ADIV.Interpolation.HodgeTateSpectral

attribute [local instance] HasDerivedCategory.standard
  Stacks.DerivedProducts.hasProductsOfShape_nat

local notation "SchFT" => (ObjectProperty.FullSubcategory
  (fun Y : Descent.smoothSchemes.FullSubcategory => QuasiCompact (specZIsTerminal.from Y.obj)))
local notation "H[" p "," n "," d "]" =>
  DerivedCategory.homologyFunctor (ModuleCat (localCycl p n)) (d : ℤ)
local notation "nerve[" p "," n "]" => Original.ordinary ⋙
  Functor.mapHomologicalComplex (ModuleCat.extendScalars (localPoint p n)) (ComplexShape.up ℕ)

section OpenDiagram

variable {p : Nat.Primes} {n : ℕ} [NeZero n]

/-- Paper: Complete Theorem I.3.1.4.1, pp. 79–80. Identify twisted forms
with the cohomology of the nonnegative nerve, naturally for all maps of
smooth ℤ-algebras. Use the same completion unit as `localNerveIso`. -/
public def nerveRowsIso (hn : n = p.val) (j : ℕ) :
    twistedForms p n j ≅ nerve[p,n] ⋙ HomologicalComplex.homologyFunctor _ _ j := by
  let e := ComplexShape.embeddingUpNat
  let G := ModuleCat.extendScalars (localPoint p n)
  have : G.Additive := (ModuleCat.extendRestrictScalarsAdj.{0} (localPoint p n)).left_adjoint_additive
  let a := Functor.isoWhiskerRight (Stacks.DerivedIndexing.mapExtendNatIso G e).symm
    (HomologicalComplex.homologyFunctor _ _ (j : ℤ))
  let b := Functor.isoWhiskerLeft (G.mapHomologicalComplex (.up ℕ))
    (Stacks.DerivedIndexing.extendHomologyNatIso e (j := j) (j' := (j : ℤ)) rfl)
  let c := localNerveHomologyIso p n (hn ▸ p.property.one_lt) j
  exact htNat hn j ≪≫ c.symm ≪≫ Functor.isoWhiskerLeft Original.ordinary (a ≪≫ b)

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. On the diagram computing
the common abutment, the local rows are twisted forms with their restriction maps. -/
@[expose] public def openRowsIso (Y : SchFT) (hn : n = p.val) (j : ℕ) :
    openRings Y.obj ⋙ twistedForms p n j ≅
      (openRings Y.obj ⋙ nerve[p,n]) ⋙ HomologicalComplex.homologyFunctor _ _ j :=
  Functor.isoWhiskerLeft (openRings Y.obj) (nerveRowsIso hn j)

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. Cohomology of the derived
limit of the specialized affine nerve on the affine opens of `Y`. -/
@[expose] public def openTarget (p : Nat.Primes) (n : ℕ) [NeZero n] (Y : SchFT) (d : ℕ) :
    ModuleCat.{0} (localCycl p n) :=
  (H[p,n,d]).obj (derivedDiagram (openRings Y.obj ⋙ nerve[p,n]))

variable {Y : SchFT}

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. Identify the common
abutment with the site via the inverse of the first arrow of (I.2.3.1.3). -/
@[expose] public def openSiteTargetIso (hn : n = p.val) (T : ThreeValues Y.obj)
    (a : DerivedCategory.Plus.ι.obj (CrystallineSite.cohomology Y.obj) ≅ T.site.sections)
    (d : ℕ) :
    openTarget p n Y d ≅ hodgeTateSiteTarget p n Y.obj d :=
  (H[p,n,d]).mapIso (openSiteFibreIso p n hn T ≪≫ (localFibreFunctor p n).mapIso a.symm)

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. Identify the common
abutment with the shifted étale model via the second arrow of (I.2.3.1.3). -/
@[expose] public def openEtaleTargetIso (hn : n = p.val) (T : ThreeValues Y.obj)
    (b : T.et.sections ≅ (Descent.etaleSections Y.obj habiroCohomologyShifted)⟦(1 : ℤ)⟧)
    (d : ℕ) :
    openTarget p n Y d ≅ hodgeTateTarget p n Y.obj d :=
  (H[p,n,d]).mapIso (openFibreIso p n hn T ≪≫
    @asIso _ _ _ _ _ (isIso_localFibre_zariskiToEtale T p n hn) ≪≫
    (localFibreFunctor p n).mapIso b)

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. The triangle on the
abutments commutes for the specified comparison of (I.2.3.1.3). -/
public theorem openSiteTargetIso_comp (hn : n = p.val) (T : ThreeValues Y.obj)
    (a : DerivedCategory.Plus.ι.obj (CrystallineSite.cohomology Y.obj) ≅ T.site.sections)
    (b : T.et.sections ≅ (Descent.etaleSections Y.obj habiroCohomologyShifted)⟦(1 : ℤ)⟧)
    (d : ℕ) :
    (openSiteTargetIso hn T a d).hom ≫ hodgeTateTargetMap T p n a b d =
      (openEtaleTargetIso hn T b d).hom := by
  let G := localFibreFunctor p n
  let H := H[p,n,d]
  change H.map ((openSiteFibreIso p n hn T).hom ≫ G.map a.inv) ≫
    H.map (G.map (a.hom ≫ (T.siteToZariski ≫ T.zariskiToEtale) ≫ b.hom)) =
    H.map ((openFibreIso p n hn T).hom ≫ G.map T.zariskiToEtale ≫ G.map b.hom)
  erw [← H.map_comp, Category.assoc (openSiteFibreIso p n hn T).hom (G.map a.inv),
    ← G.map_comp, a.inv_hom_id_assoc, Category.assoc T.siteToZariski,
    G.map_comp T.siteToZariski (T.zariskiToEtale ≫ b.hom), G.map_comp T.zariskiToEtale b.hom,
    ← Category.assoc (openSiteFibreIso p n hn T).hom,
    openSiteFibreIso_comp]
  rfl

end OpenDiagram

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. A candidate pullback
on the site agrees with the pullback on opens exactly when it commutes
with the first comparison and the given simultaneous Zariski resolution. -/
public theorem openSiteFibreIso_naturality_iff (p : Nat.Primes) (n : ℕ) [NeZero n]
    (hn : n = p.val) {X Y : SchFT} (f : Y ⟶ X) (TX : ThreeValues X.obj) (TY : ThreeValues Y.obj)
    (s : localFibre p n TX.site.sections ⟶ localFibre p n TY.site.sections) :
    let M := LocalizationModel.exists_model.some
    let G := localFibreFunctor p n
    (M.openDiagram p n hn).map f.op ≫ (openSiteFibreIso p n hn TY).hom =
        (openSiteFibreIso p n hn TX).hom ≫ s ↔
      s ≫ G.map TY.siteToZariski = G.map TX.siteToZariski ≫ G.map
        ((M.zariskiIso TX).inv ≫ DerivedCategory.Q.map (M.zar.val.map f.hom.op) ≫
          (M.zariskiIso TY).hom) := by
  intro M G
  let u : localFibre p n TY.site.sections ⟶ localFibre p n TY.zar.sections :=
    G.map TY.siteToZariski
  have : IsIso u := isIso_localFibre_siteToZariski TY p n hn
  erw [← cancel_mono u, Category.assoc _ (openSiteFibreIso p n hn TY).hom u,
    Category.assoc _ s u, openSiteFibreIso_comp p n hn TY, openFibreIso_naturality p n hn f TX TY,
    ← openSiteFibreIso_comp p n hn TX, Category.assoc (openSiteFibreIso p n hn TX).hom,
    cancel_epi (openSiteFibreIso p n hn TX).hom]
  exact eq_comm

section Filtration

variable {R : Type} [CommRing R]

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. A finite decreasing
filtration in total degree `d`, with its graded pieces on page `d + 2`. -/
@[expose] public def HTFiltration (E : E₂CohomologicalSpectralSequenceNat (ModuleCat.{0} R))
    (d : ℕ) {M : ModuleCat.{0} R} (F : ℕ → Submodule R M) : Prop :=
  Antitone F ∧ F 0 = ⊤ ∧ F (d + 1) = ⊥ ∧
    ∀ i j : ℕ, i + j = d →
      Nonempty ((E.page (d + 2)).X (i, j) ≅
        ModuleCat.of R (F i ⧸ (F (i + 1)).comap (F i).subtype))

variable {M N : ModuleCat.{0} R}

/-- Restrict the comparison to a filtration step and descend it to the quotient. -/
private def gradedIso (e : M ≅ N) (P Q : Submodule R N) :
    ModuleCat.of R (P.comap e.hom.hom ⧸ (Q.comap e.hom.hom).comap (P.comap e.hom.hom).subtype) ≅
      ModuleCat.of R (P ⧸ Q.comap P.subtype) := by
  let f : P.comap e.hom.hom ≃ₗ[R] P := e.toLinearEquiv.ofSubmodule' P
  exact (Submodule.Quotient.equiv _ _ f
    (Submodule.map_comap_eq_of_surjective f.surjective (Q.comap P.subtype))).toModuleIso

private theorem HTFiltration.comap {E : E₂CohomologicalSpectralSequenceNat (ModuleCat.{0} R)}
    {d : ℕ} {F : ℕ → Submodule R N} (h : HTFiltration E d F) (e : M ≅ N) :
    HTFiltration E d (fun i => (F i).comap e.hom.hom) := by
  obtain ⟨ha, h₀, hd, hg⟩ := h
  refine ⟨fun _ _ hij => Submodule.comap_mono (ha hij), ?_, ?_, fun i j hij => ?_⟩
  · simp only [h₀, Submodule.comap_top]
  · simp only [hd, Submodule.comap_bot, LinearMap.ker_eq_bot]
    exact e.toLinearEquiv.injective
  · exact ⟨(hg i j hij).some ≪≫ (gradedIso e (F i) (F (i + 1))).symm⟩

private theorem HTFiltration.map {E : E₂CohomologicalSpectralSequenceNat (ModuleCat.{0} R)}
    {d : ℕ} {F : ℕ → Submodule R M} (h : HTFiltration E d F) (e : M ≅ N) :
    HTFiltration E d (fun i => (F i).map e.hom.hom) := by
  have he (i : ℕ) : (F i).map e.hom.hom = (F i).comap e.inv.hom :=
    Submodule.map_equiv_eq_comap_symm e.toLinearEquiv (F i)
  simp only [he]
  exact h.comap e.symm

end Filtration

section Abutments

/-- Paper: Complete Proposition I.3.1.4.2, p. 81, (I.3.1.4.7). The full
objectwise assertion with twisted second page and finite filtrations of `M`. -/
@[expose] public def HasHT (p : Nat.Primes) (n : ℕ) [NeZero n] (Y : SchFT)
    (M : ℕ → ModuleCat.{0} (localCycl p n)) : Prop :=
  ∃ E : E₂CohomologicalSpectralSequenceNat (ModuleCat.{0} (localCycl p n)),
    (∀ i j : ℕ, Nonempty ((E.page 2).X (i, j) ≅ hodgeTateTerm p n Y.obj.obj i j)) ∧
    ∀ d : ℕ, ∃ F : ℕ → Submodule (localCycl p n) (M d), HTFiltration E d F

variable {p : Nat.Primes} {n : ℕ} [NeZero n]

/-- Paper: Complete Proposition I.3.1.4.2, p. 81. Realize the chart
filtration on the cohomology of the localized diagram on affine opens. -/
public theorem htOpen (Y : SchFT) (hn : n = p.val) :
    HasHT p n Y (openTarget p n Y) := by
  obtain ⟨T⟩ := exists_threeValues Y.obj
  obtain ⟨b⟩ := T.et_iso_etaleSections
  have h : HasHT p n Y (hodgeTateTarget p n Y.obj) := objectwise_from_charts p n hn Y
  obtain ⟨E, h₂, hF⟩ := h
  refine ⟨E, h₂, fun d => ?_⟩
  obtain ⟨F, hf⟩ := hF d
  exact ⟨_, hf.comap (openEtaleTargetIso hn T b d)⟩

/-- Paper: Complete Proposition I.3.1.4.2, p. 81, both sentences. For
any models of the three values and identifications of the endpoints,
the two images of the filtration on opens have the same stable page.
The composite in (I.2.3.1.3) identifies every step of these filtrations. -/
public theorem htComparison (Y : SchFT) (hn : n = p.val) :
    let O := localCycl p n
    ∃ E : E₂CohomologicalSpectralSequenceNat (ModuleCat.{0} O),
      (∀ i j : ℕ, Nonempty ((E.page 2).X (i, j) ≅ hodgeTateTerm p n Y.obj.obj i j)) ∧
      ∀ d : ℕ, ∃ F : ℕ → Submodule O (openTarget p n Y d), HTFiltration E d F ∧
        ∀ (T : ThreeValues Y.obj)
          (a : DerivedCategory.Plus.ι.obj (CrystallineSite.cohomology Y.obj) ≅ T.site.sections)
          (b : T.et.sections ≅ (Descent.etaleSections Y.obj habiroCohomologyShifted)⟦(1 : ℤ)⟧),
          let S := fun i => (F i).map (openSiteTargetIso hn T a d).hom.hom
          let B := fun i => (F i).map (openEtaleTargetIso hn T b d).hom.hom
          let φ := hodgeTateTargetMap T p n a b d
          IsIso φ ∧ HTFiltration E d S ∧ HTFiltration E d B ∧
            ∀ i, (S i).map φ.hom = B i ∧ (B i).comap φ.hom = S i := by
  obtain ⟨E, h₂, hF⟩ := htOpen Y hn
  refine ⟨E, h₂, fun d => ?_⟩
  obtain ⟨F, hf⟩ := hF d
  refine ⟨F, hf, fun T a b => ?_⟩
  intro S B φ
  have hi := isIso_hodgeTateTargetMap T p n hn a b d
  refine ⟨hi, hf.map (openSiteTargetIso hn T a d), hf.map (openEtaleTargetIso hn T b d),
    fun i => ?_⟩
  have h : (S i).map φ.hom = B i := by
    dsimp only [S, B, φ]
    rw [← Submodule.map_comp, ← ModuleCat.hom_comp, openSiteTargetIso_comp]
  exact ⟨h, h ▸ Submodule.comap_map_eq_of_injective (asIso φ).toLinearEquiv.injective (S i)⟩

/-- Paper: Complete Proposition I.3.1.4.2, p. 81, c1 and c3. For a smooth
finite-type scheme over ℤ, both abutments have the twisted second page
and the finite filtration of the common spectral sequence. -/
public theorem htBoth (Y : SchFT) (hn : n = p.val) :
    HasHT p n Y (hodgeTateTarget p n Y.obj) ∧ HasHT p n Y (hodgeTateSiteTarget p n Y.obj) := by
  obtain ⟨T⟩ := exists_threeValues Y.obj
  obtain ⟨a⟩ := CrystallineSite.threeValues_site_iso Y.obj T
  obtain ⟨b⟩ := T.et_iso_etaleSections
  obtain ⟨E, h₂, hF⟩ := htComparison Y hn
  refine ⟨⟨E, h₂, fun d => ?_⟩, ⟨E, h₂, fun d => ?_⟩⟩
  · obtain ⟨_, _, h⟩ := hF d
    exact ⟨_, (h T a.symm b).2.2.1⟩
  · obtain ⟨_, _, h⟩ := hF d
    exact ⟨_, (h T a.symm b).2.1⟩

/-- Paper: Complete Proposition I.3.1.4.2, p. 81, (I.3.1.4.7), c1.
The Hodge–Tate spectral sequence abuts to the localized étale hypercohomology. -/
public theorem htEtale (Y : SchFT) (hn : n = p.val) :
    HasHT p n Y (hodgeTateTarget p n Y.obj) :=
  (htBoth Y hn).1

/-- Paper: Complete Proposition I.3.1.4.2, p. 81, second sentence, c3.
The Hodge–Tate spectral sequence abuts to the localized hypercohomology
of the structure sheaf on the uncompleted q-crystalline site. -/
public theorem htSite (Y : SchFT) (hn : n = p.val) :
    HasHT p n Y (hodgeTateSiteTarget p n Y.obj) :=
  (htBoth Y hn).2

end Abutments

end Masullo.ADII.Hab.PrimePower.SpectralConstruction
