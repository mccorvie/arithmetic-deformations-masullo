module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.HodgeTateChartClasses_Tests
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.SiteCech

/-!
# Derived sections of affine charts by marked diagrams

Complete, Theorem II.3.8.3.1, p. 209, with Theorem II.3.7.1.2, pp. 202–204. The derived sections of
the structure sheaf on the prismatic site of the Adams pullback of an affine scheme are computed by
the cochains of a relative Čech–Alexander diagram. The computation carries restriction along a map
of affine schemes to the map of cochains given by any map of marked diagrams over it.
-/

public section
noncomputable section
namespace Masullo.ADIV.PrimeComparison.HodgeTateChart

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti Simplicial Opposite
open Masullo.Foundations.PrismaticSite ChaoticNerve NerveRoos Prismatic AlgebraicTopology
open Masullo.Roos SiteSquare SectionModels HomologicalComplex CechCochains
attribute [local instance] HasDerivedCategory.standard

universe u

local notation "emb" => ComplexShape.embeddingUpNat
local notation:max "mc" F:arg => CategoryTheory.Functor.mapHomologicalComplex F (ComplexShape.up ℕ)

section Restriction

variable {l : ℕ} [Fact l.Prime] {P : BP.{u} l} {Y Y' : PadicFormalTarget P} (v : Y' ⟶ Y)
  {K : SimplexCategory ⥤ (Site P Y)ᵒᵖ} {K' : SimplexCategory ⥤ (Site P Y')ᵒᵖ}
  (τ : K ⟶ K' ⋙ (siteMap v).op)

/-- The coefficients are unchanged by restriction of tests. -/
@[expose] def restrictCoefficient : (siteMap v).op ⋙ deltaPre P Y ⟶ deltaPre P Y' := 𝟙 _

/-- The map of cochains of two nerves over a restriction of targets. -/
@[expose] def nerveRestriction : (mc (low P.obj.carrier)).obj (cochainsUp Y K) ⟶
    (mc (low P.obj.carrier)).obj (cochainsUp Y' K') :=
  (mc (low P.obj.carrier)).map ((alternatingCofaceMapComplex _).map
    (nerveChange (siteMap v).op τ (restrictCoefficient v)))

private theorem cancel_square {V : Type*} [Category* V] {A A' B B' T T' N N' : V}
    (e : A ≅ B) (e' : A' ≅ B') {k : B ⟶ B'} {a : A ⟶ A'} {r : A ⟶ T} {r' : A' ⟶ T'}
    {n : N ⟶ T} {n' : N' ⟶ T'} (hn : IsIso n') {i : B ⟶ N} {i' : B' ⟶ N'} {t : T ⟶ T'} {c : N ⟶ N'}
    (s : e.hom ≫ i ≫ n = r) (s' : e'.hom ≫ i' ≫ n' = r')
    (h₀ : a ≫ e'.hom = e.hom ≫ k) (h₁ : r ≫ t = a ≫ r') (h₂ : n ≫ t = c ≫ n') :
    k ≫ i' = i ≫ c := by
  rw [← cancel_epi e.hom, ← cancel_mono n', Category.assoc, Category.assoc, Category.assoc,
    Category.assoc, ← h₂, ← Category.assoc, ← h₀, Category.assoc, s', ← h₁, ← s, Category.assoc,
    Category.assoc]

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–204. Restriction of derived sections along a map of
targets is computed by any map of nerves over the functor of sites. -/
theorem nerveIso_restrict (hK : IsNerve K) (hK' : IsNerve K') :
    deltaPullback P v ≫ (nerveIso Y' hK').hom =
      (nerveIso Y hK).hom ≫ realMor (nerveRestriction v τ) := by
  let L := mc (low P.obj.carrier)
  have h₁ : L.map (rootRoos (deltaPre P Y) (K.obj ⦋0⦌)) ≫ L.map (roosPullComplex
      (rootChange (siteMap v).op (τ.app ⦋0⦌))
        (rootCoefficients (siteMap v).op (restrictCoefficient v) (τ.app ⦋0⦌))) =
      sectionMapC P v ≫ L.map (rootRoos (deltaPre P Y') (K'.obj ⦋0⦌)) :=
    (L.map_comp _ _).symm.trans ((congrArg L.map
      (rootRoos_change (siteMap v).op (restrictCoefficient v) (τ.app ⦋0⦌))).trans (L.map_comp _ _))
  have h₂ : L.map (nerveRoos hK (deltaPre P Y)) ≫ L.map (roosPullComplex
      (rootChange (siteMap v).op (τ.app ⦋0⦌))
        (rootCoefficients (siteMap v).op (restrictCoefficient v) (τ.app ⦋0⦌))) =
      nerveRestriction v τ ≫ L.map (nerveRoos hK' (deltaPre P Y')) :=
    (L.map_comp _ _).symm.trans ((congrArg L.map
      (nerveRoos_change (siteMap v).op τ (restrictCoefficient v) hK hK')).trans (L.map_comp _ _))
  exact cancel_square (roosToDelta P Y) (roosToDelta P Y') (nerve_isIso Y' hK') (nerveIso_spec Y hK)
    (nerveIso_spec Y' hK') (roosToDelta_natural P v)
    ((realMor_comp _ _).symm.trans ((congrArg realMor h₁).trans (realMor_comp _ _)))
    ((realMor_comp _ _).symm.trans ((congrArg realMor h₂).trans (realMor_comp _ _)))

/-- The coefficients of a nerve as the modules underlying its rings. -/
@[expose] def nerveModules (K : SimplexCategory ⥤ (Site P Y)ᵒᵖ) :
    (K ⋙ deltaPre P Y) ⋙ low P.obj.carrier ≅
      ((K ⋙ deltaRings P Y) ⋙ forgetMod P.obj.carrier) ⋙
        ModuleCat.uliftFunctor.{u + 1, u} P.obj.carrier :=
  let X := (K ⋙ deltaPre P Y) ⋙ low P.obj.carrier
  let Z := ((K ⋙ deltaRings P Y) ⋙ forgetMod P.obj.carrier) ⋙
    ModuleCat.uliftFunctor.{u + 1, u} P.obj.carrier
  NatIso.ofComponents (fun a =>
    { hom := ModuleCat.ofHom (X := X.obj a) (Y := Z.obj a)
        { toFun := fun x => x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      inv := ModuleCat.ofHom (X := Z.obj a) (Y := X.obj a)
        { toFun := fun x => x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl })
    (fun _ => rfl)

end Restriction

section Cochains

variable {T : Type u} [CommRing T]

/-- The map of cochains given by a map of cosimplicial algebras. -/
@[expose] def cechLin {L L' : CosimplicialObject (CommAlgCat.{u} T)} (d : L ⟶ L') :
    cech L ⟶ cech L' :=
  (mc (ModuleCat.uliftFunctor.{u + 1, u} T)).map ((affineCochains T).map d)

theorem cechLin_f {L L' : CosimplicialObject (CommAlgCat.{u} T)} (d : L ⟶ L') (n : ℕ)
    (x : ULift.{u + 1} (L.obj ⦋n⦌)) :
    ((cechLin d).f n).hom x = ULift.up ((d.app ⦋n⦌).hom x.down) := by rfl

theorem cechLin_comp {L L' L'' : CosimplicialObject (CommAlgCat.{u} T)} (d : L ⟶ L')
    (d' : L' ⟶ L'') : cechLin (d ≫ d') = cechLin d ≫ cechLin d' :=
  (congrArg _ ((affineCochains T).map_comp d d')).trans (CategoryTheory.Functor.map_comp _ _ _)

theorem cechLin_id (L : CosimplicialObject (CommAlgCat.{u} T)) : cechLin (𝟙 L) = 𝟙 _ :=
  (congrArg _ ((affineCochains T).map_id L)).trans (CategoryTheory.Functor.map_id _ _)

theorem cechLin_quasiIso {L L' : CosimplicialObject (CommAlgCat.{u} T)} (d : L ⟶ L')
    (h : QuasiIso ((affineCochains T).map d)) : QuasiIso (cechLin d) :=
  quasiIso_map_of_preservesHomology ((affineCochains T).map d) _ (hφ := h)

end Cochains

section Affine

variable {A : Type u} [CommRing A] {G : GlobalPrism A} {N : Normalization G} {p : Nat.Primes}
  [Fact p.val.Prime]
  {R : Type u} [CommRing R] [Algebra (A ⧸ G.I) R] {V : Chart G R}
  {R' : Type u} [CommRing R'] [Algebra (A ⧸ G.I) R'] {V' : Chart G R'}
  {g : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (A ⧸ G.I))}
  {g' : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of (A ⧸ G.I))}

local notation "B" => CompletedBase G p

/-- The coefficients of the nerve of a marked diagram are the modules of the diagram. -/
@[expose] def chartModules (hg : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R)) = g)
    (F : MarkedDiagram N V p) :
    (chartNerve hg F ⋙ deltaPre (completedBP p N) (adamsOver p N g)) ⋙
        low (completedBP p N).obj.carrier ≅
      (F.algebras ⋙ forgetMod B) ⋙ ModuleCat.uliftFunctor.{u + 1, u} B :=
  nerveModules (chartNerve hg F) ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerRight (chartCoefficients hg F) (forgetMod B)) _

/-- The cochains of the nerve of a marked diagram are the cochains of the diagram. -/
@[expose] def chartCochains (hg : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R)) = g)
    (F : MarkedDiagram N V p) :
    (mc (low (completedBP p N).obj.carrier)).obj
      (cochainsUp (adamsOver p N g) (chartNerve hg F)) ≅ cech F.algebras :=
  SiteCech.cofaceIso _ _ (chartModules hg F)

/-- Paper: Complete Theorem II.3.7.1.2, p. 202. The derived sections of the Adams pullback of an
affine scheme are the cochains of a relative Čech–Alexander diagram. -/
@[expose] def sourceSections (hg : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R)) = g)
    (F : MarkedDiagram N V p) (hF : F.IsCechAlexander) :
    RGammaDelta (completedBP p N) (adamsOver p N g) ≅ real (cech F.algebras) :=
  nerveIso (adamsOver p N g) (chartNerve_isNerve hg F hF) ≪≫
    DerivedCategory.Q.mapIso ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso
      (chartCochains hg F))

theorem sourceSections_hom (hg : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R)) = g)
    (F : MarkedDiagram N V p) (hF : F.IsCechAlexander) :
    (sourceSections hg F hF).hom = (nerveIso (adamsOver p N g) (chartNerve_isNerve hg F hF)).hom ≫
      realMor (chartCochains hg F).hom := by rfl

variable {v : adamsOver p N g' ⟶ adamsOver p N g}

theorem chartCochains_square
    (hg : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R)) = g)
    (hg' : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R')) = g')
    (ρ : R →ₐ[A ⧸ G.I] R') (w : Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ g = g')
    (hv : Covers N p (Spec.map (CommRingCat.ofHom ρ.toRingHom)) v)
    {F : MarkedDiagram N V p} {F' : MarkedDiagram N V' p} (d : F.algebras ⟶ F'.algebras)
    (hd : IsRestriction ρ F F' d) :
    nerveRestriction v (chartNerveMap hg hg' ρ w hv d hd) ≫ (chartCochains hg' F').hom =
      (chartCochains hg F).hom ≫ cechLin d := by
  apply HomologicalComplex.hom_ext
  intro n
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ULift.ext ?_)
  exact ConcreteCategory.congr_hom
    (chartNerveMap_coefficients hg hg' ρ w hv d hd ⦋n⦌) (ULift.down x)

/-- Paper: Complete Theorem II.3.7.1.2, pp. 202–204. Restriction of derived sections along a map of
affine schemes is the map of cochains given by a map of marked diagrams. -/
theorem sourceSections_restrict
    (hg : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R)) = g)
    (hg' : Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ G.I) R')) = g')
    (ρ : R →ₐ[A ⧸ G.I] R') (w : Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ g = g')
    (hv : Covers N p (Spec.map (CommRingCat.ofHom ρ.toRingHom)) v)
    {F : MarkedDiagram N V p} {F' : MarkedDiagram N V' p} (hF : F.IsCechAlexander)
    (hF' : F'.IsCechAlexander) (d : F.algebras ⟶ F'.algebras) (hd : IsRestriction ρ F F' d) :
    deltaPullback (completedBP p N) v ≫ (sourceSections hg' F' hF').hom =
      (sourceSections hg F hF).hom ≫ realMor (cechLin d) := by
  have h := nerveIso_restrict v (chartNerveMap hg hg' ρ w hv d hd) (chartNerve_isNerve hg F hF)
    (chartNerve_isNerve hg' F' hF')
  have h' := (realMor_comp (nerveRestriction v (chartNerveMap hg hg' ρ w hv d hd))
    (chartCochains hg' F').hom).symm.trans ((congrArg realMor
      (chartCochains_square hg hg' ρ w hv d hd)).trans (realMor_comp _ _))
  rw [sourceSections_hom, sourceSections_hom]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h').trans (Category.assoc _ _ _).symm)

end Affine

end Masullo.ADIV.PrimeComparison.HodgeTateChart
