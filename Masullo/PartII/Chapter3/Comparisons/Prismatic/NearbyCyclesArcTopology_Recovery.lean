module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesArcTopology_Products
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesArcTopology_Coefficients
public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesArcTopology_Sections
public import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcComparisonRecovery
import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesArcTopology_Completion
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.ArcLocalTorsionExact
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.RigidDescent_WithoutArc
import Masullo.PartII.Chapter3.Comparisons.Interpolation.NearbyCycles.Descent.LiftCompletion
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
import StacksFrontier.Homology.DerivedIndexing.Extend

/-!
# Étale cochains have descent for finite punctured arc covers

Complete Theorem II.3.8.4.1, p. 211; BS, arXiv:1905.08229v4, proof of Theorem 9.1, pp. 71–73.

`RigidDescent.generic_withoutArc` gives Čech descent of torsion étale cochains of the punctured
completion along single maps. Here we pass to the topology of finite families.

We sheafify the integral cochains for finite families and choose an injective resolution. Its terms
are injective also as sheaves for single maps (`single_injective`), so it satisfies the same Čech
descent. A class which vanishes, or lifts, on the members of a finite family does so on the product
of their completions, since both sides are additive there. The comparison of complexes with Čech
descent then shows that the resolution computes the torsion cochains on every ring
(`torsion_recovery`).
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.ArcTopology

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex DerivedCategory
open Masullo.Foundations.PrismaticSite
open Masullo.ADIV.Interpolation.NearbyCycles.Descent

attribute [local instance] HasDerivedCategory.standard sheafify_large resolutions_large

universe u

local notation "N" => ComplexShape.up ℕ

section Single

variable {p : ℕ}

/-- A sheaf for finite families is a sheaf for single maps. -/
@[expose] def toSingle : Sheaf (familyTopology.{u} p) AddCommGrpCat.{u+1} ⥤
    Sheaf (topology.{u} p) AddCommGrpCat.{u+1} where
  obj F := ⟨F.obj, F.property.of_le (topology_le_family p)⟩
  map f := ⟨f.hom⟩

instance instToSingleAdditive : (toSingle.{u} (p := p)).Additive := ⟨rfl⟩

/-- An injective sheaf for finite families remains injective for single maps. -/
theorem single_injective (F : Sheaf (familyTopology.{u} p) AddCommGrpCat.{u+1}) [Injective F] :
    Injective (toSingle.obj F) := by
  refine ⟨fun {A B} g i hi ↦ ?_⟩
  let a := sheafificationAdjunction (familyTopology.{u} p) AddCommGrpCat.{u+1}
  have : Mono ((sheafToPresheaf (topology.{u} p) AddCommGrpCat.{u+1}).map i) := inferInstance
  have hm : Mono ((presheafToSheaf (familyTopology.{u} p) AddCommGrpCat.{u+1}).map i.hom) :=
    inferInstanceAs (Mono ((presheafToSheaf (familyTopology.{u} p) AddCommGrpCat.{u+1}).map
      ((sheafToPresheaf (topology.{u} p) AddCommGrpCat.{u+1}).map i)))
  let g' : A.obj ⟶ F.obj := g.hom
  obtain ⟨h, hh⟩ := Injective.factors ((a.homEquiv A.obj F).symm g')
    ((presheafToSheaf (familyTopology.{u} p) AddCommGrpCat.{u+1}).map i.hom)
  refine ⟨⟨(a.homEquiv B.obj F) h⟩, Sheaf.hom_ext ?_⟩
  change i.hom ≫ (a.homEquiv B.obj F) h = g'
  rw [← a.homEquiv_naturality_left, hh, Equiv.apply_symm_apply]

end Single

section Product

variable {p : ℕ}

/-- A covering sieve contains all members of a finite family of complete rings which covers through
the map to its product. -/
theorem exists_complete_family {R : CommRingCat.{u}} {S : Sieve (op R)}
    (hS : S ∈ familyTopology p (op R)) :
    ∃ (ι : Type) (_ : Finite ι) (T : ι → CommRingCat.{u})
      (_ : ∀ i, IsAdicComplete (Ideal.span {(p : T i)}) (T i))
      (g : R ⟶ CommRingCat.of (∀ i, T i)), IsArcAt p g.hom ∧ ∀ i, S (g ≫ project T i).op := by
  obtain ⟨ι, hι, Y, f, hf, ha⟩ := hS
  refine ⟨ι, hι, fun i ↦ CommRingCat.of (AdicCompletion (Ideal.span {(p : Y i)}) (Y i)),
    fun i ↦ LiftConstants.complete p (Y i), CommRingCat.ofHom (RingHom.pi fun i ↦
      (algebraMap (Y i) (AdicCompletion (Ideal.span {(p : Y i)}) (Y i))).comp (f i).hom),
    jointArc_iff_pi.mp (JointArc.complete ha), fun i ↦ ?_⟩
  exact S.downward_closed (hf i) (CommRingCat.ofHom (algebraMap (Y i)
    (AdicCompletion (Ideal.span {(p : Y i)}) (Y i)))).op

variable {F G : CommRingCat.{u} ⥤ AddCommGrpCat.{u+1}} (f : F ⟶ G)

private theorem vanish
    (hF : ∀ {ι : Type} [Finite ι] (T : ι → CommRingCat.{u}),
      (∀ i, IsAdicComplete (Ideal.span {(p : T i)}) (T i)) → Additive T F)
    (h : IsIso ((presheafToSheaf (familyTopology.{u} p) AddCommGrpCat.{u+1}).map
      (Functor.whiskerLeft (unopUnop _) f)))
    (R : CommRingCat.{u}) (x : F.obj R) (hx : f.app R x = 0) :
    ∃ (S : CommRingCat.{u}) (g : R ⟶ S), IsArcAt p g.hom ∧ F.map g x = 0 := by
  let a := Functor.whiskerLeft (unopUnop _) f
  have hw : (familyTopology p).W a := ((familyTopology p).W_iff a).mpr h
  have := hw.isLocallyInjective
  obtain ⟨ι, _, T, hT, g, hg, hs⟩ := exists_complete_family
    (Presheaf.equalizerSieve_mem (familyTopology p) a (X := op (op R)) x 0
      (hx.trans (map_zero (f.app R).hom).symm))
  refine ⟨_, g, hg, (hF T hT).1 (funext fun i ↦ ?_)⟩
  have e : F.map (g ≫ project T i) x = F.map (g ≫ project T i) 0 := hs i
  rw [map_zero, F.map_comp] at e
  exact e.trans (map_zero (F.map (project T i)).hom).symm

private theorem lift
    (hF : ∀ {ι : Type} [Finite ι] (T : ι → CommRingCat.{u}),
      (∀ i, IsAdicComplete (Ideal.span {(p : T i)}) (T i)) → Additive T F)
    (hG : ∀ {ι : Type} [Finite ι] (T : ι → CommRingCat.{u}), Additive T G)
    (h : IsIso ((presheafToSheaf (familyTopology.{u} p) AddCommGrpCat.{u+1}).map
      (Functor.whiskerLeft (unopUnop _) f)))
    (R : CommRingCat.{u}) (y : G.obj R) :
    ∃ (S : CommRingCat.{u}) (g : R ⟶ S), IsArcAt p g.hom ∧
      ∃ x : F.obj S, f.app S x = G.map g y := by
  let a := Functor.whiskerLeft (unopUnop _) f
  have hw : (familyTopology p).W a := ((familyTopology p).W_iff a).mpr h
  have := hw.isLocallySurjective
  obtain ⟨ι, _, T, hT, g, hg, hs⟩ := exists_complete_family
    (Presheaf.imageSieve_mem (familyTopology p) a (U := op (op R)) y)
  choose z hz using hs
  obtain ⟨x, hx⟩ := (hF T hT).2 z
  refine ⟨_, g, hg, x, (hG T).1 (funext fun i ↦ ?_)⟩
  have e₁ : G.map (project T i) (f.app _ x) = f.app (T i) (F.map (project T i) x) :=
    (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (f.naturality (project T i))) x).symm
  have e₂ : f.app (T i) (z i) = G.map (g ≫ project T i) y := hz i
  rw [G.map_comp] at e₂
  exact e₁.trans ((congrArg (f.app (T i)) (congrFun hx i)).trans e₂)

end Product

section Resolution

variable {p : ℕ}

private theorem exists_resolution (K : CochainComplex (Sheaf (familyTopology.{u} p)
    AddCommGrpCat.{u+1}) ℕ) :
    ∃ I : CochainComplex (Sheaf (familyTopology.{u} p) AddCommGrpCat.{u+1}) ℕ,
      (∀ n, Injective (I.X n)) ∧ ∃ t : K ⟶ I, QuasiIso t := by
  have : EssentiallySmall.{u+1} CommRingCat.{u}ᵒᵖ := inferInstance
  have : IsGrothendieckAbelian.{u+1} (Sheaf (familyTopology.{u} p) AddCommGrpCat.{u+1}) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{u+1} (familyTopology.{u} p)
      AddCommGrpCat.{u+1}
  have : EnoughInjectives (Sheaf (familyTopology.{u} p) AddCommGrpCat.{u+1}) :=
    IsGrothendieckAbelian.enoughInjectives
  let e := ComplexShape.embeddingUpNat
  obtain ⟨L, t, ht, hi, hL⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective (K.extend e) 0
  let s : K.extend e ⟶ (L.restriction e).extend e := t ≫ inv (L.ιStupidTrunc e)
  let F := e.extendFunctor (Sheaf (familyTopology.{u} p) AddCommGrpCat.{u+1})
  let k := F.preimage s
  refine ⟨L.restriction e, fun n ↦ hi (n : ℤ), k, (quasiIso_extendMap_iff k e).mp ?_⟩
  have hk : extendMap k e = s := F.map_preimage s
  rw [hk]
  unfold s
  infer_instance

private theorem sheafified {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
    {F : A ⥤ B} [F.Additive] {U : B ⥤ A} [U.Additive] [U.Full] [U.Faithful]
    (adj : F ⊣ U) {K : CochainComplex A ℕ} {I : CochainComplex B ℕ}
    (t : (F.mapHomologicalComplex N).obj K ⟶ I) (ht : QuasiIso t) :
    QuasiIso ((F.mapHomologicalComplex N).map
      ((NatTrans.mapHomologicalComplex adj.unit N).app K ≫
        (U.mapHomologicalComplex N).map t)) := by
  let j := (Functor.mapHomologicalComplexCompIso (asIso adj.counit) N ≪≫
    Functor.mapHomologicalComplexIdIso B N).app I
  refine (quasiIso_iff_of_arrow_mk_iso _ t ?_).mpr ht
  refine Arrow.isoMk (Iso.refl _) j ?_
  ext n
  change 𝟙 _ ≫ t.f n = F.map (adj.unit.app (K.X n) ≫ U.map (t.f n)) ≫
    adj.counit.app (I.X n) ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id, Functor.map_comp, Category.assoc]
  have hn := adj.counit.naturality (t.f n)
  change F.map (U.map _) ≫ _ = _ ≫ t.f n at hn
  rw [hn, ← Category.assoc]
  erw [adj.left_triangle_components (K.X n), Category.id_comp]

variable {I : CochainComplex (Sheaf (familyTopology.{u} p) AddCommGrpCat.{u+1}) ℕ}

/-- The presheaves underlying a complex of sheaves for finite families. -/
@[expose] def underlying (I : CochainComplex (Sheaf (familyTopology.{u} p)
    AddCommGrpCat.{u+1}) ℕ) : CochainComplex (CommRingCat.{u}ᵒᵖᵒᵖ ⥤ AddCommGrpCat.{u+1}) ℕ :=
  ((sheafToPresheaf _ _).mapHomologicalComplex _).obj I

/-- Integral étale cochains of the punctured completion map to a complex of injective sheaves for
finite families, by a map which sheafification turns into a quasi-isomorphism. -/
theorem exists_family_resolution (p : ℕ) :
    ∃ I : CochainComplex (Sheaf (familyTopology.{u} p) AddCommGrpCat.{u+1}) ℕ,
      (∀ n, Injective (I.X n)) ∧ ∃ v : ArcResolution.presheaves.{u} p ⟶ underlying I,
        QuasiIso (((presheafToSheaf (familyTopology.{u} p)
          AddCommGrpCat.{u+1}).mapHomologicalComplex N).map v) := by
  obtain ⟨I, hI, t, ht⟩ := exists_resolution (((presheafToSheaf (familyTopology.{u} p)
    AddCommGrpCat.{u+1}).mapHomologicalComplex N).obj (ArcResolution.presheaves.{u} p))
  exact ⟨I, hI, _, sheafified (sheafificationAdjunction (familyTopology.{u} p) AddCommGrpCat.{u+1})
    t ht⟩

/-- A map from integral cochains to a complex of presheaves, on the value at each ring. -/
@[expose] def onRings (I : CochainComplex (Sheaf (familyTopology.{u} p) AddCommGrpCat.{u+1}) ℕ)
    (v : ArcResolution.presheaves.{u} p ⟶ underlying I) :
    Generic.cochains.{u} p ⟶
      ArcResolution.sections ((toSingle.mapHomologicalComplex _).obj I) :=
  Functor.whiskerLeft (opOp _) (complexOfFunctorsToFunctorToComplex.map v)

variable [∀ n, Injective (I.X n)]

open TorsionTotal

private theorem injective_terms (n : ℕ) :
    Injective (((toSingle.{u} (p := p)).mapHomologicalComplex N).obj I |>.X n) :=
  single_injective (I.X n)

attribute [local instance] injective_terms

private theorem torsion_sheafified (v : ArcResolution.presheaves.{u} p ⟶ underlying I)
    (hv : QuasiIso (((presheafToSheaf (familyTopology.{u} p)
      AddCommGrpCat.{u+1}).mapHomologicalComplex N).map v)) (m : ℕ) (hm : m ≠ 0)
    (n : ℕ) :
    IsIso ((presheafToSheaf (familyTopology.{u} p) AddCommGrpCat.{u+1}).map
      (Functor.whiskerLeft (unopUnop _) (Functor.whiskerRight (Functor.whiskerRight (onRings I v)
        (part m AddCommGrpCat.{u+1})) (homologyFunctor _ N n)))) :=
  ArcLocalTorsion.map_torsion_homology m (presheafToSheaf (familyTopology.{u} p) _) v
    (fun X ↦ generic_divisible p m hm X.unop.unop)
    (fun X ↦ arc_divisible (I := (toSingle.mapHomologicalComplex _).obj I) m hm X.unop.unop) hv n

private theorem cochains_additive (m n : ℕ) {ι : Type} [Finite ι] (T : ι → CommRingCat.{u})
    (hT : ∀ i, IsAdicComplete (Ideal.span {(p : T i)}) (T i)) :
    Additive T ((Generic.cochains p ⋙ part m _) ⋙ homologyFunctor _ N n) :=
  additive_bijective T (Generic.cochains p) (cochains_bijective p T)
    (part m _ ⋙ homologyFunctor _ N n)

private theorem sections_additive (m n : ℕ) {ι : Type} [Finite ι] (T : ι → CommRingCat.{u}) :
    Additive T ((ArcResolution.sections ((toSingle.mapHomologicalComplex _).obj I) ⋙ part m _) ⋙
      homologyFunctor _ N n) :=
  additive_bijective T (ArcResolution.sections ((toSingle.mapHomologicalComplex _).obj I))
    (fun n ↦ family_bijective T (I.X n)) (part m _ ⋙ homologyFunctor _ N n)

private theorem locally_zero (v : ArcResolution.presheaves.{u} p ⟶ underlying I)
    (hv : QuasiIso (((presheafToSheaf (familyTopology.{u} p)
      AddCommGrpCat.{u+1}).mapHomologicalComplex N).map v)) (m : ℕ) (hm : m ≠ 0) :
    ArcRelative.LocallyZero
    (Functor.whiskerRight (onRings I v) (part m _)) p := fun n R x hx ↦
  vanish (Functor.whiskerRight (Functor.whiskerRight (onRings I v) (part m _))
    (homologyFunctor _ N n)) (cochains_additive m n) (torsion_sheafified v hv m hm n) R x hx

private theorem locally_surjective (v : ArcResolution.presheaves.{u} p ⟶ underlying I)
    (hv : QuasiIso (((presheafToSheaf (familyTopology.{u} p)
      AddCommGrpCat.{u+1}).mapHomologicalComplex N).map v)) (m : ℕ) (hm : m ≠ 0) :
    ArcRelative.LocallySurjective
    (Functor.whiskerRight (onRings I v) (part m _)) p := fun n R y ↦
  lift (Functor.whiskerRight (Functor.whiskerRight (onRings I v) (part m _))
    (homologyFunctor _ N n)) (cochains_additive m n) (sections_additive m n)
      (torsion_sheafified v hv m hm n) R y

/-- Zero cycles of torsion étale cochains are separated for covers at `p`. -/
private theorem cycles_separated (m : ℕ) [NeZero m] {R S : CommRingCat.{u}} (g : R ⟶ S)
    (hg : IsArcAt p g.hom) (x : ((part m _).obj ((Generic.cochains p).obj R)).X 0)
    (hx : ((part m _).obj ((Generic.cochains p).obj R)).d 0 1 x = 0)
    (h : ((part m _).map ((Generic.cochains p).map g)).f 0 x = 0) : x = 0 := by
  obtain ⟨L, hL, t, ht⟩ := ArcResolution.exists_injective.{u} p
  let r := Functor.whiskerRight (ArcResolution.recovery t) (part m AddCommGrpCat.{u+1})
  have hr : QuasiIso (r.app R) := (recovery_iff m (NeZero.ne m) t R).mp
    (ArcComparison.recovery_of_descent m (NeZero.ne m) t ht
      (RigidDescent.generic_withoutArc p m) R)
  refine ArcRelative.zero_of_isIso (r.app R) inferInstance x hx ?_
  have hm : Mono ((L.X 0).obj.map g.op.op) := mono_restriction (L.X 0) g.op hg
  have hp : Mono ((torsion m AddCommGrpCat.{u+1}).map ((L.X 0).obj.map g.op.op)) := by
    have e := part_natural m ((L.X 0).obj.map g.op.op)
    have : Mono ((torsion m AddCommGrpCat.{u+1}).map ((L.X 0).obj.map g.op.op) ≫
        kernel.ι (m • 𝟙 ((L.X 0).obj.obj (op (op S))))) := by
      rw [e]
      exact mono_comp (kernel.ι (m • 𝟙 ((L.X 0).obj.obj (op (op R))))) _
    exact mono_of_mono _ (kernel.ι (m • 𝟙 ((L.X 0).obj.obj (op (op S)))))
  refine (AddCommGrpCat.mono_iff_injective _).mp hp (Eq.trans ?_ (map_zero _).symm)
  have e := DFunLike.congr_fun (congrArg (fun k ↦ AddCommGrpCat.Hom.hom (HomologicalComplex.Hom.f k 0))
    (r.naturality g)) x
  exact e.symm.trans ((congrArg ((r.app S).f 0) h).trans (map_zero _))

private theorem zero_cycles (v : ArcResolution.presheaves.{u} p ⟶ underlying I)
    (hv : QuasiIso (((presheafToSheaf (familyTopology.{u} p)
      AddCommGrpCat.{u+1}).mapHomologicalComplex N).map v)) (m : ℕ) (hm : m ≠ 0)
    [NeZero m] (R : CommRingCat.{u}) :
    ArcRelative.Zero ((Functor.whiskerRight (onRings I v) (part m _)).app R) := by
  intro x hx hfx
  obtain ⟨z, rfl⟩ := ArcRelative.cycle _ 0 x hx
  have h₀ := (ArcRelative.image_zero ((Functor.whiskerRight (onRings I v) (part m _)).app R) 0
    z).mpr ⟨0, (map_zero _).trans hfx.symm⟩
  obtain ⟨S, g, hg, hz⟩ := locally_zero v hv m hm 0 R _ h₀
  obtain ⟨y, hy⟩ := (ArcRelative.image_zero _ 0 z).mp hz
  refine cycles_separated m g hg _ hx (hy.symm.trans ?_)
  exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
    (((part m _).obj ((Generic.cochains p).obj S)).shape 0 0 (by decide))) y

/-- Torsion étale cochains of the punctured completion agree on every ring with those of an
injective resolution for finite punctured arc covers. -/
theorem torsion_recovery (v : ArcResolution.presheaves.{u} p ⟶ underlying I)
    (hv : QuasiIso (((presheafToSheaf (familyTopology.{u} p)
      AddCommGrpCat.{u+1}).mapHomologicalComplex N).map v)) (m : ℕ) (hm : m ≠ 0)
    [NeZero m] (R : CommRingCat.{u}) :
    QuasiIso ((part m _).map ((onRings I v).app R)) :=
  ArcComparison.global_of_local (Functor.whiskerRight (onRings I v) (part m _))
    (RigidDescent.generic_withoutArc p m)
    (ArcComparison.arc_torsion ((toSingle.mapHomologicalComplex _).obj I) m hm)
    (locally_zero v hv m hm) (locally_surjective v hv m hm) (zero_cycles v hv m hm) R

end Resolution

end Masullo.Foundations.PrismaticSite.ArcTopology
