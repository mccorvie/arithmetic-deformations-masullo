module

public import Masullo.PartI.Chapter3.Periods.Analytic.ConstantsToAInfAssembly_Transfer
import Masullo.PartI.Chapter3.Periods.Analytic.ProperBetaFiniteComparison_Derived_Imports

/-!
# Derived evaluation and change of site on a single resolution

We use the defining equation of the transfer on complexes. Thus the map
on sections is computed by any cochain map extending the coefficient map
into the direct image.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.ProperBetaBMS57.FiniteStage

open CategoryTheory CategoryTheory.Limits HomologicalComplex DerivedCategory.Plus
open Masullo.Foundations.PrismaticSite.AOmega ConstantsAssembly ConstantsArrow

attribute [local instance] HasDerivedCategory.standard

variable {C D T M : Type 2} [Category.{1} C] [Category.{1} D] [Category.{1} T] [Category.{1} M]
  [Abelian C] [Abelian D] [Abelian T] [Abelian M]
  [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives T]
  {X : C} {Y : D} (I : InjectiveResolution X) (J : InjectiveResolution Y)
  (P : D ⥤ C) [P.Additive] (G : C ⥤ T) [G.Additive] (H : D ⥤ T) [H.Additive]
  (E : T ⥤ M) [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]

local notation "emb" => ComplexShape.embeddingUpNat
local notation "cc(" F "," K ")" => Functor.obj (Functor.mapHomologicalComplex F (ComplexShape.up ℕ)) K

/-- A cochain lift of the adjoint coefficient map exists by exactness of inverse image. -/
theorem exists_lift (L : C ⥤ D) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    (adj : L ⊣ P) (f : X ⟶ P.obj Y) :
    ∃ ψ : I.cocomplex ⟶ cc(P,J.cocomplex), I.ι.f 0 ≫ ψ.f 0 = f ≫ P.map (J.ι.f 0) := by
  let U := InjectiveResolution.of (L.obj X)
  obtain ⟨φ, hφ⟩ := Stacks.Cohomology.ModuleComparison.exists_mapResolutionComparison L I U
  let g := (adj.homEquiv _ _).symm f
  let b := φ ≫ InjectiveResolution.desc g J U
  let ψ : I.cocomplex ⟶ cc(P,J.cocomplex) :=
    { f := fun i => adj.homEquiv _ _ (b.f i)
      comm' := fun i j _ => by
        rw [Functor.mapHomologicalComplex_obj_d, ← adj.homEquiv_naturality_right,
          ← adj.homEquiv_naturality_left, b.comm, Functor.mapHomologicalComplex_obj_d] }
  refine ⟨ψ, ?_⟩
  change I.ι.f 0 ≫ (adj.homEquiv _ _ (φ.f 0 ≫ _)) = _
  rw [← adj.homEquiv_naturality_left, ← Category.assoc, hφ,
    InjectiveResolution.desc_commutes_zero, adj.homEquiv_naturality_right]
  exact congrArg (· ≫ P.map (J.ι.f 0)) ((adj.homEquiv X Y).apply_symm_apply f)

private def res : CochainComplex.Plus C := ⟨I.cochainComplex, ⟨0, inferInstance⟩⟩

private def aug : (inDegreeZero C).obj X ⟶ res I := ObjectProperty.homMk I.ι'

private instance augIso : IsIso (Q.map (aug I)) :=
  Localization.inverts Q (CochainComplex.Plus.quasiIso C) _ (show QuasiIso I.ι' by infer_instance)

private instance sectionIso : IsIso (G.mapCochainComplexPlusDerivedUnit.app (res I)) := by
  rw [G.mapCochainComplexPlusDerivedUnit_app]
  have : ∀ n : ℤ, Injective (((HomotopyCategory.Plus.quotient C).obj (res I)).obj.as.X n) :=
    fun n => inferInstanceAs (Injective (I.cochainComplex.X n))
  infer_instance

private def resolve : Q.obj (G.mapCochainComplexPlus.obj (res I)) ≅ (derivedSections G).obj X :=
  asIso (G.mapCochainComplexPlusDerivedUnit.app (res I)) ≪≫
    (G.rightDerivedFunctorPlus.mapIso (asIso (Q.map (aug I)))).symm

private def lifted (ψ : I.cocomplex ⟶ cc(P,J.cocomplex)) :
    res I ⟶ P.mapCochainComplexPlus.obj (res J) :=
  ObjectProperty.homMk (extendMap ψ emb ≫ (mapHomologicalComplexExtendIso P J.cocomplex emb).hom)

private theorem aug_lifted (f : X ⟶ P.obj Y) (ψ : I.cocomplex ⟶ cc(P,J.cocomplex))
    (hψ : I.ι.f 0 ≫ ψ.f 0 = f ≫ P.map (J.ι.f 0)) :
    aug I ≫ lifted I J P ψ = singleMap P f ≫ P.mapCochainComplexPlus.map (aug J) := by
  apply ObjectProperty.hom_ext
  apply HomologicalComplex.from_single_hom_ext (j := (0 : ℤ))
  change (I.ι' ≫ (extendMap ψ emb ≫ (mapHomologicalComplexExtendIso P J.cocomplex emb).hom)).f 0 =
    ((singleMap P f).hom ≫ (P.mapHomologicalComplex (.up ℤ)).map J.ι').f 0
  rw [comp_f, comp_f, singleMap_zero]
  erw [Functor.mapHomologicalComplex_map_f P,
    extendMap_mapHomologicalComplexExtendIso_f P _ ψ emb (i := 0) rfl,
    I.ι'_f_zero, J.ι'_f_zero]
  change (𝟙 X ≫ I.ι.f 0 ≫ (I.cochainComplexXIso 0 0 rfl).inv) ≫
      (I.cochainComplexXIso 0 0 rfl).hom ≫ ψ.f 0 ≫ P.map (J.cochainComplexXIso 0 0 rfl).inv =
    f ≫ P.map (𝟙 Y ≫ J.ι.f 0 ≫ (J.cochainComplexXIso 0 0 rfl).inv)
  rw [Category.id_comp, Category.id_comp, Category.assoc,
    Iso.inv_hom_id_assoc, ← Category.assoc, hψ, Category.assoc, Functor.map_comp]

private theorem resolve_hom_aug :
    (resolve I G).hom ≫ G.rightDerivedFunctorPlus.map (Q.map (aug I)) =
      G.mapCochainComplexPlusDerivedUnit.app (res I) := by
  change (_ ≫ (G.rightDerivedFunctorPlus.mapIso (asIso (Q.map (aug I)))).inv) ≫ (G.rightDerivedFunctorPlus.mapIso (asIso (Q.map (aug I)))).hom = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl
private theorem compose_site {A : Type 2} [Category.{2} A] {U V W X Y Z B D : A}
    (r : U ⟶ V) (s : W ⟶ X) (i : V ⟶ Y) (j : X ⟶ Z)
    (f : V ⟶ B) (p : B ⟶ X) (q : D ⟶ Z) (g : B ⟶ D) (l : Y ⟶ D)
    (u : U ⟶ Y) (v : W ⟶ Z) (a : U ⟶ W) {N : A} (d : U ⟶ N)
    {e : N ⟶ W} {t : N ⟶ D}
    (hi : r ≫ i = u) (hj : s ≫ j = v) (hp : g ≫ q = p ≫ j)
    (hg : f ≫ g = i ≫ l) (hl : d ≫ t = u ≫ l) (hq : t ≫ q = e ≫ v) (ha : a = d ≫ e)
    [Mono j] : (r ≫ f ≫ p) ≫ j = (a ≫ s) ≫ j := by
  rw [Category.assoc, Category.assoc, ← hp, ← Category.assoc f, hg, Category.assoc i,
    ← Category.assoc r, hi, ← Category.assoc, ← hl, Category.assoc, hq, ha,
    Category.assoc (d ≫ e), hj, Category.assoc]


private theorem resolve_site (e : P ⋙ G ⟶ H) (h : AcyclicImage P G)
    (f : X ⟶ P.obj Y) (ψ : I.cocomplex ⟶ cc(P,J.cocomplex))
    (hψ : I.ι.f 0 ≫ ψ.f 0 = f ≫ P.map (J.ι.f 0)) :
    (resolve I G).hom ≫ siteArrow P G H e h f =
      Q.map (G.mapCochainComplexPlus.map (lifted I J P ψ) ≫
        e.mapCochainComplexPlus.app (res J)) ≫ (resolve J H).hom := by
  have w := (siteTransfer P G H e h).naturality (aug J)
  have t := G.mapCochainComplexPlusDerivedUnit.naturality (lifted I J P ψ)
  dsimp only [Functor.comp_map] at w t
  refine (cancel_mono (H.rightDerivedFunctorPlus.map (Q.map (aug J)))).mp ?_
  let b := G.mapCochainComplexPlus.map (lifted I J P ψ)
  let c := e.mapCochainComplexPlus.app (res J)
  change ((_ ≫ (G.rightDerivedFunctorPlus.map (Q.map (singleMap P f)) ≫
    (siteTransfer P G H e h).app _)) ≫ _) = (Q.map (b ≫ c) ≫ (resolve J H).hom) ≫ _
  exact compose_site _ _ _ _ (G.rightDerivedFunctorPlus.map (Q.map (singleMap P f))) _ _ _ _ _ _ _ _
    (resolve_hom_aug I G) (resolve_hom_aug J H) w
    (by rw [← Functor.map_comp, ← Q.map_comp, ← aug_lifted I J P f ψ hψ, Q.map_comp, Functor.map_comp])
    t (siteTransfer_fac P G H e h (res J)) (Q.map_comp b c)

private instance exactUnit (K : CochainComplex.Plus T) :
    IsIso (E.rightDerivedFunctorPlusUnit.app K) := by
  have := E.preservesHomologyOfExact
  obtain ⟨n, hn⟩ := K.property
  obtain ⟨L, _, i, hi⟩ := CochainComplex.Plus.exists_quasiIso_injective K n
  have hi' : QuasiIso i.hom := hi
  have : IsIso (Q.map i) := Localization.inverts Q (CochainComplex.Plus.quasiIso T) _ hi
  have : IsIso (Q.map (E.mapCochainComplexPlus.map i)) :=
    Localization.inverts Q (CochainComplex.Plus.quasiIso M) _
      (show QuasiIso ((E.mapHomologicalComplex (.up ℤ)).map i.hom) by infer_instance)
  have w := E.rightDerivedFunctorPlusUnit.naturality i
  dsimp only [Functor.comp_map] at w
  have hj : IsIso (E.rightDerivedFunctorPlusUnit.app K ≫ E.rightDerivedFunctorPlus.map (Q.map i)) := by
    rw [← w]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (E.rightDerivedFunctorPlus.map (Q.map i))

private def computeQ :
    Q.obj ((G ⋙ E).mapCochainComplexPlus.obj (res I)) ≅
      E.rightDerivedFunctorPlus.obj ((derivedSections G).obj X) :=
  asIso (E.rightDerivedFunctorPlusUnit.app (G.mapCochainComplexPlus.obj (res I))) ≪≫
    E.rightDerivedFunctorPlus.mapIso (resolve I G)

private theorem computeQ_site (e : P ⋙ G ⟶ H) (h : AcyclicImage P G)
    (f : X ⟶ P.obj Y) (ψ : I.cocomplex ⟶ cc(P,J.cocomplex))
    (hψ : I.ι.f 0 ≫ ψ.f 0 = f ≫ P.map (J.ι.f 0)) :
    (computeQ I G E).hom ≫ E.rightDerivedFunctorPlus.map (siteArrow P G H e h f) =
      Q.map (E.mapCochainComplexPlus.map (G.mapCochainComplexPlus.map (lifted I J P ψ) ≫
        e.mapCochainComplexPlus.app (res J))) ≫ (computeQ J H E).hom := by
  let a := G.mapCochainComplexPlus.map (lifted I J P ψ) ≫ e.mapCochainComplexPlus.app (res J)
  have w := E.rightDerivedFunctorPlusUnit.naturality a
  dsimp only [Functor.comp_map] at w
  simp only [computeQ, Iso.trans_hom, asIso_hom, Functor.mapIso_hom]
  erw [Category.assoc, ← Functor.map_comp, resolve_site I J P G H e h f ψ hψ,
    Functor.map_comp, ← Category.assoc, ← w, Category.assoc]

variable (E' : T ⥤ M) [E'.Additive] [PreservesFiniteLimits E'] [PreservesFiniteColimits E']

private theorem computeQ_change (a : E ⟶ E') :
    (computeQ I G E).hom ≫ a.rightDerivedFunctorPlus.app ((derivedSections G).obj X) =
      Q.map (a.mapCochainComplexPlus.app (G.mapCochainComplexPlus.obj (res I))) ≫
        (computeQ I G E').hom := by
  simp only [computeQ, Iso.trans_hom, asIso_hom, Functor.mapIso_hom]
  erw [Category.assoc, a.rightDerivedFunctorPlus.naturality,
    ← Category.assoc, NatTrans.rightDerivedFunctorPlus_fac_app, Category.assoc]

local notation "HH(" M "," n ")" => ι ⋙ DerivedCategory.homologyFunctor M (n : ℤ)

/-- Evaluate derived sections by taking ordinary cohomology of the evaluated resolution. -/
def compute (n : ℕ) :
    (cc(G ⋙ E,I.cocomplex)).homology n ≅
      (HH(M,n)).obj (E.rightDerivedFunctorPlus.obj ((derivedSections G).obj X)) :=
  ((cc(G ⋙ E,I.cocomplex)).extendHomologyIso emb (j := n) rfl).symm ≪≫
    homologyMapIso (mapHomologicalComplexExtendIso (G ⋙ E) I.cocomplex emb) n ≪≫
    ((DerivedCategory.homologyFunctorFactors M n).app _).symm ≪≫
    (HH(M,n)).mapIso (computeQ I G E)

private theorem paste {A : Type 2} [Category.{1} A] {X Y Z U V W : A}
    {i : X ≅ Y} {j : Y ≅ Z} {k : U ≅ V} {l : V ≅ W} {a : X ⟶ U} (b : Y ⟶ V) {c : Z ⟶ W}
    (h : i.hom ≫ b = a ≫ k.hom) (g : j.hom ≫ c = b ≫ l.hom) :
    (i ≪≫ j).hom ≫ c = a ≫ (k ≪≫ l).hom := by
  rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, g, ← Category.assoc, h, Category.assoc]

private theorem natural (n : ℕ)
    (a : cc(G ⋙ E,I.cocomplex) ⟶ cc(H ⋙ E',J.cocomplex))
    (b : (G ⋙ E).mapCochainComplexPlus.obj (res I) ⟶ (H ⋙ E').mapCochainComplexPlus.obj (res J))
    (c : E.rightDerivedFunctorPlus.obj ((derivedSections G).obj X) ⟶
      E'.rightDerivedFunctorPlus.obj ((derivedSections H).obj Y))
    (ha : (mapHomologicalComplexExtendIso (G ⋙ E) I.cocomplex emb).hom ≫ b.hom =
      extendMap a emb ≫ (mapHomologicalComplexExtendIso (H ⋙ E') J.cocomplex emb).hom)
    (hb : (computeQ I G E).hom ≫ c = Q.map b ≫ (computeQ J H E').hom) :
    (compute I G E n).hom ≫ (HH(M,n)).map c = homologyMap a n ≫ (compute J H E' n).hom := by
  refine paste (homologyMap (extendMap a emb) (n : ℤ)) ?_ ?_
  · rw [Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc, ← extendHomologyIso_hom_naturality a emb (j := n) rfl, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl
  refine paste (homologyMap b.hom (n : ℤ)) ?_ ?_
  · exact (homologyMap_comp _ _ _).symm.trans
      ((congrArg (fun u => homologyMap u (n : ℤ)) ha).trans (homologyMap_comp _ _ _))
  refine paste ((HH(M,n)).map (Q.map b)) ?_ ?_
  · exact ((DerivedCategory.homologyFunctorFactors M n).inv.naturality b.hom).symm
  · exact ((HH(M,n)).map_comp _ _).symm.trans
      ((congrArg (HH(M,n)).map hb).trans ((HH(M,n)).map_comp _ _))

/-- Transition between two exact evaluations, on the same resolution. -/
theorem compute_change (a : E ⟶ E') (n : ℕ) :
    (compute I G E n).hom ≫ (HH(M,n)).map
        (a.rightDerivedFunctorPlus.app ((derivedSections G).obj X)) =
      homologyMap ((Functor.whiskerLeft G a).mapHomologicalComplex (.up ℕ) |>.app I.cocomplex) n ≫
        (compute I G E' n).hom := by
  refine natural I I G G E E' n _ _ _ ?_ (computeQ_change I G E E' a)
  have w := mapHomologicalComplexExtendIso_inv_naturality_functor (G ⋙ E) I.cocomplex
    (Functor.whiskerLeft G a) emb
  apply (Iso.comp_inv_eq _).mp
  erw [Category.assoc]
  exact ((Iso.eq_inv_comp _).mp w)

/-- The map of evaluated section complexes induced by a map into the direct image. -/
@[expose] def sectionMap (e : P ⋙ G ⟶ H) (ψ : I.cocomplex ⟶ cc(P,J.cocomplex)) :
    cc(G ⋙ E,I.cocomplex) ⟶ cc(H ⋙ E,J.cocomplex) :=
  ((G ⋙ E).mapHomologicalComplex (.up ℕ)).map ψ ≫
    ((Functor.whiskerRight e E).mapHomologicalComplex (.up ℕ)).app J.cocomplex

private theorem compEval (e : P ⋙ G ⟶ H) {A B : C} {U V : D}
    (i : A ≅ B) (j : U ≅ V) (g : B ⟶ P.obj V) :
    E.map (G.map i.inv) ≫ E.map (G.map (i.hom ≫ g ≫ P.map j.inv) ≫ e.app U) =
      (E.map (G.map g) ≫ E.map (e.app V)) ≫ E.map (H.map j.inv) := by
  have w : G.map (P.map j.inv) ≫ e.app U = e.app V ≫ H.map j.inv := e.naturality j.inv
  rw [← E.map_comp, ← E.map_comp, ← E.map_comp, ← Category.assoc, ← G.map_comp,
    Iso.inv_hom_id_assoc, G.map_comp, Category.assoc, w, Category.assoc]

private theorem commuteExtend (e : P ⋙ G ⟶ H) (ψ : I.cocomplex ⟶ cc(P,J.cocomplex)) :
    (mapHomologicalComplexExtendIso (G ⋙ E) I.cocomplex emb).hom ≫
      (E.mapCochainComplexPlus.map (G.mapCochainComplexPlus.map (lifted I J P ψ) ≫
        e.mapCochainComplexPlus.app (res J))).hom =
    extendMap (sectionMap I J P G H E e ψ) emb ≫
      (mapHomologicalComplexExtendIso (H ⋙ E) J.cocomplex emb).hom := by
  ext m
  by_cases hm : 0 ≤ m
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    erw [extendMap_mapHomologicalComplexExtendIso_f (H ⋙ E) J.cocomplex _ emb (i := i) rfl,
      comp_f (mapHomologicalComplexExtendIso (G ⋙ E) I.cocomplex emb).hom,
      mapHomologicalComplexExtendIso_hom_f (G ⋙ E) _ emb (i := i) rfl]
    change (_ ≫ E.map (G.map ((extendMap ψ emb ≫
      (mapHomologicalComplexExtendIso P J.cocomplex emb).hom).f (i : ℤ)) ≫
      e.app (J.cochainComplex.X i))) = _
    erw [extendMap_mapHomologicalComplexExtendIso_f _ _ _ _ (i := i) rfl]
    erw [Category.assoc]
    exact congrArg (((cc(G ⋙ E,I.cocomplex)).extendXIso emb (i := i) rfl).hom ≫ ·)
      (compEval P G H E e (I.cochainComplexXIso i i rfl)
      (J.cochainComplexXIso i i rfl) (ψ.f i))
  · exact (CochainComplex.isZero_of_isStrictlyGE
      ((cc(G ⋙ E,I.cocomplex)).extend emb) 0 _ (lt_of_not_ge hm)).eq_of_src _ _

/-- Site transfer is induced on cohomology by the chosen cochain lift. -/
theorem compute_site (e : P ⋙ G ⟶ H) (h : AcyclicImage P G)
    (f : X ⟶ P.obj Y) (ψ : I.cocomplex ⟶ cc(P,J.cocomplex))
    (hψ : I.ι.f 0 ≫ ψ.f 0 = f ≫ P.map (J.ι.f 0)) (n : ℕ) :
    (compute I G E n).hom ≫ (HH(M,n)).map (E.rightDerivedFunctorPlus.map
        (siteArrow P G H e h f)) =
      homologyMap (sectionMap I J P G H E e ψ) n ≫ (compute J H E n).hom :=
  natural I J G H E E n _ _ _ (commuteExtend I J P G H E e ψ)
    (computeQ_site I J P G H E e h f ψ hψ)

end Masullo.Complete.BettiLattices.ProperBetaBMS57.FiniteStage
