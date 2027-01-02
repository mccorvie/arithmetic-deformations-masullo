module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.SiteSquare
public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.CechCriterion
import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-! Complete Theorem II.3.8.2.1, display (II.3.8.2.4), p. 208, and BS Construction 4.17,
p. 42. A chosen isomorphism between the derived sections of the prismatic site and the
Čech–Alexander cochains, and the restriction square for a change of prisms. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.SiteCech

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti Simplicial Opposite
open Masullo.Foundations.PrismaticSite AlgebraicTopology PrismaticPoints SiteSquare
open SectionModels CechCochains HomologicalComplex
attribute [local instance] HasDerivedCategory.standard

universe u

local notation "emb" => ComplexShape.embeddingUpNat
local notation:max "mc" F:arg => CategoryTheory.Functor.mapHomologicalComplex F (ComplexShape.up ℕ)
local notation:max "df" F:arg => CategoryTheory.Functor.mapDerivedCategory F

section Coface

variable {A : Type u} [CommRing A]

private theorem coface_small (X : CosimplicialObject (ModuleCat.{u} A)) (n : ℕ) (x : X.obj ⦋n⦌) :
    (((alternatingCofaceMapComplex _).obj X).d n (n + 1)).hom x =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (X.map (SimplexCategory.δ i)).hom x := by
  refine (ConcreteCategory.congr_hom
    (Stacks.CechPushforward.alternatingCofaceMapComplex_obj_d X n) x).trans ?_
  change (AlternatingCofaceMapComplex.objD X n).hom x = _
  simp only [AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
    LinearMap.sum_apply, LinearMap.smul_apply]
  rfl

private theorem sum_natural {M : Type (u + 1)} {N : Type (u + 1)} {M' N' : Type u}
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N'] {n : ℕ} (g : N →+ N')
    (d : Fin n → M →+ N) (d' : Fin n → M' →+ N') (f : M →+ M')
    (h : ∀ i x, d' i (f x) = g (d i x)) (x : M) :
    ∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) • d' i (f x) = g (∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) • d i x) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, h]

/-- An identification of cosimplicial modules over the lifted ring with lifted modules induces
an identification of alternating cochains. -/
@[expose] def cofaceIso (G : CosimplicialObject (ModuleCat.{u + 1} (ULift.{u + 1} A)))
    (X : CosimplicialObject (ModuleCat.{u} A))
    (e : G ⋙ low A ≅ X ⋙ ModuleCat.uliftFunctor.{u + 1, u} A) :
    (mc (low A)).obj ((alternatingCofaceMapComplex _).obj G) ≅ cochains X :=
  HomologicalComplex.Hom.isoOfComponents (fun n => e.app ⦋n⦌) fun n m h => by
    obtain rfl : n + 1 = m := h
    let g (a : SimplexCategory) : G.obj a →+ X.obj a :=
      (ULift.moduleEquiv (R := A) (M := X.obj a)).toLinearMap.toAddMonoidHom.comp
        (e.hom.app a).hom.toAddMonoidHom
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ULift.ext ?_)
    refine (coface_small X n (g ⦋n⦌ x)).trans ?_
    refine Eq.trans ?_ (congrArg (g ⦋n + 1⦌) (coface_apply G n x)).symm
    exact sum_natural (g ⦋n + 1⦌) (fun i => (G.map (SimplexCategory.δ i)).hom.toAddMonoidHom)
      (fun i => (X.map (SimplexCategory.δ i)).hom.toAddMonoidHom) (g ⦋n⦌)
      (fun i y => congrArg ULift.down
        (ConcreteCategory.congr_hom (e.hom.naturality (SimplexCategory.δ i)) y).symm) x

end Coface

section Coefficients

variable {p : Nat.Primes} [Fact p.val.Prime] {P Q : BP.{u} p.val}
  {R : CommAlgCat.{u} (P.obj.carrier ⧸ P.obj.prism.ideal)}

/-- The coefficients of the nerve of a Čech–Alexander diagram are its rings. -/
@[expose] def coeffIso (hP : P.obj.prism.ideal = Ideal.span {(p.val : P.obj.carrier)})
    (E : RelativeCech p R) :
    (siteNerve hP E ⋙ deltaPre P (target P R)) ⋙ low P.obj.carrier ≅
      (E.rings ⋙ forgetMod P.obj.carrier) ⋙ ModuleCat.uliftFunctor.{u + 1, u} P.obj.carrier :=
  let X := (siteNerve hP E ⋙ deltaPre P (target P R)) ⋙ low P.obj.carrier
  let Y := (E.rings ⋙ forgetMod P.obj.carrier) ⋙ ModuleCat.uliftFunctor.{u + 1, u} P.obj.carrier
  have hs (a : SimplexCategory) (t : P.obj.carrier) (x : ULift.{u + 1} (E.rings.obj a)) :
      ULift.up (algebraMap P.obj.carrier (E.rings.obj a) t * x.down) = t • x :=
    congrArg ULift.up (Algebra.smul_def t x.down).symm
  NatIso.ofComponents (fun a =>
    { hom := ModuleCat.ofHom (X := X.obj a) (Y := Y.obj a)
        { toFun := fun x => x, map_add' := fun _ _ => rfl, map_smul' := hs a }
      inv := ModuleCat.ofHom (X := Y.obj a) (Y := X.obj a)
        { toFun := fun x => x, map_add' := fun _ _ => rfl, map_smul' := fun t x => (hs a t x).symm }
      hom_inv_id := rfl
      inv_hom_id := rfl })
    (fun _ => rfl)

/-- The cochains of the nerve are the Čech–Alexander cochains. -/
@[expose] def cochainsIso (hP : P.obj.prism.ideal = Ideal.span {(p.val : P.obj.carrier)})
    (E : RelativeCech p R) :
    (mc (low P.obj.carrier)).obj (cochainsUp (target P R) (siteNerve hP E)) ≅ cech E.rings :=
  cofaceIso _ _ (coeffIso hP E)

variable {f : P ⟶ Q} {Y : CommAlgCat.{u} (Q.obj.carrier ⧸ Q.obj.prism.ideal)} {u : R →+* Y}

/-- The coefficients of the nerve on the base changed target are the rings of the diagram. -/
@[expose] def twistCoeffIso (hu : IsTwist f u)
    (hQ : Q.obj.prism.ideal = Ideal.span {(p.val : Q.obj.carrier)}) (E' : RelativeCech p Y) :
    (twistNerve hu hQ E' ⋙ deltaPre Q (bc f (target P R))) ⋙ low Q.obj.carrier ≅
      (E'.rings ⋙ forgetMod Q.obj.carrier) ⋙ ModuleCat.uliftFunctor.{u + 1, u} Q.obj.carrier :=
  let X := (twistNerve hu hQ E' ⋙ deltaPre Q (bc f (target P R))) ⋙ low Q.obj.carrier
  let Z := (E'.rings ⋙ forgetMod Q.obj.carrier) ⋙ ModuleCat.uliftFunctor.{u + 1, u} Q.obj.carrier
  have hs (a : SimplexCategory) (t : Q.obj.carrier) (x : ULift.{u + 1} (E'.rings.obj a)) :
      ULift.up (algebraMap Q.obj.carrier (E'.rings.obj a) t * x.down) = t • x :=
    congrArg ULift.up (Algebra.smul_def t x.down).symm
  NatIso.ofComponents (fun a =>
    { hom := ModuleCat.ofHom (X := X.obj a) (Y := Z.obj a)
        { toFun := fun x => x, map_add' := fun _ _ => rfl, map_smul' := hs a }
      inv := ModuleCat.ofHom (X := Z.obj a) (Y := X.obj a)
        { toFun := fun x => x, map_add' := fun _ _ => rfl, map_smul' := fun t x => (hs a t x).symm }
      hom_inv_id := rfl
      inv_hom_id := rfl })
    (fun _ => rfl)

/-- The cochains of the nerve on the base changed target are the Čech–Alexander cochains of
the base changed ring. -/
@[expose] def twistCochainsIso (hu : IsTwist f u)
    (hQ : Q.obj.prism.ideal = Ideal.span {(p.val : Q.obj.carrier)}) (E' : RelativeCech p Y) :
    (mc (low Q.obj.carrier)).obj (cochainsUp (bc f (target P R)) (twistNerve hu hQ E')) ≅
      cech E'.rings :=
  cofaceIso _ _ (twistCoeffIso hu hQ E')

theorem cochains_square (hu : IsTwist f u)
    (hP : P.obj.prism.ideal = Ideal.span {(p.val : P.obj.carrier)})
    (hQ : Q.obj.prism.ideal = Ideal.span {(p.val : Q.obj.carrier)})
    {E : RelativeCech p R} {E' : RelativeCech p Y} (j : Lift f u E E') :
    cochainsLow f (target P R) (nerveLift hu hP hQ j) ≫
        (mc (SiteSquare.res f.hom.toRingHom)).map (twistCochainsIso hu hQ E').hom =
      (cochainsIso hP E).hom ≫ cechMap f.hom.toRingHom j.map j.base j.natural := by
  apply HomologicalComplex.hom_ext
  intro n
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  rfl

/-- Derived sections on the site of Spec R are realized by the Čech–Alexander cochains in the
module universe of the site. -/
@[expose] def siteCochains (hP : P.obj.prism.ideal = Ideal.span {(p.val : P.obj.carrier)})
    (E : RelativeCech p R) : RGammaDelta P (target P R) ≅ real (cech E.rings) :=
  nerveIso (target P R) (siteNerve_isNerve hP E) ≪≫
    DerivedCategory.Q.mapIso ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso
      (cochainsIso hP E))

/-- Derived sections on the site of the base changed target are realized by the
Čech–Alexander cochains of the base changed ring. -/
@[expose] def twistCochains (hu : IsTwist f u)
    (hQ : Q.obj.prism.ideal = Ideal.span {(p.val : Q.obj.carrier)}) (E' : RelativeCech p Y) :
    RGammaDelta Q (bc f (target P R)) ≅ real (cech E'.rings) :=
  nerveIso (bc f (target P R)) (twistNerve_isNerve hu hQ E') ≪≫
    DerivedCategory.Q.mapIso ((ComplexShape.embeddingUpNat.extendFunctor _).mapIso
      (twistCochainsIso hu hQ E'))

/-- Lifting the module universe commutes with the realization of Čech–Alexander cochains. -/
@[expose] def liftAffine {T : Type u} [CommRing T] (L : CosimplicialObject (CommAlgCat.{u} T)) :
    (ModuleCat.uliftFunctor.{u + 1, u} T).mapDerivedCategory.obj (affineComplex L) ≅
      real (cech L) :=
  let G := ModuleCat.uliftFunctor.{u + 1, u} T
  let K := (alternatingCofaceMapComplex _).obj (L ⋙ forgetMod T)
  G.mapDerivedCategoryFactors.app (K.extend emb) ≪≫ DerivedCategory.Q.mapIso (mapExtendIso G K emb)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208, and BS Construction 4.17, p. 42. The chosen
isomorphism between the derived sections of the structure sheaf on the prismatic site of Spec R
over a prism (T,(p)) and the complex of a relative Čech–Alexander diagram of R. It is the
composite of the comparison with Roos cochains and their evaluation on the strings of the
nerve. -/
@[expose] def siteIsoCech (hP : P.obj.prism.ideal = Ideal.span {(p.val : P.obj.carrier)})
    (E : RelativeCech p R) : RGammaDelta P (target P R) ≅
      (ModuleCat.uliftFunctor.{u + 1, u} P.obj.carrier).mapDerivedCategory.obj
        (affineComplex E.rings) :=
  siteCochains hP E ≪≫ (liftAffine E.rings).symm

theorem siteIsoCech_cochains (hP : P.obj.prism.ideal = Ideal.span {(p.val : P.obj.carrier)})
    (E : RelativeCech p R) :
    (siteIsoCech hP E).hom ≫ (liftAffine E.rings).hom = (siteCochains hP E).hom := by
  rw [siteIsoCech, Iso.trans_hom, Category.assoc, Iso.symm_hom, Iso.inv_hom_id, Category.comp_id]

/-- Paper: Complete Theorem II.3.8.2.1, display (II.3.8.2.4), p. 208, and BS Theorem 1.8(5),
p. 4. Under the chosen isomorphisms, restriction of derived sections along a map of prisms is
the map of Čech–Alexander cochains on the full diagram. -/
theorem restrictDelta_cech (hu : IsTwist f u)
    (hP : P.obj.prism.ideal = Ideal.span {(p.val : P.obj.carrier)})
    (hQ : Q.obj.prism.ideal = Ideal.span {(p.val : Q.obj.carrier)})
    {E : RelativeCech p R} {E' : RelativeCech p Y} (j : Lift f u E E') :
    letI := instCocontinuous_of_bs_3_12 f
    restrictDelta f (target P R) ≫
        (df (SiteSquare.res f.hom.toRingHom)).map (twistCochains hu hQ E').hom =
      (siteCochains hP E).hom ≫ act (SiteSquare.res f.hom.toRingHom)
        (cechMap f.hom.toRingHom j.map j.base j.natural) := by
  let := instCocontinuous_of_bs_3_12 f
  let G := SiteSquare.res f.hom.toRingHom
  let X := target P R
  have h := restrictDelta_nerve f X (nerveLift hu hP hQ j) (siteNerve_isNerve hP E)
    (twistNerve_isNerve hu hQ E')
  have h' := (SiteSquare.act_post G (cochainsLow f X (nerveLift hu hP hQ j))
    (twistCochainsIso hu hQ E').hom).trans
    ((congrArg (act G) (cochains_square hu hP hQ j)).trans
      (SiteSquare.act_pre G (cochainsIso hP E).hom
        (cechMap f.hom.toRingHom j.map j.base j.natural)).symm)
  refine (congrArg (restrictDelta f X ≫ ·) ((df G).map_comp _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  refine (Category.assoc _ _ _).trans ((congrArg ((nerveIso X (siteNerve_isNerve hP E)).hom ≫ ·)
    h').trans (Category.assoc _ _ _).symm)

end Coefficients

end Masullo.ADIV.PrimeComparison.SiteCech
