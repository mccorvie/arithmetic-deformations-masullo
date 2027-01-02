module

public import Masullo.PartII.Chapter3.Comparisons.Classical.CrystallineBaseChange.SiteNerve
public import Masullo.Foundations.PrismaticSite.SectionDiagram_Models
import StacksFrontier.AlgebraicGeometry.CechPushforwardComplex.Basic
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-! Complete Theorem II.3.8.2.1, display (II.3.8.2.4), p. 208, and BS Theorem 1.8(5), p. 4.
Restriction of derived sections along a map of prisms, computed on the nerves of weakly
initial objects of the two prismatic sites. -/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.SiteSquare

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti Simplicial Opposite
open Masullo.Foundations.PrismaticSite AlgebraicTopology Masullo.Roos NerveRoos
open SectionModels HomologicalComplex
attribute [local instance] HasDerivedCategory.standard

universe u

local notation "emb" => ComplexShape.embeddingUpNat
local notation:max "mc" F:arg => CategoryTheory.Functor.mapHomologicalComplex F (ComplexShape.up ℕ)
local notation:max "df" F:arg => CategoryTheory.Functor.mapDerivedCategory F

/-- Lower the scalars of a module over the lifted ring. -/
abbrev low (A : Type u) [CommRing A] : ModuleCat.{u + 1} (ULift.{u + 1} A) ⥤ ModuleCat.{u + 1} A :=
  ModuleCat.restrictScalars.{u + 1} (ULift.ringEquiv.{u, u + 1} (R := A)).symm.toRingHom

section Swap

variable {A B : Type u} [CommRing A] [CommRing B] (σ : A →+* B)

/-- Restriction of scalars along σ. -/
abbrev res : ModuleCat.{u + 1} B ⥤ ModuleCat.{u + 1} A := ModuleCat.restrictScalars.{u + 1} σ

/-- Restriction of scalars along σ, for the lifted rings. -/
abbrev resUp : ModuleCat.{u + 1} (ULift.{u + 1} B) ⥤ ModuleCat.{u + 1} (ULift.{u + 1} A) :=
  ModuleCat.restrictScalars.{u + 1} σ.ulift.{u + 1, u + 1}

theorem coface_apply {Λ : Type (u + 1)} [CommRing Λ] (X : CosimplicialObject (ModuleCat.{u + 1} Λ))
    (n : ℕ) (x : X.obj ⦋n⦌) :
    (((alternatingCofaceMapComplex _).obj X).d n (n + 1)).hom x =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (X.map (SimplexCategory.δ i)).hom x := by
  refine (ConcreteCategory.congr_hom
    (Stacks.CechPushforward.alternatingCofaceMapComplex_obj_d X n) x).trans ?_
  change (AlternatingCofaceMapComplex.objD X n).hom x = _
  simp only [AlternatingCofaceMapComplex.objD, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
    LinearMap.sum_apply, LinearMap.smul_apply]
  rfl

/-- The identity between the two restrictions of the cochains of a cosimplicial module. -/
@[expose] def swap (X : CosimplicialObject (ModuleCat.{u + 1} (ULift.{u + 1} B))) :
    (mc (low A)).obj ((alternatingCofaceMapComplex _).obj (X ⋙ resUp σ)) ⟶
      (mc (res σ)).obj ((mc (low B)).obj ((alternatingCofaceMapComplex _).obj X)) where
  f n := ModuleCat.ofHom
    (X := (low A).obj (((alternatingCofaceMapComplex _).obj (X ⋙ resUp σ)).X n))
    (Y := (res σ).obj ((low B).obj (((alternatingCofaceMapComplex _).obj X).X n)))
    { toFun := fun x => x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  comm' n m h := by
    obtain rfl : n + 1 = m := h
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact (coface_apply X n x).trans (coface_apply (X ⋙ resUp σ) n x).symm

variable {J : Type (u + 1)} [SmallCategory J]

/-- The identity between the two restrictions of the Roos cochains of a diagram. -/
@[expose] def swapRoos (G : J ⥤ ModuleCat.{u + 1} (ULift.{u + 1} B)) :
    (mc (low A)).obj (complexFunctor.obj (G ⋙ resUp σ)) ⟶
      (mc (res σ)).obj ((mc (low B)).obj (complexFunctor.obj G)) where
  f n := ModuleCat.ofHom
    (X := (low A).obj ((complexFunctor.obj (G ⋙ resUp σ)).X n))
    (Y := (res σ).obj ((low B).obj ((complexFunctor.obj G).X n)))
    { toFun := fun x => x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  comm' n m h := by
    obtain rfl : n + 1 = m := h
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun τ => ?_)
    exact (dₗ_apply G n x τ).trans (dₗ_apply (G ⋙ resUp σ) n x τ).symm

end Swap

section Strict

variable {l : ℕ} [Fact l.Prime] {P Q : BP.{u} l} (f : P ⟶ Q) (X : PadicFormalTarget P)

/-- The change of coefficients on pointed tests. -/
@[expose] def coeff : changeTestsSite f X ⋙ deltaPre P X ⟶
    deltaPre Q (bc f X) ⋙ resUp f.hom.toRingHom where
  app T := (testModules_res f).app ((toUnder Q (bc f X)).obj T)
  naturality _ _ g := (testModules_res f).naturality ((toUnder Q (bc f X)).map g)

theorem changeTestsAt_eq : changeTestsAt f X =
    (mc (low P.obj.carrier)).map (roosPullComplex (changeTestsSite f X) (coeff f X)) ≫
      swapRoos f.hom.toRingHom (deltaPre Q (bc f X)) := by rfl

variable {F : SimplexCategory ⥤ (Site P X)ᵒᵖ} {F' : SimplexCategory ⥤ (Site Q (bc f X))ᵒᵖ}
  (τ : F ⟶ F' ⋙ changeTestsSite f X)

variable (F) in
/-- The cochains of a nerve with values in the structure presheaf. -/
@[expose] def cochainsUp : CochainComplex (ModuleCat.{u + 1} (ULift.{u + 1} P.obj.carrier)) ℕ :=
  (alternatingCofaceMapComplex _).obj (F ⋙ deltaPre P X)

/-- The map of cochains over the lifted rings induced by a map of nerves. -/
@[expose] def cochainsMap : cochainsUp X F ⟶ (alternatingCofaceMapComplex _).obj
    ((F' ⋙ deltaPre Q (bc f X)) ⋙ resUp f.hom.toRingHom) :=
  (alternatingCofaceMapComplex _).map (nerveChange (changeTestsSite f X) τ (coeff f X))

/-- The rooted strings under a map of nerves. -/
@[expose] def rootedMap :
    (mc (low P.obj.carrier)).obj (complexFunctor.obj (unroot (F.obj ⦋0⦌) ⋙ deltaPre P X)) ⟶
      (mc (res f.hom.toRingHom)).obj ((mc (low Q.obj.carrier)).obj
        (complexFunctor.obj (unroot (F'.obj ⦋0⦌) ⋙ deltaPre Q (bc f X)))) :=
  (mc (low P.obj.carrier)).map (roosPullComplex (rootChange (changeTestsSite f X) (τ.app ⦋0⦌))
    (rootCoefficients (changeTestsSite f X) (coeff f X) (τ.app ⦋0⦌))) ≫
      swapRoos f.hom.toRingHom (unroot (F'.obj ⦋0⦌) ⋙ deltaPre Q (bc f X))

theorem root_square :
    changeTestsAt f X ≫ (mc (res f.hom.toRingHom)).map ((mc (low Q.obj.carrier)).map
        (rootRoos (deltaPre Q (bc f X)) (F'.obj ⦋0⦌))) =
      (mc (low P.obj.carrier)).map (rootRoos (deltaPre P X) (F.obj ⦋0⦌)) ≫ rootedMap f X τ := by
  apply HomologicalComplex.hom_ext
  intro n
  rfl

theorem nerve_square (hF : ChaoticNerve.IsNerve F) (hF' : ChaoticNerve.IsNerve F') :
    (mc (low P.obj.carrier)).map (nerveRoos hF (deltaPre P X)) ≫ rootedMap f X τ =
      ((mc (low P.obj.carrier)).map (cochainsMap f X τ) ≫
        swap f.hom.toRingHom (F' ⋙ deltaPre Q (bc f X))) ≫
        (mc (res f.hom.toRingHom)).map ((mc (low Q.obj.carrier)).map
          (nerveRoos hF' (deltaPre Q (bc f X)))) := by
  have h := nerveRoos_change (changeTestsSite f X) τ (coeff f X) hF hF'
  refine Eq.trans (congrArg (fun k => (mc (low P.obj.carrier)).map k ≫
    swapRoos f.hom.toRingHom (unroot (F'.obj ⦋0⦌) ⋙ deltaPre Q (bc f X))) h) ?_
  apply HomologicalComplex.hom_ext
  intro n
  rfl

end Strict

section Realization

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- The object of the derived category given by a nonnegative complex. -/
abbrev real (K : CochainComplex C ℕ) : DerivedCategory C := DerivedCategory.Q.obj (K.extend emb)

/-- The realization of a cochain map. -/
abbrev realMor {K L : CochainComplex C ℕ} (g : K ⟶ L) : real K ⟶ real L :=
  DerivedCategory.Q.map (extendMap g emb)

theorem realMor_comp {K L M : CochainComplex C ℕ} (g : K ⟶ L) (h : L ⟶ M) :
    realMor (g ≫ h) = realMor g ≫ realMor h :=
  (congrArg DerivedCategory.Q.map (extendMap_comp g h emb)).trans (DerivedCategory.Q.map_comp _ _)

theorem realMor_isIso {K L : CochainComplex C ℕ} (g : K ⟶ L) (h : QuasiIso g) : IsIso (realMor g) :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr ((quasiIso_extendMap_iff _ _).mpr h)

theorem act_pre {K K' : CochainComplex D ℕ} {L : CochainComplex C ℕ} (g : K' ⟶ K)
    (φ : K ⟶ (mc G).obj L) : realMor g ≫ act G φ = act G (g ≫ φ) := by
  unfold act extendAfter
  rw [← Category.assoc, ← Functor.map_comp, ← Category.assoc, ← extendMap_comp]

theorem act_post {K : CochainComplex D ℕ} {L L' : CochainComplex C ℕ}
    (φ : K ⟶ (mc G).obj L) (g : L ⟶ L') :
    act G φ ≫ (df G).map (realMor g) = act G (φ ≫ (mc G).map g) := by
  have h : extendAfter G φ ≫ (G.mapHomologicalComplex (.up ℤ)).map (extendMap g emb) =
      extendAfter G (φ ≫ (mc G).map g) := by
    apply SectionModels.ext_nat
    intro n
    rw [← cancel_mono (G.map (L'.extendXIso emb (i := n) rfl).hom), extendAfter_f, comp_f,
      comp_f, Category.assoc, Functor.mapHomologicalComplex_map_f, ← G.map_comp,
      show (extendMap g emb).f (n : ℤ) = _ from extendMap_f g emb (i := n) rfl, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, G.map_comp, ← Category.assoc, extendAfter_f, Category.assoc]
    rfl
  unfold act
  rw [← h, DerivedCategory.Q.map_comp, Category.assoc, Category.assoc]
  exact congrArg (DerivedCategory.Q.map (extendAfter G φ) ≫ ·)
    (G.mapDerivedCategoryFactors.inv.naturality (extendMap g emb)).symm

end Realization

section Pasting

variable {V W : Type*} [Category* V] [Category* W]

private theorem triangle {A B T C : V} (e : A ≅ B) (r : A ⟶ T) (n : C ⟶ T) (hr : IsIso r)
    (hn : IsIso n) : e.hom ≫ (e.symm ≪≫ asIso r ≪≫ (asIso n).symm).hom ≫ n = r := by
  simp

private theorem paste (G : W ⥤ V) {A B T C : V} {A' B' T' C' : W} (e : A ≅ B) (e' : A' ≅ B')
    (N : B ≅ C) (N' : B' ≅ C') {r : A ⟶ T} {n : C ⟶ T} {r' : A' ⟶ T'} {n' : C' ⟶ T'}
    (hn : IsIso n') (s : e.hom ≫ N.hom ≫ n = r) (s' : e'.hom ≫ N'.hom ≫ n' = r')
    {k : B ⟶ G.obj B'} {a : A ⟶ G.obj A'} {t : T ⟶ G.obj T'} {c : C ⟶ G.obj C'}
    (h₀ : a ≫ G.map e'.hom = e.hom ≫ k) (h₁ : a ≫ G.map r' = r ≫ t)
    (h₂ : n ≫ t = c ≫ G.map n') : k ≫ G.map N'.hom = N.hom ≫ c := by
  have : IsIso (G.map n') := inferInstance
  rw [← cancel_epi e.hom, ← cancel_mono (G.map n'), Category.assoc, Category.assoc,
    Category.assoc, Category.assoc, ← h₂, ← Category.assoc, ← h₀, Category.assoc,
    ← G.map_comp, ← G.map_comp, s', h₁, ← s, Category.assoc, Category.assoc]

end Pasting

section Comparison

variable {l : ℕ} [Fact l.Prime] {P Q : BP.{u} l} (f : P ⟶ Q) (X : PadicFormalTarget P)
  {F : SimplexCategory ⥤ (Site P X)ᵒᵖ} {F' : SimplexCategory ⥤ (Site Q (bc f X))ᵒᵖ}
  (τ : F ⟶ F' ⋙ changeTestsSite f X)

theorem root_isIso (hF : ChaoticNerve.IsNerve F) : IsIso (realMor ((mc (low P.obj.carrier)).map
    (rootRoos (deltaPre P X) (F.obj ⦋0⦌)))) := by
  have := rootRoos_quasiIso (deltaPre P X) hF.weak
  exact realMor_isIso _ (quasiIso_map_of_preservesHomology _ _)

theorem nerve_isIso (hF : ChaoticNerve.IsNerve F) : IsIso (realMor ((mc (low P.obj.carrier)).map
    (nerveRoos hF (deltaPre P X)))) := by
  have := nerveRoos_quasiIso (deltaPre P X) hF
  exact realMor_isIso _ (quasiIso_map_of_preservesHomology _ _)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208, and BS Construction 4.17, p. 42. Derived
sections of the structure sheaf are computed by the cochains of a nerve of a weakly initial
object, through the restriction of cochains to rooted strings. -/
def nerveIso (hF : ChaoticNerve.IsNerve F) :
    RGammaDelta P X ≅ real ((mc (low P.obj.carrier)).obj (cochainsUp X F)) :=
  (roosToDelta P X).symm ≪≫ @asIso _ _ _ _ _ (root_isIso X hF) ≪≫
    (@asIso _ _ _ _ _ (nerve_isIso X hF)).symm

theorem nerveIso_spec (hF : ChaoticNerve.IsNerve F) :
    (roosToDelta P X).hom ≫ (nerveIso X hF).hom ≫
    realMor ((mc (low P.obj.carrier)).map (nerveRoos hF (deltaPre P X))) =
      realMor ((mc (low P.obj.carrier)).map (rootRoos (deltaPre P X) (F.obj ⦋0⦌))) := by
  exact triangle (roosToDelta P X) _ _ (root_isIso X hF) (nerve_isIso X hF)

/-- The map of cochains of the two nerves, with scalars lowered. -/
@[expose] def cochainsLow : (mc (low P.obj.carrier)).obj (cochainsUp X F) ⟶
    (mc (res f.hom.toRingHom)).obj ((mc (low Q.obj.carrier)).obj (cochainsUp (bc f X) F')) :=
  (mc (low P.obj.carrier)).map (cochainsMap f X τ) ≫
    swap f.hom.toRingHom (F' ⋙ deltaPre Q (bc f X))

/-- Paper: Complete Theorem II.3.8.2.1, display (II.3.8.2.4), p. 208, and BS Theorem 1.8(5),
p. 4. Restriction of derived sections along a map of prisms is computed by any map of nerves
over the change of tests. -/
theorem restrictDelta_nerve (hF : ChaoticNerve.IsNerve F) (hF' : ChaoticNerve.IsNerve F') :
    letI := instCocontinuous_of_bs_3_12 f
    restrictDelta f X ≫ (df (res f.hom.toRingHom)).map (nerveIso (bc f X) hF').hom =
      (nerveIso X hF).hom ≫ act (res f.hom.toRingHom) (cochainsLow f X τ) := by
  let := instCocontinuous_of_bs_3_12 f
  let G := res f.hom.toRingHom
  have h₀ : act G (changeTestsAt f X) ≫ (df G).map (roosToDelta Q (bc f X)).hom =
      (roosToDelta P X).hom ≫ restrictDelta f X := by
    refine Eq.trans ?_ (roosToDelta_changeTests f X)
    unfold act extendAfter
    rw [DerivedCategory.Q.map_comp, Category.assoc, Category.assoc]
  refine paste (df G) (roosToDelta P X) (roosToDelta Q (bc f X)) (nerveIso X hF)
    (nerveIso (bc f X) hF') (nerve_isIso (bc f X) hF') (nerveIso_spec X hF)
    (nerveIso_spec (bc f X) hF') h₀ (t := act G (rootedMap f X τ)) ?_ ?_
  · exact (act_post G _ _).trans ((congrArg (act G) (root_square f X τ)).trans
      (act_pre G _ _).symm)
  · exact (act_pre G _ _).trans ((congrArg (act G) (nerve_square f X τ hF hF')).trans
      (act_post G _ _).symm)

end Comparison

end Masullo.ADIV.PrimeComparison.SiteSquare
