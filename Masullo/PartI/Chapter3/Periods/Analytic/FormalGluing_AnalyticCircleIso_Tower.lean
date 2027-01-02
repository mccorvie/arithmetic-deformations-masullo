module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_KummerCircle_Levels
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_AnalyticCircleIso_Free

/-!
# Descent of the comparison isomorphism along a tower

Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 §3 and Theorem 9.3. Let `K` be a tower of finite étale domains
over the ring of a strongly noetherian affinoid `D`. The comparison map of the level `m` is the map
`H^n(Spec Kₘ) ⟶ H^n(Vₘ)`, where `Vₘ` is the étale space of `Kₘ`.

* `algebraicClass`: extension classes of the free sheaf on `Spec Kₘ` on the joined site are the étale cohomology of
  `Spec Kₘ`. This is the algebraic side.
* `levelMap_algebraicClass`: the comparison map of a level is restriction of extension classes to the analytic site.
* `levelMap_bijective_of_tower`: suppose that the transition maps are Galois coverings of the joined site and that
  the comparison map in the limit is bijective in every degree. Then the comparison map of every level is bijective
  in every degree.

No invariance of cohomology under the coverings is assumed. The free Čech resolution of `Spec Kₘ' ⟶ Spec Kₘ` is
restricted to the analytic site, and the comparison is made on each Čech power on both sides.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.AnalyticCircleIso
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite TauCeti TauCeti.Huber
open Masullo.Foundations.PrismaticSite.Analytification
open Masullo.Foundations.PrismaticSite.AnalyticSite
open Masullo.Complete.BettiLattices.ProperBeta
open AlgebraicGeometry (Scheme Spec Etale)
open KummerCircle
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard HasDerivedCategory.standard

local notation "Ab₁" => (AddCommGrpCat : Type 2)
local notation "ℤ₁" => (AddCommGrpCat.of (ULift ℤ) : (AddCommGrpCat : Type 2))

section Algebraic
variable (D : Test) (S : Type) [CommRing S] [Algebra D.R S] [Algebra.Etale D.R S] [IsTateRing D.R]
  [IsStronglyNoetherian D.R] {p : ℕ}
attribute [local instance] specSlice_continuous specSlice_cocontinuous adicSlice_continuous
  adicSlice_cocontinuous

local notation "Ét" => Scheme.smallEtaleTopology (Spec (CommRingCat.of S))
local notation "Jt" => affinoidSite D
local notation "An" => AnalyticEtale.topology D.space
local notation "In₁" => Bridge.inFirst (functionSpace D) (Scheme.Etale.forget (Spec (CommRingCat.of D.R)))
local notation "In₂" => Bridge.inSecond (functionSpace D) (Scheme.Etale.forget (Spec (CommRingCat.of D.R)))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Extension classes of the free sheaf on the spectrum of `S` on the
joined site, as étale cohomology classes of this spectrum. -/
@[expose] def algebraicClass (hp : IsPseudoUniformizer (p : D.R)) (n : ℕ) (A : Ab₁) :
    Ext.{2} (freeOn (Jt hp) (algebraObject D S)) ((constantSheaf (Jt hp) Ab₁).obj A) n →+
      Sheaf.H.{2} ((constantSheaf Ét Ab₁).obj A) n :=
  (restrictH.{2} Ét ((Jt hp).over (algebraObject D S)) (specSlice D S) n A).comp
    (onSlice (Jt hp) (algebraObject D S)
      ((constantRestrict ((Jt hp).over (algebraObject D S)) (Jt hp) (Over.forget (algebraObject D S))).inv.app A) n)

theorem algebraicClass_bijective (hp : IsPseudoUniformizer (p : D.R)) (n : ℕ) (A : Ab₁) :
    Function.Bijective (algebraicClass D S hp n A) := by
  have h : IsIso ((constantRestrict ((Jt hp).over (algebraObject D S)) (Jt hp)
    (Over.forget (algebraObject D S))).inv.app A) := ((constantRestrict ((Jt hp).over (algebraObject D S)) (Jt hp)
      (Over.forget (algebraObject D S))).app A).isIso_inv
  exact (specSlice_bijective D S hp n A).comp (@onSlice_bijective _ _ (Jt hp) (algebraObject D S) _ _ _ h n)

variable {S} (M : FiniteModel D S)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 Theorem 9.3. The comparison map over the étale space of `S` is the
restriction of extension classes from the joined site to the analytic étale site. -/
theorem levelMap_algebraicClass (hp : IsPseudoUniformizer (p : D.R)) (n : ℕ) (A : Ab₁)
    (x : Ext.{2} (freeOn (Jt hp) (algebraObject D S)) ((constantSheaf (Jt hp) Ab₁).obj A) n) :
    levelMap D M hp n A (algebraicClass D S hp n A x) =
      onModel (Jt hp) M.model A n (x.mapExactFunctor (siteRestrict An (Jt hp) (In₁))) := by
  refine (levelMap_restrict D M hp n A _).trans ?_
  let G : Over M.model.obj ⥤ Over (algebraObject D S) := adicSlice D M
  have h₁ : G.IsContinuous ((An).over M.model.obj) ((Jt hp).over (algebraObject D S)) :=
    adicSlice_continuous D M hp
  have h₂ : G.IsCocontinuous ((An).over M.model.obj) ((Jt hp).over (algebraObject D S)) :=
    adicSlice_cocontinuous D M hp
  refine restrictH_onSlice (Z := algebraObject D S) (Jt hp) M.model G (Iso.refl _) ?_ A n x
  refine (Category.id_comp _).trans ?_
  exact (congrArg (· ≫ modelMap D M) ((In₁).map_id _)).trans (Category.id_comp _)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The comparison map over the étale space of `S` is bijective if the
restriction to the analytic site is bijective on extension classes of the free sheaf. -/
theorem levelMap_bijective (hp : IsPseudoUniformizer (p : D.R)) (n : ℕ) (A : Ab₁)
    (h : Function.Bijective ((siteRestrict An (Jt hp) (In₁)).mapExtAddHom (freeOn (Jt hp) (algebraObject D S))
        ((constantSheaf (Jt hp) Ab₁).obj A) n)) : Function.Bijective (levelMap D M hp n A) := by
  refine (Function.Bijective.of_comp_iff _ (algebraicClass_bijective D S hp n A)).mp ?_
  have e : levelMap D M hp n A ∘ algebraicClass D S hp n A = onModel (Jt hp) M.model A n ∘
      (siteRestrict An (Jt hp) (In₁)).mapExtAddHom (freeOn (Jt hp) (algebraObject D S))
        ((constantSheaf (Jt hp) Ab₁).obj A) n := funext fun x ↦ levelMap_algebraicClass D M hp n A x
  rw [e]
  exact (onModel_bijective (Jt hp) M.model A n).comp h

variable {S' : Type} [CommRing S'] [Algebra D.R S'] [Algebra.Etale D.R S'] (φ : S →ₐ[D.R] S')

/-- An étale scheme over `S'` viewed over the ring of `D` in two ways. -/
private def changeBase [Etale (sp φ.toRingHom)] (U : (Spec (CommRingCat.of S')).Etale) :
    haveI := algebra_etale D S
    haveI := algebra_etale D S'
    (compEtale (sp (algebraMap D.R S))).obj ((compEtale (sp φ.toRingHom)).obj U) ⟶
      (compEtale (sp (algebraMap D.R S'))).obj U :=
  haveI := algebra_etale D S
  haveI := algebra_etale D S'
  MorphismProperty.Over.homMk (𝟙 U.left) (by
    change 𝟙 U.left ≫ U.hom ≫ sp (algebraMap D.R S') = (U.hom ≫ sp φ.toRingHom) ≫ sp (algebraMap D.R S)
    rw [Category.id_comp, Category.assoc]
    exact congrArg (U.hom ≫ ·) ((congrArg sp φ.comp_algebraMap).symm.trans (sp_comp _ _))) trivial

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. The morphism of spectra given by a map of étale algebras, on the joined
site. -/
@[expose] def spectrumMap : algebraObject D S' ⟶ algebraObject D S := (In₂).map (algebraEtaleMap D φ)

/-- The two ways to view an étale scheme over `S'` over the spectrum of `S` agree. -/
private def changeSlice [Etale (sp φ.toRingHom)] : compEtale (sp φ.toRingHom) ⋙ specSlice D S ⟶
      specSlice D S' ⋙ Over.map (spectrumMap D φ) where
  app U := Over.homMk ((In₂).map (changeBase D φ U)) (by
    refine (congrArg (_ ≫ ·) ((In₂).map_comp _ _).symm).trans (((In₂).map_comp _ _).symm.trans ?_)
    exact congrArg (In₂).map (MorphismProperty.Over.Hom.ext (Category.id_comp (U.hom ≫ sp φ.toRingHom))))
  naturality U V f := Over.OverMorphism.ext (((In₂).map_comp _ _).symm.trans
    ((congrArg (In₂).map (MorphismProperty.Over.Hom.ext
      ((Category.comp_id f.left).trans (Category.id_comp f.left).symm))).trans ((In₂).map_comp _ _)))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Pullback of étale cohomology classes is composition with the map of
free sheaves on the joined site. -/
theorem algebraicClass_pull (hp : IsPseudoUniformizer (p : D.R)) (hφ : Etale (sp φ.toRingHom)) (n : ℕ) (A : Ab₁)
    (x : Ext.{2} (freeOn (Jt hp) (algebraObject D S)) ((constantSheaf (Jt hp) Ab₁).obj A) n) :
    (IntegralEtale.finiteEtaleMap (sp φ.toRingHom) n).app A (algebraicClass D S hp n A x) =
      algebraicClass D S' hp n A (pull (freeMap (Jt hp) (spectrumMap D φ)) x) := by
  refine (restrictH_compEtale (sp φ.toRingHom) n A _).symm.trans ?_
  refine (restrictH_square (Spec (CommRingCat.of S')).smallEtaleTopology Ét
    ((Jt hp).over (algebraObject D S')) ((Jt hp).over (algebraObject D S))
    (compEtale (sp φ.toRingHom)) (specSlice D S) (specSlice D S') (Over.map (spectrumMap D φ))
    (changeSlice D φ) n A _).trans ?_
  exact congrArg (restrictH.{2} (Spec (CommRingCat.of S')).smallEtaleTopology
    ((Jt hp).over (algebraObject D S')) (specSlice D S') n A) (restrictOver_onSlice (Jt hp) _ A n x)

end Algebraic

section Tower
variable {D : Test} [IsTateRing D.R] [IsStronglyNoetherian D.R] {p : ℕ}
  (K : RingTower D)

local notation "Jt" => affinoidSite D
local notation "An" => AnalyticEtale.topology D.space
local notation "In₁" => Bridge.inFirst (functionSpace D) (Scheme.Etale.forget (Spec (CommRingCat.of D.R)))
local notation "In₂" => Bridge.inSecond (functionSpace D) (Scheme.Etale.forget (Spec (CommRingCat.of D.R)))
local notation "Zm" r:max => (AddCommGrpCat.of (ULift (ZMod r)) : (AddCommGrpCat : Type 2))

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 §3. The transition map from the level `n` to the level `m` on the
joined site. -/
@[expose] def transitionMap {m n : ℕ} (h : m ≤ n) : algebraObject D (K.level n) ⟶ algebraObject D (K.level m) :=
  spectrumMap D (K.levelHom h)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103; Sch1 §3. All transition maps of the tower are coverings of the joined
site with a finite locally simply transitive set of automorphisms. -/
@[expose] def IsGaloisTower (hp : IsPseudoUniformizer (p : D.R)) : Prop :=
  ∀ ⦃m n : ℕ⦄ (h : m ≤ n), ∃ (Γ : Type) (_ : Finite Γ)
    (s : Γ → (algebraObject D (K.level n) ⟶ algebraObject D (K.level n))),
      GaloisCover (Jt hp) (transitionMap K h) Γ s

private theorem zero_later (r n : ℕ) (c : Cocone K.ring) (hc : IsColimit ((affineEtale r n).mapCocone c)) (m : ℕ)
    (x : (affineEtale r n).obj (K.ring.obj m)) (hx : (affineEtale r n).map (c.ι.app m) x = 0) :
    ∃ (m' : ℕ) (h : m ≤ m'), (affineEtale r n).map (K.ring.map (homOfLE h)) x = 0 := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{2}) :=
    preservesFilteredColimitsOfSize_shrink.{0, 2, 0, 2} _
  obtain ⟨m', f, g, e⟩ := Concrete.isColimit_exists_of_rep_eq (K.ring ⋙ affineEtale r n) hc x
    (0 : (affineEtale r n).obj (K.ring.obj m)) (hx.trans (map_zero ((affineEtale r n).map (c.ι.app m)).hom).symm)
  exact ⟨m', leOfHom f, e.trans (map_zero ((affineEtale r n).map (K.ring.map g)).hom)⟩

private theorem exists_level (r n : ℕ) (c : Cocone K.ring) (hc : IsColimit ((affineEtale r n).mapCocone c))
    (x : (affineEtale r n).obj c.pt) : ∃ (m : ℕ) (y : (affineEtale r n).obj (K.ring.obj m)),
      (affineEtale r n).map (c.ι.app m) y = x :=
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{2}) :=
    preservesFilteredColimitsOfSize_shrink.{0, 2, 0, 2} _
  Concrete.isColimit_exists_rep _ hc x

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. If the comparison map in the limit is injective, a class of a level
which is killed by the comparison map of this level vanishes at a later level. -/
theorem levelMap_eq_zero (hp : IsPseudoUniformizer (p : D.R)) (r n : ℕ) (c : Cocone K.ring)
    (hc : IsColimit ((affineEtale r n).mapCocone c))
    (hi : Function.Injective (towerAlpha K hp r n c hc)) (m : ℕ)
    (x : Sheaf.H.{2} ((constantSheaf (Spec (CommRingCat.of (K.level m))).smallEtaleTopology Ab₁).obj (Zm r)) n)
    (hx : levelMap D (K.model m) hp n (Zm r) x = 0) : ∃ (m' : ℕ) (h : m ≤ m'),
      (IntegralEtale.finiteEtaleMap (sp (K.levelHom h).toRingHom) n).app (Zm r) x = 0 := by
  have h₁ : K.levelToPro hp m n (Zm r) x = 0 :=
    (congrArg (stageToPro (test_noetherian D) K.spaces K.spaces_transition m n (Zm r)) hx).trans (map_zero _)
  have h₂ : (affineEtale r n).map (c.ι.app m) x = 0 :=
    hi ((towerAlpha_level K hp r n c hc m x).trans (h₁.trans (map_zero (towerAlpha K hp r n c hc).hom).symm))
  obtain ⟨m', h, e⟩ := zero_later K r n c hc m x h₂
  exact ⟨m', h, (K.affineEtale_transition r n h x).symm.trans e⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. If the comparison map in the limit is surjective, every class on the
étale space of a level is in the image of the comparison map at a later level. -/
theorem levelMap_exists (hp : IsPseudoUniformizer (p : D.R)) (r n : ℕ) (c : Cocone K.ring)
    (hc : IsColimit ((affineEtale r n).mapCocone c))
    (hs : Function.Surjective (towerAlpha K hp r n c hc)) (m : ℕ)
    (y : Sheaf.H.{2} ((constantSheaf ((An).over (K.model m).etaleSpace) Ab₁).obj (Zm r)) n) :
    ∃ (m' : ℕ) (h : m ≤ m') (x : Sheaf.H.{2} ((constantSheaf
        (Spec (CommRingCat.of (K.level m'))).smallEtaleTopology Ab₁).obj (Zm r)) n),
      levelMap D (K.model m') hp n (Zm r) x = restrictOver.{2} An (K.spaceMap h) n (Zm r) y := by
  let σ (k : ℕ) : Sheaf.H.{2} ((constantSheaf ((An).over (K.model k).etaleSpace) Ab₁).obj (Zm r)) n →+
      K.limitCohomology r n := stageToPro (test_noetherian D) K.spaces K.spaces_transition k n (Zm r)
  have hσ {k k' : ℕ} (h : k ≤ k') (z : Sheaf.H.{2} ((constantSheaf ((An).over (K.model k).etaleSpace) Ab₁).obj
      (Zm r)) n) : σ k' (restrictOver.{2} An (K.spaceMap h) n (Zm r) z) = σ k z :=
    stageToPro_restrict (test_noetherian D) K.spaces K.spaces_transition h n (Zm r) z
  obtain ⟨w, hw⟩ := hs (σ m y)
  obtain ⟨k, u, rfl⟩ := exists_level K r n c hc w
  have hu : σ k (levelMap D (K.model k) hp n (Zm r) u) = σ m y := (towerAlpha_level K hp r n c hc k u).symm.trans hw
  let l := max m k
  let z := restrictOver.{2} An (K.spaceMap (le_max_right m k)) n (Zm r) (levelMap D (K.model k) hp n (Zm r) u) -
    restrictOver.{2} An (K.spaceMap (le_max_left m k)) n (Zm r) y
  have hz : σ l z = 0 := by
    rw [_root_.map_sub, hσ, hσ, hu, sub_self]
  obtain ⟨m', h, e⟩ := stageToPro_eq_zero (test_noetherian D) K.spaces K.spaces_transition K.spaces_affinoid l n
    (Zm r) z hz
  have e' : restrictOver.{2} An (K.spaceMap h) n (Zm r) z = 0 := e
  have hk : k ≤ m' := (le_max_right m k).trans h
  refine ⟨m', (le_max_left m k).trans h, (IntegralEtale.finiteEtaleMap (sp (K.levelHom hk).toRingHom) n).app (Zm r) u,
    ?_⟩
  rw [levelMap_naturality D (K.model k) (K.model m') (K.levelHom hk) (K.spaceMap hk) hp (K.levelHom_etale hk)
    (K.spaceMap_functions hk) n (Zm r) u, K.spaceMap_comp (le_max_right m k) h, K.spaceMap_comp (le_max_left m k) h,
    ← restrictOver_comp, ← restrictOver_comp]
  exact sub_eq_zero.mp ((_root_.map_sub (restrictOver.{2} An (K.spaceMap h) n (Zm r)) _ _).symm.trans e')

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 §3 and Theorem 9.3. **Descent along the tower.** Suppose that
the transition maps of the tower are Galois coverings of the joined site, and that the comparison map in the limit is
bijective in every degree. Then the comparison map of every level is bijective in every degree. -/
theorem levelMap_bijective_of_tower (hp : IsPseudoUniformizer (p : D.R)) (hK : IsGaloisTower K hp) (r : ℕ)
    (c : Cocone K.ring)
    (hc : ∀ n, IsColimit ((affineEtale r n).mapCocone c))
    (h : ∀ n, Function.Bijective (towerAlpha K hp r n c (hc n))) (m n : ℕ) :
    Function.Bijective (levelMap D (K.model m) hp n (Zm r)) := by
  refine levelMap_bijective D (K.model m) hp n (Zm r) ?_
  choose Γ hΓ s hs using hK
  refine bijective_of_tower (siteRestrict An (Jt hp) (In₁)) ((constantSheaf (Jt hp) Ab₁).obj (Zm r))
    (fun m ↦ freeOn (Jt hp) (algebraObject D (K.level m))) (fun h ↦ freeMap (Jt hp) (transitionMap K h))
    (fun {_ _} h ↦ freeOnResolution (Jt hp) (transitionMap K h) (hs h)) (fun n m x hx ↦ ?_) (fun n m y ↦ ?_) n m
  · obtain ⟨m', h', e⟩ := levelMap_eq_zero K hp r n c (hc n) (h n).1 m (algebraicClass D (K.level m) hp n (Zm r) x)
      ((levelMap_algebraicClass D (K.model m) hp n (Zm r) x).trans ((congrArg _ hx).trans (map_zero _)))
    refine ⟨m', h', (algebraicClass_bijective D (K.level m') hp n (Zm r)).1 ?_⟩
    exact (algebraicClass_pull D (K.levelHom h') hp (K.levelHom_etale h') n (Zm r) x).symm.trans
      (e.trans (map_zero _).symm)
  · obtain ⟨m', h', x, e⟩ := levelMap_exists K hp r n c (hc n) (h n).2 m (onModel (Jt hp) (K.model m).model (Zm r) n y)
    obtain ⟨x, rfl⟩ := (algebraicClass_bijective D (K.level m') hp n (Zm r)).2 x
    refine ⟨m', h', x, (onModel_bijective (Jt hp) (K.model m').model (Zm r) n).1 ?_⟩
    refine (levelMap_algebraicClass D (K.model m') hp n (Zm r) x).symm.trans (e.trans ?_)
    exact restrictOver_onModel (Jt hp) (K.model m).model (Zm r) n (K.model m').model (transitionMap K h')
      (K.spaceMap h') (K.spaceMap_functions h') y

end Tower
end Masullo.Complete.BettiLattices.FormalGluing.AnalyticCircleIso
