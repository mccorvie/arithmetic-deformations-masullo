module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.MarkedPrismaticDescent_RootComparisons

/-!
# Pullback on Roos complexes over a fixed ambient category

Paper: Complete Theorem II.3.8.2.1, p. 208. A restriction of rooted strings
commutes with the ambient functor by equality. Transport the last object
along this equality before applying the ambient coefficient.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.MarkedDescent.CobarRoots

open CategoryTheory Masullo.Foundations.PrismaticSite Masullo.Roos

universe u

variable {E H K L : Type (u + 1)} [SmallCategory E] [SmallCategory H]
  [SmallCategory K] [SmallCategory L] {B : Type (u + 1)} [CommRing B]
  {d : H ⥤ E} {e : K ⥤ E} {w : L ⥤ E}
  (M : E ⥤ ModuleCat.{u + 1} B)

/-- Restriction of a global cochain along a functor to the ambient category. -/
@[expose] def restrict (d : H ⥤ E) :
    complexFunctor.obj M ⟶ complexFunctor.obj (d ⋙ M) :=
  roosPullComplex d (𝟙 _)

/-- Restrict the string and apply the coefficient to the endpoint transport. -/
@[expose] def pull (r : K ⥤ H) (h : r ⋙ d = e) :
    complexFunctor.obj (d ⋙ M) ⟶ complexFunctor.obj (e ⋙ M) :=
  roosPullComplex r (Functor.whiskerRight (eqToHom h) M)

theorem pull_apply (r : K ⥤ H) (h : r ⋙ d = e)
    (n : ℕ) (x : Cochains (d ⋙ M) n) (σ : Fin (n + 1) ⥤ K) :
    ((pull M r h).f n).hom x σ =
      (M.map (eqToHom (Functor.congr_obj h (σ.obj (Fin.last n))))).hom (x (σ ⋙ r)) := by
  exact congrArg (fun g => (M.map g).hom (x (σ ⋙ r))) (eqToHom_app h _)

/-- On cobar coefficients the incoming arrow is pulled back too. -/
theorem pull_cobar (r : K ⥤ H) (h : r ⋙ d = e)
    (q n : ℕ) (x : Cochains (d ⋙ cbObj M q) n) (σ : Fin (n + 1) ⥤ K)
    (τ : Fin (q + 1) ⥤ E) (g : e.obj (σ.obj (Fin.last n)) ⟶ τ.obj 0) :
    cbEv M τ g (((pull (cbObj M q) r h).f n).hom x σ) =
      cbEv M τ (eqToHom (Functor.congr_obj h (σ.obj (Fin.last n))) ≫ g) (x (σ ⋙ r)) := by
  rw [pull_apply, cbEv_map]

section

private theorem pull_refl (d : H ⥤ E) (r : K ⥤ H) :
    pull M r (d := d) (e := r ⋙ d) rfl = restrict (d ⋙ M) r := by
  unfold pull
  erw [eqToHom_refl, Functor.whiskerRight_id]
  rfl

end

theorem pull_id (r : H ⥤ H) (h : r ⋙ d = d) (hr : r = 𝟭 _) :
    pull M r h = 𝟙 _ := by
  subst r
  erw [pull_refl M d (𝟭 H)]
  apply HomologicalComplex.hom_ext
  intro n
  rfl

theorem pull_comp (r : K ⥤ H) (s : L ⥤ K) (t : L ⥤ H)
    (hr : r ⋙ d = e) (hs : s ⋙ e = w) (ht : t ⋙ d = w) (h : t = s ⋙ r) :
    pull M t ht = pull M r hr ≫ pull M s hs := by
  subst t e w
  erw [pull_refl M d (s ⋙ r), pull_refl M d r, pull_refl M (r ⋙ d) s]
  apply HomologicalComplex.hom_ext
  intro n
  rfl

theorem restrict_pull (r : K ⥤ H) (h : r ⋙ d = e) :
    restrict M d ≫ pull M r h = restrict M e := by
  subst e
  erw [pull_refl M d r]
  apply HomologicalComplex.hom_ext
  intro n
  rfl

variable {M} {N : E ⥤ ModuleCat.{u + 1} B}

theorem pull_natural (r : K ⥤ H) (h : r ⋙ d = e) (a : M ⟶ N) :
    pull M r h ≫ complexFunctor.map (Functor.whiskerLeft e a) =
      complexFunctor.map (Functor.whiskerLeft d a) ≫ pull N r h := by
  apply HomologicalComplex.hom_ext
  intro n
  refine ModuleCat.hom_ext (LinearMap.ext fun x =>
    funext fun σ => ?_)
  exact ConcreteCategory.congr_hom (a.naturality ((eqToHom h).app (σ.obj (Fin.last n))))
    (x (σ ⋙ r))

theorem restrict_natural (d : H ⥤ E) (a : M ⟶ N) :
    complexFunctor.map a ≫ restrict N d =
      restrict M d ≫ complexFunctor.map (Functor.whiskerLeft d a) := by
  apply HomologicalComplex.hom_ext
  intro n
  refine ModuleCat.hom_ext (LinearMap.ext fun x =>
    funext fun σ => ?_)
  rfl

end Masullo.ADIV.PrimeComparison.MarkedDescent.CobarRoots
