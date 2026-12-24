module

public import Masullo.PartI.Chapter3.Periods.Analytic.AdicProEtaleSite

/-!
# Finite analytic charts and their algebraic products

Paper: Complete I.3.5.3.1, p. 102. A product over an affinoid base
can be tested on finite étale algebras when the geometric product
is itself finite étale. We retain all the projections.
-/

public section
noncomputable section

namespace Masullo.Foundations.PrismaticSite.AOmega

open CategoryTheory CategoryTheory.Limits Opposite ProEtale
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
open AnalyticSite

/-- The universal property with specified projections. -/
@[expose] def IsPower {C : Type*} [Category* C] {Y Z : C} {k : ℕ}
    (p : Fin (k+1) → (Z ⟶ Y)) : Prop :=
  ∀ (W : C) (u : Fin (k+1) → (W ⟶ Y)), ∃! v : W ⟶ Z, ∀ i, v ≫ p i = u i

theorem IsPower.ext {C : Type*} [Category* C] {Y Z W : C} {k : ℕ}
    {p : Fin (k+1) → (Z ⟶ Y)} (h : IsPower p) {a b : W ⟶ Z}
    (hab : ∀ i, a ≫ p i = b ≫ p i) : a = b :=
  (h W (fun i => b ≫ p i)).unique hab (fun _ => rfl)

section

variable {A : TateChart.{0}} {K L M : Type} [CommRing K] [CommRing L] [CommRing M]
    {i : A.R →+* K} {j : A.R →+* L} {k : A.R →+* M}
    (B : FiniteModel A i) (C : FiniteModel A j) (D : FiniteModel A k)

private def pull (f : C.obj ⟶ B.obj) : K →+* L :=
  C.coord.toRingHom.comp ((ofPairHomEquiv B.chart.sheaf C.chart.sheaf
    ((AnalyticEtale.toAdic _).map f)).toRingHom.comp B.coord.symm.toRingHom)

private theorem pull_coord (f : C.obj ⟶ B.obj) (x : B.chart.R) :
    pull B C f (B.coord x) = C.coord ((ofPairHomEquiv B.chart.sheaf C.chart.sheaf
      ((AnalyticEtale.toAdic _).map f)).toRingHom x) := by
  simp only [pull, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply]

private theorem pull_inj : Function.Injective (pull B C) := by
  intro f g e
  apply (AnalyticEtale.toAdic _).map_injective
  apply (ofPairHomEquiv B.chart.sheaf C.chart.sheaf).injective
  apply Pair.Hom.ext
  ext x
  apply C.coord.injective
  rw [← pull_coord, ← pull_coord, e]

private theorem pull_over (f : C.obj ⟶ B.obj) : (pull B C f).comp i = j := by
  have h : (AnalyticEtale.toAdic _).map f ≫ B.π = C.π := AnalyticEtale.w f
  have e := congrArg (ofPairHomEquiv A.sheaf C.chart.sheaf) h
  erw [ofPairHomEquiv_comp A.sheaf B.chart.sheaf C.chart.sheaf, FiniteModel.π,
    FiniteModel.π, ofPairHomEquiv_comapOfPair, ofPairHomEquiv_comapOfPair] at e
  ext x
  rw [RingHom.comp_apply, ← B.over, pull_coord, ← C.over, ← e, Pair.Hom.toRingHom_comp]
  rfl

private theorem pull_arrow (t : K →+* L) (h : t.comp i = j) : pull B C (B.arrow C t h) = t := by
  ext x
  obtain ⟨y,rfl⟩ := B.coord.surjective x
  erw [pull_coord, FiniteModel.arrow_map, ofPairHomEquiv_comapOfPair]
  exact B.pairMap_apply C t h y

private theorem pull_comp (f : D.obj ⟶ C.obj) (g : C.obj ⟶ B.obj) :
    pull B D (f ≫ g) = (pull C D f).comp (pull B C g) := by
  ext x
  obtain ⟨y,rfl⟩ := B.coord.surjective x
  change pull B D (f ≫ g) (B.coord y) = pull C D f (pull B C g (B.coord y))
  erw [pull_coord B C, pull_coord C D, pull_coord B D, Functor.map_comp,
    ofPairHomEquiv_comp B.chart.sheaf C.chart.sheaf D.chart.sheaf, Pair.Hom.toRingHom_comp]
  rfl

/-- Over an affinoid base a finite étale object is a single finite chart. -/
private theorem existsModel [IsStronglyNoetherian A.R] (Z : AnalyticEtale A.space)
    (h : AffinoidFiniteEtale Z.π) :
    ∃ (L : Type) (_ : CommRing L) (j : A.R →+* L) (C : FiniteModel A j), Nonempty (C.obj ≅ Z) := by
  obtain ⟨T,p,q,hq,hp⟩ := h A inferInstance (𝟙 _)
  let φ := ofPairHomEquiv A.sheaf T.sheaf p
  let E : FiniteModel A φ.toRingHom := ⟨T,φ,hp,RingEquiv.refl _,fun _ => rfl⟩
  have he : E.π = p := comapOfPair_ofPairHomEquiv A.sheaf T.sheaf p
  have : IsIso q := hq.isIso_snd_of_isIso
  let r := inv q
  have h₁ : q ≫ Z.π = E.π := hq.w.symm.trans ((Category.comp_id _).trans he.symm)
  have h₂ : inv q ≫ E.π = Z.π := by rw [← h₁, IsIso.inv_hom_id_assoc]
  refine ⟨T.R, inferInstance, φ.toRingHom, E, ⟨⟨AnalyticEtale.homMk q h₁,
    AnalyticEtale.homMk r h₂, ?_, ?_⟩⟩⟩
  · apply (AnalyticEtale.toAdic _).map_injective
    erw [Functor.map_comp, AnalyticEtale.map_homMk, AnalyticEtale.map_homMk,
      IsIso.hom_inv_id]
    exact ((AnalyticEtale.toAdic _).map_id _).symm
  · apply (AnalyticEtale.toAdic _).map_injective
    erw [Functor.map_comp, AnalyticEtale.map_homMk, AnalyticEtale.map_homMk,
      IsIso.inv_hom_id]
    exact ((AnalyticEtale.toAdic _).map_id _).symm


/-- Recognition of the analytic product from the universal property of
the tensor ring, including its distinguished embeddings. -/
theorem chartPower [IsStronglyNoetherian A.R] {n : ℕ}
    (a : Fin (n+1) → (K →+* L)) (ha : ∀ t, (a t).comp i = j)
    (univ : ∀ {R : Type} [CommRing R] (r : A.R →+* R) (u : Fin (n+1) → (K →+* R)),
      (∀ t, (u t).comp i = r) →
        ∃! v : L →+* R, v.comp j = r ∧ ∀ t, v.comp (a t) = u t)
    {Z : AnalyticEtale A.space} (p : Fin (n+1) → (Z ⟶ B.obj))
    (hp : IsPower p) (hf : AffinoidFiniteEtale Z.π) :
    ∃ e : C.obj ≅ Z, ∀ t, e.hom ≫ p t = B.arrow C (a t) (ha t) := by
  obtain ⟨N,_,r,E,⟨d⟩⟩ := existsModel (A := A) Z hf
  let l (t : Fin (n+1)) := B.arrow C (a t) (ha t)
  obtain ⟨v,hv,_⟩ := hp _ l
  obtain ⟨w,⟨hw,hw'⟩,_⟩ := univ r (fun t => pull B E (d.hom ≫ p t))
    (fun t => pull_over B E _)
  let u := d.inv ≫ C.arrow E w hw
  have hu (t : Fin (n+1)) : u ≫ l t = p t := by
    apply (cancel_epi d.hom).mp
    dsimp only [u, l]
    rw [Category.assoc, d.hom_inv_id_assoc]
    apply pull_inj B E
    rw [pull_comp, pull_arrow, pull_arrow, hw']
  have e : v ≫ u = 𝟙 _ := by
    apply pull_inj C C
    apply (univ j a ha).unique
    · refine ⟨pull_over C C _, fun t => ?_⟩
      have h : (v ≫ u) ≫ l t = l t := by rw [Category.assoc, hu, hv]
      have e := congrArg (pull B C) h
      dsimp only [l] at e
      rw [pull_comp, pull_arrow] at e
      exact e
    · refine ⟨pull_over C C _, fun t => ?_⟩
      have e := congrArg (pull B C) (Category.id_comp (l t))
      dsimp only [l] at e
      rw [pull_comp, pull_arrow] at e
      exact e
  have e' : u ≫ v = 𝟙 _ := hp.ext fun i => by rw [Category.assoc, hv, hu, Category.id_comp]
  exact ⟨⟨v,u,e,e'⟩,hv⟩

end

end Masullo.Foundations.PrismaticSite.AOmega
