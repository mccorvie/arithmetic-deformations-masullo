module

public import Masullo.PartII.Chapter2.Globalisation.AffineCrystallineCupProduct_Comparison

/-! # Restriction of chains along a functor

Complete, Theorem II.2.3.2.1, pp. 166–167. A natural transformation `α : k ⟶ 𝟭` gives an operator
on the chains of a diagram, `z ↦ (σ ↦ α(z(k σ)))`, which is the identity on cohomology. Hence
restriction along `i : D ⥤ D'` is a quasi-isomorphism on chains if there are `r : D' ⥤ D` and
compatible transformations of `r ⋙ i` and `i ⋙ r` to the identities.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter2.AffineCup

open CategoryTheory CategoryTheory.Limits AlgebraicTopology HomologicalComplex
open FactorialNerve FactorialNerve.Chains
open scoped Simplicial

universe u

attribute [local instance] HasDerivedCategory.standard ModuleCat.hasLimitsOfShape
attribute [local instance] Functor.additive_of_preservesBinaryBiproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts enoughInjectives_diagrams

variable {B : Type u} [CommRing B] {D D' D'' : Type (u + 1)} [Category.{u} D] [Category.{u} D']
  [Category.{u} D'']

/-- Restriction of chains along `i : D ⥤ D'`, followed by a map of coefficients `i ⋙ F' ⟶ F`. -/
@[expose] def pullChains {F' : D' ⥤ CommAlgCat.{u} B} {F : D ⥤ CommAlgCat.{u} B} (i : D ⥤ D')
    (c : i ⋙ F' ⟶ F) : chains F' ⟶ chains F where
  app a := CommAlgCat.ofHom (AlgHom.pi fun σ => (c.app (σ.obj (Fin.last a.len))).hom.comp
    (Pi.evalAlgHom B (fun τ : ComposableArrows D' a.len => F'.obj (τ.obj (Fin.last a.len))) (σ ⋙ i)))
  naturality _ _ θ := CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun σ =>
    congrArg (fun t => CommAlgCat.Hom.hom t (x (cut θ σ ⋙ i))) (c.naturality (finish θ σ)))

theorem pullChains_apply {F' : D' ⥤ CommAlgCat.{u} B} {F : D ⥤ CommAlgCat.{u} B} (i : D ⥤ D')
    (c : i ⋙ F' ⟶ F) (a : SimplexCategory) (x : (chains F').obj a) (σ : ComposableArrows D a.len) :
    ((pullChains i c).app a).hom x σ = (c.app (σ.obj (Fin.last a.len))).hom (x (σ ⋙ i)) := by rfl

theorem pullChains_comp {F' : D' ⥤ CommAlgCat.{u} B} {F : D ⥤ CommAlgCat.{u} B}
    {F'' : D'' ⥤ CommAlgCat.{u} B} (i : D ⥤ D') (c : i ⋙ F' ⟶ F) (r : D'' ⥤ D) (c' : r ⋙ F ⟶ F'') :
    pullChains i c ≫ pullChains r c' =
      pullChains (F' := F') (F := F'') (r ⋙ i) (Functor.whiskerLeft r c ≫ c') := by rfl

section Shift

variable {F : D ⥤ CommAlgCat.{u} B} {k : D ⥤ D} (α : k ⟶ 𝟭 D)

/-- The local form of the operator given by `α`. -/
private def localShift (W : D) : localChains F (k.obj W) ⟶ localChains F W where
  app a := CommAlgCat.ofHom
    { toFun := fun x σ t => (F.map (α.app (σ.obj (Fin.last a.len)))).hom
        (x (σ ⋙ k) (fun i => k.map (t i)))
      map_one' := funext fun _ => funext fun _ => map_one _
      map_mul' := fun _ _ => funext fun _ => funext fun _ => map_mul _ _ _
      map_zero' := funext fun _ => funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => funext fun _ => map_add _ _ _
      commutes' := fun _ => funext fun _ => funext fun _ => AlgHom.commutes _ _ }
  naturality a b θ := by
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun σ => funext fun t => ?_)
    have h : (fun i => k.map (t i) ≫ k.map (start θ σ)) = fun i => k.map (t i ≫ start θ σ) :=
      funext fun i => (k.map_comp _ _).symm
    have e : F.map (k.map (finish θ σ)) ≫ F.map (α.app (σ.obj (Fin.last b.len))) =
        F.map (α.app ((cut θ σ).obj (Fin.last a.len))) ≫ F.map (finish θ σ) := by
      rw [← F.map_comp, ← F.map_comp]
      exact congrArg F.map (α.naturality (finish θ σ))
    refine (congrArg (fun g => CommAlgCat.Hom.hom g (x (cut θ σ ⋙ k)
      (fun i => k.map (t i) ≫ k.map (start θ σ)))) e).trans ?_
    exact congrArg (fun s => (F.map (finish θ σ)).hom
      ((F.map (α.app ((cut θ σ).obj (Fin.last a.len)))).hom (x (cut θ σ ⋙ k) s))) h

private theorem localShift_natural {W W' : D} (f : W ⟶ W') :
    localMap F (k.map f) ≫ localShift α W' = localShift α W ≫ localMap F f := by
  refine NatTrans.ext (funext fun a => CommAlgCat.hom_ext (AlgHom.ext fun x =>
    funext fun σ => funext fun t => ?_))
  exact congrArg (fun s => (F.map (α.app (σ.obj (Fin.last a.len)))).hom (x (σ ⋙ k) s))
    (funext fun i => (k.map_comp f (t i)).symm)

private theorem localShift_scalar (W : D) (a : SimplexCategory) (r : F.obj (k.obj W)) :
    ((localShift α W).app a).hom (scalar F (k.obj W) a r) =
      scalar F W a ((F.map (α.app W)).hom r) := by
  refine funext fun σ => funext fun t => ?_
  let s := σ.map (homOfLE (Fin.zero_le (Fin.last a.len)))
  have h : F.map (k.map (t 0) ≫ k.map s) ≫ F.map (α.app (σ.obj (Fin.last a.len))) =
      F.map (α.app W) ≫ F.map (t 0 ≫ s) := by
    rw [← F.map_comp, ← F.map_comp, ← k.map_comp]
    exact congrArg F.map (α.naturality (t 0 ≫ s))
  exact congrArg (fun t => CommAlgCat.Hom.hom t r) h

private theorem spread_shift (c : k ⋙ F ⟶ F) (hc : ∀ W, c.app W = F.map (α.app W)) (W : D) :
    spread F (k.obj W) ≫ localShift α W = pullChains k c ≫ spread F W := by
  refine NatTrans.ext (funext fun a => CommAlgCat.hom_ext (AlgHom.ext fun x =>
    funext fun σ => funext fun t => ?_))
  exact congrArg (fun t => CommAlgCat.Hom.hom t (x (σ ⋙ k))) (hc (σ.obj (Fin.last a.len))).symm

/-- The operator as a map from the resolution along `k` to the resolution. -/
private def shiftRow (n : ℕ) : k ⋙ (resolution F).X n ⟶ (resolution F).X n where
  app W := (algebraCochains.map (localShift α W)).f n
  naturality _ _ f := congrArg (fun t => (algebraCochains.map t).f n) (localShift_natural α f)

/-- The cone of restrictions of cochains on all chains to the chains under `k W`. -/
private def shiftCone (F : D ⥤ CommAlgCat.{u} B) (k : D ⥤ D) (n : ℕ) :
    Cone (k ⋙ (resolution F).X n) where
  pt := (algebraCochains.obj (chains F)).X n
  π :=
    { app := fun W => (algebraCochains.map (spread F (k.obj W))).f n
      naturality := fun _ _ _ => rfl }

private theorem along_resolves (F : D ⥤ CommAlgCat.{u} B) (k : D ⥤ D) :
    Resolves (K := fun n => k ⋙ (resolution F).X n) (Functor.whiskerLeft k (augmentation F))
      (fun n => Functor.whiskerLeft k ((resolution F).d n (n + 1))) := by
  let W : (D ⥤ ModuleCat.{u + 1} B) ⥤ (D ⥤ ModuleCat.{u + 1} B) := (Functor.whiskeringLeft _ _ _).obj k
  have : W.Additive := ⟨rfl⟩
  have := augmentation_mono F
  refine resolves_of_exact _ _ ?_ ?_ ?_ ?_ ?_
  · exact inferInstanceAs (Mono (W.map (augmentation F)))
  · exact congrArg W.map (augmentation_d F)
  · exact (resolution_exact_zero F).map W
  · exact fun n => congrArg W.map ((resolution F).d_comp_d n (n + 1) (n + 2))
  · exact fun n => (resolution_exact_succ F n).map W

/-- The operator on chains given by a transformation to the identity acts trivially on
cohomology. -/
theorem shift_cohomology (c : k ⋙ F ⟶ F) (hc : ∀ W, c.app W = F.map (α.app W)) (n : ℕ) :
    (cohomologyAt n).map (representedBy.map (algebraCochains.map (pullChains k c))) = 𝟙 _ := by
  let I := injectiveResolution (coefficients F)
  let P := resolution F
  have hI (n : ℕ) : Injective (I.cocomplex.X n) := I.injective n
  obtain ⟨Φ, h₀⟩ := exists_comparison I.ι hI
  let φ (n : ℕ) : P.X n ⟶ I.cocomplex.X n := Φ.f n
  have h₁ (n : ℕ) : φ n ≫ I.cocomplex.d n (n + 1) = P.d n (n + 1) ≫ φ (n + 1) := Φ.comm n (n + 1)
  have hs : QuasiIso (evaluate Φ) := evaluate_quasiIso I.ι Φ inferInstance h₀
    fun n => injective_acyclic _ (hI n)
  -- The two maps from the resolution along `k` extend the same map on coefficients.
  let ψ (n : ℕ) : k ⋙ P.X n ⟶ I.cocomplex.X n :=
    (Functor.whiskerRight α (P.X n) - shiftRow α n) ≫ φ n
  have hψ₀ : Functor.whiskerLeft k (augmentation F) ≫ ψ 0 = 0 := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ 0) ?_).trans zero_comp)
    refine NatTrans.ext (funext fun W => ModuleCat.hom_ext (LinearMap.ext fun r => ?_))
    exact sub_eq_zero.2 ((localMap_scalar F (α.app W) ⦋0⦌ r.down).trans
      (localShift_scalar α W ⦋0⦌ r.down).symm)
  have hψ (n : ℕ) : ψ n ≫ I.cocomplex.d n (n + 1) =
      Functor.whiskerLeft k (P.d n (n + 1)) ≫ ψ (n + 1) := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (h₁ n)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ φ (n + 1)) ?_
    refine NatTrans.ext (funext fun W => ?_)
    have e₁ := (algebraCochains.map (localMap F (α.app W))).comm n (n + 1)
    have e₂ := (algebraCochains.map (localShift (F := F) α W)).comm n (n + 1)
    exact (Preadditive.sub_comp _ _ _).trans
      ((congrArg₂ (fun a b : (k ⋙ P.X n).obj W ⟶ (P.X (n + 1)).obj W => a - b) e₁ e₂).trans (Preadditive.comp_sub _ _ _).symm)
  obtain ⟨κ, hκ₀, hκ⟩ := (along_resolves F k).exists_homotopy hI
    (fun n => I.cocomplex.d_comp_d _ _ _) ψ hψ₀ hψ
  let E := algebraCochains.obj (chains F)
  let f := algebraCochains.map (pullChains k c)
  let s := evaluate Φ
  let M := (limitComplex (B := B)).obj I.cocomplex
  have hval (n : ℕ) (z : E.X n) (W : D) :
      (limit.π (I.cocomplex.X n) W).hom ((s.f n).hom z - ((f ≫ s).f n).hom z) =
        ((ψ n).app W).hom (((algebraCochains.map (spread F (k.obj W))).f n).hom z) := by
    refine (map_sub (limit.π (I.cocomplex.X n) W).hom _ _).trans ?_
    have e₀ := evaluate_π Φ n z W
    have e : (limit.π (I.cocomplex.X n) W).hom (((f ≫ s).f n).hom z) =
        ((φ n).app W).hom (((algebraCochains.map (spread F W)).f n).hom ((f.f n).hom z)) :=
      evaluate_π Φ n ((f.f n).hom z) W
    have e' : ((algebraCochains.map (spread F W)).f n).hom ((f.f n).hom z) =
        ((algebraCochains.map (localShift α W)).f n).hom
          (((algebraCochains.map (spread F (k.obj W))).f n).hom z) :=
      (congrArg (fun t => ((algebraCochains.map t).f n).hom z) (spread_shift α c hc W)).symm
    refine (congrArg₂ (· - ·) e₀ (e.trans (congrArg _ e'))).trans ?_
    exact (map_sub ((φ n).app W).hom _ _).symm
  have hd (n : ℕ) (z : E.X n) (hz : (E.d n (n + 1)).hom z = 0) (W : D) :
      ((P.d n (n + 1)).app W).hom (((algebraCochains.map (spread F W)).f n).hom z) = 0 :=
    (ConcreteCategory.congr_hom ((algebraCochains.map (spread F W)).comm n (n + 1)) z).trans
      ((congrArg ((algebraCochains.map (spread F W)).f (n + 1)).hom hz).trans (map_zero _))
  have key := map_eq_of_sub s (f ≫ s) (fun n z hz => by
    cases n with
    | zero =>
      refine isCoboundary_zero_iff.2 (lim_ext fun W => ?_)
      rw [hval, hκ₀]
      exact (congrArg ((κ 0).app W).hom (hd 0 z hz (k.obj W))).trans
        ((map_zero _).trans (map_zero (limit.π (I.cocomplex.X 0) W).hom).symm)
    | succ n =>
      let a := ((lim : (D ⥤ ModuleCat.{u + 1} B) ⥤ _).map (κ n)).hom
        ((limit.lift _ (shiftCone F k (n + 1))).hom z)
      refine isCoboundary_succ_iff.2 ⟨a, lim_ext fun W => ?_⟩
      rw [hval, hκ]
      have e₁ : (limit.π (I.cocomplex.X (n + 1)) W).hom ((M.d n (n + 1)).hom a) =
          ((I.cocomplex.d n (n + 1)).app W).hom ((limit.π (I.cocomplex.X n) W).hom a) :=
        ConcreteCategory.congr_hom (limMap_π (I.cocomplex.d n (n + 1)) W) a
      have e₂ : (limit.π (I.cocomplex.X n) W).hom a = ((κ n).app W).hom
          (((algebraCochains.map (spread F (k.obj W))).f (n + 1)).hom z) :=
        (ConcreteCategory.congr_hom (limMap_π (κ n) W) _).trans
          (congrArg ((κ n).app W).hom
            (ConcreteCategory.congr_hom (limit.lift_π (shiftCone F k (n + 1)) W) z))
      rw [e₁, e₂]
      refine (add_zero _).symm.trans (congrArg₂ (· + ·) rfl ?_)
      exact ((congrArg ((κ (n + 1)).app W).hom (hd (n + 1) z hz (k.obj W))).trans
        (map_zero _)).symm) n
  have : IsIso (representedBy.map s) := isIso_representedBy s hs
  rw [← cancel_mono ((cohomologyAt n).map (representedBy.map s)), Category.id_comp,
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  exact key.symm

end Shift

/-- Restriction of chains along a functor which is invertible up to compatible transformations to
the identities is a quasi-isomorphism. -/
theorem pullChains_quasiIso (F : D' ⥤ CommAlgCat.{u} B) (i : D ⥤ D') (r : D' ⥤ D)
    (α : r ⋙ i ⟶ 𝟭 D') (β : i ⋙ r ⟶ 𝟭 D) (h : ∀ W, α.app (i.obj W) = i.map (β.app W)) :
    QuasiIso (algebraCochains.map (pullChains (F' := F) i (𝟙 (i ⋙ F)))) := by
  let f := pullChains (F' := F) i (𝟙 (i ⋙ F))
  let g : chains (i ⋙ F) ⟶ chains F := pullChains r (Functor.whiskerRight α F)
  have h₁ (n : ℕ) : (cohomologyAt n).map (representedBy.map (algebraCochains.map (f ≫ g))) = 𝟙 _ :=
    shift_cohomology α (Functor.whiskerLeft r (𝟙 (i ⋙ F)) ≫ Functor.whiskerRight α F)
      (fun W => Category.id_comp _) n
  have h₂ (n : ℕ) : (cohomologyAt n).map (representedBy.map (algebraCochains.map (g ≫ f))) = 𝟙 _ :=
    shift_cohomology β (F := i ⋙ F)
      (Functor.whiskerLeft i (Functor.whiskerRight α F) ≫ 𝟙 (i ⋙ F))
      (fun W => (Category.comp_id _).trans (congrArg F.map (h W))) n
  refine quasiIso_of_cohomology _ fun n => ⟨((cohomologyAt n).map
    (representedBy.map (algebraCochains.map g))), ?_, ?_⟩
  · simpa only [CategoryTheory.Functor.map_comp] using h₁ n
  · simpa only [CategoryTheory.Functor.map_comp] using h₂ n

end Masullo.PartII.Chapter2.AffineCup
