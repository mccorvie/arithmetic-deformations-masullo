module
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_BaseChange
public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_SupportedDescent
import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_OSupport_Detect_Imports

/-!
# Detecting invariance of cohomology with support

Paper: Complete Theorem I.3.5.3.2, p. 103. Assume that étale cochains with torsion coefficients
satisfy descent for valuation covers. Then every map of rings which is an isomorphism modulo
all powers of `p` induces an isomorphism on cohomology with support in the special fibre. The
proof tests the comparison on absolutely integrally closed valuation rings.
-/

noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.Support
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Masullo.ADIV.Interpolation.NearbyCycles.Descent ArcSupport
universe u

section Pairs
variable {F : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ}

/-- The value of a functor on any ring presented as a product of two rings. -/
private theorem pairs_general (hF : Pairs F) {T T₁ T₂ : CommRingCat.{u}} (a₁ : T ⟶ T₁) (a₂ : T ⟶ T₂)
    (h : Function.Bijective (fun x : T ↦ (a₁.hom x, a₂.hom x))) (n : ℕ) :
    Function.Bijective (fun x ↦ (((F.map a₁).f n).hom x, ((F.map a₂).f n).hom x)) := by
  let e : T ⟶ CommRingCat.of (T₁ × T₂) := CommRingCat.ofHom (a₁.hom.prod a₂.hom)
  have : IsIso e := (ConcreteCategory.isIso_iff_bijective e).mpr h
  have hi : Function.Bijective ((F.map e).f n) :=
    (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  have h₁ := congrArg (fun t ↦ t.f n) (F.map_comp e (CommRingCat.ofHom (RingHom.fst T₁ T₂)))
  have h₂ := congrArg (fun t ↦ t.f n) (F.map_comp e (CommRingCat.ofHom (RingHom.snd T₁ T₂)))
  change Function.Bijective (fun x ↦
    ((F.map (e ≫ CommRingCat.ofHom (RingHom.fst T₁ T₂))).f n x,
     (F.map (e ≫ CommRingCat.ofHom (RingHom.snd T₁ T₂))).f n x))
  simp only [h₁, h₂]
  exact (hF T₁ T₂ n).comp hi

private theorem away_splits (p : ℕ) (hF : Pairs F) : Pairs (away p ⋙ F) := by
  intro A B _ _ n
  let A' := Localization.Away (p : A)
  let B' := Localization.Away (p : B)
  let f := pair p A B
  have : IsIso f := pair_iso p A B
  have hi : Function.Bijective ((F.map f).f n) :=
    (ConcreteCategory.isIso_iff_bijective _).mp inferInstance
  have fst := congrArg (fun t ↦ t.f n) (F.map_comp f (CommRingCat.ofHom (RingHom.fst A' B')))
  have snd := congrArg (fun t ↦ t.f n) (F.map_comp f (CommRingCat.ofHom (RingHom.snd A' B')))
  change Function.Bijective (fun x ↦
    ((F.map (f ≫ CommRingCat.ofHom (RingHom.fst A' B'))).f n x,
     (F.map (f ≫ CommRingCat.ofHom (RingHom.snd A' B'))).f n x))
  simp only [fst, snd]
  exact (hF A' B' n).comp hi

private theorem nat_apply {F G : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ}
    (f : F ⟶ G) {A B : CommRingCat.{u}} (a : A ⟶ B) (n : ℕ) (x : (F.obj A).X n) :
    (f.app B).f n ((F.map a).f n x) = (G.map a).f n ((f.app A).f n x) :=
  DFunLike.congr_fun (congrArg (fun t ↦ AddCommGrpCat.Hom.hom (t.f n)) (f.naturality a)) x

private theorem kernel_pairs {K F G : CommRingCat.{u} ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ}
    (k : K ⟶ F) (s : F ⟶ G) (w : k ≫ s = 0)
    (hs : (ShortComplex.mk k s w).ShortExact) (hf : Pairs F) (hg : Pairs G) : Pairs K := by
  intro A B _ _ n
  let a := CommRingCat.ofHom (RingHom.fst A B)
  let b := CommRingCat.ofHom (RingHom.snd A B)
  have hshort (R : CommRingCat.{u}) := (hs.map_of_exact ((evaluation _ _).obj R)).map_of_exact
    (HomologicalComplex.eval _ (.up ℕ) n)
  have hi (R : CommRingCat.{u}) : Function.Injective ((k.app R).f n) :=
    (AddCommGrpCat.mono_iff_injective _).mp (hshort R).mono_f
  have hz (R : CommRingCat.{u}) (x : (K.obj R).X n) :
      (s.app R).f n ((k.app R).f n x) = 0 :=
    DFunLike.congr_fun (congrArg (fun t ↦ AddCommGrpCat.Hom.hom ((t.app R).f n)) w) x
  have he (R : CommRingCat.{u}) (x : (F.obj R).X n) (hx : (s.app R).f n x = 0) :
      ∃ y, (k.app R).f n y = x :=
    (ShortComplex.ab_exact_iff _).mp (hshort R).exact _ hx
  constructor
  · intro x y h
    apply hi
    apply (hf A B n).injective
    exact Prod.ext
      ((nat_apply k a n x).symm.trans ((congrArg ((k.app _).f n) (congrArg Prod.fst h)).trans
        (nat_apply k a n y)))
      ((nat_apply k b n x).symm.trans ((congrArg ((k.app _).f n) (congrArg Prod.snd h)).trans
        (nat_apply k b n y)))
  · rintro ⟨x, y⟩
    obtain ⟨u, hu⟩ := (hf A B n).surjective ((k.app _).f n x, (k.app _).f n y)
    have ha : (F.map a).f n u = (k.app _).f n x := congrArg Prod.fst hu
    have hb : (F.map b).f n u = (k.app _).f n y := congrArg Prod.snd hu
    have hu' : (s.app _).f n u = 0 := by
      apply (hg A B n).injective
      apply Prod.ext
      · change (G.map a).f n _ = (G.map a).f n 0
        rw [← nat_apply, ha, hz, map_zero]
      · change (G.map b).f n _ = (G.map b).f n 0
        rw [← nat_apply, hb, hz, map_zero]
    obtain ⟨z, hz'⟩ := he _ u hu'
    exact ⟨z, Prod.ext (hi _ ((nat_apply k a n z).trans (by rw [hz', ha])))
      (hi _ ((nat_apply k b n z).trans (by rw [hz', hb])))⟩

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Étale cochains with support in the special fibre
take a product of two rings to a product, degree by degree. -/
public theorem supported_pairs (p m : ℕ) : Pairs (supported p (etale.{u} m)) :=
  kernel_pairs (kernel.ι (restriction p _)) (restriction p _) (kernel.condition _)
    (supported_exact p _ (etale_epi p m)) (etale_pairs m) (away_splits p (etale_pairs m))

end Pairs

section Detect
variable (p m : ℕ) (B : CommRingCat.{u})

private abbrev under : Under B ⥤ CochainComplex AddCommGrpCat.{u+1} ℕ :=
  Under.forget B ⋙ supported p (etale.{u} m)

private theorem supported_splits (n : ℕ) :
    SplitsPairs (under p m B ⋙ homologyFunctor _ (.up ℕ) n) :=
  fun a₁ a₂ h ↦ homology_pair _ _ (pairs_general (supported_pairs p m) a₁.right a₂.right h) n

private theorem supported_directed [NeZero m] (n : ℕ) :
    DirectedContinuous (under p m B ⋙ homologyFunctor _ (.up ℕ) n) := by
  intro I _ _ _ G c hc
  obtain ⟨hc⟩ := hc
  have : PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget AddCommGrpCat.{u+1}) :=
    preservesFilteredColimitsOfSize_shrink.{u, u+1, u, u+1} _
  have : PreservesColimitsOfShape I (CategoryTheory.forget AddCommGrpCat.{u+1}) :=
    PreservesFilteredColimitsOfSize.preserves_filtered_colimits I
  obtain ⟨h⟩ := supported_continuity ((Under.forget B).mapCocone c) hc p m n
  exact ⟨fun y ↦ Concrete.isColimit_exists_rep _ h y, fun i x y e ↦ by
    obtain ⟨j, g, g', hg⟩ := Concrete.isColimit_exists_of_rep_eq _ h x y e
    obtain rfl := Subsingleton.elim g g'
    exact ⟨j, g, hg⟩⟩

variable {B}

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. Assume descent for valuation covers for the étale
cochains with torsion coefficients. A map of rings which is an isomorphism modulo every power
of `p` induces an isomorphism on cohomology with support in the special fibre. -/
public theorem iso_mod_quasi [NeZero m] (hd : ValuativeUnder.DescentAll (etale.{u} m))
    {B' : CommRingCat.{u}} (f : B ⟶ B') (hf : IsoModPowers p f) :
    QuasiIso ((supported p (etale.{u} m)).map f) := by
  have hs : ValuativeDetection.VDescent (under p m B) :=
    ValuativeUnder.forget B (supported_descentAll p m hd)
  have h := ValuativeDetection.detect (Functor.whiskerRight (toPushChange f) (under p m B))
    (fun A _ _ _ _ b n ↦ local_data A b _ (supported_splits p m B n) (supported_directed p m B n))
    (fun A _ _ _ _ b n ↦ local_data A b _ (splits_push f (supported_splits p m B n))
      (continuous_push f (supported_directed p m B n)))
    (fun V _ _ _ hV b ↦ valuation_test p m (V := CommRingCat.of V) hV
      ((toPushChange f).app (Under.mk b)).right (iso_mod_push hf _))
    hs (ValuativeUnder.base (pushChange f) (toPushChange f) (push_square f) hs)
    (Under.mk (𝟙 B))
  let := f.hom.toAlgebra
  have sq := CommRingCat.isPushout_tensorProduct B B' (Under.mk (𝟙 B) : Under B)
  have : IsIso (CommRingCat.ofHom (algebraMap B (Under.mk (𝟙 B) : Under B))) :=
    inferInstanceAs (IsIso (𝟙 B))
  let l := CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := B) (A := B')
    (B := (Under.mk (𝟙 B) : Under B)))
  have hl : IsIso l := sq.isIso_inl_of_isIso
  have hw : f ≫ l = ((toPushChange f).app (Under.mk (𝟙 B))).right :=
    sq.w.trans (Category.id_comp _)
  have hq : QuasiIso ((supported p (etale.{u} m)).map f ≫ (supported p (etale.{u} m)).map l) := by
    rw [← Functor.map_comp, hw]
    exact h
  exact quasiIso_of_comp_right _ ((supported p (etale.{u} m)).map l)

end Detect
end Masullo.Complete.BettiLattices.FormalGluing.Support
