module

public import Masullo.Foundations.ChartSite.Basic
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# The topology of the site of étale charts

A sieve on `(i, W)` covers if its members with the index `i` fixed are jointly surjective onto `W`.
These coverings are stable under pullback, and a presheaf is a sheaf as soon as its restriction to
the small affine étale site of every `T_i` is one. Generic form of Complete, Part II,
Definition II.2.1.1.1, p. 158.
-/

public section
noncomputable section

namespace Masullo.Foundations.ChartSite

open AlgebraicGeometry CategoryTheory Opposite

universe u v

variable {A : Type u} [CommRing A] {I : Type v} [Category.{u} I]
variable (D : I ⥤ CommAlgCat.{u} A)

namespace EtaleChart

variable {D}

/-- A map `W' → W` over `T_i` as a map of the site with fixed index. -/
@[expose] def vertical (Y : EtaleChart D) {W : (chartScheme D Y.index).AffineEtale}
    (g : W ⟶ Y.W) : (⟨Y.index, W⟩ : EtaleChart D) ⟶ Y :=
  ⟨𝟙 _, g.left.unop, etale_w g⟩

/-- The map of affine schemes underlying a map of the site. -/
@[expose] def points {Y' Y : EtaleChart D} (g : Y' ⟶ Y) :
    Spec Y'.W.left.unop ⟶ Spec Y.W.left.unop := Spec.map g.pullback

/-- A map of affine étale `T`-schemes commutes with the structure maps to `T`. -/
theorem affineEtale_w {T : Scheme.{u}} {W W' : T.AffineEtale} (g : W' ⟶ W) :
    Spec.map g.left.unop ≫ W.hom = W'.hom := by simpa using g.w

private def csite_affineHom {T : Scheme.{u}} {W W' : T.AffineEtale} (r : W.left.unop ⟶ W'.left.unop)
    (h : Spec.map r ≫ W.hom = W'.hom) : W' ⟶ W :=
  MorphismProperty.CostructuredArrow.homMk r.op trivial h

private theorem csite_etale_of_hom {T : Scheme.{u}} {W W' : T.AffineEtale} (g : W' ⟶ W) :
    Etale (Spec.map g.left.unop) := by
  have : Etale W.hom := W.prop
  have : Etale (Spec.map g.left.unop ≫ W.hom) := by
    rw [affineEtale_w]
    exact W'.prop
  exact Etale.of_comp _ W.hom

/-- Paper: Complete Definition II.2.1.1.1, p. 158. Étale maps are stable under base change: an
étale `v : W → W₀` over `T_i` has a pullback along every map of the site into `(i, W₀)`, and it is
the fibre product of schemes. -/
theorem exists_isPullback {Y' Y : EtaleChart D} (g : Y' ⟶ Y)
    {W : (chartScheme D Y.index).AffineEtale} (v : W ⟶ Y.W) :
    ∃ (W' : (chartScheme D Y'.index).AffineEtale) (v' : W' ⟶ Y'.W)
      (g' : (⟨Y'.index, W'⟩ : EtaleChart D) ⟶ ⟨Y.index, W⟩),
      IsPullback g' (Y'.vertical v') (Y.vertical v) g ∧
      IsPullback (points g') (Spec.map v'.left.unop) (Spec.map v.left.unop) (points g) := by
  have hp := IsPushout.of_hasPushout v.left.unop g.pullback
  have hq := isPullback_SpecMap_of_isPushout _ _ _ _ hp
  have he : Etale (Spec.map (Limits.pushout.inr v.left.unop g.pullback)) :=
    have := csite_etale_of_hom v
    MorphismProperty.of_isPullback (P := @Etale) hq this
  have : Etale Y'.W.hom := Y'.W.prop
  have : Etale (Spec.map (Limits.pushout.inr v.left.unop g.pullback) ≫ Y'.W.hom) := inferInstance
  let W' : (chartScheme D Y'.index).AffineEtale :=
    .mk (Spec.map (Limits.pushout.inr v.left.unop g.pullback) ≫ Y'.W.hom)
  let v' : W' ⟶ Y'.W := csite_affineHom (Limits.pushout.inr v.left.unop g.pullback) rfl
  have hw : Spec.map (Limits.pushout.inl v.left.unop g.pullback) ≫ W.hom =
      W'.hom ≫ chartSchemeMap D g.indices := by
    change _ = (Spec.map (Limits.pushout.inr v.left.unop g.pullback) ≫ Y'.W.hom) ≫ _
    rw [Category.assoc, ← g.w, ← affineEtale_w v]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Y.W.hom) hq.w).trans
      (Category.assoc _ _ _))
  let g' : (⟨Y'.index, W'⟩ : EtaleChart D) ⟶ ⟨Y.index, W⟩ := ⟨g.indices, _, hw⟩
  refine ⟨W', v', g', ?_, hq⟩
  have hc : g' ≫ Y.vertical v = Y'.vertical v' ≫ g :=
    Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm) hp.w
  refine IsPullback.of_isLimit' ⟨hc⟩ (Limits.PullbackCone.IsLimit.mk _ (fun s => ?_) ?_ ?_ ?_)
  · have h1 : v.left.unop ≫ s.fst.pullback = g.pullback ≫ s.snd.pullback :=
      congrArg Hom.pullback s.condition
    refine ⟨s.snd.indices, Limits.pushout.desc s.fst.pullback s.snd.pullback h1, ?_⟩
    change Spec.map _ ≫ Spec.map (Limits.pushout.inr v.left.unop g.pullback) ≫ Y'.W.hom = _
    rw [← Category.assoc, ← Spec.map_comp, Limits.pushout.inr_desc]
    exact s.snd.w
  · intro s
    refine Hom.ext ?_ (Limits.pushout.inl_desc _ _ _)
    exact ((Category.id_comp _).symm.trans (congrArg Hom.indices s.condition)).symm
  · intro s
    exact Hom.ext (Category.id_comp _) (Limits.pushout.inr_desc _ _ _)
  · intro s m h1 h2
    refine Hom.ext ((Category.id_comp _).symm.trans (congrArg Hom.indices h2)) ?_
    exact Limits.pushout.hom_ext
      ((congrArg Hom.pullback h1).trans (Limits.pushout.inl_desc _ _ _).symm)
      ((congrArg Hom.pullback h2).trans (Limits.pushout.inr_desc _ _ _).symm)

/-- Paper: Complete Definition II.2.1.1.1, p. 158. A sieve on `(i, W)` is covering if its members
with fixed index `i` are jointly surjective onto `W`. -/
@[expose] def Covers (Y : EtaleChart D) (S : Sieve Y) : Prop :=
  ∀ x : Spec Y.W.left.unop, ∃ (W : (chartScheme D Y.index).AffineEtale) (v : W ⟶ Y.W),
    S (Y.vertical v) ∧ x ∈ Set.range (Spec.map v.left.unop)

/-- Paper: Complete Definition II.2.1.1.1, p. 158. "Such coverings pull back to coverings
since étale maps are stable under base change." -/
theorem Covers.pullback {Y' Y : EtaleChart D} {S : Sieve Y} (hS : Covers Y S) (g : Y' ⟶ Y) :
    Covers Y' (S.pullback g) := by
  intro x
  obtain ⟨W, v, hv, y, hy⟩ := hS (points g x)
  obtain ⟨W', v', g', hp, hq⟩ := exists_isPullback g v
  obtain ⟨z, -, hz⟩ : ∃ z, points g' z = y ∧ Spec.map v'.left.unop z = x := by
    obtain ⟨z, h1, h2⟩ := Scheme.Pullback.exists_preimage_pullback y x hy
    refine ⟨hq.isoPullback.inv z, ?_, ?_⟩
    · rw [← h1, ← Scheme.Hom.comp_apply, hq.isoPullback_inv_fst]
    · rw [← h2, ← Scheme.Hom.comp_apply, hq.isoPullback_inv_snd]
  refine ⟨W', v', ?_, z, hz⟩
  change S (Y'.vertical v' ≫ g)
  rw [← hp.w]
  exact S.downward_closed hv g'

/-- Maps with fixed index compose as maps over `T_i`. -/
theorem vertical_comp (Y : EtaleChart D) {W W' : (chartScheme D Y.index).AffineEtale}
    (v : W ⟶ Y.W) (v' : W' ⟶ W) :
    (⟨Y.index, W⟩ : EtaleChart D).vertical v' ≫ Y.vertical v = Y.vertical (v' ≫ v) :=
  Hom.ext (Category.comp_id _) rfl

variable (D) in
/-- Paper: Complete Definition II.2.1.1.1, p. 158. The topology of
the site, generated by the jointly surjective étale families over `W` with fixed `i`. -/
@[expose] def topology : GrothendieckTopology (EtaleChart D) where
  sieves Y := {S | Covers Y S}
  top_mem' Y x := ⟨Y.W, 𝟙 _, trivial, x, congrArg (fun t => t.base x) (Spec.map_id _)⟩
  pullback_stable' _ _ _ g hS := hS.pullback g
  transitive' Y S hS R hR x := by
    obtain ⟨W, v, hv, y, rfl⟩ := hS x
    obtain ⟨W', v', hv', z, rfl⟩ := hR hv y
    refine ⟨W', v' ≫ v, ?_, z, ?_⟩
    · rw [← vertical_comp]
      exact hv'
    · exact congrArg (fun t => t.base z) (Spec.map_comp v.left.unop v'.left.unop)

/-- Characterizing lemma for `EtaleChart.topology`. -/
theorem mem_topology (Y : EtaleChart D) (S : Sieve Y) :
    S ∈ topology D Y ↔ Covers Y S := Iff.rfl

/-- A sieve of the small affine étale site is covering exactly when it is jointly surjective. -/
theorem mem_affineEtale_topology {T : Scheme.{u}} (W : T.AffineEtale) (S : Sieve W) :
    S ∈ Scheme.AffineEtale.topology T W ↔ ∀ x : Spec W.left.unop,
      ∃ (V : T.AffineEtale) (v : V ⟶ W), S v ∧ x ∈ Set.range (Spec.map v.left.unop) := by
  rw [← Functor.functorPushforward_mem_iff (J := Scheme.AffineEtale.topology T)
    (K := T.smallEtaleTopology) (G := Scheme.AffineEtale.Spec T)]
  let R := S.functorPushforward (Scheme.AffineEtale.Spec T)
  have hR : Sieve.ofArrows
      (fun i : Σ Y : T.Etale, {g : Y ⟶ (Scheme.AffineEtale.Spec T).obj W // R g} ↦ i.1)
      (fun i ↦ i.2.1) = R := by
    ext Y g
    rw [Sieve.mem_ofArrows_iff]
    exact ⟨fun ⟨i, a, h⟩ => h ▸ R.downward_closed i.2.2 a,
      fun hg => ⟨⟨Y, g, hg⟩, 𝟙 _, (Category.id_comp _).symm⟩⟩
  change R ∈ _ ↔ _
  rw [← hR, Scheme.ofArrows_mem_smallEtaleTopology_iff, Set.eq_univ_iff_forall]
  refine forall_congr' fun x => ?_
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨⟨Y, g, V, v, a, hv, rfl⟩, y, rfl⟩
    exact ⟨V, v, hv, a.left y, rfl⟩
  · rintro ⟨V, v, hv, y, rfl⟩
    exact ⟨⟨_, (Scheme.AffineEtale.Spec T).map v, Sieve.image_mem_functorPushforward _ _ hv⟩,
      y, rfl⟩

/-- Paper: Complete Definition II.2.1.1.1, p. 158. A sieve on `(i, W)` is covering exactly when its
restriction to fixed index is covering in the small étale site of `T_i`. -/
theorem mem_topology_iff (Y : EtaleChart D) (S : Sieve Y) :
    S ∈ topology D Y ↔
      Sieve.functorPullback (X := Y.W) (atIndex D Y.index) S ∈
        Scheme.AffineEtale.topology _ Y.W := by
  rw [mem_affineEtale_topology]
  exact Iff.rfl

end EtaleChart

section ScalarDescent

private theorem csite_smallEtale_forget_continuous (S : Scheme.{u}) :
    (Scheme.Etale.forget S).IsContinuous S.smallEtaleTopology (Scheme.etaleTopology.over S) := by
  have : RepresentablyFlat (Scheme.Etale.forget S) := flat_of_preservesFiniteLimits _
  apply Functor.isContinuous_iff_coverPreserving.mpr
  let : Category.{u} (MorphismProperty.Over @Etale ⊤ S) :=
    inferInstanceAs (Category S.Etale)
  have : MorphismProperty.IsStableUnderComposition (C := Scheme.{u}) @Etale :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have := Scheme.locallyCoverDense_of_le (P := @Etale) S le_rfl
  have : (MorphismProperty.Over.forget @Etale ⊤ S).Full :=
    inferInstanceAs (Scheme.Etale.forget S).Full
  have : (MorphismProperty.Over.forget @Etale ⊤ S).Faithful :=
    inferInstanceAs (Scheme.Etale.forget S).Faithful
  exact Functor.coverPreserving_restrictedTopology
    (MorphismProperty.Over.forget @Etale ⊤ S) (S.overGrothendieckTopology @Etale)

private theorem csite_ulift_int_ringHom_ext {B : Type u} [CommRing B] (φ ψ : ULift.{u} ℤ →+* B) :
    φ = ψ := by
  refine RingHom.ext fun x => ?_
  obtain ⟨x, rfl⟩ := ULift.ringEquiv.symm.surjective x
  exact RingHom.congr_fun (Subsingleton.elim (φ.comp ULift.ringEquiv.symm.toRingHom)
    (ψ.comp ULift.ringEquiv.symm.toRingHom)) x

private def csite_affineLinePoints (B : CommRingCat.{u}) :
    (Spec B ⟶ Spec (CommRingCat.of (Polynomial (ULift.{u} ℤ)))) ≃ B :=
  Spec.homEquiv.trans
    { toFun := fun f => f.hom Polynomial.X
      invFun := fun a => CommRingCat.ofHom (Polynomial.eval₂RingHom
        ((Int.castRingHom B).comp ULift.ringEquiv.toRingHom) a)
      left_inv := fun _ => CommRingCat.hom_ext
        (Polynomial.ringHom_ext' (csite_ulift_int_ringHom_ext _ _) (Polynomial.eval₂_X _ _))
      right_inv := fun _ => Polynomial.eval₂_X _ _ }

private theorem csite_affineLinePoints_natural {B C : CommRingCat.{u}} (f : B ⟶ C)
    (g : Spec B ⟶ Spec (CommRingCat.of (Polynomial (ULift.{u} ℤ)))) :
    csite_affineLinePoints C (Spec.map f ≫ g) = f (csite_affineLinePoints B g) := by
  change (Spec.preimage (Spec.map f ≫ g)).hom Polynomial.X =
    f.hom ((Spec.preimage g).hom Polynomial.X)
  rw [Spec.preimage_comp, Spec.preimage_map]
  rfl

/-- The rings `Γ(W, O_W)` on the small affine étale site of a scheme. -/
@[expose] def affineEtaleRings (T : Scheme.{u}) : T.AffineEtaleᵒᵖ ⥤ CommRingCat.{u} where
  obj W := W.unop.left.unop
  map g := g.unop.left.unop
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Paper: Complete Definition II.2.1.1.1, p. 158. Étale descent for functions on the affine étale
site of a scheme. -/
theorem affineEtaleRings_isSheaf (T : Scheme.{u}) :
    Presieve.IsSheaf (Scheme.AffineEtale.topology T) (affineEtaleRings T ⋙ forget CommRingCat) := by
  have h : Scheme.etaleTopology.{u} ≤ Scheme.fppfTopology := by
    apply Precoverage.toGrothendieck_mono
    exact Scheme.precoverage_mono (P := @Etale) (Q := @Flat ⊓ @LocallyOfFinitePresentation)
      fun _ _ _ _ => ⟨inferInstance, inferInstance⟩
  have : Scheme.etaleTopology.{u}.Subcanonical := .of_le h
  have := csite_smallEtale_forget_continuous T
  let L := Spec (CommRingCat.of (Polynomial (ULift.{u} ℤ)))
  have hL : Presieve.IsSheaf Scheme.etaleTopology (yoneda.obj L) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  have h₁ := (Over.forget T).op_comp_isSheaf_of_isSheaf_type
    (Scheme.etaleTopology.over T) hL
  have h₂ := (Scheme.Etale.forget T).op_comp_isSheaf_of_isSheaf_type
    T.smallEtaleTopology h₁
  have h₃ := (Scheme.AffineEtale.Spec T).op_comp_isSheaf_of_isSheaf_type
    (Scheme.AffineEtale.topology T) h₂
  refine Presieve.isSheaf_iso _ ?_ h₃
  refine NatIso.ofComponents (fun U => (csite_affineLinePoints U.unop.left.unop).toIso) ?_
  intro U V f
  ext (x : Spec _ ⟶ L)
  exact csite_affineLinePoints_natural f.unop.left.unop x

end ScalarDescent

namespace EtaleChart

variable {D}

/-- Paper: Complete Definition II.2.1.1.1, p. 158. A presheaf of sets on the site is a sheaf if
its restriction to the étale site of every `T_i` is a sheaf. -/
theorem isSheaf_of_atIndex {P : (EtaleChart D)ᵒᵖ ⥤ Type u}
    (h : ∀ i, Presieve.IsSheaf (Scheme.AffineEtale.topology _) ((atIndex D i).op ⋙ P)) :
    Presieve.IsSheaf (topology D) P := by
  intro Y S hS s hs
  have hfib (Z : EtaleChart D) {T : Sieve Z} (hT : Covers Z T) :
      Presieve.IsSheafFor ((atIndex D Z.index).op ⋙ P)
        (Sieve.functorPullback (X := Z.W) (atIndex D Z.index) T).arrows :=
    h Z.index _ ((mem_topology_iff Z T).1 hT)
  obtain ⟨t, ht, hunique⟩ := hfib Y hS
    (s.functorPullback (atIndex D Y.index)) (hs.functorPullback (atIndex D Y.index))
  have hc := hs.to_sieveCompatible
  let R : Sieve Y :=
    { arrows := fun _ g => ∃ hg : S g, P.map g.op t = s g hg
      downward_closed := by
        rintro Z T g ⟨hg, ha⟩ l
        exact ⟨S.downward_closed hg l, by
          calc
            P.map (l ≫ g).op t = P.map l.op (P.map g.op t) := by
              rw [op_comp, P.map_comp]
              rfl
            _ = P.map l.op (s g hg) := congrArg (fun x => P.map l.op x) ha
            _ = _ := (hc g l hg).symm⟩ }
  have hR : Covers Y R := by
    intro x
    obtain ⟨W, v, hv, hx⟩ := hS x
    exact ⟨W, v, ⟨hv, ht v hv⟩, hx⟩
  refine ⟨t, ?_, fun b hb => hunique b fun V l hl => hb ((atIndex D Y.index).map l) hl⟩
  intro Z g hg
  apply (hfib Z (hR.pullback g)).isSeparatedFor.ext
  intro U l hl
  let j := Z.vertical l
  obtain ⟨hgj, he⟩ : R (j ≫ g) := hl
  have he' := he.trans (hc g j hg)
  rw [op_comp, P.map_comp] at he'
  exact he'

end EtaleChart

end Masullo.Foundations.ChartSite
