module

public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Pushforward
import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Cartesian
import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Identity
import Mathlib.AlgebraicGeometry.Cover.Directed

/-! Complete III.4.2.3.4, p. 318. Descent of bounded lifts. -/

public section

noncomputable section

namespace Masullo.ADIII.RamifiedCrisObj

/-! The first precision of a bounded envelope. -/

open NumberField CategoryTheory Limits Opposite AlgebraicGeometry

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)
    {X Y : Over (specB H)}

private theorem ker_zero {R : Type} [CommRing R] [Algebra (𝓞 H) R]
    {J : Ideal R} (γ : RamifiedDividedPowers M J) (h : γ.factorialFiltration 1 = ⊥) :
    J = ⊥ := by
  rw [RamifiedDividedPowers.factorialFiltration, scalarFactorial_one, map_one,
    Ideal.span_singleton_one, Ideal.top_mul] at h
  refine bot_unique (fun x hx ↦ ?_)
  rw [← h]
  apply Ideal.subset_span
  exact ⟨1, fun _ ↦ x, fun _ ↦ 1, fun _ ↦ hx,
    by rw [Fin.sum_univ_one], by rw [Fin.prod_univ_one, γ.dpow_one hx]⟩

/-- At factorial bound one, the closed immersion is an isomorphism. -/
theorem isIso_of_first_bound (Z : RamifiedCrisObj M X)
    (h : ∀ V : Z.T.left.Opens,
      letI : Algebra (𝓞 H) Γ(Z.T.left, V) := (overSpecBAlgMap V).toAlgebra
      (Z.dpow V).factorialFiltration (0+1) = ⊥) : IsIso Z.i := by
  have := Z.isClosed
  apply IsClosedImmersion.isIso_iff_ker_eq_bot.mpr
  apply Scheme.IdealSheafData.ext
  funext V
  let : Algebra (𝓞 H) Γ(Z.T.left, V.val) := (overSpecBAlgMap V.val).toAlgebra
  rw [Scheme.Hom.ker_apply]
  exact ker_zero M (Z.dpow V.val) (h V.val)

/-- For a closed immersion the first level represents the lifting problem
by the identity thickening of the closed part. -/
theorem first_bound_lift (j : X ⟶ Y) [IsClosedImmersion j.left] (Z : RamifiedCrisObj M X)
    (h : ∀ V : Z.T.left.Opens,
      letI : Algebra (𝓞 H) Γ(Z.T.left, V) := (overSpecBAlgMap V).toAlgebra
      (Z.dpow V).factorialFiltration (0+1) = ⊥)
    (v : Z.T ⟶ Y) (hv : Z.i ≫ v.left = Z.U.hom ≫ j.left) :
    ∃! f : Z ⟶ trivialRamifiedCrisObj M X, f.t ≫ j = v := by
  have := isIso_of_first_bound M Z h
  let t : Z.T ⟶ X := Over.homMk (inv Z.i ≫ Z.U.hom)
    (by rw [Category.assoc, ← Z.overBase, IsIso.inv_hom_id_assoc])
  have ht : Z.i ≫ t.left = Z.U.hom := IsIso.hom_inv_id_assoc _ _
  let f := RamifiedCrisCrystal.homToIdentity M Z t ht
  have hf : f.t ≫ j = v := by
    rw [show f.t = t from RamifiedCrisCrystal.homToIdentity_t M Z t ht]
    exact Over.OverMorphism.ext (by
      change (inv Z.i ≫ Z.U.hom) ≫ j.left = v.left
      rw [Category.assoc, ← hv, IsIso.inv_hom_id_assoc])
  refine ⟨f,hf,fun b hb ↦ ?_⟩
  have he : b.t.left = f.t.left :=
    (cancel_mono j.left).mp (congrArg (fun k ↦ Over.Hom.left k) (hb.trans hf.symm))
  apply RamifiedCrisHom.ext _ (Over.OverMorphism.ext he)
  apply MorphismProperty.Over.Hom.ext
  exact (cancel_mono (𝟙 X.left)).mp (b.comm.symm.trans ((congrArg (Z.i ≫ ·) he).trans f.comm))

end Masullo.ADIII.RamifiedCrisObj

namespace Masullo.ADIII.RamifiedCrisObj

open NumberField CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
    {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
    {X Y : Over (specB H)}

section Gluing

@[instance_reducible]
private def glueAlgebra (T : Over (specB H)) (V : T.left.Opens) :
    Algebra (𝓞 H) Γ(T.left, V) := (overSpecBAlgMap V).toAlgebra

attribute [local instance] glueAlgebra

variable {Z A : RamifiedCrisObj M X}

private theorem dp_app (f : Z ⟶ A) (t : Z.T.left ⟶ A.T.left) (ht : t = f.t.left)
    (V : A.T.left.Opens) (n : ℕ) (x : Γ(A.T.left, V)) (hx : x ∈ RingHom.ker (A.i.app V).hom) :
    t.app V ((A.dpow V).dpow n x) = (Z.dpow (t ⁻¹ᵁ V)).dpow n (t.app V x) := by
  subst t
  have h := (f.dp_compat V).2 n x hx
  change (overSpecBAlgHom f.t V).toRingHom _ =
    (Z.dpow _).dpow n ((overSpecBAlgHom f.t V).toRingHom x) at h
  rw [overSpecBAlgHom_toRingHom] at h
  exact h

private theorem dp_local (t : Z.T ⟶ A.T) (u : Z.U ⟶ A.U)
    (h : Z.i ≫ t.left = u.left ≫ A.i)
    (hloc : ∀ z : Z.T.left, ∃ (D : RamifiedCrisObj M X) (a : D ⟶ Z) (f : D ⟶ A),
      IsOpenImmersion a.t.left ∧ z ∈ Set.range a.t.left.base ∧ a.t.left ≫ t.left = f.t.left)
    (V : A.T.left.Opens) :
    letI : Algebra (𝓞 H) Γ(A.T.left, V) := (overSpecBAlgMap V).toAlgebra
    letI : Algebra (𝓞 H) Γ(Z.T.left, t.left ⁻¹ᵁ V) := (overSpecBAlgMap _).toAlgebra
    (A.dpow V).IsDPMorphism (Z.dpow (t.left ⁻¹ᵁ V)) (overSpecBAlgHom t V) := by
  have hmem (x : Γ(A.T.left, V)) (hx : x ∈ RingHom.ker (A.i.app V).hom) :
      t.left.app V x ∈ RingHom.ker (Z.i.app (t.left ⁻¹ᵁ V)).hom := by
    change (Z.i ≫ t.left).app V x = 0
    rw [h]
    change u.left.app _ (A.i.app V x) = 0
    rw [show A.i.app V x = 0 from hx, map_zero]
  refine ⟨Ideal.map_le_iff_le_comap.mpr ?_, ?_⟩
  · rw [overSpecBAlgHom_toRingHom]
    exact fun {x} hx ↦ hmem x hx
  intro n x hx
  change (overSpecBAlgHom t V).toRingHom _ =
    (Z.dpow _).dpow n ((overSpecBAlgHom t V).toRingHom x)
  rw [overSpecBAlgHom_toRingHom]
  apply TopCat.Presheaf.IsSheaf.section_ext Z.T.left.sheaf.property
  intro z hz
  obtain ⟨D, a, f, ha, hz', hf⟩ := hloc z
  let W := t.left ⁻¹ᵁ V
  let U := W ⊓ a.t.left.opensRange
  have hu : U ≤ W := inf_le_left
  refine ⟨U, hu, ⟨hz, hz'⟩, ?_⟩
  have : IsIso (a.t.left.app U) := a.t.left.isIso_app U inf_le_right
  apply (ConcreteCategory.bijective_of_isIso (a.t.left.app U)).1
  have eq : a.t.left.app W (t.left.app V ((A.dpow V).dpow n x)) =
      a.t.left.app W ((Z.dpow W).dpow n (t.left.app V x)) :=
    (dp_app f _ hf V n x hx).trans (dp_app a _ rfl W n _ (hmem x hx)).symm
  have hn (y : Γ(Z.T.left, W)) :
      a.t.left.app U (Z.T.left.presheaf.map (homOfLE hu).op y) =
        D.T.left.presheaf.map ((Opens.map a.t.left.base).map (homOfLE hu)).op
          (a.t.left.app W y) :=
    ConcreteCategory.congr_hom (a.t.left.naturality (homOfLE hu).op) y
  exact (hn _).trans ((congrArg _ eq).trans (hn _).symm)

private theorem local_factor {D B : RamifiedCrisObj M X} (a : D ⟶ Z) (b : B ⟶ Z)
    (hb : IsRamifiedCrisEtaleArrow M b) (m : D.T.left ⟶ B.T.left)
    (hm : m ≫ b.t.left = a.t.left) :
    ∃ l : D ⟶ B, l ≫ b = a := by
  let k := hb.2.lift (D.i ≫ m) a.u.left (by rw [Category.assoc, hm, a.comm])
  have hk : k ≫ b.u.left = a.u.left := hb.2.lift_snd ..
  let u : D.U ⟶ B.U := MorphismProperty.Over.homMk k
    (by
      have hb : b.u.left ≫ Z.U.hom = B.U.hom := b.u.w
      rw [← hb, ← Category.assoc, hk]
      exact a.u.w)
  obtain ⟨l, hl, _⟩ := cartesian_lift_unique b hb a u (MorphismProperty.Over.Hom.ext hk)
  exact ⟨l, hl.1⟩

private theorem local_comm (u : Z.U ⟶ A.U) (hu : ∀ {U} (a b : U ⟶ A.U), a = b)
    (t : Z.T.left ⟶ A.T.left) (𝒰 : Z.T.left.OpenCover)
    (hloc : ∀ i : 𝒰.I₀, ∃ (D : RamifiedCrisObj M X) (a : D ⟶ Z) (f : D ⟶ A)
      (e : D.T.left ≅ 𝒰.X i), IsRamifiedCrisEtaleArrow M a ∧
      a.t.left = e.hom ≫ 𝒰.f i ∧ a.t.left ≫ t = f.t.left) :
    Z.i ≫ t = u.left ≫ A.i := by
  apply Scheme.Cover.hom_ext (𝒰.pullback₁ Z.i)
  intro i
  obtain ⟨D,a,f,e,ha,he,hf⟩ := hloc i
  let k := pullback.fst Z.i (𝒰.f i)
  let m := pullback.snd Z.i (𝒰.f i) ≫ e.inv
  have hm : m ≫ a.t.left = k ≫ Z.i := by
    rw [he]
    exact (Category.assoc _ _ _).trans ((congrArg (pullback.snd Z.i (𝒰.f i) ≫ ·)
      (e.inv_hom_id_assoc (𝒰.f i))).trans pullback.condition.symm)
  let p := ha.2.lift m k hm
  have hp : p ≫ D.i = m := ha.2.lift_fst ..
  have hp' : p ≫ a.u.left = k := ha.2.lift_snd ..
  have hfu : a.u.left ≫ u.left = f.u.left :=
    congrArg (fun v : D.U ⟶ A.U ↦ v.left) (hu (a.u ≫ u) f.u)
  change k ≫ Z.i ≫ t = k ≫ u.left ≫ A.i
  rw [← Category.assoc, ← hm, Category.assoc, hf, ← hp, Category.assoc,
    f.comm, ← hfu, ← Category.assoc, ← Category.assoc, hp', Category.assoc]

private theorem glue_lifts (q : A.T ⟶ Y) (v : Z.T ⟶ Y)
    (u : Z.U ⟶ A.U) (hu : ∀ {U} (a b : U ⟶ A.U), a = b)
    (𝒰 : Z.T.left.OpenCover) [Category* 𝒰.I₀] [𝒰.LocallyDirected]
    (hloc : ∀ (i : 𝒰.I₀) (D : RamifiedCrisObj M X) (a : D ⟶ Z) (e : D.T.left ≅ 𝒰.X i),
      IsRamifiedCrisEtaleArrow M a → a.t.left = e.hom ≫ 𝒰.f i →
      ∃! f : D ⟶ A, f.t ≫ q = a.t ≫ v) :
    ∃! f : Z ⟶ A, f.t ≫ q = v := by
  choose D a e ha he using fun i ↦ Z.exists_etale_lift (𝒰.f i)
  choose f hf huniq using fun i ↦ hloc i (D i) (a i) (e i) (ha i) (he i)
  let g (i) := (e i).inv ≫ (f i).t.left
  have hg {i j} (b : i ⟶ j) : 𝒰.trans b ≫ g j = g i := by
    let m := (e i).hom ≫ 𝒰.trans b ≫ (e j).inv
    have hm : m ≫ (a j).t.left = (a i).t.left := by
      simp only [m, he, Category.assoc, Iso.inv_hom_id_assoc, 𝒰.trans_map]
    obtain ⟨l, hl⟩ := local_factor (a i) (a j) (ha j) m hm
    have htl : l.t.left ≫ (a j).t.left = (a i).t.left :=
      congrArg (fun k : D i ⟶ Z ↦ k.t.left) hl
    have : IsOpenImmersion (a j).t.left := by rw [he]; infer_instance
    have hml := (cancel_mono (a j).t.left).mp (htl.trans hm.symm)
    have hlf : l ≫ f j = f i := by
      apply huniq
      change (l.t ≫ (f j).t) ≫ q = _
      rw [Category.assoc, hf, ← Category.assoc]
      exact congrArg (fun k : D i ⟶ Z ↦ k.t ≫ v) hl
    have ht : l.t.left ≫ (f j).t.left = (f i).t.left :=
      congrArg (fun k : D i ⟶ A ↦ k.t.left) hlf
    apply (cancel_epi (e i).hom).mp
    rw [hml] at ht
    simpa only [m, g, Category.assoc, Iso.hom_inv_id_assoc] using ht
  let p := 𝒰.glueMorphismsOfLocallyDirected g hg
  have hp (i) : (a i).t.left ≫ p = (f i).t.left := by
    rw [he, Category.assoc, show 𝒰.f i ≫ p = g i from 𝒰.map_glueMorphismsOfLocallyDirected g hg i]
    exact Iso.hom_inv_id_assoc _ _
  have ext {B : Scheme.{0}} (p₁ p₂ : Z.T.left ⟶ B)
      (h : ∀ i, (a i).t.left ≫ p₁ = (a i).t.left ≫ p₂) : p₁ = p₂ := by
    refine 𝒰.hom_ext _ _ (fun i ↦ (cancel_epi (e i).hom).mp ?_)
    rw [← Category.assoc, ← Category.assoc, ← he, h]
  have hv : p ≫ q.left = v.left := by
    apply ext
    intro i
    rw [← Category.assoc, hp]
    exact congrArg (fun k ↦ Over.Hom.left k) (hf i)
  let t : Z.T ⟶ A.T := Over.homMk p (by rw [← Over.w q, ← Category.assoc, hv, Over.w])
  have h := local_comm u hu p 𝒰 (fun i ↦ ⟨_, a i, f i, e i, ha i, he i, hp i⟩)
  have h₁ (z : Z.T.left) : ∃ (D : RamifiedCrisObj M X) (a : D ⟶ Z) (f : D ⟶ A),
      IsOpenImmersion a.t.left ∧ z ∈ Set.range a.t.left.base ∧ a.t.left ≫ t.left = f.t.left := by
    let i := 𝒰.idx z
    obtain ⟨w,hw⟩ := 𝒰.covers z
    refine ⟨D i,a i,f i,by rw [he]; infer_instance, ?_,hp i⟩
    rw [he]
    obtain ⟨x,hx⟩ := (e i).hom.surjective w
    exact ⟨x, (congrArg (𝒰.f i) hx).trans hw⟩
  refine ⟨⟨u,t,h,dp_local t u h h₁⟩, Over.OverMorphism.ext hv, fun k hk ↦ ?_⟩
  apply RamifiedCrisHom.ext (hu _ _)
  apply Over.OverMorphism.ext
  apply ext
  intro i
  have hki := huniq i (a i ≫ k) (by
    change ((a i).t ≫ k.t) ≫ q = _
    rw [Category.assoc, hk])
  exact (congrArg (fun l : D i ⟶ A ↦ l.t.left) hki).trans (hp i).symm

private theorem over_comp (j : X ⟶ Y) (v : Z.T ⟶ Y)
    (hv : Z.i ≫ v.left = Z.U.hom ≫ j.left) {D : RamifiedCrisObj M X} (a : D ⟶ Z) :
    D.i ≫ (a.t ≫ v).left = D.U.hom ≫ j.left := by
  rw [Over.comp_left, ← Category.assoc, a.comm, Category.assoc, hv, ← Category.assoc]
  exact congrArg (· ≫ j.left) a.u.w

/-- Paper: Complete III.4.2.3.4, p. 318. To test the representing
property at a fixed bound it suffices to test affine thickenings whose
given map factors through an affine open of the ambient scheme. -/
theorem universal_of_affine_tests (j : X ⟶ Y) (r : ℕ)
    (e : A.U ≅ MorphismProperty.Over.mk ⊤ (𝟙 X.left) inferInstance)
    (q : A.T ⟶ Y)
    (h : ∀ (D : RamifiedCrisObj M X), IsAffine D.T.left →
      (∀ V : D.T.left.Opens,
        letI : Algebra (𝓞 H) Γ(D.T.left, V) := (overSpecBAlgMap V).toAlgebra
        (D.dpow V).factorialFiltration (r+1) = ⊥) →
      ∀ (w : D.T ⟶ Y), D.i ≫ w.left = D.U.hom ≫ j.left →
      ∀ U : Y.left.affineOpens, (⊤ : D.T.left.Opens) ≤ w.left ⁻¹ᵁ U.val →
        ∃! f : D ⟶ A, f.t ≫ q = w)
    (Z : RamifiedCrisObj M X)
    (hz : ∀ V : Z.T.left.Opens,
      letI : Algebra (𝓞 H) Γ(Z.T.left, V) := (overSpecBAlgMap V).toAlgebra
      (Z.dpow V).factorialFiltration (r+1) = ⊥)
    (v : Z.T ⟶ Y) (hv : Z.i ≫ v.left = Z.U.hom ≫ j.left) :
    ∃! f : Z ⟶ A, f.t ≫ q = v := by
  let u (D : RamifiedCrisObj M X) : D.U ⟶ A.U :=
    (show D.U ⟶ MorphismProperty.Over.mk ⊤ (𝟙 X.left) inferInstance from
      MorphismProperty.Over.homMk D.U.hom (Category.comp_id _)) ≫ e.inv
  have hu {U} (a b : U ⟶ A.U) : a = b := by
    let L : X.left.Etale := MorphismProperty.Over.mk ⊤ (𝟙 X.left) inferInstance
    let e : A.U ≅ L := e
    apply (cancel_mono e.hom).mp
    apply MorphismProperty.Over.Hom.ext
    have hb : (b ≫ e.hom).left ≫ 𝟙 X.left = U.hom := (b ≫ e.hom).w
    have ha : (a ≫ e.hom).left ≫ 𝟙 X.left = U.hom := (a ≫ e.hom).w
    erw [Category.comp_id] at ha hb
    exact ha.trans hb.symm
  let 𝒰 : Z.T.left.OpenCover := Y.left.directedAffineCover.pullback₁ v.left
  refine glue_lifts q v (u Z) hu 𝒰 ?_
  intro i B b eb hb he
  have := hb.1
  have hB := bound_of_flat_cartesian M b hb.2 r hz
  have hvB := over_comp j v hv b
  let U : Y.left.affineOpens := i
  have hw (z : B.T.left) : (b.t ≫ v).left z ∈ U.val := by
    have heq : b.t.left ≫ v.left = (eb.hom ≫ pullback.snd v.left U.val.ι) ≫ U.val.ι := by
      erw [he, Category.assoc, Category.assoc]
      exact congrArg (eb.hom ≫ ·) (pullback.condition (f := v.left) (g := U.val.ι))
    change (b.t.left ≫ v.left) z ∈ U.val
    rw [heq]
    exact ((eb.hom ≫ pullback.snd v.left U.val.ι) z).property
  refine glue_lifts q (b.t ≫ v) (u B) hu B.T.left.directedAffineCover ?_
  intro k D a ea ha _
  have := ha.1
  have hk : IsAffine (B.T.left.directedAffineCover.X k) :=
    (show B.T.left.affineOpens from k).property
  refine h D (IsAffine.of_isIso ea.hom) (bound_of_flat_cartesian M a ha.2 r hB) _
    (over_comp j _ hvB a) U ?_
  exact fun z _ ↦ hw (a.t.left z)

end Gluing

end Masullo.ADIII.RamifiedCrisObj
