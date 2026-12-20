module

public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Basic
import StacksFrontier.AlgebraicGeometry.Thickenings.Affine

/-! Complete III.4.2.3.4, pp. 318–319. Images of maps of bounded crystalline thickenings. -/

public section

noncomputable section

namespace Masullo.ADIII.RamifiedCrisObj

open NumberField CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} (M : IntegralModel c)

section Injective

variable {R S : Type} [CommRing R] [CommRing S] [Algebra (𝓞 H) R] [Algebra (𝓞 H) S]
    {I : Ideal R} {J : Ideal S}

/-- Restrict divided powers along an injective map whose image is stable under them. -/
private theorem powers_of_injective (δ : RamifiedDividedPowers M J)
    (a : R →ₐ[𝓞 H] S) (ha : Function.Injective a)
    (hi : ∀ x, x ∈ I ↔ a x ∈ J)
    (hd : ∀ n x, x ∈ I → ∃ y, a y = δ.dpow n (a x)) :
    ∃ γ : RamifiedDividedPowers M I, γ.IsDPMorphism δ a := by
  classical
  have h (n x) : ∃ y, a y = δ.dpow n (a x) := by
    by_cases hx : x ∈ I
    · exact hd n x hx
    · exact ⟨0, (map_zero a).trans (δ.dpow_null (mt (hi x).mpr hx)).symm⟩
  choose d he using h
  refine ⟨{ dpow := d
            dpow_null := fun {n x} hx ↦ ha (by
              rw [he, δ.dpow_null (mt (hi x).mpr hx), map_zero])
            dpow_zero := fun {x} hx ↦ ha (by rw [he, δ.dpow_zero ((hi x).mp hx), map_one])
            dpow_one := fun {x} hx ↦ ha (by rw [he, δ.dpow_one ((hi x).mp hx)])
            dpow_mem := fun {n x} hn hx ↦ (hi _).mpr (by
              rw [he]; exact δ.dpow_mem hn ((hi _).mp hx))
            dpow_mul := fun {n b x} hx ↦ ha (by
              rw [he, map_mul, δ.dpow_mul ((hi _).mp hx), map_mul, map_pow, he])
            mul_dpow := fun {n m x} hx ↦ ha (by
              rw [map_mul, he, he, δ.mul_dpow ((hi _).mp hx), map_mul, a.commutes, he])
            dpow_add := fun {r x y} hx hy ↦ ha (by
              simp only [he, map_add, δ.dpow_add ((hi _).mp hx) ((hi _).mp hy), map_sum,
                map_mul, a.commutes])
            dpow_comp := fun {n m x} hm hx ↦ ha (by
              rw [he, he, δ.dpow_comp hm ((hi _).mp hx), map_mul, a.commutes, he]) },
    Ideal.map_le_iff_le_comap.mpr (fun x hx ↦ (hi x).mp hx), fun n x _ ↦ he n x⟩

private theorem image_factorial_zero_iff {R : Type} [CommRing R] [Algebra (𝓞 H) R]
    {I : Ideal R} (γ : RamifiedDividedPowers M I) (r : ℕ) :
    γ.factorialFiltration r = ⊥ ↔
      ∀ (k : ℕ) (x : Fin k → R) (d : Fin k → ℕ),
        (∀ i, x i ∈ I) → r ≤ ∑ i, d i →
        algebraMap (𝓞 H) R (scalarFactorial M r) * (∏ i, γ.dpow (d i) (x i)) = 0 := by
  rw [RamifiedDividedPowers.factorialFiltration, RamifiedDividedPowers.dpFiltration,
    Ideal.span_mul_span, eq_bot_iff, Ideal.span_le]
  constructor
  · intro h k x d hx hd
    exact Ideal.mem_bot.mp (h ⟨_, rfl, _, ⟨k, x, d, hx, hd, rfl⟩, rfl⟩)
  · rintro h _ ⟨_, rfl, _, ⟨k, x, d, hx, hd, rfl⟩, rfl⟩
    exact Ideal.mem_bot.mpr (h k x d hx hd)

private theorem bound_of_injective (γ : RamifiedDividedPowers M I) (δ : RamifiedDividedPowers M J)
    (a : R →ₐ[𝓞 H] S) (ha : Function.Injective a) (hm : γ.IsDPMorphism δ a)
    (r : ℕ) (h : δ.factorialFiltration r = ⊥) : γ.factorialFiltration r = ⊥ := by
  apply (image_factorial_zero_iff M _ _).mpr
  intro k x d hx hd
  apply ha
  rw [map_mul, map_prod, a.commutes, map_zero]
  have hp (i) := hm.2 (d i) (x i) (hx i)
  simp only [hp]
  exact (image_factorial_zero_iff M _ _).mp h k (a ∘ x) d
    (fun i ↦ hm.1 (Ideal.mem_map_of_mem _ (hx i))) hd

end Injective

section LocalImage

variable {X Y Z : Scheme.{0}}

private theorem app_res (p : X ⟶ Z) {V W : Z.Opens} (h : W ≤ V) (x : Γ(Z, V)) :
    p.app W (Z.presheaf.map (homOfLE h).op x) =
      X.presheaf.map ((Opens.map p.base).map (homOfLE h)).op (p.app V x) :=
  ConcreteCategory.congr_hom (p.naturality (homOfLE h).op) x

private theorem image_injective (f : X ⟶ Y) [QuasiCompact f] (V : f.image.Opens) :
    Function.Injective (f.toImage.app V) := by
  intro x y h
  apply TopCat.Presheaf.IsSheaf.section_ext f.image.sheaf.property
  intro z hz
  obtain ⟨_, ⟨W, hW, rfl⟩, hzW, hWV⟩ := Opens.isBasis_iff_nbhd.mp
    (Y.isBasis_affineOpens.of_isInducing f.imageι.isEmbedding.isInducing) (U := V) hz
  refine ⟨_, hWV, hzW, f.toImage_app_injective ⟨W, hW⟩ ?_⟩
  exact (app_res _ hWV x).trans ((congrArg _ h).trans (app_res _ hWV y).symm)

/-- A section along a schematically dominant map comes from the target if it
does so locally on the target. Injectivity forces compatibility on overlaps. -/
private theorem exists_of_local_image (p : X ⟶ Z) (hp : ∀ V, Function.Injective (p.app V))
    (V : Z.Opens) (s : Γ(X, p ⁻¹ᵁ V))
    (hl : ∀ z ∈ V, ∃ (W : Z.Opens) (h : W ≤ V) (y : Γ(Z, W)), z ∈ W ∧
      p.app W y = X.presheaf.map ((Opens.map p.base).map (homOfLE h)).op s) :
    ∃ y, p.app V y = s := by
  choose U hu y hz hy using fun z : V ↦ hl z.1 z.2
  have hcov : V ≤ iSup U := fun z h ↦ Opens.mem_iSup.mpr ⟨⟨z, h⟩, hz _⟩
  have hres (z : V) {W : Z.Opens} (g : W ⟶ U z) :
      p.app W (Z.presheaf.map g.op (y z)) =
        X.presheaf.map ((Opens.map p.base).map (homOfLE (g.le.trans (hu z)))).op s := by
    refine (app_res p g.le (y z)).trans ?_
    rw [hy, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  have hc : TopCat.Presheaf.IsCompatible Z.presheaf U y := by
    intro i j
    apply hp
    exact (hres i _).trans (hres j _).symm
  obtain ⟨b, hb, _⟩ := Z.sheaf.existsUnique_gluing' U V (fun z ↦ homOfLE (hu z)) hcov y hc
  refine ⟨b, ?_⟩
  apply TopCat.Presheaf.IsSheaf.section_ext X.sheaf.property
  intro x hx
  let z : V := ⟨p x, hx⟩
  refine ⟨p ⁻¹ᵁ U z, ((Opens.map p.base).map (homOfLE (hu z))).le, hz z, ?_⟩
  exact (app_res p (hu z) b).symm.trans ((congrArg (p.app (U z)) (hb z)).trans (hy z))

end LocalImage

section Restriction

@[instance_reducible]
private def imageAlgebra (T : Over (specB H)) (V : T.left.Opens) :
    Algebra (𝓞 H) Γ(T.left, V) := (overSpecBAlgMap V).toAlgebra

attribute [local instance] imageAlgebra

variable {M} {X : Over (specB H)} {A B : RamifiedCrisObj M X}

private theorem over_app {S T : Over (specB H)} (p : S ⟶ T) (V : T.left.Opens)
    (x : Γ(T.left, V)) : overSpecBAlgHom p V x = p.left.app V x :=
  DFunLike.congr_fun (overSpecBAlgHom_toRingHom p V) x

private theorem restrict_app {T : Over (specB H)} {V W : T.left.Opens} (h : W ≤ V)
    (x : Γ(T.left, V)) : overSpecBRestrictAlgHom T h x = T.left.presheaf.map (homOfLE h).op x :=
  DFunLike.congr_fun (overSpecBRestrictAlgHom_toRingHom T h) x

private theorem restrict_powers (A : RamifiedCrisObj M X) {V W : A.T.left.Opens}
    (h : W ≤ V) (n : ℕ) (x : Γ(A.T.left, V)) (hx : x ∈ RingHom.ker (A.i.app V).hom) :
    A.T.left.presheaf.map (homOfLE h).op x ∈ RingHom.ker (A.i.app W).hom ∧
    A.T.left.presheaf.map (homOfLE h).op ((A.dpow V).dpow n x) =
      (A.dpow W).dpow n (A.T.left.presheaf.map (homOfLE h).op x) := by
  rw [← restrict_app h, ← restrict_app h]
  exact ⟨(A.dpow_restrict h).1 (Ideal.mem_map_of_mem _ hx), (A.dpow_restrict h).2 n x hx⟩

private theorem reflects_kernel (f : A ⟶ B) [IsIso f.u.left]
    (g : A.T.left ⟶ B.T.left) (hg : g = f.t.left) (V : B.T.left.Opens)
    (x : Γ(B.T.left, V)) (hx : g.app V x ∈ RingHom.ker (A.i.app (g ⁻¹ᵁ V)).hom) :
    x ∈ RingHom.ker (B.i.app V).hom := by
  have h : (A.i ≫ g).app V x = 0 := hx
  have hw : A.i ≫ g = f.u.left ≫ B.i := hg ▸ f.comm
  have h' : (f.u.left ≫ B.i).app V x = 0 := by
    rw [← hw]
    exact h
  apply (ConcreteCategory.bijective_of_isIso (f.u.left.app (B.i ⁻¹ᵁ V))).1
  exact h'.trans (map_zero _).symm

private theorem map_powers (f : A ⟶ B) (g : A.T.left ⟶ B.T.left) (hg : g = f.t.left)
    (V : B.T.left.Opens) (n : ℕ) (x : Γ(B.T.left, V)) (hx : x ∈ RingHom.ker (B.i.app V).hom) :
    g.app V ((B.dpow V).dpow n x) = (A.dpow (g ⁻¹ᵁ V)).dpow n (g.app V x) := by
  subst g
  rw [← over_app, ← over_app]
  exact (f.dp_compat V).2 n x hx

/-- On preimages of affine opens, lift through the closed immersion.
The isomorphism on the closed parts forces the lift into the defining ideal. -/
private theorem stable_image (f : A ⟶ B) [IsIso f.u.left] {Z : Over (specB H)} (p : A.T ⟶ Z)
    (k : Z.left ⟶ B.T.left) [IsClosedImmersion k] (hk : p.left ≫ k = f.t.left)
    (hp : ∀ V, Function.Injective (p.left.app V)) (V : Z.left.Opens)
    (n : ℕ) (x : Γ(Z.left, V)) (hx : x ∈ RingHom.ker ((A.i ≫ p.left).app V).hom) :
    ∃ y, p.left.app V y = (A.dpow (p.left ⁻¹ᵁ V)).dpow n (p.left.app V x) := by
  apply exists_of_local_image p.left hp
  intro z hz
  obtain ⟨_, ⟨W, hW, rfl⟩, hzW, hWV⟩ := Opens.isBasis_iff_nbhd.mp
    (B.T.left.isBasis_affineOpens.of_isInducing k.isEmbedding.isInducing) (U := V) hz
  obtain ⟨a, ha⟩ := k.app_surjective W hW (Z.left.presheaf.map (homOfLE hWV).op x)
  have hr := restrict_powers A ((Opens.map p.left.base).map (homOfLE hWV)).le n (p.left.app V x) hx
  have he : (p.left ≫ k).app W a = A.T.left.presheaf.map
      ((Opens.map p.left.base).map (homOfLE hWV)).op (p.left.app V x) :=
    (congrArg (p.left.app (k ⁻¹ᵁ W)) ha).trans (app_res p.left hWV x)
  have ha' := reflects_kernel f _ hk W a (he.symm ▸ hr.1)
  refine ⟨_, hWV, k.app W ((B.dpow W).dpow n a), hzW, ?_⟩
  refine (map_powers f _ hk W n a ha').trans ?_
  exact (congrArg ((A.dpow _).dpow n) he).trans hr.2.symm

variable {Z : Over (specB H)} (p : A.T ⟶ Z)

private theorem image_powers (f : A ⟶ B) [IsIso f.u.left] (k : Z.left ⟶ B.T.left)
    [IsClosedImmersion k] (hk : p.left ≫ k = f.t.left)
    (hp : ∀ V, Function.Injective (p.left.app V)) (V : Z.left.Opens) :
    ∃ γ : RamifiedDividedPowers M (RingHom.ker ((A.i ≫ p.left).app V).hom),
      γ.IsDPMorphism (A.dpow (p.left ⁻¹ᵁ V)) (overSpecBAlgHom p V) := by
  apply powers_of_injective
  · simpa only [Function.Injective, over_app] using hp V
  · intro x
    rw [over_app]
    rfl
  · intro n x hx
    simp only [over_app]
    exact stable_image f p k hk hp V n x hx

private theorem image_restrict (hp : ∀ V, Function.Injective (p.left.app V))
    (γ : ∀ V, RamifiedDividedPowers M (RingHom.ker ((A.i ≫ p.left).app V).hom))
    (hγ : ∀ V, (γ V).IsDPMorphism (A.dpow (p.left ⁻¹ᵁ V)) (overSpecBAlgHom p V))
    {V W : Z.left.Opens} (h : W ≤ V) : (γ V).IsDPMorphism (γ W) (overSpecBRestrictAlgHom Z h) := by
  have hs (n : ℕ) (x : Γ(Z.left, V)) (hx : x ∈ RingHom.ker ((A.i ≫ p.left).app V).hom) :=
    restrict_powers A ((Opens.map p.left.base).map (homOfLE h)).le n (p.left.app V x) hx
  have hm (x : Γ(Z.left, V)) (hx : x ∈ RingHom.ker ((A.i ≫ p.left).app V).hom) :
      overSpecBRestrictAlgHom Z h x ∈ RingHom.ker ((A.i ≫ p.left).app W).hom := by
    change p.left.app W (overSpecBRestrictAlgHom Z h x) ∈ RingHom.ker (A.i.app _).hom
    rw [restrict_app, app_res]
    exact (hs 0 x hx).1
  refine ⟨Ideal.map_le_iff_le_comap.mpr hm, fun n x hx ↦ hp W ?_⟩
  have h₁ := (hγ V).2 n x hx
  have h₂ := (hγ W).2 n _ (hm x hx)
  simp only [over_app] at h₁ h₂
  rw [h₂, restrict_app, restrict_app, app_res, app_res, h₁]
  exact (hs n x hx).2

private theorem bounded_factor (f : A ⟶ B) [IsIso f.u.left] (k : Z ⟶ B.T)
    [IsClosedImmersion k.left] (hk : p ≫ k = f.t) (hp : ∀ V, Function.Injective (p.left.app V))
    (r : ℕ) (hr : ∀ V, (A.dpow V).factorialFiltration (r+1) = ⊥) :
    ∃ (I : RamifiedCrisObj M X) (q : A ⟶ I) (u : I.T ⟶ B.T),
      IsIso q.u ∧ IsClosedImmersion u.left ∧ q.t ≫ u = f.t ∧
      ∀ W, (I.dpow W).factorialFiltration (r+1) = ⊥ := by
  have hpk : p.left ≫ k.left = f.t.left := congrArg (fun t ↦ t.left) hk
  choose γ hγ using image_powers p f k.left hpk hp
  have hb (V) : (γ V).factorialFiltration (r+1) = ⊥ :=
    bound_of_injective M _ _ _ (by simpa only [Function.Injective, over_app] using hp V)
      (hγ V) _ (hr _)
  have hc : IsClosedImmersion ((A.i ≫ p.left) ≫ k.left) := by
    rw [Category.assoc, hpk, f.comm]
    have := B.isClosed
    infer_instance
  let I : RamifiedCrisObj M X :=
    { U := A.U
      T := Z
      i := A.i ≫ p.left
      isClosed := IsClosedImmersion.of_comp_isClosedImmersion _ k.left
      overBase := by rw [Category.assoc, Over.w, A.overBase]
      dpow := γ
      dpow_restrict := image_restrict p hp γ hγ
      local_bound := fun x ↦ by
        obtain ⟨V, hV, hx, _⟩ := exists_isAffineOpen_mem_and_subset
          (U := ⊤) (TopologicalSpace.Opens.mem_top x)
        exact ⟨V, hx, hV, ⟨r+1, Nat.succ_pos r⟩, hb V⟩ }
  let q : A ⟶ I :=
    { u := 𝟙 _
      t := p
      comm := (Category.id_comp _).symm
      dp_compat := hγ }
  exact ⟨I, q, k, inferInstanceAs (IsIso (𝟙 A.U)), inferInstance, hk, hb⟩

end Restriction

section AffineTransition

variable {M} {X : Over (specB H)}

/-- The closed chart meets every point of the crystalline thickening. -/
theorem chart_thickening_surjective (T : RamifiedCrisObj M X) : Function.Surjective T.i.base := by
  have : IsClosedImmersion T.i := T.isClosed
  intro x
  obtain ⟨V, hx, hV, r, hr⟩ := T.local_bound x
  let : Algebra (𝓞 H) Γ(T.T.left, V) := (overSpecBAlgMap V).toAlgebra
  have hn := RamifiedDividedPowers.isNil_of_factorialFiltration_eq_bot (T.dpow V) r.val hr
  have hs : x ∈ T.i.ker.support := by
    apply (Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨V, hV⟩) hx).mpr
    rw [Scheme.Hom.ker_apply,
      (Scheme.zeroLocus_eq_univ_iff_subset_nilradical_of_isCompact hV.isCompact _).mpr
        (fun z hz ↦ mem_nilradical.mpr (hn z hz).2)]
    exact Set.mem_univ _
  exact (T.i.support_ker.trans T.i.isClosedEmbedding.isClosed_range.closure_eq).le hs

private theorem thickening_affine (T : RamifiedCrisObj M X) (h : IsAffine T.U.left) :
    IsAffine T.T.left :=
  Stacks.Thickenings.isAffine_of_isThickening (i := T.i) ⟨T.isClosed, chart_thickening_surjective T⟩

private theorem appTop_surjective_of_retract {A I B : RamifiedCrisObj M X}
    (f : A ⟶ B) (q : A ⟶ I) (k : I.T ⟶ B.T) (hk : q.t ≫ k = f.t) [IsAffine B.T.left]
    [IsClosedImmersion k.left] (g : I ⟶ A) (hg : q ≫ g = 𝟙 A) :
    Function.Surjective f.t.left.appTop.hom := by
  have h : q.t.left ≫ g.t.left = 𝟙 A.T.left :=
    congrArg (fun t : A ⟶ A ↦ t.t.left) hg
  intro x
  obtain ⟨y, hy⟩ := (IsClosedImmersion.isAffine_surjective_of_isAffine k.left).2 (g.t.left.appTop x)
  refine ⟨y, ?_⟩
  have he : g.t.left.appTop ≫ q.t.left.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, h, Scheme.Hom.id_appTop]
  rw [← hk, Over.comp_left, Scheme.Hom.comp_appTop]
  exact (congrArg (q.t.left.appTop) hy).trans (ConcreteCategory.congr_hom he x)

private theorem crystalMap_surjective_of_affine (C : RamifiedCrisCrystal M X)
    {T S : RamifiedCrisObj M X} (f : T ⟶ S) (hT : IsAffine T.T.left) (hS : IsAffine S.T.left)
    (hf : Function.Surjective f.t.left.appTop.hom) :
    Function.Surjective (C.sheaf.obj.map f.op) := by
  intro y
  let : Algebra Γ(S.T.left, ⊤) Γ(T.T.left, ⊤) := f.t.left.appTop.hom.toAlgebra
  let : Module Γ(S.T.left, ⊤) (C.sheaf.obj.obj (op S)) := C.modStruct S
  let : Module Γ(T.T.left, ⊤) (C.sheaf.obj.obj (op T)) := C.modStruct T
  let : Module Γ(S.T.left, ⊤) (C.sheaf.obj.obj (op T)) :=
    Module.compHom (C.sheaf.obj.obj (op T)) f.t.left.appTop.hom
  obtain ⟨z, hz⟩ := (C.baseChange_bijective f hT hS).2 y
  rw [← hz]
  clear hz y
  induction z using TensorProduct.inductionOn with
  | tmul a m =>
    obtain ⟨b, hb⟩ := hf a
    refine ⟨b • m, ?_⟩
    change C.sheaf.obj.map f.op (b • m) = a • C.sheaf.obj.map f.op m
    rw [C.map_smul f, hb]
  | add x y hx hy =>
    obtain ⟨x', hx'⟩ := hx
    obtain ⟨y', hy'⟩ := hy
    exact ⟨x' + y', by simp only [map_add, hx', hy']⟩

/-- Paper: Complete Theorem III.4.2.3.2, p. 319. On affine charts a map over
an isomorphism of closed parts induces a surjection on crystal values if its
bounded image retracts to the source. For the transitions this retraction is
given by the universal property at the lower precision. -/
theorem surjective_of_bounded_retract (C : RamifiedCrisCrystal M X)
    {A B : RamifiedCrisObj M X} (f : A ⟶ B) [IsIso f.u.left]
    (hA : IsAffine A.U.left) (hB : IsAffine B.U.left)
    (r : ℕ) (hr : ∀ V : A.T.left.Opens,
      letI : Algebra (𝓞 H) Γ(A.T.left, V) := (overSpecBAlgMap V).toAlgebra
      (A.dpow V).factorialFiltration (r+1) = ⊥)
    (hf : ∀ (I : RamifiedCrisObj M X) (q : A ⟶ I) (k : I.T ⟶ B.T),
      IsIso q.u → q.t ≫ k = f.t →
      (∀ V : I.T.left.Opens,
        letI : Algebra (𝓞 H) Γ(I.T.left, V) := (overSpecBAlgMap V).toAlgebra
        (I.dpow V).factorialFiltration (r+1) = ⊥) →
      ∃ g : I ⟶ A, q ≫ g = 𝟙 A) :
    Function.Surjective (C.sheaf.obj.map f.op) := by
  have ha := thickening_affine A hA
  have hb := thickening_affine B hB
  let Z : Over (specB H) := Over.mk (f.t.left.imageι ≫ B.T.hom)
  let p : A.T ⟶ Z := Over.homMk f.t.left.toImage
    (by change _ ≫ _ ≫ _ = _; rw [← Category.assoc, Scheme.Hom.toImage_imageι, Over.w])
  let k : Z ⟶ B.T := Over.homMk f.t.left.imageι rfl
  have hk : p ≫ k = f.t := Over.OverMorphism.ext f.t.left.toImage_imageι
  have : IsClosedImmersion k.left := inferInstanceAs (IsClosedImmersion f.t.left.imageι)
  obtain ⟨I, q, u, hq, hu, he, hi⟩ := bounded_factor (A := A) p f k hk
    (image_injective f.t.left) r hr
  obtain ⟨g, hg⟩ := hf I q u hq he hi
  exact crystalMap_surjective_of_affine C f ha hb (appTop_surjective_of_retract f q u he g hg)

end AffineTransition

end Masullo.ADIII.RamifiedCrisObj
