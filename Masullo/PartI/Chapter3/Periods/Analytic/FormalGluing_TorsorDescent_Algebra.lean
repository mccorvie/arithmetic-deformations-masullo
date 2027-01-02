module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_TorsorDescent_BaseChange
public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight

/-!
# From étale torsors to finite étale torsor algebras

Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. Let a finite abelian group `G` act
on an étale algebra `B` over a ring `A`. If the action on the étale sheaf of sections of `Spec B` is
locally simply transitive, then `B` is a finite étale `G`-torsor over `A` in the algebraic sense.
The proof checks the criterion of Chase, Harrison and Rosenberg: the structure map is injective, the
invariants are the base ring, and the action is free.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.TorsorDescent
open CategoryTheory CategoryTheory.Limits Opposite TauCeti
open AlgebraicGeometry
open Stacks.EtaleCohomology
open scoped TensorProduct

section Separated
variable {A : Type} [CommRing A]

/-- A global function on an étale scheme as a section of the affine line. -/
private def lineSection (U : (Spec (CommRingCat.of A)).Etale) (d : Γ(U.left, ⊤)) :
    (Scheme.Etale.forget (Spec (CommRingCat.of A))).obj U ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A))) :=
  Over.homMk (ofCoord (Polynomial.eval₂RingHom (coord U.hom) d)) (coord_injective
    ((coord_map _ _).trans ((congrArg (fun k : Polynomial A →+* _ ↦ k.comp Polynomial.C)
      (coord_ofCoord (Polynomial.eval₂RingHom (coord U.hom) d))).trans
      (RingHom.ext fun _ ↦ Polynomial.eval₂_C _ _))))

private theorem coord_lineSection (U : (Spec (CommRingCat.of A)).Etale) (d : Γ(U.left, ⊤)) :
    coord (lineSection U d).left Polynomial.X = d :=
  (DFunLike.congr_fun (coord_ofCoord (Polynomial.eval₂RingHom (coord U.hom) d)) Polynomial.X).trans
    (Polynomial.eval₂_X _ _)

private theorem coord_lineSection_C (U : (Spec (CommRingCat.of A)).Etale) (d : Γ(U.left, ⊤))
    (a : A) : coord (lineSection U d).left (Polynomial.C a) = coord U.hom a :=
  (DFunLike.congr_fun (coord_ofCoord (Polynomial.eval₂RingHom (coord U.hom) d))
    (Polynomial.C a)).trans (Polynomial.eval₂_C _ _)

private theorem hom_eq_of_cover {Y : Over (Spec (CommRingCat.of A))}
    {U : (Spec (CommRingCat.of A)).Etale}
    (x y : (Scheme.Etale.forget (Spec (CommRingCat.of A))).obj U ⟶ Y)
    (S : Sieve U) (hS : S ∈ (Spec (CommRingCat.of A)).smallEtaleTopology U)
    (h : ∀ ⦃V⦄ (f : V ⟶ U), S f → f.left ≫ x.left = f.left ≫ y.left) : x = y :=
  eq_of_locally (F := (Scheme.Etale.forget (Spec (CommRingCat.of A))).op ⋙ yoneda.obj Y)
    (isSheaf_smallEtale_of_isRepresentable_restrict _ (yoneda.obj Y))
    ⟨S, hS, fun _ f hf ↦ Over.OverMorphism.ext (h f hf)⟩

private theorem lineSection_restrict {U V : (Spec (CommRingCat.of A)).Etale} (f : V ⟶ U)
    {d d' : Γ(U.left, ⊤)} (h : f.left.appTop.hom d = f.left.appTop.hom d') :
    f.left ≫ (lineSection U d).left = f.left ≫ (lineSection U d').left := by
  refine coord_injective ((coord_comp f.left (lineSection U d).left).trans
    (Eq.trans ?_ (coord_comp f.left (lineSection U d').left).symm))
  refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
  · exact congrArg f.left.appTop.hom
      ((coord_lineSection_C U d a).trans (coord_lineSection_C U d' a).symm)
  · exact (congrArg f.left.appTop.hom (coord_lineSection U d)).trans
      (h.trans (congrArg f.left.appTop.hom (coord_lineSection U d')).symm)

/-- Global functions which agree on an étale covering are equal. -/
private theorem eq_of_cover {U : (Spec (CommRingCat.of A)).Etale} {d d' : Γ(U.left, ⊤)}
    (S : Sieve U) (hS : S ∈ (Spec (CommRingCat.of A)).smallEtaleTopology U)
    (h : ∀ ⦃V⦄ (f : V ⟶ U), S f → f.left.appTop.hom d = f.left.appTop.hom d') : d = d' := by
  have e := hom_eq_of_cover (lineSection U d) (lineSection U d') S hS
    fun V f hf ↦ lineSection_restrict f (h f hf)
  rw [← coord_lineSection U d, e, coord_lineSection]

end Separated

section Criterion
variable {G A B : Type} [AddCommGroup G] [CommRing A] [CommRing B] [Algebra A B]
  [Algebra.Etale A B] [MulSemiringAction (Multiplicative G) B]
  [SMulCommClass (Multiplicative G) A B]

private theorem faithfullyFlat
    (h : (sectionAction G A B).IsLocalTorsor (Spec (CommRingCat.of A)).smallEtaleTopology) :
    Module.FaithfullyFlat A B := by
  refine Module.FaithfullyFlat.of_comap_surjective fun w ↦ ?_
  let U : (Spec (CommRingCat.of A)).Etale := Scheme.Etale.mk (𝟙 _)
  obtain ⟨S, hS, h'⟩ := h.nonempty U
  obtain ⟨V, g, hg, v, hv⟩ := (mem_smallEtaleTopology_iff S).mp hS w
  obtain ⟨⟨t⟩⟩ := h' hg
  refine ⟨t.left v, ?_⟩
  have h₁ : g.left = V.hom := (Category.comp_id _).symm.trans (MorphismProperty.Over.w g)
  have h₂ : t.left ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)) = V.hom :=
    MorphismProperty.Over.w t
  exact (Scheme.Hom.comp_apply t.left _ v).symm.trans
    ((congrArg (fun k : V.left ⟶ Spec (CommRingCat.of A) ↦ k v) (h₂.trans h₁.symm)).trans hv)

private theorem free
    (h : (sectionAction G A B).IsLocalTorsor (Spec (CommRingCat.of A)).smallEtaleTopology)
    (g : Multiplicative G) (hg : g ≠ 1) :
    Ideal.span (Set.range fun b : B ↦ g • b - b) = ⊤ := by
  let I := Ideal.span (Set.range fun b : B ↦ g • b - b)
  let φ : B ⊗[A] B →ₐ[A] B := (Algebra.TensorProduct.lmul' A).comp
    (Algebra.TensorProduct.map (AlgHom.id A B) (MulSemiringAction.toAlgHom A B g))
  let c : B := φ (Algebra.FormallyUnramified.elem A B)
  have hc (b : B) : c * (g • b) = c * b := by
    have := congrArg φ (Algebra.FormallyUnramified.one_tmul_mul_elem (R := A) b)
    rw [map_mul, map_mul] at this
    have h₁ : φ (1 ⊗ₜ b) = g • b := one_mul _
    have h₂ : φ (b ⊗ₜ 1) = b := (congrArg (b * ·) (smul_one g)).trans (mul_one b)
    rw [h₁, h₂] at this
    rw [mul_comm c, mul_comm c]
    exact this
  have hI : Ideal.Quotient.mk I c = 1 := by
    have e : (Ideal.Quotient.mkₐ A I).comp φ =
        (Ideal.Quotient.mkₐ A I).comp (Algebra.TensorProduct.lmul' A) := by
      refine Algebra.TensorProduct.ext' fun x y ↦ ?_
      refine Ideal.Quotient.eq.mpr ?_
      have : φ (x ⊗ₜ y) - Algebra.TensorProduct.lmul' A (x ⊗ₜ[A] y) = x * (g • y - y) :=
        (mul_sub x _ _).symm
      exact this.symm ▸ I.mul_mem_left _ (Ideal.subset_span ⟨y, rfl⟩)
    exact (DFunLike.congr_fun e _).trans ((congrArg (Ideal.Quotient.mk I)
      (Algebra.FormallyUnramified.lmul_elem (R := A) (S := B))).trans (map_one _))
  have : Algebra.Etale A (Localization.Away c) := Algebra.Etale.comp A B _
  let ι : B →ₐ[A] Localization.Away c := IsScalarTower.toAlgHom A B _
  have hι (b : B) : ι (g • b) = ι b := by
    have hu : IsUnit (ι c) := IsLocalization.Away.algebraMap_isUnit c
    exact hu.mul_left_cancel ((map_mul ι _ _).symm.trans
      ((congrArg ι (hc b)).trans (map_mul ι _ _)))
  let U := specEtale A (Localization.Away c)
  let s : (sectionSheaf A B).obj.obj (op U) := ULift.up (specMap ι)
  let m : coefficients G := ULift.up g.toAdd
  obtain ⟨S, hS, h'⟩ := h.injective s m 0 (by
    refine ULift.ext ?_
    change specMap ι ≫ specMap (MulSemiringAction.toAlgHom A B g) =
      specMap ι ≫ specMap (MulSemiringAction.toAlgHom A B 1)
    rw [← specMap_comp, ← specMap_comp]
    exact congrArg specMap (AlgHom.ext fun b ↦ (hι b).trans (congrArg ι (one_smul _ b)).symm))
  have he : IsEmpty (PrimeSpectrum (Localization.Away c)) := ⟨fun w ↦ by
    obtain ⟨V, f, hf, -⟩ := (mem_smallEtaleTopology_iff S).mp hS w
    exact hg (congrArg (fun z : coefficients G ↦ Multiplicative.ofAdd z.down) (h' f hf))⟩
  have hs : Subsingleton (Localization.Away c) := PrimeSpectrum.isEmpty_iff_subsingleton.mp he
  obtain ⟨n, hn⟩ := (IsLocalization.subsingleton_iff (S := Localization.Away c)
    (M := Submonoid.powers c)).mp hs
  refine (Ideal.eq_top_iff_one I).mpr (Ideal.Quotient.eq_zero_iff_mem.mp ?_)
  have := congrArg (Ideal.Quotient.mk I) hn
  rw [map_pow, hI, one_pow, map_zero] at this
  exact (map_one _).trans this

private theorem isInvariant
    (h : (sectionAction G A B).IsLocalTorsor (Spec (CommRingCat.of A)).smallEtaleTopology) :
    Algebra.IsInvariant A B (Multiplicative G) := by
  have := faithfullyFlat h
  refine ⟨fun b hb ↦ ?_⟩
  have : Algebra.Etale A (B ⊗[A] B) := Algebra.Etale.comp A B _
  let U := specEtale A (B ⊗[A] B)
  let i₁ : B →ₐ[A] B ⊗[A] B := Algebra.TensorProduct.includeLeft
  let i₂ : B →ₐ[A] B ⊗[A] B := Algebra.TensorProduct.includeRight
  let s : (sectionSheaf A B).obj.obj (op U) := ULift.up (specMap i₁)
  let t : (sectionSheaf A B).obj.obj (op U) := ULift.up (specMap i₂)
  obtain ⟨S, hS, h'⟩ := h.surjective s t
  have e : coord (specMap i₂).left b = coord (specMap i₁).left b := by
    refine eq_of_cover S hS fun V f hf ↦ ?_
    obtain ⟨m, hm⟩ := h' f hf
    have h₁ : f ≫ specMap i₂ = (f ≫ specMap i₁) ≫
        specMap (MulSemiringAction.toAlgHom A B (Multiplicative.ofAdd m.down)) :=
      congrArg ULift.down hm
    have h₂ := congrArg (fun k : V ⟶ specEtale A B ↦ coord k.left b) h₁
    refine (DFunLike.congr_fun (coord_comp f.left (specMap i₂).left) b).symm.trans
      (h₂.trans ?_)
    refine (DFunLike.congr_fun (coord_map (f ≫ specMap i₁).left
      (MulSemiringAction.toAlgHom A B (Multiplicative.ofAdd m.down)).toRingHom) b).trans ?_
    exact (congrArg (coord (f ≫ specMap i₁).left) (hb _)).trans
      (DFunLike.congr_fun (coord_comp f.left (specMap i₁).left) b)
  have e' : (1 : B) ⊗ₜ[A] b = b ⊗ₜ 1 := by
    let E := (Scheme.ΓSpecIso (CommRingCat.of (B ⊗[A] B))).inv
    have hE : Function.Injective E.hom :=
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of (B ⊗[A] B))).inv).1
    have h₁ (j : B →ₐ[A] B ⊗[A] B) : coord (specMap j).left b = E.hom (j b) :=
      (ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom j.toRingHom)) b).symm
    exact hE ((h₁ i₂).symm.trans (e.trans (h₁ i₁)))
  obtain ⟨a, ha⟩ := (Algebra.IsEffective.of_faithfullyFlat (R := A) (S := B) b).mp
    (by simp [e'])
  exact ⟨a, ha⟩

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. If the action of the group on
the étale sheaf of sections of the spectrum of an étale algebra is locally simply transitive, the
algebra is a finite étale torsor. -/
theorem isFiniteEtaleTorsor_of_isLocalTorsor [Finite G]
    (h : (sectionAction G A B).IsLocalTorsor (Spec (CommRingCat.of A)).smallEtaleTopology) :
    Algebra.IsFiniteEtaleTorsor (Multiplicative G) A B := by
  have := faithfullyFlat h
  exact Algebra.isFiniteEtaleTorsor_iff.mpr ⟨inferInstance, isInvariant h, free h⟩

end Criterion

end Masullo.Complete.BettiLattices.FormalGluing.TorsorDescent
