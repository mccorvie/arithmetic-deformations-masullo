module

public import Masullo.PartIII.Chapter4.LubinTateCrystals.VertexModules

/-! From Cartesian diagrams to connections in Complete III.4.3.1.3, p. 326.

The repeated vertex splits the diagonal ideal off the edge ring as a module
over vertex zero. Thus tensoring the inclusion with any coefficient module
preserves injectivity. We use this to recover the connection from the two
vertex sections, then test integrability, horizontality and the tensor rule
on finite expansions of their difference. -/

public section

noncomputable section

namespace Masullo.ADIII.LTCrystals.Pullback

open NumberField IsDedekindDomain CategoryTheory Limits Opposite AlgebraicGeometry
open MonoidalCategory
open Masullo.ADIV ModuleCat
open scoped TensorProduct Simplicial

section Transfer

variable {A B A' B' : Type} [CommRing A] [CommRing B] [CommRing A'] [CommRing B']

/-- The generator of an extension of scalars corresponding to a module element. -/
private def gen (f : A →+* B) {L : ModuleCat A} (x : L) : (extendScalars f).obj L :=
  (extendRestrictScalarsAdj f).unit.app L x

private theorem ext_gen (f : A →+* B) {L : ModuleCat A} {T : ModuleCat B}
    {a b : (extendScalars f).obj L ⟶ T} (h : ∀ x : L, a (gen f x) = b (gen f x)) : a = b := by
  apply ((extendRestrictScalarsAdj f).homEquiv L T).injective
  exact ModuleCat.hom_ext (LinearMap.ext h)

private theorem map_gen (f : A →+* B) {L L' : ModuleCat A} (g : L ⟶ L') (x : L) :
    (extendScalars f).map g (gen f x) = gen f (g x) :=
  congrArg (fun h => h x) ((extendRestrictScalarsAdj f).unit.naturality g).symm

private def squareIso (f : A →+* B) (g : A' →+* B') (a : A →+* A') (b : B →+* B')
    (h : b.comp f = g.comp a) (L : ModuleCat A) :
    (extendScalars b).obj ((extendScalars f).obj L) ≅
    (extendScalars g).obj ((extendScalars a).obj L) :=
  ((extendScalarsComp f b).app L).symm ≪≫
    eqToIso (congrArg (fun r => (extendScalars r).obj L) h) ≪≫
    (extendScalarsComp a g).app L

private theorem squareIso_gen (f : A →+* B) (g : A' →+* B') (a : A →+* A') (b : B →+* B')
    (h : b.comp f = g.comp a) (L : ModuleCat A) (x : L) :
    (squareIso f g a b h L).hom (gen b (gen f x)) = gen g (gen a x) := by
  have h1 : ((extendScalarsComp f b).app L).hom (gen (b.comp f) x) = gen b (gen f x) :=
    extendScalarsComp_hom_app_one_tmul f b L x
  have h2 : ((extendScalarsComp a g).app L).hom (gen (g.comp a) x) = gen g (gen a x) :=
    extendScalarsComp_hom_app_one_tmul a g L x
  have hi : ((extendScalarsComp f b).app L).inv (gen b (gen f x)) = gen (b.comp f) x :=
    ((extendScalarsComp f b).app L).toLinearEquiv.symm_apply_eq.mpr h1.symm
  have ht {r s : A →+* B'} (w : r = s) :
      (eqToIso (congrArg (fun t => (extendScalars t).obj L) w)).hom (gen r x) = gen s x := by
    subst s
    rfl
  simp only [squareIso, Iso.trans_hom, Iso.symm_hom, ModuleCat.comp_apply, hi]
  rw [ht h, h2]

private theorem iso_of_changeRings (a : A ≃+* A') (b : B ≃+* B')
    (f : A →+* B) (g : A' →+* B')
    (h : b.toRingHom.comp f = g.comp a.toRingHom)
    (P : ModuleCat A') (Q : ModuleCat B')
    (u : (extendScalars f).obj ((restrictScalars a.toRingHom).obj P) ⟶
      (restrictScalars b.toRingHom).obj Q)
    (v : (extendScalars g).obj P ⟶ Q) [IsIso v]
    (hv : ∀ (x : P), u (gen f x) = v (gen g x)) : IsIso u := by
  let L := (restrictScalars a.toRingHom).obj P
  let aA := extendRestrictScalarsAdj a.toRingHom
  let aB := extendRestrictScalarsAdj b.toRingHom
  let : (extendScalars b.toRingHom).IsEquivalence := aB.isEquivalence_left_of_isEquivalence_right
  let e := squareIso f g a.toRingHom b.toRingHom h L
  have eq : (extendScalars b.toRingHom).map u ≫ aB.counit.app Q =
      e.hom ≫ (extendScalars g).map (aA.counit.app P) ≫ v := by
    apply ((extendRestrictScalarsAdj b.toRingHom).homEquiv _ _).injective
    apply ext_gen f
    intro x
    change ((extendScalars b.toRingHom).map u ≫ aB.counit.app Q) (gen b.toRingHom (gen f x)) =
      (e.hom ≫ (extendScalars g).map (aA.counit.app P) ≫ v) (gen b.toRingHom (gen f x))
    simp only [ModuleCat.comp_apply, map_gen, e, squareIso_gen]
    have cA (z : P) : aA.counit.app P (gen a.toRingHom z) = z :=
      extendRestrictScalarsAdj_counit_app_apply_one_tmul a.toRingHom P z
    have cB (z : Q) : aB.counit.app Q (gen b.toRingHom z) = z :=
      extendRestrictScalarsAdj_counit_app_apply_one_tmul b.toRingHom Q z
    exact (cB _).trans ((hv x).trans
      (congrArg (fun z : P => v (gen g z)) (cA x).symm))
  have : IsIso (e.hom ≫ (extendScalars g).map (aA.counit.app P) ≫ v) := inferInstance
  have hc : IsIso ((extendScalars b.toRingHom).map u ≫ aB.counit.app Q) := by rw [eq]; infer_instance
  have : IsIso ((extendScalars b.toRingHom).map u) := (isIso_comp_right_iff _ _).mp hc
  exact isIso_of_reflects_iso u (extendScalars b.toRingHom)

end Transfer

section Restrict
variable {C D : Type*} [Category.{0} C] [Category.{0} D]
    {R : Dᵒᵖ ⥤ CommRingCat.{0}} {S : Cᵒᵖ ⥤ CommRingCat.{0}}
    (F : C ⥤ D) (α : S ⟶ F.op ⋙ R) [∀ i, IsIso (α.app i)]
    (P : PresheafOfModules.{0} (R ⋙ forget₂ _ RingCat))

private theorem cartesian_pushforward {i j : Cᵒᵖ} (f : i ⟶ j)
    (h : IsIso (chartPullback R P (F.op.map f))) :
    IsIso (chartPullback S ((PresheafOfModules.pushforward
      (Functor.whiskerRight α (forget₂ _ RingCat))).obj P) f) := by
  let a := (asIso (α.app i)).commRingCatIsoToRingEquiv
  let b := (asIso (α.app j)).commRingCatIsoToRingEquiv
  let N := (PresheafOfModules.pushforward (Functor.whiskerRight α (forget₂ _ RingCat))).obj P
  have w : b.toRingHom.comp (S.map f).hom = (R.map (F.op.map f)).hom.comp a.toRingHom :=
    congrArg CommRingCat.Hom.hom (α.naturality f)
  refine iso_of_changeRings a b (S.map f).hom (R.map (F.op.map f)).hom w (P.obj _) (P.obj _)
    (chartPullback S N f) (chartPullback R P (F.op.map f)) ?_
  intro x
  exact (chartPullback_one_tmul S N f x).trans (chartPullback_one_tmul R P (F.op.map f) x).symm
end Restrict

section Split
variable {A B N : Type} [CommRing A] [CommRing B] [AddCommGroup N] [Module A N]
variable (p : A →+* B) (s : B →+* A)

private def projection (h : ∀ x, s (p x) = x) : B →+ RingHom.ker s where
  toFun b := ⟨b - p (s b), by rw [RingHom.mem_ker, map_sub, h, sub_self]⟩
  map_zero' := Subtype.ext (by
    change (0 : B) - p (s 0) = 0
    rw [map_zero, map_zero, sub_zero])
  map_add' x y := Subtype.ext (by
    change x + y - p (s (x + y)) = (x - p (s x)) + (y - p (s y))
    rw [map_add, map_add]
    abel)

private theorem projection_val (h : ∀ x, s (p x) = x) (b : B) : (projection p s h b).val = b - p (s b) := rfl

private theorem projection_smul (h : ∀ x, s (p x) = x) (a : A) (b : B) :
    projection p s h (p a • b) = p a • projection p s h b := by
  apply Subtype.ext
  change p a * b - p (s (p a * b)) = p a * (b - p (s b))
  rw [map_mul s, h, map_mul p, mul_sub]

private theorem projection_incl (h : ∀ x, s (p x) = x) (b : RingHom.ker s) : projection p s h b.val = b := by
  apply Subtype.ext
  rw [projection_val, show s b.val = 0 from b.property, map_zero, sub_zero]

private def projectionBalanced (h : ∀ x, s (p x) = x) : B →+ N →+ VertexTensor p (RingHom.ker s) N :=
  AddMonoidHom.mk' (fun b ↦ AddMonoidHom.mk' (VertexTensor.tmul p (projection p s h b))
        (VertexTensor.tmul_add p _)) (fun b b' ↦ AddMonoidHom.ext fun m ↦ by
    change VertexTensor.tmul p (projection p s h (b + b')) m =
      VertexTensor.tmul p (projection p s h b) m + VertexTensor.tmul p (projection p s h b') m
    rw [map_add, VertexTensor.add_tmul])

private theorem projectionBalanced_smul (h : ∀ x, s (p x) = x) (a : A) (b : B) (m : N) :
    projectionBalanced p s h (p a • b) m = projectionBalanced p s h b (a • m) := by
  change VertexTensor.tmul p (projection p s h (p a • b)) m =
    VertexTensor.tmul p (projection p s h b) (a • m)
  rw [projection_smul, VertexTensor.tmul_smul]

private def tensorProjection (h : ∀ x, s (p x) = x) :
    VertexTensor p B N →+ VertexTensor p (RingHom.ker s) N :=
  VertexTensor.lift p (projectionBalanced p s h) (projectionBalanced_smul p s h)

private theorem tensorProjection_tmul (h : ∀ x, s (p x) = x) (b : B) (m : N) :
    tensorProjection p s h (VertexTensor.tmul p b m) = VertexTensor.tmul p (projection p s h b) m :=
  VertexTensor.lift_tmul p _ _ b m

private def tensorInclusion : VertexTensor p (RingHom.ker s) N →+ VertexTensor p B N :=
  VertexTensor.map p (q := p) (RingHom.id _) (RingHom.id _) (fun _ ↦ rfl)
    (RingHom.ker s).subtype LinearMap.id

private theorem tensorInclusion_tmul (b : RingHom.ker s) (m : N) :
    tensorInclusion p s (VertexTensor.tmul p b m) = VertexTensor.tmul p b.val m :=
  VertexTensor.map_tmul p (RingHom.id _) (RingHom.id _) (fun _ ↦ rfl) (RingHom.ker s).subtype LinearMap.id b m

private theorem tensorProjection_inclusion (h : ∀ x, s (p x) = x) (z : VertexTensor p (RingHom.ker s) N) :
    tensorProjection p s h (tensorInclusion p s z) = z := by
  induction z using VertexTensor.inductionOn with
  | tmul b m => rw [tensorInclusion_tmul, tensorProjection_tmul, projection_incl]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

private def tensorAugmentation (h : ∀ x, s (p x) = x) : VertexTensor p B N →+ N :=
  VertexTensor.lift p (AddMonoidHom.mk' (fun b ↦ s b • AddMonoidHom.id N) (fun a b ↦ by
    rw [map_add, add_smul])) (fun a b m ↦ by
    change s (p a * b) • m = s b • a • m
    rw [map_mul, h, mul_comm, mul_smul])

private theorem tensorAugmentation_tmul (h : ∀ x, s (p x) = x) (b : B) (m : N) :
    tensorAugmentation p s h (VertexTensor.tmul p b m) = s b • m := by
  exact VertexTensor.lift_tmul p _ _ b m

private theorem tensorInclusion_projection (h : ∀ x, s (p x) = x) (z : VertexTensor p B N) :
    tensorInclusion p s (tensorProjection p s h z) =
      z - VertexTensor.tmul p (1 : B) (tensorAugmentation p s h z) := by
  induction z using VertexTensor.inductionOn with
  | tmul b m =>
    rw [tensorProjection_tmul, tensorInclusion_tmul, projection_val, tensorAugmentation_tmul,
      VertexTensor.tmul_smul, smul_eq_mul, mul_one]
    have e := VertexTensor.add_tmul p (b - p (s b)) (p (s b)) m
    rw [sub_add_cancel] at e
    exact eq_sub_of_add_eq e.symm
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, VertexTensor.tmul_add]
    abel

end Split

section StratificationHelpers

/-- Extend a semilinear map over a vertex to a linear map on the pullback. -/
theorem extendVertex {A B N T : Type} [CommRing A] [CommRing B]
    [AddCommGroup N] [Module A N] [AddCommGroup T] [Module B T] (p : A →+* B)
    (f : N →+ T) (hf : ∀ (b : A) (m : N), f (b • m) = p b • f m) :
    ∃ t : VertexTensor p B N →ₗ[B] T, ∀ (a : B) m, t (VertexTensor.tmul p a m) = a • f m := by
  let F : B →+ N →+ T := AddMonoidHom.mk' (fun a ↦ a • f)
    (fun a b ↦ add_smul a b f)
  have h : ∀ (b : A) (a : B) (m : N), F (p b • a) m = F a (b • m) := by
    intro b a m
    change (p b * a) • f m = a • f (b • m)
    rw [hf, mul_comm, mul_smul]
  let t := VertexTensor.lift p F h
  have e (a : B) (m : N) : t (VertexTensor.tmul p a m) = a • f m :=
    VertexTensor.lift_tmul p F h a m
  have hl (c : B) (z : VertexTensor p B N) : t (c • z) = c • t z := by
    induction z using VertexTensor.inductionOn with
    | tmul a m => rw [VertexTensor.smul_tmul, e, e, smul_eq_mul, mul_smul]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  exact ⟨{ __ := t, map_smul' := hl }, e⟩

/-- Every element of the vertex tensor product admits a finite sum expression. -/
theorem tensorExpansion {A B J N : Type} [CommRing A] [CommRing B]
    [AddCommGroup J] [Module B J] [AddCommGroup N] [Module A N] (p : A →+* B)
    (z : VertexTensor p J N) :
    ∃ (n : ℕ) (a : Fin n → J) (x : Fin n → N), z = ∑ j, VertexTensor.tmul p (a j) (x j) := by
  induction z using VertexTensor.inductionOn with
  | tmul a m =>
    exact ⟨1, fun _ ↦ a, fun _ ↦ m, (Fin.sum_univ_one (fun _ ↦ VertexTensor.tmul p a m)).symm⟩
  | add z w hz hw =>
    obtain ⟨n, a, x, rfl⟩ := hz
    obtain ⟨m, b, y, rfl⟩ := hw
    refine ⟨n + m, Fin.append a b, Fin.append x y, ?_⟩
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- Identify vertex pullbacks with categorical scalar extension on generators. -/
private theorem compareExtend {A B N : Type} [CommRing A] [CommRing B]
    [AddCommGroup N] [Module A N] (p : A →+* B) (L : ModuleCat.{0} A)
    (e : N ≃+ L) (he : ∀ (b : A) m, e (b • m) = b • e m) :
    ∃ E : VertexTensor p B N ≃ₗ[B] (extendScalars p).obj L,
      ∀ a m, E (VertexTensor.tmul p a m) = a • gen p (e m) := by
  let adj := extendRestrictScalarsAdj.{0} p
  let f : N →+ (extendScalars p).obj L := (adj.unit.app L).hom.toAddMonoidHom.comp e.toAddMonoidHom
  have hf (b : A) (m : N) : f (b • m) = p b • f m :=
    (congrArg (fun x ↦ adj.unit.app L x) (he b m)).trans (map_smul (adj.unit.app L).hom b (e m))
  obtain ⟨T, hT⟩ := extendVertex p f hf
  let V := ModuleCat.of B (VertexTensor p B N)
  let jlin : L →ₗ[A] (restrictScalars p).obj V :=
    { toFun := fun x ↦ VertexTensor.tmul p (1 : B) (e.symm x)
      map_add' := fun x y ↦ (congrArg (VertexTensor.tmul p (1 : B)) (map_add e.symm x y)).trans
        (VertexTensor.tmul_add p 1 (e.symm x) (e.symm y))
      map_smul' := fun b x ↦ by
        have h : e.symm (b • x) = b • e.symm x := by
          apply e.injective
          rw [e.apply_symm_apply, he, e.apply_symm_apply]
        exact (congrArg (VertexTensor.tmul p (1 : B)) h).trans
          ((VertexTensor.tmul_smul p b (1 : B) (e.symm x)).trans
            (VertexTensor.smul_tmul p (p b) (1 : B) (e.symm x)).symm) }
  let j : L ⟶ (restrictScalars p).obj V := ModuleCat.homEquiv.symm jlin
  let U := (adj.homEquiv L V).symm j
  have hU (x : L) : U (gen p x) = VertexTensor.tmul p (1 : B) (e.symm x) :=
    congrArg (fun z ↦ z x) ((adj.homEquiv L V).apply_symm_apply j)
  let Ulin : (extendScalars p).obj L →ₗ[B] VertexTensor p B N := U.hom
  have hu (m : N) : Ulin (f m) = VertexTensor.tmul p (1 : B) m :=
    (hU (e m)).trans (congrArg _ (e.symm_apply_apply m))
  have inv : U ≫ (ModuleCat.homEquiv.symm T : V ⟶ (extendScalars p).obj L) = 𝟙 _ := by
    apply ext_gen p
    intro x
    exact (congrArg T (hU x)).trans ((hT _ _).trans ((one_smul _ _).trans
      (congrArg (fun y : L ↦ gen p y) (e.apply_symm_apply x))))
  refine ⟨{ __ := T, invFun := Ulin, right_inv := fun z ↦ congrArg (fun w ↦ w z) inv
            left_inv := ?_ }, hT⟩
  intro z
  induction z using VertexTensor.inductionOn with
  | tmul a m =>
    exact (congrArg Ulin (hT a m)).trans ((map_smul Ulin a (f m)).trans
      ((congrArg (a • ·) (hu m)).trans ((VertexTensor.smul_tmul p a (1 : B) m).trans
        (congrArg (fun b ↦ VertexTensor.tmul p b m) (mul_one a)))))
  | add x y hx hy =>
    exact (congrArg Ulin (map_add T x y)).trans ((map_add Ulin _ _).trans (congrArg₂ (· + ·) hx hy))

end StratificationHelpers

section Crystal
variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
variable {X : (smoothBSchemes H).FullSubcategory}

/-- Restriction to the entire affine charts with scalars transported along ΓSpec. -/
@[expose] def wholeRestriction : PresheafOfModules.{0} (siteRings M X ⋙ forget₂ _ RingCat) ⥤
    PresheafOfModules.{0} (chartRings M X ⋙ forget₂ _ RingCat) :=
  PresheafOfModules.pushforward (F := wholeChartFunctor M X) (R := siteRings M X ⋙ forget₂ _ RingCat)
    (Functor.whiskerRight (chartRingsToSite M X) (forget₂ _ RingCat))

private theorem wholeChart_affine (ch : DeformationChart X) :
    IsAffine (wholeChart (M := M) ch).etale.left := by
  change IsAffine (Spec (CommRingCat.of (deformationChartRing M ch)))
  infer_instance

private theorem chartRingsToSite_iso (i : (DeformationChart X)ᵒᵖ) :
    IsIso ((chartRingsToSite M X).app i) := by
  exact inferInstanceAs (IsIso (Scheme.ΓSpecIso (CommRingCat.of (deformationChartRing M i.unop))).inv)

/-- Paper: Complete Theorem III.4.3.1.3, p. 326. The crystal comparison is invertible on
all arrows of the diagram of whole charts. -/
theorem wholeRestriction_cartesian (P : PresheafOfModules.{0} (siteRings M X ⋙ forget₂ _ RingCat))
    (hP : IsCrystal M X P) {i j : (DeformationChart X)ᵒᵖ} (f : i ⟶ j) :
    IsIso (chartPullback (chartRings M X) (wholeRestriction.obj P) f) := by
  have hα : ∀ i, IsIso ((chartRingsToSite M X).app i) := chartRingsToSite_iso
  have h : IsIso (chartPullback (siteRings M X) P ((wholeChartFunctor M X).op.map f)) :=
    hP.2 (wholeChartHom (M := M) f.unop) (wholeChart_affine (M := M) i.unop)
      (wholeChart_affine (M := M) j.unop)
  exact @cartesian_pushforward (DeformationChart X) (DeformationSiteObj M X) _ _
    (siteRings M X) (chartRings M X) (wholeChartFunctor M X) (chartRingsToSite M X) hα P i j f h

private theorem incl_eq (N : VertexModules M X) (i : ConnIndex X) (z : ConnTarget N i) :
    ConnTarget.toPullback N i z =
      tensorInclusion (vertexMap M i 1 0).toRingHom (repeatVertex M i).toRingHom z := by
  induction z using VertexTensor.inductionOn with
  | tmul a m =>
    exact (ConnTarget.toPullback_tmul N i a m).trans
      (tensorInclusion_tmul (vertexMap M i 1 0).toRingHom (repeatVertex M i).toRingHom a m).symm
  | add x y hx hy => exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans
      (map_add (tensorInclusion (vertexMap M i 1 0).toRingHom (repeatVertex M i).toRingHom) x y).symm)

/-- Paper: Complete Theorem III.4.3.1.3, p. 326. The inclusion remains injective
for arbitrary modules because the diagonal is split. -/
private theorem connTarget_injective (N : VertexModules M X) (i : ConnIndex X) :
    Function.Injective (ConnTarget.toPullback N i) := by
  let p := (vertexMap M i 1 0).toRingHom
  let s := (repeatVertex M i).toRingHom
  have h : ∀ b, s (p b) = b := repeatVertex_vertexMap M i 0
  intro z w e
  have eq := (incl_eq N i z).symm.trans (e.trans (incl_eq N i w))
  exact (tensorProjection_inclusion p s h z).symm.trans
    ((congrArg (tensorProjection p s h) eq).trans (tensorProjection_inclusion p s h w))

end Crystal

section SingleConnection
variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
variable {X : (smoothBSchemes H).FullSubcategory} (N : VertexModules M X) (i : ConnIndex X)

private theorem connTarget_toPullback_smul (a : ringAt M i 1) (z : ConnTarget N i) :
    ConnTarget.toPullback N i (a • z) = a • ConnTarget.toPullback N i z := by
  rw [incl_eq, incl_eq]
  exact VertexTensor.map_smul (vertexMap M i 1 0).toRingHom (q := (vertexMap M i 1 0).toRingHom)
    (RingHom.id _) (RingHom.id _) (fun _ ↦ rfl) (diagonalIdeal M i).subtype LinearMap.id a z

private theorem vertex_coeff (k : Fin 2) (a : ringAt M i 1) (m : Value N i) :
    VertexPullback.tmul (N := N) k a m = a • VertexPullback.tmul k 1 m := by
  exact (congrArg (fun x ↦ VertexPullback.tmul (N := N) k x m) (mul_one a).symm).trans
    (VertexTensor.smul_tmul (vertexMap M i 1 k).toRingHom a (1 : ringAt M i 1) m).symm

private theorem vertex_gen_smul (k : Fin 2) (b : ringAt M i 0) (m : Value N i) :
    VertexPullback.tmul k 1 (b • m) = vertexMap M i 1 k b • VertexPullback.tmul k 1 m := by
  refine (VertexTensor.tmul_smul (vertexMap M i 1 k).toRingHom b (1 : ringAt M i 1) m).trans ?_
  rw [smul_eq_mul, mul_one]
  exact vertex_coeff N i k _ m

/-- Restriction of the first pullback along repetition of a vertex. -/
private def augmentPullback : VertexPullback N i 1 0 →+ Value N i :=
  tensorAugmentation (vertexMap M i 1 0).toRingHom (repeatVertex M i).toRingHom
    (repeatVertex_vertexMap M i 0)

/-- Repetition acts on a pure tensor by applying the augmentation to its coefficient. -/
private theorem augmentPullback_tmul (b : ringAt M i 1) (m : Value N i) :
    augmentPullback N i (VertexPullback.tmul 0 b m) = repeatVertex M i b • m :=
  tensorAugmentation_tmul (vertexMap M i 1 0).toRingHom (repeatVertex M i).toRingHom
    (repeatVertex_vertexMap M i 0) b m

/-- Paper: Complete Theorem III.4.3.1.3, p. 326. A normalized linear transport
gives an ideal-valued difference satisfying the Leibniz rule. -/
private theorem difference_leibniz
    (T : VertexPullback N i 1 1 →ₗ[ringAt M i 1] VertexPullback N i 1 0)
    (hT : ∀ m : Value N i, augmentPullback N i (T (VertexPullback.tmul 1 1 m)) = m) :
    ∃ nabla : Value N i →+ ConnTarget N i,
      (∀ m, ConnTarget.toPullback N i (nabla m) = T (VertexPullback.tmul 1 1 m) - VertexPullback.tmul 0 1 m) ∧
      ∀ b : ringAt M i 0, ∀ m, nabla (b • m) =
        ConnTarget.tmul (vertexDifference M i b) m + vertexMap M i 1 1 b • nabla m := by
  let p := (vertexMap M i 1 0).toRingHom
  let s := (repeatVertex M i).toRingHom
  have h : ∀ b, s (p b) = b := repeatVertex_vertexMap M i 0
  let t : Value N i →+ VertexPullback N i 1 0 := T.toAddMonoidHom.comp
    (AddMonoidHom.mk' (VertexPullback.tmul 1 1) (VertexTensor.tmul_add _ _))
  let nabla : Value N i →+ ConnTarget N i := (tensorProjection p s h).comp t
  have hn (m : Value N i) : ConnTarget.toPullback N i (nabla m) =
      T (VertexPullback.tmul 1 1 m) - VertexPullback.tmul 0 1 m := by
    have e := tensorInclusion_projection p s h (t m)
    exact (incl_eq N i (nabla m)).trans (e.trans (congrArg (fun z ↦ t m - VertexPullback.tmul 0 1 z) (hT m)))
  refine ⟨nabla, hn, fun b m ↦ connTarget_injective N i ?_⟩
  have hz : VertexPullback.tmul 0 (vertexDifference M i b).val m =
      vertexMap M i 1 1 b • VertexPullback.tmul 0 1 m -
        vertexMap M i 1 0 b • VertexPullback.tmul 0 1 m := by
    rw [vertex_coeff N i, vertexDifference, sub_smul]
  rw [hn, map_add, ConnTarget.toPullback_tmul, connTarget_toPullback_smul, hn,
    hz, vertex_gen_smul N i, vertex_gen_smul N i, map_smul, smul_sub]
  abel

end SingleConnection

section Diagram

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
variable {X : (smoothBSchemes H).FullSubcategory}

/-- A Cartesian module on the diagram of whole charts. -/
@[expose] def Cartesian (M : IntegralModel c) (X : (smoothBSchemes H).FullSubcategory) :
    ObjectProperty (PresheafOfModules.{0} (chartRings M X ⋙ forget₂ _ RingCat)) :=
  fun P ↦ ∀ ⦃i j⦄ (f : i ⟶ j), IsIso (chartPullback (chartRings M X) P f)

/-- Evaluation on degree zero of the chart diagram. -/
@[expose] def zeroDegree (M : IntegralModel c) (X : (smoothBSchemes H).FullSubcategory) :
    PresheafOfModules.{0} (chartRings M X ⋙ forget₂ _ RingCat) ⥤ VertexModules M X :=
  PresheafOfModules.pushforward₀OfCommRingCat (degreeCharts ⦋0⦌) (chartRings M X)

variable (P : PresheafOfModules.{0} (chartRings M X ⋙ forget₂ _ RingCat))

local notation "N" => Functor.obj (zeroDegree M X) P

/-- Cartesian restriction in degree zero. -/
theorem zero_cartesian (hP : Cartesian M X P) : IsCartesian M X N := by
  intro i j f
  have h := chartPullback_pushforward₀ (chartRings M X) (degreeCharts ⦋0⦌) P f
  have e := hP ((degreeCharts ⦋0⦌).op.map f)
  rw [← h] at e
  exact e

/-- Module on a chart of degree a. -/
@[expose] def secAt (i : ConnIndex X) (a : ℕ) : ModuleCat.{0} (ringAt M i a) :=
  P.obj (op (i.chart ⦋a⦌))

/-- Restriction along an index change and a simplicial operator. -/
@[expose] def resAt {i' i : ConnIndex X} (f : i' ⟶ i) {a b : ℕ} (θ : ⦋a⦌ ⟶ ⦋b⦌) :
    secAt P i a →ₛₗ[(ringMap M f θ).toRingHom] secAt P i' b :=
  P.restrictₛₗ (ConnIndex.chartHom f θ).op

/-- The section obtained by restriction to a vertex. -/
@[expose] def atV (i : ConnIndex X) {a : ℕ} (k : Fin (a + 1)) : Value N i →+ secAt P i a :=
  (resAt P (𝟙 i) (SimplexCategory.const ⦋0⦌ ⦋a⦌ k)).toAddMonoidHom.comp
    (valueEquiv N i).toAddMonoidHom

private theorem resAt_comp {i'' i' i : ConnIndex X} (f : i'' ⟶ i') (k : i' ⟶ i) {a b d : ℕ}
    (θ : ⦋a⦌ ⟶ ⦋b⦌) (η : ⦋b⦌ ⟶ ⦋d⦌) (x : secAt P i a) :
    resAt P f η (resAt P k θ x) = resAt P (f ≫ k) (θ ≫ η) x :=
  (P.map_comp_apply (ConnIndex.chartHom k θ).op (ConnIndex.chartHom f η).op x).symm

private theorem resAt_id (i : ConnIndex X) (a : ℕ) (x : secAt P i a) :
    resAt P (𝟙 i) (𝟙 ⦋a⦌) x = x := by
  change P.map (𝟙 (op (i.chart ⦋a⦌))) x = x
  rw [P.map_id]
  rfl

private theorem resAt_vertex (i : ConnIndex X) {a b : ℕ} (θ : ⦋a⦌ ⟶ ⦋b⦌)
    (k : Fin (a + 1)) (m : Value N i) :
    resAt P (𝟙 i) θ (atV P i k m) = atV P i (θ.toOrderHom k) m := by
  refine (resAt_comp P (𝟙 i) (𝟙 i) (SimplexCategory.const ⦋0⦌ ⦋a⦌ k) θ (valueEquiv N i m)).trans ?_
  exact congrArg (fun η ↦ resAt P (𝟙 i) η (valueEquiv N i m))
    (SimplexCategory.Hom.ext _ _ (by ext x; rfl))

private theorem resAt_change {i' i : ConnIndex X} (f : i' ⟶ i) {a : ℕ}
    (k : Fin (a + 1)) (m : Value N i) :
    resAt P f (𝟙 ⦋a⦌) (atV P i k m) = atV P i' k (Value.change N f m) := by
  let θ := SimplexCategory.const ⦋0⦌ ⦋a⦌ k
  refine (resAt_comp P f (𝟙 i) θ (𝟙 ⦋a⦌) (valueEquiv N i m)).trans ?_
  have eq : valueEquiv N i' (Value.change N f m) = resAt P f (𝟙 ⦋0⦌) (valueEquiv N i m) :=
    Value.change_def N f m
  change _ = resAt P (𝟙 i') θ (valueEquiv N i' (Value.change N f m))
  rw [eq]
  refine Eq.trans ?_ (resAt_comp P (𝟙 i') f (𝟙 ⦋0⦌) θ (valueEquiv N i m)).symm
  rw [Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]

private theorem repeat_atV (i : ConnIndex X) (k : Fin 2) (m : Value N i) :
    resAt P (𝟙 i) (SimplexCategory.σ (n := 0) 0) (atV P i k m) = valueEquiv N i m := by
  refine (resAt_comp P (𝟙 i) (𝟙 i) (SimplexCategory.const ⦋0⦌ ⦋1⦌ k)
    (SimplexCategory.σ (n := 0) 0) (valueEquiv N i m)).trans ?_
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋1⦌ k ≫ SimplexCategory.σ (n := 0) 0) (𝟙 ⦋0⦌)]
  exact resAt_id P i 0 _

private theorem vertexComparison (hP : Cartesian M X P) (i : ConnIndex X) {a : ℕ} (k : Fin (a + 1)) :
    ∃ E : VertexPullback N i a k ≃ₗ[ringAt M i a] secAt P i a,
      ∀ b m, E (VertexPullback.tmul k b m) = b • atV P i k m := by
  obtain ⟨T, hT⟩ := compareExtend (vertexMap M i a k).toRingHom (secAt P i 0) (valueEquiv N i)
    (valueEquiv_smul N i)
  let v := (ConnIndex.chartHom (𝟙 i) (SimplexCategory.const ⦋0⦌ ⦋a⦌ k)).op
  let u := chartPullback (chartRings M X) P v
  have : IsIso u := hP v
  let D : (extendScalars (vertexMap M i a k).toRingHom).obj (secAt P i 0) ≃ₗ[ringAt M i a]
      secAt P i a := (asIso u).toLinearEquiv
  refine ⟨T.trans D, fun b m ↦ ?_⟩
  refine (congrArg D (hT b m)).trans ((map_smul D b _).trans ?_)
  exact congrArg (fun z : secAt P i a ↦ b • z)
    (chartPullback_one_tmul (chartRings M X) P v (valueEquiv N i m))

private def edgeEval (hP : Cartesian M X P) (i : ConnIndex X) : ConnTarget N i →+ secAt P i 1 :=
  (vertexComparison P hP i (0 : Fin 2)).choose.toAddEquiv.toAddMonoidHom.comp
    (ConnTarget.toPullback N i)

private theorem edgeEval_tmul (hP : Cartesian M X P) (i : ConnIndex X) (a : diagonalIdeal M i)
    (x : Value N i) :
    edgeEval P hP i (ConnTarget.tmul a x) = a.val • atV P i 0 x := by
  let E := vertexComparison P hP i (0 : Fin 2)
  exact (congrArg E.choose (ConnTarget.toPullback_tmul N i a x)).trans (E.choose_spec a.val x)

private theorem edgeEval_injective (hP : Cartesian M X P) (i : ConnIndex X) :
    Function.Injective (edgeEval P hP i) :=
  (vertexComparison P hP i (0 : Fin 2)).choose.injective.comp (connTarget_injective N i)

private theorem repeat_comparison (hP : Cartesian M X P) (i : ConnIndex X)
    (z : VertexPullback N i 1 0) :
    resAt P (𝟙 i) (SimplexCategory.σ (n := 0) 0)
      ((vertexComparison P hP i (0 : Fin 2)).choose z) =
      valueEquiv N i (augmentPullback N i z) := by
  let E := vertexComparison P hP i (0 : Fin 2)
  induction z using VertexTensor.inductionOn with
  | tmul b m =>
    have h := E.choose_spec b m
    refine (congrArg (resAt P (𝟙 i) (SimplexCategory.σ (n := 0) 0)) h).trans ?_
    rw [map_smulₛₗ, repeat_atV]
    exact (valueEquiv_smul N i (repeatVertex M i b) m).symm.trans
      (congrArg (valueEquiv N i) (augmentPullback_tmul N i b m).symm)
  | add x y hx hy =>
    let R := resAt P (𝟙 i) (SimplexCategory.σ (n := 0) 0)
    let L := R.toAddMonoidHom.comp E.choose.toAddEquiv.toAddMonoidHom
    let D := (valueEquiv N i).toAddMonoidHom.comp (augmentPullback N i)
    exact (map_add L x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add D x y).symm)

private theorem existsDifference (hP : Cartesian M X P) (i : ConnIndex X) :
    ∃ d : Value N i →+ ConnTarget N i,
      (∀ m, edgeEval P hP i (d m) = atV P i 1 m - atV P i 0 m) ∧
      ∀ b : ringAt M i 0, ∀ m, d (b • m) =
        ConnTarget.tmul (vertexDifference M i b) m + vertexMap M i 1 1 b • d m := by
  let E := (vertexComparison P hP i (0 : Fin 2)).choose
  let D := (vertexComparison P hP i (1 : Fin 2)).choose
  let T := (D.trans E.symm).toLinearMap
  have ht (m : Value N i) : E (T (VertexPullback.tmul 1 1 m)) = atV P i 1 m :=
    (E.apply_symm_apply _).trans (((vertexComparison P hP i (1 : Fin 2)).choose_spec 1 m).trans
      (one_smul _ _))
  have hn (m : Value N i) : augmentPullback N i (T (VertexPullback.tmul 1 1 m)) = m := by
    apply (valueEquiv N i).injective
    refine (repeat_comparison P hP i _).symm.trans ?_
    exact (congrArg (resAt P (𝟙 i) (SimplexCategory.σ (n := 0) 0)) (ht m)).trans
      (repeat_atV P i 1 m)
  obtain ⟨d, hd, hl⟩ := difference_leibniz N i T hn
  refine ⟨d, fun m ↦ (congrArg E (hd m)).trans ?_, hl⟩
  rw [map_sub, ht]
  exact congrArg (_ - ·) (((vertexComparison P hP i (0 : Fin 2)).choose_spec 1 m).trans
    (one_smul _ _))

/-- Paper: Complete Theorem III.4.3.1.3, p. 326. The difference of the two vertex sections. -/
def difference (hP : Cartesian M X P) (i : ConnIndex X) : Value N i →+ ConnTarget N i :=
  (existsDifference P hP i).choose

/-- The Leibniz rule for the normalized difference. -/
theorem difference_leibniz_rule (hP : Cartesian M X P) (i : ConnIndex X)
    (b : ringAt M i 0) (m : Value N i) :
    difference P hP i (b • m) =
      ConnTarget.tmul (vertexDifference M i b) m + vertexMap M i 1 1 b • difference P hP i m :=
  (existsDifference P hP i).choose_spec.2 b m

/-- Test a finite expansion of the connection on the two vertex sections. -/
theorem difference_iff (hP : Cartesian M X P) (i : ConnIndex X) (m : Value N i)
    {n : ℕ} (a : Fin n → diagonalIdeal M i) (x : Fin n → Value N i) :
    difference P hP i m = ∑ l, ConnTarget.tmul (a l) (x l) ↔
      atV P i (1 : Fin 2) m - atV P i 0 m = ∑ l, (a l).val • atV P i (0 : Fin 2) (x l) := by
  have h : edgeEval P hP i (difference P hP i m) = atV P i 1 m - atV P i 0 m :=
    (existsDifference P hP i).choose_spec.1 m
  rw [← (edgeEval_injective P hP i).eq_iff, h, map_sum]
  simp only [edgeEval_tmul]

/-- Compatibility with changes of presentation and order. -/
theorem difference_compatible (hP : Cartesian M X P) {i' i : ConnIndex X} (f : i' ⟶ i)
    (m : Value N i) :
    ConnTarget.change N f (difference P hP i m) = difference P hP i' (Value.change N f m) := by
  obtain ⟨n, a, x, h⟩ := tensorExpansion _ (difference P hP i m)
  have e : difference P hP i m = ∑ l, ConnTarget.tmul (a l) (x l) := h
  rw [e, map_sum]
  simp only [ConnTarget.change_tmul]
  symm
  apply (difference_iff P hP i' _ (fun l ↦ diagonalIdealMap f (a l)) (fun l ↦ Value.change N f (x l))).mpr
  have d := congrArg (resAt P f (𝟙 ⦋1⦌)) ((difference_iff P hP i m a x).mp e)
  simp only [map_sub, resAt_change, map_sum, map_smulₛₗ] at d
  simp only [diagonalIdealMap_val]
  exact d

variable {P} {Q : PresheafOfModules.{0} (chartRings M X ⋙ forget₂ _ RingCat)}

private def sectionMap (φ : P ⟶ Q) (i : ConnIndex X) (a : ℕ) :
    secAt P i a →ₗ[ringAt M i a] secAt Q i a :=
  (PresheafOfModules.Hom.app φ (op (i.chart ⦋a⦌))).hom

private theorem sectionMap_atV (φ : P ⟶ Q) (i : ConnIndex X) {a : ℕ}
    (k : Fin (a + 1)) (m : Value N i) :
    sectionMap φ i a (atV P i k m) =
      atV Q i k (Value.map ((zeroDegree M X).map φ) i m) := by
  refine (PresheafOfModules.naturality_apply φ
    (ConnIndex.chartHom (𝟙 i) (SimplexCategory.const ⦋0⦌ ⦋a⦌ k)).op (valueEquiv N i m)).trans ?_
  exact congrArg (resAt Q (𝟙 i) (SimplexCategory.const ⦋0⦌ ⦋a⦌ k))
    (Value.map_def ((zeroDegree M X).map φ) i m).symm

/-- All morphisms of Cartesian modules induce horizontal maps in degree zero. -/
theorem difference_map (hP : Cartesian M X P) (hQ : Cartesian M X Q) (φ : P ⟶ Q)
    (i : ConnIndex X) (m : Value N i) :
    difference Q hQ i (Value.map ((zeroDegree M X).map φ) i m) =
      ConnTarget.map ((zeroDegree M X).map φ) i (difference P hP i m) := by
  obtain ⟨n, a, x, h⟩ := tensorExpansion _ (difference P hP i m)
  have e : difference P hP i m = ∑ l, ConnTarget.tmul (a l) (x l) := h
  rw [e, map_sum]
  simp only [ConnTarget.map_tmul]
  apply (difference_iff Q hQ i _ a (fun l ↦ Value.map ((zeroDegree M X).map φ) i (x l))).mpr
  have d := congrArg (sectionMap φ i 1) ((difference_iff P hP i m a x).mp e)
  simp only [map_sub, sectionMap_atV, map_sum, map_smul] at d
  exact d

variable (P)

private theorem difference_edge (hP : Cartesian M X P) (i : ConnIndex X) (m : Value N i)
    {n : ℕ} (a : Fin n → diagonalIdeal M i) (x : Fin n → Value N i)
    (e : difference P hP i m = ∑ l, ConnTarget.tmul (a l) (x l))
    (j k : Fin 3) (hjk : j ≤ k) :
    ∑ l, edgeMap M i 2 j k hjk (a l).val • atV P i j (x l) =
      atV P i k m - atV P i j m := by
  let θ := SimplexCategory.mkOfLe j k hjk
  have d := congrArg (resAt P (𝟙 i) θ) ((difference_iff P hP i m a x).mp e)
  simp only [map_sub, resAt_vertex, map_sum, map_smulₛₗ] at d
  exact d.symm

private theorem difference_first (hP : Cartesian M X P) (i : ConnIndex X)
    (E : VertexPullback N i 2 0 ≃ₗ[ringAt M i 2] secAt P i 2)
    (hE : ∀ b m, E (VertexPullback.tmul 0 b m) = b • atV P i (0 : Fin 3) m)
    (m : Value N i) :
    E (ConnTarget.pullFirstEdge N i (difference P hP i m)) =
      atV P i 1 m - atV P i 0 m := by
  obtain ⟨n, a, x, h⟩ := tensorExpansion _ (difference P hP i m)
  have e : difference P hP i m = ∑ l, ConnTarget.tmul (a l) (x l) := h
  rw [e, map_sum, map_sum]
  simp only [ConnTarget.pullFirstEdge_tmul, hE]
  exact difference_edge P hP i m a x e 0 1 (by decide)

private theorem edge_sum {A B : Type} [CommRing A] [AddCommGroup B] [Module A B] {n : ℕ}
    (a b c : Fin n → A) (u v : Fin n → B) (m₀ m₁ m₂ : B)
    (h₁ : ∑ j, a j • u j = m₁ - m₀)
    (h₂ : ∑ j, b j • v j = m₂ - m₁)
    (h₃ : ∑ j, c j • u j = m₂ - m₀) :
    ∑ j, (a j + b j - c j) • u j + ∑ j, b j • (v j - u j) = 0 := by
  simp only [sub_smul, add_smul, smul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    h₁, h₂, h₃]
  abel

/-- Paper: Complete Definition III.4.3.1.2, p. 325, (III.4.3.1.5).
The three edge differences telescope after identifying the first pullback with the sections. -/
theorem difference_integrable (hP : Cartesian M X P)
    (i : ConnIndex X) (m : Value N i) {n : ℕ}
    (a : Fin n → diagonalIdeal M i) (x : Fin n → Value N i)
    (e : difference P hP i m = ∑ l, ConnTarget.tmul (a l) (x l)) :
    ∑ l, VertexPullback.tmul (0 : Fin 3)
        (edgeMap M i 2 0 1 (by decide) (a l).val + edgeMap M i 2 1 2 (by decide) (a l).val -
          edgeMap M i 2 0 2 (by decide) (a l).val) (x l) +
      ∑ l, edgeMap M i 2 1 2 (by decide) (a l).val •
        ConnTarget.pullFirstEdge N i (difference P hP i (x l)) = 0 := by
  obtain ⟨E, hE⟩ := vertexComparison P hP i (0 : Fin 3)
  apply E.injective
  simp only [map_zero, map_add, map_sum, map_smul, hE, difference_first P hP i E hE]
  exact edge_sum (fun l ↦ edgeMap M i 2 0 1 (by decide) (a l).val)
    (fun l ↦ edgeMap M i 2 1 2 (by decide) (a l).val)
    (fun l ↦ edgeMap M i 2 0 2 (by decide) (a l).val)
    (fun l ↦ atV P i (0 : Fin 3) (x l)) (fun l ↦ atV P i (1 : Fin 3) (x l))
    (atV P i 0 m) (atV P i 1 m) (atV P i 2 m)
    (difference_edge P hP i m a x e 0 1 (by decide))
    (difference_edge P hP i m a x e 1 2 (by decide))
    (difference_edge P hP i m a x e 0 2 (by decide))

private theorem atV_smul (i : ConnIndex X) {a : ℕ} (k : Fin (a + 1))
    (b : ringAt M i 0) (m : Value N i) :
    atV P i k (b • m) = vertexMap M i a k b • atV P i k m :=
  (congrArg (resAt P (𝟙 i) (SimplexCategory.const ⦋0⦌ ⦋a⦌ k))
    (valueEquiv_smul N i b m)).trans
      (map_smulₛₗ (resAt P (𝟙 i) (SimplexCategory.const ⦋0⦌ ⦋a⦌ k)) b (valueEquiv N i m))

private theorem atV_zero (i : ConnIndex X) (m : Value N i) :
    atV P i (0 : Fin 1) m = valueEquiv N i m := by
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
  exact (congrArg (fun θ ↦ resAt P (𝟙 i) θ (valueEquiv N i m)) h).trans (resAt_id P i 0 _)

private theorem atV_span (hP : Cartesian M X P) (i : ConnIndex X) (a : ℕ) (z : secAt P i a) :
    ∃ (n : ℕ) (b : Fin n → ringAt M i a) (x : Fin n → Value N i),
      z = ∑ l, b l • atV P i (0 : Fin (a + 1)) (x l) := by
  obtain ⟨E, hE⟩ := vertexComparison P hP i (0 : Fin (a + 1))
  obtain ⟨n, b, x, h⟩ := tensorExpansion _ (E.symm z)
  have e : E.symm z = ∑ l, VertexPullback.tmul 0 (b l) (x l) := h
  refine ⟨n, b, x, (E.apply_symm_apply z).symm.trans ?_⟩
  rw [e, map_sum]
  simp only [hE]

variable {P}

private theorem extendAtZero (hP : Cartesian M X P) (φ : N ⟶ (zeroDegree M X).obj Q)
    (i : ConnIndex X) (a : ℕ) :
    ∃ L : secAt P i a →ₗ[ringAt M i a] secAt Q i a, ∀ m,
      L (atV P i 0 m) = atV Q i 0 (Value.map φ i m) := by
  obtain ⟨E, hE⟩ := vertexComparison P hP i (0 : Fin (a + 1))
  let v := (atV Q i (0 : Fin (a + 1))).comp (Value.map φ i).toAddMonoidHom
  have hv (b : ringAt M i 0) (m : Value N i) :
      v (b • m) = (vertexMap M i a 0).toRingHom b • v m :=
    (congrArg (atV Q i (0 : Fin (a + 1))) (map_smul (Value.map φ i) b m)).trans
      (atV_smul Q i 0 b _)
  obtain ⟨T, hT⟩ := extendVertex (vertexMap M i a 0).toRingHom v hv
  refine ⟨T.comp E.symm.toLinearMap, fun m ↦ ?_⟩
  have he : E.symm (atV P i 0 m) = VertexPullback.tmul 0 1 m :=
    E.symm_apply_eq.mpr ((hE 1 m).trans (one_smul _ _)).symm
  exact (congrArg T he).trans ((hT 1 m).trans (one_smul _ _))

private theorem extendAtVertex (hP : Cartesian M X P) (hQ : Cartesian M X Q)
    (φ : N ⟶ (zeroDegree M X).obj Q)
    (hφ : ∀ i m, difference Q hQ i (Value.map φ i m) = ConnTarget.map φ i (difference P hP i m))
    (i : ConnIndex X) (a : ℕ) (L : secAt P i a →ₗ[ringAt M i a] secAt Q i a)
    (hL : ∀ m, L (atV P i 0 m) = atV Q i 0 (Value.map φ i m))
    (k : Fin (a + 1)) (m : Value N i) :
    L (atV P i k m) = atV Q i k (Value.map φ i m) := by
  obtain ⟨n, b, x, h⟩ := tensorExpansion _ (difference P hP i m)
  have e : difference P hP i m = ∑ l, ConnTarget.tmul (b l) (x l) := h
  have e' : difference Q hQ i (Value.map φ i m) =
      ∑ l, ConnTarget.tmul (b l) (Value.map φ i (x l)) := by
    rw [hφ, e, map_sum]
    simp only [ConnTarget.map_tmul]
  let θ : ⦋1⦌ ⟶ ⦋a⦌ := SimplexCategory.mkOfLe 0 k (Fin.zero_le _)
  have d := congrArg (resAt P (𝟙 i) θ) ((difference_iff P hP i m b x).mp e)
  have d' := congrArg (resAt Q (𝟙 i) θ)
    ((difference_iff Q hQ i _ b (fun l ↦ Value.map φ i (x l))).mp e')
  have h₀ : θ.toOrderHom 0 = 0 := rfl
  have h₁ : θ.toOrderHom 1 = k := rfl
  simp only [map_sub, resAt_vertex, h₀, h₁, map_sum, map_smulₛₗ] at d d'
  have eq := congrArg L d
  simp only [map_sub, map_sum, map_smul, hL] at eq
  exact sub_left_inj.mp (eq.trans d'.symm)

private theorem extend_natural (hP : Cartesian M X P)
    (φ : N ⟶ (zeroDegree M X).obj Q)
    (L : ∀ i a, secAt P i a →ₗ[ringAt M i a] secAt Q i a)
    (hL : ∀ i a (k : Fin (a + 1)) m, L i a (atV P i k m) = atV Q i k (Value.map φ i m))
    {i' i : ConnIndex X} (f : i' ⟶ i) {a b : ℕ} (θ : ⦋a⦌ ⟶ ⦋b⦌) (z : secAt P i a) :
    L i' b (resAt P f θ z) = resAt Q f θ (L i a z) := by
  have v (D : PresheafOfModules.{0} (chartRings M X ⋙ forget₂ _ RingCat))
      (m : Value ((zeroDegree M X).obj D) i) :
      resAt D f θ (atV D i 0 m) = atV D i' (θ.toOrderHom 0) (Value.change _ f m) := by
    have h := resAt_comp D f (𝟙 i) θ (𝟙 ⦋b⦌) (atV D i 0 m)
    rw [Category.comp_id, Category.comp_id] at h
    rw [← h, resAt_vertex, resAt_change]
  obtain ⟨n, c, x, rfl⟩ := atV_span P hP i a z
  simp only [map_sum, map_smulₛₗ, RingHom.id_apply, hL, v, Value.map_change]

private def indexOf (ch : DeformationChart X) : ConnIndex X := ⟨ch.Y, ch.U, ch.gen, ch.r⟩

private theorem zeroDegree_faithful (hP : Cartesian M X P) {φ ψ : P ⟶ Q}
    (h : (zeroDegree M X).map φ = (zeroDegree M X).map ψ) : φ = ψ := by
  have eq (i : ConnIndex X) (a : ℕ) (z : secAt P i a) : sectionMap φ i a z = sectionMap ψ i a z := by
    obtain ⟨n, c, x, rfl⟩ := atV_span P hP i a z
    simp only [map_sum, map_smul, sectionMap_atV, h]
  apply PresheafOfModules.hom_ext
  intro ch
  exact ModuleCat.hom_ext (LinearMap.ext (eq (indexOf ch.unop) ch.unop.a.len))

/-- Paper: Complete Theorem III.4.3.1.3, p. 326. A horizontal morphism extends uniquely
to the whole diagram, by scalar extension from the first vertex in each degree. -/
theorem lift_horizontal (hP : Cartesian M X P) (hQ : Cartesian M X Q)
    (φ : N ⟶ (zeroDegree M X).obj Q)
    (hφ : ∀ i m, difference Q hQ i (Value.map φ i m) = ConnTarget.map φ i (difference P hP i m)) :
    ∃! ψ : P ⟶ Q, (zeroDegree M X).map ψ = φ := by
  choose L hL using extendAtZero hP φ
  have hv := fun i a ↦ extendAtVertex hP hQ φ hφ i a (L i a) (hL i a)
  let ψ : P ⟶ Q :=
    { app := fun ch ↦ ModuleCat.homEquiv.symm (L (indexOf ch.unop) ch.unop.a.len)
      naturality := fun {u v} f ↦ by
        let k : indexOf v.unop ⟶ indexOf u.unop :=
          ⟨f.unop.y, f.unop.genMap, f.unop.levelLE⟩
        exact ModuleCat.hom_ext (LinearMap.ext (extend_natural hP φ L hv k
          (a := u.unop.a.len) (b := v.unop.a.len) f.unop.θ)) }
  have he (i : ConnIndex X) (m : Value N i) :
      L i 0 (valueEquiv N i m) =
        valueEquiv ((zeroDegree M X).obj Q) i (Value.map φ i m) := by
    exact (congrArg (L i 0) (atV_zero P i m).symm).trans
      ((hL i 0 m).trans (atV_zero Q i _))
  have hψ : (zeroDegree M X).map ψ = φ := by
    apply PresheafOfModules.hom_ext
    intro j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨m, rfl⟩ := (valueEquiv N j.unop).surjective x
    exact (he j.unop m).trans (Value.map_def φ j.unop m)
  exact ⟨ψ, hψ, fun χ hχ ↦ zeroDegree_faithful hP (hχ.trans hψ.symm)⟩

end Diagram

section Tensor

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
variable {X : (smoothBSchemes H).FullSubcategory}

/-- Base change along an arrow commutes with tensor products. -/
theorem cartesian_tensor {C : Type 1} [Category.{0} C] (R : Cᵒᵖ ⥤ CommRingCat.{0})
    (P Q : PresheafOfModules.{0} (R ⋙ forget₂ _ RingCat)) {i j : Cᵒᵖ}
    (f : i ⟶ j) (hP : IsIso (chartPullback R P f)) (hQ : IsIso (chartPullback R Q f)) :
    IsIso (chartPullback R (P ⊗ Q) f) := by
  have h : chartPullback R (P ⊗ Q) f =
      Functor.OplaxMonoidal.δ (extendScalars (R.map f).hom) (P.obj i) (Q.obj i) ≫
        (chartPullback R P f ⊗ₘ chartPullback R Q f) := by
    apply ((extendRestrictScalarsAdj (R.map f).hom).homEquiv _ _).injective
    rw [chartPullback_homEquiv]
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro x y
    have hx := chartPullback_one_tmul R P f x
    have hy := chartPullback_one_tmul R Q f y
    rw [extendRestrictScalarsAdj_unit_app_apply] at hx hy
    exact (congrArg₂ (fun a b ↦ a ⊗ₜ b) hx hy).symm
  have hδ : IsIso (Functor.OplaxMonoidal.δ (extendScalars (R.map f).hom) (P.obj i) (Q.obj i)) := by
    rw [← Functor.Monoidal.μIso_inv]
    infer_instance
  have ht : IsIso (chartPullback R P f ⊗ₘ chartPullback R Q f) := inferInstance
  rw [h]
  exact IsIso.comp_isIso' hδ ht

instance instCartesianMonoidal (M : IntegralModel c) (X : (smoothBSchemes H).FullSubcategory) :
    (Cartesian M X).IsMonoidal where
  prop_unit := fun {_ _} f ↦ (finiteCartesian_unit (chartRings M X)).2 f
  prop_tensor P Q hP hQ := fun {_ _} f ↦ cartesian_tensor (chartRings M X) P Q f (hP f) (hQ f)

@[instance_reducible] private def zeroBraided (M : IntegralModel c)
    (X : (smoothBSchemes H).FullSubcategory) : (zeroDegree M X).Braided where
  toMonoidal := (inferInstance :
    (PresheafOfModules.pushforward₀OfCommRingCat (degreeCharts ⦋0⦌) (chartRings M X)).Monoidal)
  braided P Q := by
    apply PresheafOfModules.hom_ext
    intro i
    exact ModuleCat.MonoidalCategory.tensor_ext fun _ _ ↦ rfl

/-- Restriction of Cartesian diagrams to vertices preserves the symmetric tensor product. -/
@[instance_reducible] def chartBraided (M : IntegralModel c)
    (X : (smoothBSchemes H).FullSubcategory) :
    ((Cartesian M X).ι ⋙ zeroDegree M X).Braided :=
  letI := zeroBraided M X
  inferInstance

/-- A tensor of morphisms acts on pure tensors componentwise. -/
theorem tensorValue_map {A B C D : VertexModules M X} (f : A ⟶ B) (g : C ⟶ D)
    (i : ConnIndex X) (x : Value A i) (y : Value C i) :
    Value.map (f ⊗ₘ g) i (tensorValue A C i x y) =
      tensorValue B D i (Value.map f i x) (Value.map g i y) := by
  apply (valueEquiv (B ⊗ D) i).injective
  rw [Value.map_def, tensorValue_def, tensorValue_def, Value.map_def, Value.map_def]
  rfl

private theorem tensor_expand {A L R : Type} [CommRing A] [AddCommGroup L] [Module A L]
    [AddCommGroup R] [Module A R] {n n' : ℕ} (a : Fin n → A) (a' : Fin n' → A)
    (x : Fin n → L) (x' : Fin n' → R) (u v : L) (u' v' : R)
    (h : v - u = ∑ l, a l • x l) (h' : v' - u' = ∑ l, a' l • x' l) :
    v ⊗ₜ[A] v' - u ⊗ₜ[A] u' =
      ∑ l, a l • (x l ⊗ₜ[A] u') + ∑ j, a' j • (u ⊗ₜ[A] x' j) +
      ∑ l, ∑ j, (a l * a' j) • (x l ⊗ₜ[A] x' j) := by
  rw [sub_eq_iff_eq_add.mp h, sub_eq_iff_eq_add.mp h']
  rw [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_add,
    TensorProduct.sum_tmul, TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  simp only [TensorProduct.tmul_sum, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, ← mul_smul, mul_comm]
  abel

variable (P Q : (Cartesian M X).FullSubcategory)
local notation "U" => Functor.obj (zeroDegree M X) P.obj
local notation "V" => Functor.obj (zeroDegree M X) Q.obj

private def pair (i : ConnIndex X) (x : Value U i) (y : Value V i) :
    Value ((zeroDegree M X).obj (P.obj ⊗ Q.obj)) i :=
  letI := chartBraided M X
  Value.map (Functor.LaxMonoidal.μ ((Cartesian M X).ι ⋙ zeroDegree M X) P Q) i
    (tensorValue U V i x y)

private theorem atV_pair (i : ConnIndex X) (k : Fin 2) (x : Value U i) (y : Value V i) :
    atV (P.obj ⊗ Q.obj) i k (pair P Q i x y) =
      (atV P.obj i k x ⊗ₜ[ringAt M i 1] atV Q.obj i k y :) := by
  have he : valueEquiv ((zeroDegree M X).obj (P.obj ⊗ Q.obj)) i (pair P Q i x y) =
      (valueEquiv U i x ⊗ₜ[(vertexRings M X).obj (op i)] valueEquiv V i y :) := by
    let := chartBraided M X
    let m := Functor.LaxMonoidal.μ ((Cartesian M X).ι ⋙ zeroDegree M X) P Q
    refine (Value.map_def m i (tensorValue U V i x y)).trans ?_
    exact congrArg (PresheafOfModules.Hom.app m (op i)) (tensorValue_def U V i x y)
  exact congrArg (resAt (P.obj ⊗ Q.obj) (𝟙 i) (SimplexCategory.const ⦋0⦌ ⦋1⦌ k)) he

/-- Paper: Complete Theorem III.4.3.1.3, p. 326. The tensor of two vertex
comparisons contributes a mixed term with the product of the two coefficients. -/
theorem difference_tensor (i : ConnIndex X) (m : Value U i) (m' : Value V i)
    {n n' : ℕ} (a : Fin n → diagonalIdeal M i) (x : Fin n → Value U i)
    (a' : Fin n' → diagonalIdeal M i) (x' : Fin n' → Value V i) :
    letI := chartBraided M X
    let t (y : Value U i) (y' : Value V i) :=
      Value.map (Functor.LaxMonoidal.μ ((Cartesian M X).ι ⋙ zeroDegree M X) P Q) i
        (tensorValue U V i y y')
    difference P.obj P.property i m = ∑ l, ConnTarget.tmul (a l) (x l) →
    difference Q.obj Q.property i m' = ∑ l, ConnTarget.tmul (a' l) (x' l) →
    difference (P ⊗ Q).obj (P ⊗ Q).property i (t m m') =
      ∑ l, ConnTarget.tmul (a l) (t (x l) m') + ∑ l, ConnTarget.tmul (a' l) (t m (x' l)) +
        ∑ l, ∑ j, ConnTarget.tmul (a l * a' j) (t (x l) (x' j)) := by
  intro _ e e'
  let hPQ : Cartesian M X (P.obj ⊗ Q.obj) := (P ⊗ Q).property
  let E := edgeEval (P.obj ⊗ Q.obj) hPQ i
  have h (y : Value U i) (y' : Value V i) :
      E (difference (P.obj ⊗ Q.obj) hPQ i (pair P Q i y y')) =
        (atV P.obj i (1 : Fin 2) y ⊗ₜ[ringAt M i 1] atV Q.obj i (1 : Fin 2) y') -
        (atV P.obj i (0 : Fin 2) y ⊗ₜ[ringAt M i 1] atV Q.obj i (0 : Fin 2) y') := by
    refine ((existsDifference _ hPQ i).choose_spec.1 (pair P Q i y y')).trans ?_
    rw [atV_pair, atV_pair]
    rfl
  apply edgeEval_injective (P.obj ⊗ Q.obj) hPQ i
  refine (h m m').trans ?_
  have ht (b : diagonalIdeal M i) (y : Value U i) (y' : Value V i) :
      E (ConnTarget.tmul b (pair P Q i y y')) =
        b.val • (atV P.obj i (0 : Fin 2) y ⊗ₜ[ringAt M i 1] atV Q.obj i (0 : Fin 2) y') := by
    refine (edgeEval_tmul _ hPQ i b _).trans ?_
    rw [atV_pair]
    rfl
  refine (tensor_expand (fun l ↦ (a l).val) (fun j ↦ (a' j).val)
    (fun l ↦ atV P.obj i (0 : Fin 2) (x l)) (fun j ↦ atV Q.obj i (0 : Fin 2) (x' j))
    _ _ _ _ ((difference_iff P.obj P.property i m a x).mp e)
    ((difference_iff Q.obj Q.property i m' a' x').mp e')).trans ?_
  change _ = E (∑ l, ConnTarget.tmul (a l) (pair P Q i (x l) m') +
    ∑ j, ConnTarget.tmul (a' j) (pair P Q i m (x' j)) +
    ∑ l, ∑ j, ConnTarget.tmul (a l * a' j) (pair P Q i (x l) (x' j)))
  simp only [map_add, map_sum, ht]
  rfl

end Tensor

section Pasting

variable {C : Type 1} [Category.{0} C] (R : Cᵒᵖ ⥤ CommRingCat.{0})
    (P : PresheafOfModules.{0} (R ⋙ forget₂ _ RingCat)) {i j k : Cᵒᵖ}

/-- Check the Cartesian property on scalar-extension generators with an independent
presentation of both modules. -/
theorem cartesian_of_equiv (f : i ⟶ j)
    {N : Type} [AddCommGroup N] [Module (R.obj i) N]
    (e : N ≃+ P.obj i) (he : ∀ (b : R.obj i) m, e (b • m) = b • e m)
    (E : VertexTensor (R.map f).hom (R.obj j) N ≃ₗ[R.obj j] P.obj j)
    (hE : ∀ m, E (VertexTensor.tmul (R.map f).hom (1 : R.obj j) m) = P.map f (e m)) :
    IsIso (chartPullback R P f) := by
  obtain ⟨T, hT⟩ := compareExtend (R.map f).hom (P.obj i) e he
  let D : (extendScalars (R.map f).hom).obj (P.obj i) ≅ P.obj j :=
    (T.symm.trans E).toModuleIso
  have eq : chartPullback R P f = D.hom := by
    apply ext_gen
    intro x
    obtain ⟨m, rfl⟩ := e.surjective x
    have h : T.symm (gen (R.map f).hom (e m)) = VertexTensor.tmul (R.map f).hom (1 : R.obj j) m :=
      T.symm_apply_eq.mpr ((hT 1 m).trans (one_smul _ _)).symm
    exact (chartPullback_one_tmul R P f (e m)).trans ((hE m).symm.trans (congrArg E h.symm))
  rw [eq]
  infer_instance

/-- If the first leg of a triangle is Cartesian, its second leg is Cartesian
exactly when the composite is. -/
theorem cartesian_comp_iff (f : i ⟶ j) (g : j ⟶ k) (q : i ⟶ k) (h : f ≫ g = q)
    (hf : IsIso (chartPullback R P f)) :
    IsIso (chartPullback R P q) ↔ IsIso (chartPullback R P g) := by
  have w : (R.map q).hom = (R.map g).hom.comp (R.map f).hom :=
    congrArg CommRingCat.Hom.hom ((congrArg R.map h.symm).trans (R.map_comp f g))
  let E : (extendScalars (R.map q).hom).obj (P.obj i) ≅
      (extendScalars (R.map g).hom).obj ((extendScalars (R.map f).hom).obj (P.obj i)) :=
    eqToIso (congrArg (fun r ↦ (extendScalars r).obj (P.obj i)) w) ≪≫
      (extendScalarsComp (R.map f).hom (R.map g).hom).app (P.obj i)
  have ht {a b : R.obj i →+* R.obj k} (u : a = b) (x : P.obj i) :
      (eqToIso (congrArg (fun r ↦ (extendScalars r).obj (P.obj i)) u)).hom (gen a x) = gen b x := by
    subst b
    rfl
  have eq : chartPullback R P q = E.hom ≫ (extendScalars (R.map g).hom).map (chartPullback R P f) ≫
      chartPullback R P g := by
    apply ext_gen
    intro x
    have he : E.hom (gen (R.map q).hom x) = gen (R.map g).hom (gen (R.map f).hom x) := by
      exact (congrArg ((extendScalarsComp (R.map f).hom (R.map g).hom).app (P.obj i)).hom
        (ht w x)).trans (extendScalarsComp_hom_app_one_tmul (R.map f).hom (R.map g).hom (P.obj i) x)
    simp only [ModuleCat.comp_apply, he, map_gen]
    have H (a b : Cᵒᵖ) (u : a ⟶ b) (z : P.obj a) :
        chartPullback R P u (gen (R.map u).hom z) = P.map u z := chartPullback_one_tmul R P u z
    rw [H, H, H, ← P.map_comp_apply]
    exact P.congr_map_apply h.symm x
  rw [eq, isIso_comp_left_iff, isIso_comp_left_iff]

/-- The Cartesian property is invariant under an isomorphism of presheaves. -/
theorem cartesian_of_iso {Q : PresheafOfModules.{0} (R ⋙ forget₂ _ RingCat)}
    (e : P ≅ Q) (f : i ⟶ j) (hf : IsIso (chartPullback R P f)) :
    IsIso (chartPullback R Q f) := by
  let a : P.obj i ≅ Q.obj i := (PresheafOfModules.evaluation _ i).mapIso e
  let b : P.obj j ≅ Q.obj j := (PresheafOfModules.evaluation _ j).mapIso e
  have eq : (extendScalars (R.map f).hom).map a.hom ≫ chartPullback R Q f =
      chartPullback R P f ≫ b.hom := by
    apply ext_gen
    intro x
    simp only [ModuleCat.comp_apply, map_gen]
    exact (chartPullback_one_tmul R Q f (a.hom x)).trans
      ((PresheafOfModules.naturality_apply e.hom f x).symm.trans
        (congrArg b.hom (chartPullback_one_tmul R P f x).symm))
  rw [← isIso_comp_left_iff ((extendScalars (R.map f).hom).map a.hom), eq]
  infer_instance

end Pasting
end Masullo.ADIII.LTCrystals.Pullback
