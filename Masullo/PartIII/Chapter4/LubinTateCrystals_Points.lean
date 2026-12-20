module

public import Masullo.PartIII.Chapter4.LubinTateCrystals.Basic_Pullback
public import Masullo.PartIII.Chapter4.RamifiedCrystallineSite.Pushforward
import Masullo.PartIII.Chapter4.LubinTateCrystals_Points_Imports

/-! Scalar extension on lifts in the proof of Complete III.4.3.5.1, p. 334.
Finite projectivity gives coordinates which commute with every change of target ring.
They reduce gluing at any fixed lift to the sheaf property of functions. -/

public section
noncomputable section
namespace Masullo.ADIII.LTCrystals.Points

open NumberField IsDedekindDomain CategoryTheory Opposite AlgebraicGeometry
open scoped TensorProduct

section Tensors

variable {A B D E : Type} [CommRing A] [CommRing B] [CommRing D] [CommRing E]
    {V W : Type} [AddCommGroup V] [Module A V] [AddCommGroup W] [Module B W]

/-- Scalar extension across a commuting square. -/
@[expose] def send {p : A →+* D} {q : B →+* E} (u : A →+* B) (v : D →+* E)
    (h : ∀ a, v (p a) = q (u a)) (l : V →ₛₗ[u] W) :
    VertexTensor p D V →ₛₗ[v] VertexTensor q E W :=
  let j : D →ₛₗ[v] E := { __ := v.toAddMonoidHom, map_smul' := map_mul v }
  { __ := VertexTensor.map p (q := q) u v h j l
    map_smul' := VertexTensor.map_smul p (q := q) u v h j l }

/-- Formula for the tensor map on simple tensors. -/
theorem send_tmul {p : A →+* D} {q : B →+* E} (u : A →+* B) (v : D →+* E)
    (h : ∀ a, v (p a) = q (u a)) (l : V →ₛₗ[u] W) (d : D) (x : V) :
    send u v h l (VertexTensor.tmul p d x) = VertexTensor.tmul q (v d) (l x) :=
  VertexTensor.map_tmul p (q := q) u v h _ l d x

/-- Change just the ring of the thickening. -/
@[expose] def pull (p : A →+* D) (v : D →+* E) :
    VertexTensor p D V →ₛₗ[v] VertexTensor (v.comp p) E V :=
  send (RingHom.id A) v (fun _ ↦ rfl) LinearMap.id

theorem pull_tmul (p : A →+* D) (v : D →+* E) (d : D) (x : V) :
    pull p v (VertexTensor.tmul p d x) = VertexTensor.tmul (v.comp p) (v d) x :=
  send_tmul (RingHom.id A) v (fun _ ↦ rfl) (LinearMap.id (R := A)) d x

/-- A finite system of generators and coordinate functionals splitting the module. -/
theorem frame (A V : Type) [CommRing A] [AddCommGroup V] [Module A V]
    [Module.Finite A V] [Module.Projective A V] :
    ∃ (n : ℕ) (x : Fin n → V) (l : Fin n → V →ₗ[A] A), ∀ m, ∑ i, l i m • x i = m := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' A V
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  let e := Pi.basisFun A (Fin n)
  refine ⟨n, fun i ↦ f (e i), fun i ↦ (e.coord i).comp g, fun m ↦ ?_⟩
  have h := congrArg f (e.sum_repr (g m))
  rw [map_sum] at h
  simp only [map_smul] at h
  exact h.trans (DFunLike.congr_fun hg m)

/-- Apply a coordinate functional after base change. -/
def coeff (p : A →+* D) (l : V →ₗ[A] A) : VertexTensor p D V →ₗ[D] D :=
  (Pullback.extendVertex p (p.toAddMonoidHom.comp l.toAddMonoidHom)
    (fun a x ↦ (congrArg p (map_smul l a x)).trans (map_mul p a (l x)))).choose

theorem coeff_tmul (p : A →+* D) (l : V →ₗ[A] A) (b : D) (x : V) :
    coeff p l (VertexTensor.tmul p b x) = b * p (l x) :=
  (Pullback.extendVertex p (p.toAddMonoidHom.comp l.toAddMonoidHom)
    (fun a x ↦ (congrArg p (map_smul l a x)).trans (map_mul p a (l x)))).choose_spec b x

theorem coeff_pull (p : A →+* D) (v : D →+* E) (l : V →ₗ[A] A) (z : VertexTensor p D V) :
    coeff (v.comp p) l (pull p v z) = v (coeff p l z) := by
  induction z using VertexTensor.inductionOn with
  | tmul b x => rw [pull_tmul, coeff_tmul, coeff_tmul, RingHom.comp_apply, map_mul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

theorem expand (p : A →+* D) {n : ℕ} (x : Fin n → V) (l : Fin n → V →ₗ[A] A)
    (h : ∀ m, ∑ i, l i m • x i = m) (z : VertexTensor p D V) :
    ∑ i, coeff p (l i) z • VertexTensor.tmul p (1 : D) (x i) = z := by
  induction z using VertexTensor.inductionOn with
  | tmul b m =>
    let t : V →+ VertexTensor p D V := AddMonoidHom.mk' (VertexTensor.tmul p b)
      (VertexTensor.tmul_add p b)
    refine Eq.trans ?_ ((map_sum t _ _).symm.trans (congrArg t (h m)))
    apply Finset.sum_congr rfl
    intro i _
    rw [coeff_tmul, VertexTensor.smul_tmul, smul_eq_mul, mul_one, mul_comm]
    exact (VertexTensor.tmul_smul p _ b _).symm
  | add z w hz hw => simp only [map_add, add_smul, Finset.sum_add_distrib, hz, hw]

theorem projective (p : A →+* D) [Module.Finite A V] [Module.Projective A V] :
    Module.Finite D (VertexTensor p D V) ∧ Module.Projective D (VertexTensor p D V) := by
  obtain ⟨n, x, l, h⟩ := frame A V
  let f := (Pi.basisFun D (Fin n)).constr D (fun i ↦ VertexTensor.tmul p (1 : D) (x i))
  let g := LinearMap.pi (fun i ↦ coeff p (l i))
  have he : f.comp g = LinearMap.id := by
    ext z
    rw [LinearMap.comp_apply, Module.Basis.constr_apply_fintype]
    exact expand p x l h z
  exact ⟨Module.Finite.of_surjective f (Function.RightInverse.surjective
    (show Function.RightInverse g f from fun z ↦ DFunLike.congr_fun he z)),
    Module.Projective.of_split g f he⟩

end Tensors

section Change

variable {A D E : Type} [CommRing A] [CommRing D] [CommRing E]
    {V : Type} [AddCommGroup V] [Module A V] {N L : Type 1}
    [AddCommGroup N] [Module D N] [AddCommGroup L] [Module E L]

/-- Test the base-change map on a common set of vertex generators. -/
theorem base_bijective (p : A →+* D) (v : D →+* E)
    (e : N ≃ₗ[D] VertexTensor p D V) (k : L ≃ₗ[E] VertexTensor (v.comp p) E V)
    [Module.Finite A V] [Module.Projective A V] :
    letI := v.toAlgebra
    letI : Module D L := Module.compHom L v
    ∀ f : E ⊗[D] N →ₗ[D] L, (∀ (a : E) (m : N),
      k (f (a ⊗ₜ[D] m)) = a • pull p v (e m)) → Function.Bijective f := by
  let := v.toAlgebra
  let : Module D L := Module.compHom L v
  intro f hf
  obtain ⟨n, x, l, h⟩ := frame A V
  let m := fun i ↦ e.symm (VertexTensor.tmul p (1 : D) (x i))
  let g : L →+ E ⊗[D] N := AddMonoidHom.mk'
    (fun y ↦ ∑ i, coeff (v.comp p) (l i) (k y) ⊗ₜ[D] m i)
    (fun a b ↦ by simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib])
  have hg (y : L) : g y = ∑ i, coeff (v.comp p) (l i) (k y) ⊗ₜ[D] m i := rfl
  have hgf : Function.LeftInverse g f := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add _ _ ha hb => rw [map_add, map_add, ha, hb]
    | tmul a y =>
      have hy : ∑ i, coeff p (l i) (e y) • m i = y := by
        apply e.injective
        simp only [map_sum, map_smul, m, LinearEquiv.apply_symm_apply]
        exact expand p x l h _
      rw [hg, hf, ← show a ⊗ₜ[D] (∑ i, coeff p (l i) (e y) • m i) = a ⊗ₜ[D] y by rw [hy],
        TensorProduct.tmul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, coeff_pull, ← TensorProduct.smul_tmul, smul_eq_mul, mul_comm]
      rfl
  refine ⟨hgf.injective, Function.RightInverse.surjective (g := g) ?_⟩
  intro y
  apply k.injective
  rw [hg, map_sum, map_sum]
  simp only [hf, m, LinearEquiv.apply_symm_apply, pull_tmul, map_one]
  exact expand _ x l h _

end Change

section Gluing

variable {F H : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Algebra F H]
variable {g : Ground F H} {c : CoherentGenerators g} {M : IntegralModel c}
    {X : Over (specB H)}

local notation "Site" => RamifiedCrisObj M X
variable {T U Z : RamifiedCrisObj M X}

/-- Ring map on ambient global sections. -/
@[expose] def res (f : U ⟶ T) : Γ(T.T.left, ⊤) →+* Γ(U.T.left, ⊤) := f.t.left.appTop.hom

theorem res_comp (f : U ⟶ T) (k : Z ⟶ U) (x : Γ(T.T.left, ⊤)) :
    res (k ≫ f) x = res k (res f x) :=
  ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop k.t.left f.t.left) x

theorem res_id (T : Site) (x : Γ(T.T.left, ⊤)) : res (𝟙 T) x = x :=
  ConcreteCategory.congr_hom (@Scheme.Hom.id_appTop T.T.left) x

theorem res_scalar (f : U ⟶ T) (b : 𝓞 H) :
    res f (overSpecBAlgMap (T := T.T) ⊤ b) = overSpecBAlgMap (T := U.T) ⊤ b := by
  let : Algebra (𝓞 H) Γ(T.T.left, ⊤) := (overSpecBAlgMap (T := T.T) ⊤).toAlgebra
  let : Algebra (𝓞 H) Γ(U.T.left, ⊤) := (overSpecBAlgMap (T := U.T) ⊤).toAlgebra
  let : Algebra (𝓞 H) Γ(U.T.left, f.t.left ⁻¹ᵁ ⊤) :=
    (overSpecBAlgMap (T := U.T) (f.t.left ⁻¹ᵁ ⊤)).toAlgebra
  exact (DFunLike.congr_fun (overSpecBAlgHom_toRingHom f.t ⊤) _).symm.trans
    ((overSpecBAlgHom f.t ⊤).commutes b)

section Ambient

open Limits

-- Work with the ambient functions directly, so the restrictions are appTop.
theorem thickening_surjective (T : RamifiedCrisObj M X) : Function.Surjective T.i.base := by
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

private theorem scheme_lift_etale_unique {U V A B : Scheme.{0}} (i : U ⟶ V)
    [UniversalHomeomorphism i] (f : B ⟶ A) [Etale f] (v : V ⟶ A)
    (u : U ⟶ B) (hu : u ≫ f = i ≫ v) :
    ∃! q : V ⟶ B, q ≫ f = v ∧ i ≫ q = u := by
  let s := pullback.lift u i hu
  have hs : s ≫ pullback.snd f v = i := pullback.lift_snd _ _ _
  obtain ⟨σ, ⟨hσ₁, hσ₂⟩, hσu⟩ := Stacks.Etale.existsUnique_section_of_universalHomeomorphism
    i (pullback.snd f v) s hs
  refine ⟨σ ≫ pullback.fst f v, ⟨?_, ?_⟩, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, hσ₁, Category.id_comp]
  · rw [← Category.assoc, hσ₂, pullback.lift_fst]
  · rintro q ⟨hq₁, hq₂⟩
    have hqcond : q ≫ f = (𝟙 V) ≫ v := by rw [hq₁, Category.id_comp]
    have hq' : pullback.lift q (𝟙 V) hqcond = σ := by
      refine hσu _ ⟨pullback.lift_snd _ _ _, pullback.hom_ext ?_ ?_⟩
      · rw [Category.assoc, pullback.lift_fst, hq₂, pullback.lift_fst]
      · rw [Category.assoc, pullback.lift_snd, Category.comp_id, hs]
    rw [← hq', pullback.lift_fst]

variable (M)

/-- Descent only requires a commuting square of thickenings with an ambient pullback.
The universal property in schemes suffices to test matching on every overlap. -/
private def liftsEtaleSquares (X : Over (specB H)) : Prop :=
  ∀ {A B T : RamifiedCrisObj M X} (f : A ⟶ T) (g : B ⟶ T),
    IsRamifiedCrisEtaleArrow M g →
    ∃ (D : RamifiedCrisObj M X) (p : D ⟶ A) (q : D ⟶ B),
      p ≫ f = q ≫ g ∧ IsRamifiedCrisEtaleArrow M p ∧
      IsPullback p.t.left q.t.left f.t.left g.t.left

private theorem liftThroughCartesian {B D T : RamifiedCrisObj M X}
    (g : B ⟶ T) (hg : IsRamifiedCrisEtaleArrow M g) (k : D ⟶ T)
    (q : D.T.left ⟶ B.T.left) (hq : q ≫ g.t.left = k.t.left) :
    ∃ b : D ⟶ B, k = b ≫ g ∧ b.t.left = q := by
  obtain ⟨u, hu, hv⟩ := hg.2.exists_lift (D.i ≫ q) k.u.left
    (by rw [Category.assoc, hq, k.comm])
  have huX : u ≫ B.U.hom = D.U.hom := by
    have h : g.u.left ≫ T.U.hom = B.U.hom := g.u.w
    rw [← h, ← Category.assoc, hv]
    exact k.u.w
  let a : D.U ⟶ B.U := MorphismProperty.Over.homMk u huX
  obtain ⟨b, ⟨hb, hbu⟩, _⟩ := RamifiedCrisObj.cartesian_lift_unique g hg k a
    (MorphismProperty.Over.Hom.ext hv)
  have := D.isClosed
  have : UniversalHomeomorphism D.i :=
    Stacks.Etale.universalHomeomorphism_of_isClosedImmersion_of_surjective D.i
      (thickening_surjective D)
  have := hg.1
  refine ⟨b, hb.symm, ?_⟩
  obtain ⟨_, _, huq⟩ := scheme_lift_etale_unique D.i g.t.left k.t.left (D.i ≫ q)
    (by rw [Category.assoc, hq])
  exact (huq _ ⟨congrArg (fun f : D ⟶ T ↦ f.t.left) hb, by rw [b.comm, hbu]; exact hu⟩).trans
    (huq _ ⟨hq, rfl⟩).symm

private theorem etaleSquares (X : Over (specB H)) : liftsEtaleSquares M X := by
  intro A B T f g hg
  let := hg.1
  obtain ⟨D, a, e, ha, he⟩ := A.exists_etale_lift (pullback.fst f.t.left g.t.left)
  let q := e.hom ≫ pullback.snd f.t.left g.t.left
  have hw : q ≫ g.t.left = a.t.left ≫ f.t.left := by
    rw [he, Category.assoc, Category.assoc, pullback.condition]
  obtain ⟨b, hb, hq⟩ := liftThroughCartesian M g hg (a ≫ f) q hw
  exact ⟨D, a, b, hb, ha, IsPullback.of_iso_pullback
    ⟨hw.symm.trans (congrArg (· ≫ g.t.left) hq.symm)⟩ e he.symm hq.symm⟩

private theorem pullbackCover (L : liftsEtaleSquares M X)
    {T A : RamifiedCrisObj M X} (s : Sieve T) (hs : ContainsRamifiedCrisCover M T s)
    (f : A ⟶ T) : ContainsRamifiedCrisCover M A (s.pullback f) := by
  intro x
  obtain ⟨B, g, hg, he, y, hy⟩ := hs (f.t.left.base x)
  obtain ⟨D, p, q, h, hp, H⟩ := L f g he
  obtain ⟨z, hz, _⟩ := Scheme.exists_preimage_of_isPullback H x y hy.symm
  refine ⟨D, p, ?_, hp, z, hz⟩
  rw [Sieve.pullback_apply, h]
  exact s.downward_closed hg q

private def ambient (X : Over (specB H)) : RamifiedCrisObj M X ⥤ Scheme.{0} where
  obj T := T.T.left
  map f := f.t.left
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem ambientCover {T : RamifiedCrisObj M X}
    {A : T.T.left → RamifiedCrisObj M X} (f : ∀ i, A i ⟶ T)
    (he : ∀ i, IsRamifiedCrisEtaleArrow M (f i))
    (hc : ∀ i, i ∈ Set.range (f i).t.left.base) :
    Presieve.IsSheafFor (Scheme.Γ ⋙ forget CommRingCat)
      (Presieve.ofArrows (fun i ↦ (A i).T.left) (fun i ↦ (f i).t.left)) := by
  apply Stacks.Sites.isSheaf_fpqcTopology_globalSections.isSheafFor
  apply Scheme.fppfTopology_le_fpqcTopology
  apply Precoverage.generate_mem_toGrothendieck
  apply (Scheme.ofArrows_mem_precoverage_iff
    (@AlgebraicGeometry.Flat ⊓ @AlgebraicGeometry.LocallyOfFinitePresentation)).2
  refine ⟨fun i ↦ ⟨i, hc i⟩, fun i ↦ ?_⟩
  have : AlgebraicGeometry.Etale (f i).t.left := (he i).1
  exact ⟨inferInstance, inferInstance⟩

private theorem ambientSep {T : RamifiedCrisObj M X} (s : Sieve T)
    (hs : ContainsRamifiedCrisCover M T s) :
    Presieve.IsSeparatedFor ((ambient M X).op ⋙ Scheme.Γ ⋙ forget CommRingCat) s.arrows := by
  choose A f hf he hc using hs
  intro x a b ha hb
  apply (ambientCover M f he hc).isSeparatedFor.ext (t₁ := a) (t₂ := b)
  rintro _ _ ⟨i⟩
  exact (ha (f i) (hf i)).trans (hb (f i) (hf i)).symm

private theorem restrictFromSquare (P : Scheme.{0}ᵒᵖ ⥤ Type)
    {A B D T Z : Scheme.{0}} {p : D ⟶ A} {q : D ⟶ B} {f : A ⟶ T} {g : B ⟶ T}
    (H : IsPullback p q f g) (a : Z ⟶ A) (b : Z ⟶ B) (hab : a ≫ f = b ≫ g)
    (x : P.obj (op A)) (y : P.obj (op B)) (hm : P.map p.op x = P.map q.op y) :
    P.map a.op x = P.map b.op y := by
  obtain ⟨l, ha, hb⟩ := H.exists_lift a b hab
  rw [← ha, ← hb, op_comp, op_comp, P.map_comp, P.map_comp,
    types_comp_apply, types_comp_apply, hm]

/-- Glue on a point-indexed subfamily by descent of functions on schemes, then use
separatedness on pullback covers to recover the original sieve. -/
private theorem ambientDescent (L : liftsEtaleSquares M X)
    {T : RamifiedCrisObj M X} (s : Sieve T) (hs : ContainsRamifiedCrisCover M T s) :
    Presieve.IsSheafFor ((ambient M X).op ⋙ Scheme.Γ ⋙ forget CommRingCat) s.arrows := by
  let P := Scheme.Γ.{0} ⋙ forget CommRingCat
  let Q := (ambient M X).op ⋙ P
  choose A f hf he hc using hs
  let R := Presieve.ofArrows A f
  have hR : R ≤ s.arrows := by rintro _ _ ⟨i⟩; exact hf i
  have hgen : (Sieve.generate R).arrows ≤ s.arrows := (Sieve.generate_le_iff R s).2 hR
  have hcov : ContainsRamifiedCrisCover M T (Sieve.generate R) :=
    fun i ↦ ⟨A i, f i, Sieve.le_generate R _ _ (.mk i), he i, hc i⟩
  refine Presieve.isSheafFor_subsieve_aux Q hgen ?_
    (fun _ k _ ↦ ambientSep M _ (pullbackCover M L _ hcov k))
  rw [← Presieve.isSheafFor_iff_generate, Presieve.isSheafFor_arrows_iff]
  intro x hx
  apply (Presieve.isSheafFor_arrows_iff _ _).mp (ambientCover M f he hc) x
  intro i j Z a b hab
  obtain ⟨D, p, q, h, _, H⟩ := L (f i) (f j) (he j)
  exact restrictFromSquare P H a b hab (x i) (x j) (hx i j D p q h)

private theorem functions_sheaf {M : IntegralModel c} :
    Presieve.IsSheaf (ramifiedCrisTopology M X) ((ambient M X).op ⋙ Scheme.Γ ⋙ forget CommRingCat) := by
  let Q := (ambient M X).op ⋙ Scheme.Γ ⋙ forget CommRingCat
  have le : ramifiedCrisTopology M X ≤ Sheaf.finestTopologySingle Q := by
    apply sInf_le
    intro T s hs A f
    exact ambientDescent M (etaleSquares M X) _ (pullbackCover M (etaleSquares M X) s hs f)
  intro T s hs
  have h := le T hs T (𝟙 T)
  rw [Sieve.pullback_id] at h
  exact h

end Ambient

variable {S : Sieve T}
theorem separated (hs : S ∈ ramifiedCrisTopology M X T) {x y : Γ(T.T.left, ⊤)}
    (h : ∀ ⦃U : Site⦄ (f : U ⟶ T), S f → res f x = res f y) : x = y := by
  have he := (functions_sheaf S hs).isSeparatedFor.ext
    (t₁ := x) (t₂ := y) (fun _ f hf ↦ h f hf)
  exact he

private theorem glue (hs : S ∈ ramifiedCrisTopology M X T) (x : ∀ ⦃U : Site⦄ (f : U ⟶ T), S f → Γ(U.T.left, ⊤))
    (h : ∀ ⦃U Z : Site⦄ (f : U ⟶ T) (k : Z ⟶ U) (hf : S f),
      res k (x f hf) = x (k ≫ f) (S.downward_closed hf k)) :
    ∃ y : Γ(T.T.left, ⊤), ∀ ⦃U : Site⦄ (f : U ⟶ T) (hf : S f), res f y = x f hf := by
  let s : Presieve.FamilyOfElements ((ambient M X).op ⋙ Scheme.Γ ⋙ forget CommRingCat) S.arrows :=
    fun _ f hf ↦ x f hf
  have hc : s.Compatible := by
    intro U V Z a b f k hf hk he
    refine (h f a hf).trans (Eq.trans ?_ (h k b hk).symm)
    simp only [he]
  obtain ⟨y, hy, _⟩ := functions_sheaf S hs s hc
  exact ⟨y, fun _ f hf ↦ hy f hf⟩

variable {A V : Type} [CommRing A] [AddCommGroup V] [Module A V]
    [Module.Finite A V] [Module.Projective A V]

theorem tensor_ext {T : Site} {S : Sieve T} (hs : S ∈ ramifiedCrisTopology M X T)
    (p : A →+* Γ(T.T.left, ⊤)) {x y : VertexTensor p Γ(T.T.left, ⊤) V}
    (h : ∀ ⦃U : Site⦄ (f : U ⟶ T), S f → pull p (res f) x = pull p (res f) y) :
    x = y := by
  obtain ⟨n, b, l, he⟩ := frame A V
  refine (expand p b l he x).symm.trans (Eq.trans ?_ (expand p b l he y))
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (· • VertexTensor.tmul p (1 : Γ(T.T.left, ⊤)) (b i))
  apply separated hs
  intro U f hf
  rw [← coeff_pull, ← coeff_pull, h f hf]

theorem tensor_glue {T : Site} {S : Sieve T} (hs : S ∈ ramifiedCrisTopology M X T)
    (p : A →+* Γ(T.T.left, ⊤)) (x : ∀ ⦃U : Site⦄ (f : U ⟶ T), S f →
      VertexTensor ((res f).comp p) Γ(U.T.left, ⊤) V)
    (h : ∀ ⦃U Z : Site⦄ (f : U ⟶ T) (k : Z ⟶ U) (hf : S f) (l : V →ₗ[A] A),
      res k (coeff _ l (x f hf)) = coeff _ l (x (k ≫ f) (S.downward_closed hf k))) :
    ∃ y : VertexTensor p Γ(T.T.left, ⊤) V,
      ∀ ⦃U : Site⦄ (f : U ⟶ T) (hf : S f), pull p (res f) y = x f hf := by
  obtain ⟨n, b, l, he⟩ := frame A V
  have hi (i : Fin n) := glue hs (fun _ f hf ↦ coeff _ (l i) (x f hf))
    (fun _ _ f k hf ↦ h f k hf (l i))
  choose a ha using hi
  refine ⟨∑ i, a i • VertexTensor.tmul p (1 : Γ(T.T.left, ⊤)) (b i), ?_⟩
  intro U f hf
  rw [map_sum]
  refine Eq.trans ?_ (expand _ b l he (x f hf))
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smulₛₗ, ha i f hf, pull_tmul, map_one]

end Gluing

end Masullo.ADIII.LTCrystals.Points
