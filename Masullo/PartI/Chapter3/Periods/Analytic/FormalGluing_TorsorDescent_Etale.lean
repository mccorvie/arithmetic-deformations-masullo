module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_TorsorDescent_Class
public import StacksFrontier.AlgebraicGeometry.Topologies.Etale.RepresentableSheaves
public import TauCeti.RingTheory.Etale.Torsor.Basic

/-!
# The étale torsor of a finite étale torsor

Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. Let `G` be a finite abelian group
and let `B` be a finite étale `G`-torsor over a ring `A`, in the sense of
`Algebra.IsFiniteEtaleTorsor`: the map `B ⊗[A] B → ∏ B`, `u ⊗ v ↦ (u (g v))_g`, is bijective and `B`
is finite étale and faithfully flat. The morphisms over `Spec A` from étale schemes to `Spec B` form
a torsor under the constant sheaf `G` on the small étale site of `Spec A` (`sectionTorsor`).
Isomorphic torsors come from equivariantly isomorphic algebras, and base change of algebras gives
the pullback of torsors.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.TorsorDescent
open CategoryTheory CategoryTheory.Limits Opposite TauCeti
open AlgebraicGeometry
open Stacks.EtaleCohomology
open scoped TensorProduct
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard HasDerivedCategory.standard

section Algebra
variable {G A B C : Type*} [CommGroup G] [Finite G] [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [MulSemiringAction G B] [SMulCommClass G A B] [Algebra A C]

/-- For a torsor, two homomorphisms which agree on the base differ by elements of the group on the
members of a partition of unity. -/
private theorem exists_partition (h : Algebra.IsFiniteEtaleTorsor G A B) (s t : B →ₐ[A] C) :
    ∃ e : G → C, Ideal.span (Set.range e) = ⊤ ∧ ∀ g v, e g * t v = e g * s (g • v) := by
  classical
  have := Fintype.ofFinite G
  let E := AlgEquiv.ofBijective _ h.bijective_tensorToPi
  let φ : B ⊗[A] B →ₐ[A] C := Algebra.TensorProduct.lift s t fun _ _ ↦ Commute.all _ _
  have hE (u v : B) (g : G) : E (u ⊗ₜ v) g = u * g • v := MulSemiringAction.tensorToPi_tmul ..
  refine ⟨fun g ↦ φ (E.symm (Pi.single g 1)), ?_, fun g v ↦ ?_⟩
  · rw [Ideal.eq_top_iff_one]
    have h1 : ∑ g, φ (E.symm (Pi.single g 1)) = 1 := by
      rw [← map_sum, ← map_sum, Finset.univ_sum_single (fun _ : G ↦ (1 : B))]
      exact (congrArg φ (map_one E.symm)).trans (map_one φ)
    rw [← h1]
    exact Ideal.sum_mem _ fun g _ ↦ Ideal.subset_span ⟨g, rfl⟩
  · have h2 : E.symm (Pi.single g 1) * (1 ⊗ₜ v) = E.symm (Pi.single g 1) * ((g • v) ⊗ₜ 1) := by
      apply E.injective
      rw [map_mul, map_mul, AlgEquiv.apply_symm_apply]
      funext k
      rw [Pi.mul_apply, Pi.mul_apply, hE, hE]
      by_cases hk : k = g
      · subst hk
        rw [one_mul, smul_one, mul_one]
      · rw [Pi.single_eq_of_ne hk, zero_mul, zero_mul]
    have h3 := congrArg φ h2
    rw [map_mul, map_mul] at h3
    simpa only [φ, Algebra.TensorProduct.lift_tmul, map_one, one_mul, mul_one] using h3

/-- For a torsor, two distinct elements of the group agree after a homomorphism only if the target
is zero. -/
private theorem subsingleton_of_eq (h : Algebra.IsFiniteEtaleTorsor G A B) (s : B →ₐ[A] C)
    {a b : G} (hab : a ≠ b) (e : ∀ v, s (a • v) = s (b • v)) : Subsingleton C := by
  have hfree := (Algebra.isFiniteEtaleTorsor_iff.mp h).2.2 (a⁻¹ * b)
    (fun h' ↦ hab (inv_mul_eq_one.mp h'))
  have h1 : (Ideal.span (Set.range fun v : B ↦ (a⁻¹ * b) • v - v)).map
      ((s.comp (MulSemiringAction.toAlgHom A B a)).toRingHom) ≤ ⊥ := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    change s (a • ((a⁻¹ * b) • v - v)) = 0
    rw [smul_sub, smul_smul, mul_inv_cancel_left, map_sub, e v, sub_self]
  rw [hfree, Ideal.map_top] at h1
  exact subsingleton_iff_zero_eq_one.mp
    ((Ideal.mem_bot.mp (h1 (Submodule.mem_top (x := (1 : C))))).symm)

end Algebra

section Coordinates
variable {U V : Scheme.{0}} {B C : Type} [CommRing B] [CommRing C]

/-- The ring homomorphism to global functions given by a morphism to an affine scheme. -/
@[expose] def coord (f : U ⟶ Spec (CommRingCat.of B)) : B →+* Γ(U, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫ f.appTop).hom

/-- The morphism to an affine scheme given by a ring homomorphism to global functions. -/
@[expose] def ofCoord (φ : B →+* Γ(U, ⊤)) : U ⟶ Spec (CommRingCat.of B) :=
  U.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)

theorem coord_comp (g : V ⟶ U) (f : U ⟶ Spec (CommRingCat.of B)) :
    coord (g ≫ f) = g.appTop.hom.comp (coord f) := by
  rw [coord, coord, Scheme.Hom.comp_appTop, ← Category.assoc, CommRingCat.hom_comp]

theorem coord_map (f : U ⟶ Spec (CommRingCat.of C)) (φ : B →+* C) :
    coord (f ≫ Spec.map (CommRingCat.ofHom φ)) = (coord f).comp φ := by
  rw [coord, coord, Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
    Category.assoc, CommRingCat.hom_comp, CommRingCat.hom_ofHom]

theorem coord_injective {f g : U ⟶ Spec (CommRingCat.of B)} (h : coord f = coord g) : f = g := by
  refine ext_of_isAffine ((cancel_epi (Scheme.ΓSpecIso (CommRingCat.of B)).inv).mp ?_)
  exact CommRingCat.hom_ext h

theorem coord_ofCoord (φ : B →+* Γ(U, ⊤)) : coord (ofCoord φ) = φ := by
  rw [ofCoord, coord_map, coord, Scheme.toSpecΓ_appTop, Iso.inv_hom_id]
  exact RingHom.id_comp _

end Coordinates

section Objects
variable (A : Type) [CommRing A]

/-- The spectrum of an étale algebra, as an étale scheme over the spectrum of the base. -/
@[expose] def specEtale (B : Type) [CommRing B] [Algebra A B] [Algebra.Etale A B] :
    (Spec (CommRingCat.of A)).Etale :=
  MorphismProperty.Over.mk ⊤ (Spec.map (CommRingCat.ofHom (algebraMap A B)))
    (HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance))

variable {A} {B C : Type} [CommRing B] [Algebra A B] [Algebra.Etale A B]
  [CommRing C] [Algebra A C] [Algebra.Etale A C]

/-- The morphism of étale schemes given by a homomorphism of algebras. -/
@[expose] def specMap (f : B →ₐ[A] C) : specEtale A C ⟶ specEtale A B :=
  MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (by
    refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map (CommRingCat.hom_ext ?_))
    exact f.comp_algebraMap) trivial

theorem specMap_id : specMap (AlgHom.id A B) = 𝟙 _ :=
  MorphismProperty.Over.Hom.ext (Spec.map_id _)

theorem specMap_comp {D : Type} [CommRing D] [Algebra A D] [Algebra.Etale A D] (f : B →ₐ[A] C)
    (g : C →ₐ[A] D) : specMap (g.comp f) = specMap g ≫ specMap f :=
  MorphismProperty.Over.Hom.ext
    (Spec.map_comp (CommRingCat.ofHom f.toRingHom) (CommRingCat.ofHom g.toRingHom))

/-- Every morphism between spectra of étale algebras over the base is given by a homomorphism of
algebras. -/
theorem exists_specMap (φ : specEtale A C ⟶ specEtale A B) : ∃ f : B →ₐ[A] C, specMap f = φ := by
  let g : CommRingCat.of B ⟶ CommRingCat.of C := Spec.preimage φ.left
  have hg : Spec.map g = φ.left := Spec.map_preimage _
  have w : Spec.map g ≫ Spec.map (CommRingCat.ofHom (algebraMap A B)) =
      Spec.map (CommRingCat.ofHom (algebraMap A C)) :=
    (congrArg (· ≫ _) hg).trans (MorphismProperty.Over.w φ)
  have w' := Spec.map_injective ((Spec.map_comp _ _).trans w)
  refine ⟨{ toRingHom := g.hom, commutes' := fun a ↦ ConcreteCategory.congr_hom w' a }, ?_⟩
  exact MorphismProperty.Over.Hom.ext hg

theorem specMap_injective {f g : B →ₐ[A] C} (h : specMap f = specMap g) : f = g := by
  have h' := Spec.map_injective (congrArg (fun k ↦ k.left) h)
  exact AlgHom.ext fun x ↦ ConcreteCategory.congr_hom h' x

/-- The algebra structure on the global functions of an étale scheme. -/
@[reducible] private def globalAlgebra (U : (Spec (CommRingCat.of A)).Etale) :
    Algebra A Γ(U.left, ⊤) := (coord U.hom).toAlgebra

/-- The homomorphism of algebras given by a section of the spectrum of an étale algebra. -/
private def sectionHom {U : (Spec (CommRingCat.of A)).Etale} (s : U ⟶ specEtale A B) :
    letI := globalAlgebra U
    B →ₐ[A] Γ(U.left, ⊤) :=
  letI := globalAlgebra U
  { toRingHom := coord s.left
    commutes' a := by
      have h := (coord_map s.left (algebraMap A B)).symm.trans
        (congrArg coord (MorphismProperty.Over.w s))
      exact DFunLike.congr_fun h a }

end Objects

section Torsor
variable (G : Type) [AddCommGroup G] (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
  [Algebra.Etale A B] [MulSemiringAction (Multiplicative G) B]
  [SMulCommClass (Multiplicative G) A B]

/-- The coefficient group, in the universe of étale cohomology. -/
@[expose] def coefficients (G : Type) [AddCommGroup G] : AddCommGrpCat.{1} :=
  AddCommGrpCat.of (ULift.{1} G)

/-- The sheaf of sections of the spectrum of an étale algebra on the small étale site. -/
@[expose] def sectionSheaf : Sheaf (Spec (CommRingCat.of A)).smallEtaleTopology (Type 1) :=
  (Spec (CommRingCat.of A)).smallEtaleTopology.uliftYoneda.{1}.obj (specEtale A B)

/-- The action of the group on the sections of the spectrum of an algebra with an action. -/
@[expose] def sectionAction : GroupAction (coefficients G) (sectionSheaf A B).obj where
  act m := ((Spec (CommRingCat.of A)).smallEtaleTopology.uliftYoneda.{1}.map
    (specMap (MulSemiringAction.toAlgHom A B (Multiplicative.ofAdd m.down)))).hom
  act_zero := by
    ext U s
    refine ULift.ext ?_
    refine Eq.trans ?_ (Category.comp_id s.down)
    refine congrArg (s.down ≫ ·) (Eq.trans (congrArg specMap (AlgHom.ext fun x ↦ ?_)) specMap_id)
    exact one_smul (Multiplicative G) x
  act_add a b := by
    ext U s
    refine ULift.ext ?_
    refine Eq.trans (congrArg (s.down ≫ ·) ?_) (Category.assoc s.down _ _).symm
    refine Eq.trans (congrArg specMap (AlgHom.ext fun x ↦ ?_)) (specMap_comp _ _)
    refine Eq.trans ?_ (mul_smul (Multiplicative.ofAdd b.down) (Multiplicative.ofAdd a.down) x)
    exact congrArg (fun c : G ↦ Multiplicative.ofAdd c • x) (add_comm a.down b.down)

theorem sectionAction_down (m : coefficients G) (U : ((Spec (CommRingCat.of A)).Etale)ᵒᵖ)
    (s : (sectionSheaf A B).obj.obj U) : (((sectionAction G A B).act m).app U s).down =
      s.down ≫ specMap (MulSemiringAction.toAlgHom A B (Multiplicative.ofAdd m.down)) := rfl

theorem sectionSheaf_map {U V : ((Spec (CommRingCat.of A)).Etale)ᵒᵖ} (f : U ⟶ V)
    (s : (sectionSheaf A B).obj.obj U) :
    ((sectionSheaf A B).obj.map f s).down = f.unop ≫ s.down := rfl

variable {G A B}

private theorem coord_action {U : (Spec (CommRingCat.of A)).Etale} (s : U ⟶ specEtale A B)
    (f : B →ₐ[A] B) (x : B) : coord (s ≫ specMap f).left x = coord s.left (f x) :=
  DFunLike.congr_fun (coord_map s.left f.toRingHom) x

private theorem bot_mem_of_isEmpty {X : Scheme.{0}} (U : X.Etale) (h : IsEmpty U.left)
    (S : Sieve U) : S ∈ X.smallEtaleTopology U :=
  (mem_smallEtaleTopology_iff S).mpr fun w ↦ h.elim w

private theorem isEmpty_of_subsingleton (U : Scheme.{0}) (h : Subsingleton Γ(U, ⊤)) :
    IsEmpty U := by
  by_contra h'
  rw [not_isEmpty_iff] at h'
  have : Nonempty (⊤ : U.Opens) := ⟨⟨h'.some, trivial⟩⟩
  exact not_nontrivial _ (Scheme.component_nontrivial U ⊤)

/-- The open part of an étale scheme where a global function is invertible. -/
private def openPart {X : Scheme.{0}} (U : X.Etale) (e : Γ(U.left, ⊤)) : X.Etale :=
  Scheme.Etale.mk ((U.left.basicOpen e).ι ≫ U.hom)

private def openInclusion {X : Scheme.{0}} (U : X.Etale) (e : Γ(U.left, ⊤)) : openPart U e ⟶ U :=
  MorphismProperty.Over.homMk (U.left.basicOpen e).ι rfl trivial

private theorem isUnit_openInclusion {X : Scheme.{0}} (U : X.Etale) (e : Γ(U.left, ⊤)) :
    IsUnit ((openInclusion U e).left.appTop.hom e) := by
  have h := Scheme.Hom.preimage_basicOpen_top (U.left.basicOpen e).ι e
  rw [Scheme.Opens.ι_preimage_self] at h
  refine (openPart U e).left.toLocallyRingedSpace.toRingedSpace.isUnit_of_isUnit_germ ⊤ _
    fun x hx ↦ ?_
  exact (Scheme.mem_basicOpen _ _ x hx).mp (h ▸ TopologicalSpace.Opens.mem_top x)

variable [Finite G]

private theorem section_locally (h : Algebra.IsFiniteEtaleTorsor (Multiplicative G) A B)
    {U : (Spec (CommRingCat.of A)).Etale} (s t : U ⟶ specEtale A B) (w : U.left) :
    ∃ (V : (Spec (CommRingCat.of A)).Etale) (f : V ⟶ U) (g : Multiplicative G),
      w ∈ Set.range f.left ∧ f ≫ t = f ≫ s ≫ specMap (MulSemiringAction.toAlgHom A B g) := by
  let := globalAlgebra U
  obtain ⟨e, he, h'⟩ := exists_partition h (sectionHom s) (sectionHom t)
  have hc := iSup_basicOpen_of_span_eq_top (X := U.left) ⊤ _ he
  rw [iSup_range] at hc
  obtain ⟨g, hg⟩ := TopologicalSpace.Opens.mem_iSup.mp (hc.symm ▸ TopologicalSpace.Opens.mem_top w)
  refine ⟨openPart U (e g), openInclusion U (e g), g, ⟨⟨w, hg⟩, rfl⟩, ?_⟩
  apply MorphismProperty.Over.Hom.ext
  refine coord_injective (B := B) (RingHom.ext fun x ↦ ?_)
  refine (isUnit_openInclusion U (e g)).mul_left_cancel ?_
  have h₁ := congrArg (openInclusion U (e g)).left.appTop.hom (h' g x)
  rw [map_mul, map_mul] at h₁
  refine (congrArg (_ * ·) (DFunLike.congr_fun (coord_comp (openInclusion U (e g)).left t.left)
    x)).trans (h₁.trans (congrArg (_ * ·) ?_))
  exact ((DFunLike.congr_fun (coord_comp (openInclusion U (e g)).left
    (s ≫ specMap (MulSemiringAction.toAlgHom A B g)).left) x).trans
    (congrArg (openInclusion U (e g)).left.appTop.hom (coord_action s _ x))).symm

private theorem isEmpty_of_fixed (h : Algebra.IsFiniteEtaleTorsor (Multiplicative G) A B)
    {U : (Spec (CommRingCat.of A)).Etale} (s : U ⟶ specEtale A B) {a b : Multiplicative G}
    (hab : a ≠ b) (e : s ≫ specMap (MulSemiringAction.toAlgHom A B a) =
      s ≫ specMap (MulSemiringAction.toAlgHom A B b)) : IsEmpty U.left := by
  let := globalAlgebra U
  refine isEmpty_of_subsingleton _ (subsingleton_of_eq h (sectionHom s) hab fun v ↦ ?_)
  exact (coord_action s (MulSemiringAction.toAlgHom A B a) v).symm.trans
    ((congrArg (fun k : U ⟶ specEtale A B ↦ coord k.left v) e).trans (coord_action s _ v))

private theorem exists_section [Module.FaithfullyFlat A B]
    (U : (Spec (CommRingCat.of A)).Etale) (w : U.left) :
    ∃ (V : (Spec (CommRingCat.of A)).Etale) (f : V ⟶ U), w ∈ Set.range f.left ∧
      Nonempty (V ⟶ specEtale A B) := by
  let π := Spec.map (CommRingCat.ofHom (algebraMap A B))
  have hπ : Etale π := (specEtale A B).prop
  have hs : Surjective π := ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := A) (B := B)⟩
  refine ⟨Scheme.Etale.mk (pullback.fst U.hom π ≫ U.hom),
    MorphismProperty.Over.homMk (pullback.fst U.hom π) rfl trivial,
    (pullback.fst U.hom π).surjective w,
    ⟨MorphismProperty.Over.homMk (pullback.snd U.hom π) pullback.condition.symm trivial⟩⟩

/-- The action on the sections of a finite étale torsor is locally simply transitive. -/
theorem sectionAction_isLocalTorsor [h : Algebra.IsFiniteEtaleTorsor (Multiplicative G) A B] :
    (sectionAction G A B).IsLocalTorsor (Spec (CommRingCat.of A)).smallEtaleTopology where
  injective {U} s a b e := by
    by_cases hab : a = b
    · exact ⟨⊤, GrothendieckTopology.top_mem _ _, fun _ _ _ ↦ hab⟩
    · have he := isEmpty_of_fixed h s.down (a := Multiplicative.ofAdd a.down)
        (b := Multiplicative.ofAdd b.down) (fun h' ↦ hab (ULift.ext h')) (congrArg ULift.down e)
      exact ⟨⊥, bot_mem_of_isEmpty U he ⊥, fun _ _ hf ↦ hf.elim⟩
  surjective {U} s t := by
    refine ⟨{ arrows := fun V f ↦ ∃ m : coefficients G, (sectionSheaf A B).obj.map f.op t =
        ((sectionAction G A B).act m).app (op V) ((sectionSheaf A B).obj.map f.op s)
              downward_closed := ?_ }, (mem_smallEtaleTopology_iff _).mpr fun w ↦ ?_, fun _ _ h ↦ h⟩
    · rintro V W f ⟨m, hm⟩ g
      refine ⟨m, ?_⟩
      rw [op_comp, Functor.map_comp]
      refine (congrArg ((sectionSheaf A B).obj.map g.op) hm).trans ?_
      exact (((sectionAction G A B).act m).naturality_apply g.op _).symm
    · obtain ⟨V, f, g, hw, e⟩ := section_locally h s.down t.down w
      exact ⟨V, f, ⟨ULift.up g.toAdd, ULift.ext (e.trans (Category.assoc _ _ _).symm)⟩, hw⟩
  nonempty U := by
    have := h.faithfullyFlat
    refine ⟨{ arrows := fun V f ↦ Nonempty ((sectionSheaf A B).obj.obj (op V))
              downward_closed := fun ⟨s⟩ g ↦ ⟨(sectionSheaf A B).obj.map g.op s⟩ },
      (mem_smallEtaleTopology_iff _).mpr fun w ↦ ?_, fun _ _ h ↦ h⟩
    obtain ⟨V, f, hw, ⟨s⟩⟩ := exists_section (B := B) U w
    exact ⟨V, f, ⟨ULift.up s⟩, hw⟩

variable (G A B)

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. The torsor of sections of a
finite étale torsor, on the small étale site of the spectrum of the base. -/
@[expose] def sectionTorsor [Algebra.IsFiniteEtaleTorsor (Multiplicative G) A B] :
    EtaleTorsor (Spec (CommRingCat.of A)) (coefficients G) :=
  (sectionAction G A B).torsor (sectionSheaf A B).property sectionAction_isLocalTorsor

end Torsor

end Masullo.Complete.BettiLattices.FormalGluing.TorsorDescent
