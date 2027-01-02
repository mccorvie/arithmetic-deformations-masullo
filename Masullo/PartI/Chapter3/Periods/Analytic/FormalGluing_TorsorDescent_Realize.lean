module

public import Masullo.PartI.Chapter3.Periods.Analytic.FormalGluing_TorsorDescent_Algebra
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.MainstreamRepresentability
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.SliceConstantSheaf

/-!
# Every étale torsor under a finite group is the torsor of an algebra

Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. A torsor under a finite constant
group on the small étale site of `Spec A` is a finite locally constant sheaf, so it is represented
by a finite étale scheme over `Spec A`, which is the spectrum of an algebra `B`. The group acts on
`B`, and `B` is a finite étale torsor over `A` whose étale torsor is the given one
(`exists_torsorAlgebra`).

The proof that a torsor is finite locally constant follows
`StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.TorsorUnderConstantSheaf`.
-/

public section
noncomputable section
namespace Masullo.Complete.BettiLattices.FormalGluing.TorsorDescent
open CategoryTheory CategoryTheory.Limits Opposite TauCeti
open AlgebraicGeometry
open Stacks.EtaleCohomology Stacks.Cohomology.Torsors
open scoped TensorProduct
attribute [local instance high] GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] HasExt.standard HasDerivedCategory.standard

section LocalConstancy
variable {X : Scheme.{0}} {M : AddCommGrpCat.{1}} {F : (X.Etale)ᵒᵖ ⥤ Type 1}

/-- The map from the constant presheaf given by a section of a presheaf with an action. -/
private def orbit (A : GroupAction M F) {V : X.Etale} (s : F.obj (op V)) :
    (Functor.const (Over V)ᵒᵖ).obj (M : Type 1) ⟶ (Over.forget V).op ⋙ F where
  app W := ↾fun m : M ↦ (A.act m).app (op W.unop.left) (F.map W.unop.hom.op s)
  naturality W W' g := by
    ext m
    refine Eq.trans ?_ ((A.act m).naturality_apply g.unop.left.op _)
    refine congrArg ((A.act m).app (op W'.unop.left)) ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (F.map_comp W.unop.hom.op g.unop.left.op) s)
    exact congrArg (fun k ↦ F.map (Quiver.Hom.op k) s) (Over.w g.unop).symm

private theorem orbit_injective {A : GroupAction M F} (hA : A.IsLocalTorsor X.smallEtaleTopology)
    {V : X.Etale} (s : F.obj (op V)) :
    Presheaf.IsLocallyInjective (X.smallEtaleTopology.over V) (orbit A s) where
  equalizerSieve_mem {W} x y h := by
    obtain ⟨S, hS, h'⟩ := hA.injective _ _ _ h
    refine (GrothendieckTopology.mem_over_iff _ _).mpr
      (GrothendieckTopology.superset_covering _ (fun Z f hf ↦ ?_) hS)
    exact (Sieve.overEquiv_iff _ _).mpr (h' f hf)

private theorem orbit_surjective {A : GroupAction M F} (hA : A.IsLocalTorsor X.smallEtaleTopology)
    {V : X.Etale} (s : F.obj (op V)) :
    Presheaf.IsLocallySurjective (X.smallEtaleTopology.over V) (orbit A s) where
  imageSieve_mem {W} t := by
    obtain ⟨S, hS, h'⟩ := hA.surjective (F.map W.hom.op s) t
    refine (GrothendieckTopology.mem_over_iff _ _).mpr
      (GrothendieckTopology.superset_covering _ (fun Z f hf ↦ ?_) hS)
    refine (Sieve.overEquiv_iff _ _).mpr ?_
    obtain ⟨m, hm⟩ := h' f hf
    refine ⟨m, Eq.trans ?_ hm.symm⟩
    exact congrArg ((A.act m).app (op Z))
      (ConcreteCategory.congr_hom (F.map_comp W.hom.op f.op) s)

/-- Paper: Complete Theorem I.3.5.3.2, p. 103. A sheaf on which a finite group acts locally simply
transitively is finite locally constant. -/
theorem isFiniteLocallyConstant [Finite M] {A : GroupAction M F}
    (hF : Presheaf.IsSheaf X.smallEtaleTopology F) (hA : A.IsLocalTorsor X.smallEtaleTopology) :
    Stacks.ConstantSheaf.IsFiniteLocallyConstant X.smallEtaleTopology
      (⟨F, hF⟩ : Sheaf X.smallEtaleTopology (Type 1)) := by
  have hs : IsIso (toSheafify X.smallEtaleTopology F) := isIso_toSheafify _ hF
  let ε : (presheafToSheaf X.smallEtaleTopology (Type 1)).obj F ≅
      (⟨F, hF⟩ : Sheaf X.smallEtaleTopology (Type 1)) :=
    (fullyFaithfulSheafToPresheaf _ _).preimageIso (asIso (toSheafify X.smallEtaleTopology F)).symm
  refine ⟨fun U ↦ ?_⟩
  obtain ⟨S, hS, hne⟩ := hA.nonempty U
  refine ⟨Σ V : X.Etale, {f : V ⟶ U // S f}, fun a ↦ a.1, fun a ↦ a.2.val, ?_, fun a ↦ ?_⟩
  · refine GrothendieckTopology.superset_covering _ (fun V f hf ↦ ?_) hS
    exact Sieve.ofArrows_mk (fun a : Σ V : X.Etale, {f : V ⟶ U // S f} ↦ a.1)
      (fun a ↦ a.2.val) ⟨V, f, hf⟩
  · obtain ⟨s⟩ := hne a.2.property
    exact ⟨M, inferInstance, ⟨Stacks.ConstantSheaf.constantSheafObjIsoOverPullback
      X.smallEtaleTopology a.1 (orbit A s) (orbit_injective hA s) (orbit_surjective hA s) ≪≫
        (X.smallEtaleTopology.overPullback (Type 1) a.1).mapIso ε⟩⟩

end LocalConstancy

section Transport
variable {C : Type*} [Category* C] {M : AddCommGrpCat.{1}} {F F' : Cᵒᵖ ⥤ Type 1}

/-- The action on an isomorphic presheaf. -/
private def transport (e : F ≅ F') (A : GroupAction M F) : GroupAction M F' where
  act m := e.inv ≫ A.act m ≫ e.hom
  act_zero := by rw [A.act_zero, Category.id_comp, e.inv_hom_id]
  act_add a b := by
    rw [A.act_add, Category.assoc, Category.assoc, Category.assoc, e.hom_inv_id_assoc]

private theorem isLocalTorsor_of_iso {J : GrothendieckTopology C} (e : F ≅ F')
    {A : GroupAction M F} {A' : GroupAction M F'} (h : ∀ m, e.inv ≫ A.act m = A'.act m ≫ e.inv)
    (hA : A.IsLocalTorsor J) : A'.IsLocalTorsor J where
  injective {U} s a b hs := by
    have h' (m : M) := ConcreteCategory.congr_hom (NatTrans.congr_app (h m) (op U)) s
    exact hA.injective (e.inv.app (op U) s) a b
      ((h' a).trans ((congrArg (e.inv.app (op U)) hs).trans (h' b).symm))
  surjective {U} s t := by
    obtain ⟨S, hS, h'⟩ := hA.surjective (e.inv.app (op U) s) (e.inv.app (op U) t)
    refine ⟨S, hS, fun V f hf ↦ ?_⟩
    obtain ⟨m, hm⟩ := h' f hf
    refine ⟨m, (ConcreteCategory.bijective_of_isIso (e.inv.app (op V))).1 ?_⟩
    refine (e.inv.naturality_apply f.op t).trans (hm.trans ?_)
    refine (congrArg ((A.act m).app (op V)) (e.inv.naturality_apply f.op s).symm).trans ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (h m) (op V)) (F'.map f.op s)
  nonempty U := by
    obtain ⟨S, hS, h'⟩ := hA.nonempty U
    exact ⟨S, hS, fun V f hf ↦ (h' hf).map (e.hom.app (op V))⟩

end Transport

section Representing
variable {A : Type} [CommRing A]

/-- A finite étale scheme over an affine scheme is the spectrum of an étale algebra. -/
private theorem exists_iso_specEtale (V : (Spec (CommRingCat.of A)).Etale) (hV : IsFinite V.hom) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B) (_ : Algebra.Etale A B),
      Nonempty (V ≅ specEtale A B) := by
  let v : V.left ⟶ Spec (CommRingCat.of A) := V.hom
  have : IsAffineHom v := hV.toIsAffineHom
  have : IsAffine V.left := isAffine_of_isAffineHom v
  let φ : A →+* Γ(V.left, ⊤) := coord V.hom
  have h : V.left.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ) = V.hom :=
    coord_injective (coord_ofCoord φ)
  have hφ : Etale (Spec.map (CommRingCat.ofHom φ)) := by
    have : Etale V.hom := V.prop
    rw [← Iso.eq_inv_comp] at h
    rw [h]
    infer_instance
  let : Algebra A Γ(V.left, ⊤) := φ.toAlgebra
  have : Algebra.Etale A Γ(V.left, ⊤) :=
    RingHom.etale_algebraMap.mp (HasRingHomProperty.Spec_iff.mp hφ)
  exact ⟨Γ(V.left, ⊤), inferInstance, inferInstance, this,
    ⟨MorphismProperty.Over.isoMk V.left.isoSpec h⟩⟩

variable {G B : Type} [AddCommGroup G] [CommRing B] [Algebra A B] [Algebra.Etale A B]

/-- An action on the étale sheaf of sections comes from an action on the algebra. -/
private theorem exists_action (D : GroupAction (coefficients G) (sectionSheaf A B).obj) :
    ∃ (_ : MulSemiringAction (Multiplicative G) B) (_ : SMulCommClass (Multiplicative G) A B),
      ∀ m, D.act m = (sectionAction G A B).act m := by
  let i : (sectionSheaf A B).obj.obj (op (specEtale A B)) := ULift.up (𝟙 _)
  let θ (m : coefficients G) : specEtale A B ⟶ specEtale A B := ((D.act m).app _ i).down
  have nat (m) {U : (Spec (CommRingCat.of A)).Etale} (s : U ⟶ specEtale A B) :
      (D.act m).app (op U) (ULift.up s) = ULift.up (s ≫ θ m) := by
    refine Eq.trans (congrArg ((D.act m).app (op U)) (ULift.ext ?_))
      ((D.act m).naturality_apply s.op i)
    exact (Category.comp_id s).symm
  choose a ha using fun m ↦ exists_specMap (θ m)
  have h₀ : a 0 = AlgHom.id A B := by
    refine specMap_injective ((ha 0).trans (Eq.trans ?_ specMap_id.symm))
    exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app D.act_zero _) i)
  have h₁ (m n) : a (m + n) = (a m).comp (a n) := by
    refine specMap_injective ((ha _).trans (Eq.trans ?_ (specMap_comp _ _).symm))
    rw [ha, ha, add_comm]
    refine congrArg ULift.down
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (D.act_add n m) _) i).trans ?_)
    exact nat n (θ m)
  let act : MulSemiringAction (Multiplicative G) B :=
    { smul g x := a (ULift.up g.toAdd) x
      one_smul x := DFunLike.congr_fun h₀ x
      mul_smul g h x := DFunLike.congr_fun (h₁ (ULift.up g.toAdd) (ULift.up h.toAdd)) x
      smul_zero g := map_zero (a (ULift.up g.toAdd))
      smul_add g := map_add (a (ULift.up g.toAdd))
      smul_one g := map_one (a (ULift.up g.toAdd))
      smul_mul g := map_mul (a (ULift.up g.toAdd)) }
  let comm : SMulCommClass (Multiplicative G) A B :=
    ⟨fun g r x ↦ map_smul (a (ULift.up g.toAdd)) r x⟩
  refine ⟨act, comm, fun m ↦ ?_⟩
  ext U s
  refine (nat m s.down).trans (ULift.ext ?_)
  refine congrArg (s.down ≫ ·) ((ha m).symm.trans (congrArg specMap ?_))
  exact AlgHom.ext fun _ ↦ rfl

end Representing

section Main
variable (G : Type) [AddCommGroup G] [Finite G] (A : Type) [CommRing A]

/-- A finite étale torsor algebra: an algebra `B` over `A` with an action of the finite group `G`
which is a finite étale `G`-torsor over `A`. -/
structure TorsorAlgebra where
  /-- The underlying ring. -/
  carrier : Type
  [commRing : CommRing carrier]
  [algebra : Algebra A carrier]
  [etale : Algebra.Etale A carrier]
  [action : MulSemiringAction (Multiplicative G) carrier]
  [smulComm : SMulCommClass (Multiplicative G) A carrier]
  [torsor : Algebra.IsFiniteEtaleTorsor (Multiplicative G) A carrier]

attribute [instance] TorsorAlgebra.commRing TorsorAlgebra.algebra TorsorAlgebra.etale
  TorsorAlgebra.action TorsorAlgebra.smulComm TorsorAlgebra.torsor

variable {G A}

/-- The étale torsor of a finite étale torsor algebra. -/
@[expose] def TorsorAlgebra.etaleTorsor (B : TorsorAlgebra G A) :
    EtaleTorsor (Spec (CommRingCat.of A)) (coefficients G) :=
  sectionTorsor G A B.carrier

private theorem transport_inv {C : Type*} [Category* C] {M : AddCommGrpCat.{1}}
    {F F' : Cᵒᵖ ⥤ Type 1} (e : F ≅ F') (D : GroupAction M F) (m : M) :
    e.inv ≫ D.act m = (transport e D).act m ≫ e.inv := by
  simp only [transport, Category.assoc, e.hom_inv_id, Category.comp_id]

private theorem inv_act {C : Type*} [Category* C] {M : AddCommGrpCat.{1}}
    {F F' : Cᵒᵖ ⥤ Type 1} (e : F ≅ F') {D : GroupAction M F} {D' : GroupAction M F'}
    (h : ∀ m, e.inv ≫ D.act m = D'.act m ≫ e.inv) (U : Cᵒᵖ) (m : M) (s : F'.obj U) :
    e.inv.app U ((D'.act m).app U s) = (D.act m).app U (e.inv.app U s) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (h m) U) s).symm

private theorem isIsomorphic_of_iso {T T' : EtaleTorsor (Spec (CommRingCat.of A)) (coefficients G)}
    (e : T.val.presheaf ≅ T'.val.presheaf)
    (h : ∀ U m s, e.hom.app U (constAct T U m s) = constAct T' U m (e.hom.app U s)) :
    AbelianTorsor.IsIsomorphic T T' :=
  ⟨torsorHom T T' e.hom h, e.isIso_hom⟩

private theorem sectionTorsor_isIsomorphic
    (T : EtaleTorsor (Spec (CommRingCat.of A)) (coefficients G)) (B : Type) [CommRing B]
    [Algebra A B] [Algebra.Etale A B] [MulSemiringAction (Multiplicative G) B]
    [SMulCommClass (Multiplicative G) A B] [Algebra.IsFiniteEtaleTorsor (Multiplicative G) A B]
    (e : T.val.presheaf ≅ (sectionSheaf A B).obj)
    (h : ∀ m, e.inv ≫ (torsorAction T).act m = (sectionAction G A B).act m ≫ e.inv) :
    AbelianTorsor.IsIsomorphic (sectionTorsor G A B) T := by
  have h' (U m) (s : (sectionSheaf A B).obj.obj U) :
      e.inv.app U (((sectionAction G A B).act m).app U s) = constAct T U m (e.inv.app U s) :=
    (inv_act e h U m s).trans (torsorAction_app T m U _)
  exact isIsomorphic_of_iso (T := sectionTorsor G A B) (T' := T) e.symm fun U m s ↦
    (congrArg (e.inv.app U) (sectionTorsor_act m U s)).trans (h' U m s)

private theorem exists_torsorAlgebra_of_iso
    (T : EtaleTorsor (Spec (CommRingCat.of A)) (coefficients G)) (B : Type) [CommRing B]
    [Algebra A B] [Algebra.Etale A B] (e : T.val.presheaf ≅ (sectionSheaf A B).obj) :
    ∃ B : TorsorAlgebra G A, AbelianTorsor.IsIsomorphic B.etaleTorsor T := by
  obtain ⟨a, c, h⟩ := exists_action (transport e (torsorAction T))
  have h' (m) : e.inv ≫ (torsorAction T).act m = (sectionAction G A B).act m ≫ e.inv :=
    (transport_inv e _ m).trans (congrArg (· ≫ e.inv) (h m))
  have t : Algebra.IsFiniteEtaleTorsor (Multiplicative G) A B :=
    isFiniteEtaleTorsor_of_isLocalTorsor
      (isLocalTorsor_of_iso e h' (torsorAction_isLocalTorsor T))
  exact ⟨TorsorAlgebra.mk B, sectionTorsor_isIsomorphic T B e h'⟩

/-- Paper: Complete Theorem I.3.5.3.2, pp. 103–104; Sch1 Theorem 9.3. **Realization.** Every torsor
under a finite group `G` on the small étale site of `Spec A` is isomorphic to the étale torsor of a
finite étale `G`-torsor algebra over `A`. -/
theorem exists_torsorAlgebra (T : EtaleTorsor (Spec (CommRingCat.of A)) (coefficients G)) :
    ∃ B : TorsorAlgebra G A, AbelianTorsor.IsIsomorphic B.etaleTorsor T := by
  have : Finite (coefficients G) := inferInstanceAs (Finite (ULift.{1} G))
  have := isFiniteLocallyConstant T.val.isSheaf (torsorAction_isLocalTorsor T)
  obtain ⟨V, hV, ⟨e₁⟩⟩ := exists_isFinite_iso_uliftYoneda_of_isFiniteLocallyConstant
    (⟨T.val.presheaf, T.val.isSheaf⟩ :
      Sheaf (Spec (CommRingCat.of A)).smallEtaleTopology (Type 1))
  obtain ⟨B, _, _, _, ⟨e₂⟩⟩ := exists_iso_specEtale V hV
  exact exists_torsorAlgebra_of_iso T B ((sheafToPresheaf _ _).mapIso
    (e₁ ≪≫ (Spec (CommRingCat.of A)).smallEtaleTopology.uliftYoneda.{1}.mapIso e₂))

end Main

end Masullo.Complete.BettiLattices.FormalGluing.TorsorDescent
