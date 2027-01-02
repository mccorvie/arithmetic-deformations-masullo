module

public import Masullo.PartII.Chapter3.Comparisons.Classical.LaurentFixedComparison_Semilinear

/-!
# Cochains of a cosimplicial ring under a cosimplicial algebra

Complete, Theorem II.3.8.4.1 and Equation (II.3.8.4.3), p. 211 (`2:thm:p-etale`,
lines 17487–17504).

Let `P` be a cosimplicial `S`-algebra and let `l : P ⟶ Q` be a map of cosimplicial rings. Then `Q`
is a cosimplicial `S`-module. We compare its alternating cochains with those of the underlying
groups, which are used in the definition of the fixed points, and treat ring maps and semilinear
endomorphisms on them. If `l` is the localization at `e` in every degree, the map of cochains is an
inversion of `e` in the derived category of `S`.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.ElementInversion

open CategoryTheory CategoryTheory.Limits SemilinearBaseChange FiniteFixed HomologicalComplex
  AlgebraicTopology
open scoped Simplicial
attribute [local instance] HasDerivedCategory.standard

universe u

local notation "ι" => ComplexShape.embeddingUpNat
local notation:max "U" r:arg => ModuleCat.restrictScalars r
local notation:max "res" r:arg => Functor.mapDerivedCategory (U r)
local notation:max "Cpx" r:arg => Functor.mapHomologicalComplex (U r) (ComplexShape.up ℤ)
local notation "Fgt(" S ")" => forget₂ (ModuleCat S) AddCommGrpCat
local notation "Mdl(" S ")" => forget₂ (CommAlgCat S) (AlgCat S) ⋙
  forget₂ (AlgCat S) (ModuleCat S)
local notation "Rng(" S ")" => forget₂ (CommAlgCat S) CommRingCat
local notation "Grp" => forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat

section Cochains

variable {S : Type u} [CommRing S] {M M' : CosimplicialObject (ModuleCat.{u} S)}

/-- The map of alternating cochains induced by a map of cosimplicial modules. -/
@[expose] def cochainsMap (s : M ⟶ M') : alternatingCochains M ⟶ alternatingCochains M' :=
  extendMap ((alternatingCofaceMapComplex _).map s) ι

/-- The value of the map of cochains on an element. -/
theorem cochainsMap_cochain (s : M ⟶ M') (n : ℕ) (x : M.obj ⦋n⦌) :
    (cochainsMap s).f _ (cochain M n x) = cochain M' n (s.app ⦋n⦌ x) := by
  let K := (alternatingCofaceMapComplex _).obj M
  let K' := (alternatingCofaceMapComplex _).obj M'
  have h : (K.extendXIso ι (rfl : (ι).f n = (ι).f n)).inv ≫ (cochainsMap s).f ((ι).f n) =
      s.app ⦋n⦌ ≫ (K'.extendXIso ι (rfl : (ι).f n = (ι).f n)).inv :=
    (congrArg (_ ≫ ·) (extendMap_f _ ι rfl)).trans (Iso.inv_hom_id_assoc _ _)
  exact congrArg (fun k => k.hom x) h

/-- A property of linear maps which is invariant under isomorphism and holds for zero modules is
inherited by the components of a map of cochains. -/
theorem cochainsMap_localized (s : M ⟶ M') (e : S)
    (h : ∀ n : ℕ, IsLocalizedModule (Submonoid.powers e) (s.app ⦋n⦌).hom) (i : ℤ) :
    IsLocalizedModule (Submonoid.powers e) ((cochainsMap s).f i).hom := by
  let K := (alternatingCofaceMapComplex _).obj M
  let K' := (alternatingCofaceMapComplex _).obj M'
  by_cases hi : ∃ n, (ι).f n = i
  · obtain ⟨n, hn⟩ := hi
    have h₁ : (cochainsMap s).f i = (K.extendXIso ι hn).hom ≫ s.app ⦋n⦌ ≫
        (K'.extendXIso ι hn).inv := extendMap_f _ ι hn
    have h₂ := h n
    rw [h₁]
    have h₃ : IsLocalizedModule (Submonoid.powers e) (s.app ⦋n⦌ ≫ (K'.extendXIso ι hn).inv).hom :=
      IsLocalizedModule.of_linearEquiv (Submonoid.powers e) (s.app ⦋n⦌).hom
        (K'.extendXIso ι hn).symm.toLinearEquiv
    exact @IsLocalizedModule.of_linearEquiv_right _ _ (Submonoid.powers e) _ _ _ _ _ _ _ _ _ _
      (K.extendXIso ι hn).toLinearEquiv h₃
  · have h₁ : Subsingleton ((alternatingCochains M).X i) := ModuleCat.isZero_iff_subsingleton.mp
      (K.isZero_extend_X ι i fun n hn => hi ⟨n, hn⟩)
    have h₂ : Subsingleton ((alternatingCochains M').X i) := ModuleCat.isZero_iff_subsingleton.mp
      (K'.isZero_extend_X ι i fun n hn => hi ⟨n, hn⟩)
    exact ⟨fun _ => (Module.End.isUnit_iff _).mpr
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩,
      fun _ => ⟨⟨0, 1⟩, Subsingleton.elim _ _⟩, fun _ => ⟨1, Subsingleton.elim _ _⟩⟩

/-- A square of cosimplicial modules with semilinear horizontal maps gives a square in the derived
category. -/
theorem semilinear_square (φ : S →+* S) (f : M ⟶ M ⋙ U φ) (f' : M' ⟶ M' ⋙ U φ) (s : M ⟶ M')
    (h : ∀ (a : SimplexCategory) (x : M.obj a), s.app a (f.app a x) = f'.app a (s.app a x)) :
    derivedMap φ (semilinearCochains φ f) ≫ (res φ).map (DerivedCategory.Q.map (cochainsMap s)) =
      DerivedCategory.Q.map (cochainsMap s) ≫ derivedMap φ (semilinearCochains φ f') := by
  have h₁ : semilinearCochains φ f ≫ (Cpx φ).map (cochainsMap s) =
      cochainsMap s ≫ semilinearCochains φ f' := by
    apply alternatingCochains_hom_ext
    intro n x
    have e₁ := congrArg ((cochainsMap s).f _) (semilinearCochains_cochain φ f n x)
    have e₂ := cochainsMap_cochain s n (f.app ⦋n⦌ x)
    have e₃ := congrArg ((semilinearCochains φ f').f _) (cochainsMap_cochain s n x)
    have e₄ := semilinearCochains_cochain φ f' n (s.app ⦋n⦌ x)
    exact e₁.trans (e₂.trans ((congrArg (cochain M' n) (h ⦋n⦌ x)).trans (e₃.trans e₄).symm))
  have h₂ := (U φ).mapDerivedCategoryFactors.inv.naturality (cochainsMap s)
  simp only [Functor.comp_map] at h₂
  have h₃ := congrArg DerivedCategory.Q.map h₁
  rw [Functor.map_comp, Functor.map_comp] at h₃
  rw [derivedMap, derivedMap, Category.assoc, ← h₂, reassoc_of% h₃]

end Cochains

section Groups

variable {S : Type u} [CommRing S] {M M' : CosimplicialObject (ModuleCat.{u} S)}
  {W W' : CosimplicialObject AddCommGrpCat.{u}}

/-- Passage to the underlying groups of cochains is natural. -/
theorem groupCochains_natural (s : M ⟶ M') (t : M ⋙ Fgt(S) ⟶ W) (t' : M' ⋙ Fgt(S) ⟶ W')
    (g : W ⟶ W') (h : ∀ (a : SimplexCategory) (x : M.obj a),
      t'.app a (s.app a x) = g.app a (t.app a x)) :
    ((Fgt(S)).mapHomologicalComplex (.up ℤ)).map (cochainsMap s) ≫ groupCochains t' =
      groupCochains t ≫ extendMap ((alternatingCofaceMapComplex _).map g) ι := by
  apply groupCochains_hom_ext
  intro n x
  let r := ((alternatingCofaceMapComplex _).obj W).extendXIso ι (rfl : (ι).f n = (ι).f n)
  let r' := ((alternatingCofaceMapComplex _).obj W').extendXIso ι (rfl : (ι).f n = (ι).f n)
  have h₁ := congrArg ((groupCochains t').f _) (cochainsMap_cochain s n x)
  have h₂ := (groupCochains_cochain t' n (s.app ⦋n⦌ x)).trans (congrArg r'.inv (h ⦋n⦌ x))
  have h₃ : r.inv ≫ (extendMap ((alternatingCofaceMapComplex _).map g) ι).f ((ι).f n) =
      g.app ⦋n⦌ ≫ r'.inv :=
    (congrArg (r.inv ≫ ·) (extendMap_f _ ι rfl)).trans (r.inv_hom_id_assoc _)
  have h₄ := congrArg (fun k => k.hom (t.app ⦋n⦌ x)) h₃
  have h₅ := congrArg ((extendMap ((alternatingCofaceMapComplex _).map g) ι).f ((ι).f n))
    (groupCochains_cochain t n x)
  exact h₁.trans (h₂.trans (h₄.symm.trans h₅.symm))

/-- The comparison of the underlying groups of cochains is invertible if the map of cosimplicial
groups is. -/
theorem groupCochains_isIso (t : M ⋙ Fgt(S) ⟶ W) (h : IsIso t) : IsIso (groupCochains t) := by
  have h₁ : IsIso ((Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso
      (Fgt(S))).hom.app M ≫ (alternatingCofaceMapComplex _).map t) := inferInstance
  have h₂ : IsIso (extendMap
      ((Stacks.CechPushforward.alternatingCofaceMapComplexCompMapHomologicalComplexIso
        (Fgt(S))).hom.app M ≫ (alternatingCofaceMapComplex _).map t) ι) :=
    @Functor.map_isIso _ _ _ _ _ _ ((ι).extendFunctor _) _ h₁
  have h₃ := (mapHomologicalComplexExtendIso (Fgt(S)) ((alternatingCofaceMapComplex _).obj M)
    ι).isIso_inv
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h₃ h₂

/-- The derived comparison of underlying groups is invertible if the map of cosimplicial groups
is. -/
theorem derivedGroupMap_isIso (t : M ⋙ Fgt(S) ⟶ W) (h : IsIso t) :
    IsIso (derivedGroupMap t) := by
  have := groupCochains_isIso t h
  exact IsIso.comp_isIso

/-- A map of cosimplicial modules followed by a map of the underlying groups. -/
theorem derivedGroupMap_comp (s : M ⟶ M') (t : M ⋙ Fgt(S) ⟶ W) (t' : M' ⋙ Fgt(S) ⟶ W)
    (h : ∀ (a : SimplexCategory) (x : M.obj a), t'.app a (s.app a x) = t.app a x) :
    (Fgt(S)).mapDerivedCategory.map (DerivedCategory.Q.map (cochainsMap s)) ≫ derivedGroupMap t' =
      derivedGroupMap t := by
  have h₁ := groupCochains_natural s t t' (𝟙 W) h
  have h₂ : extendMap ((alternatingCofaceMapComplex AddCommGrpCat.{u}).map (𝟙 W)) ι = 𝟙 _ := by
    rw [CategoryTheory.Functor.map_id, extendMap_id]
  have h₃ := (Fgt(S)).mapDerivedCategoryFactors.hom.naturality (cochainsMap s)
  simp only [Functor.comp_map] at h₃
  rw [h₂, Category.comp_id] at h₁
  rw [derivedGroupMap, derivedGroupMap, reassoc_of% h₃, ← Functor.map_comp, h₁]

/-- A map of cosimplicial modules whose underlying map of cochains is a quasi-isomorphism modulo `m`
becomes an isomorphism after derived reduction modulo `m`. -/
theorem isIso_reduction_of_groups (m : ℕ) (s : M ⟶ M') (t : M ⋙ Fgt(S) ⟶ W)
    (t' : M' ⋙ Fgt(S) ⟶ W') (ht : IsIso t) (ht' : IsIso t') (g : W ⟶ W')
    (h : ∀ (a : SimplexCategory) (x : M.obj a), t'.app a (s.app a x) = g.app a (t.app a x))
    (hg : QuasiIso ((reduction m).map (extendMap ((alternatingCofaceMapComplex _).map g) ι))) :
    IsIso ((FiniteFixed.derivedReduction m).map (DerivedCategory.Q.map (cochainsMap s))) := by
  have h₁ := groupCochains_isIso t ht
  have h₂ := groupCochains_isIso t' ht'
  have h₃ := congrArg (reduction m).map (groupCochains_natural s t t' g h)
  have h₄ := mapCone_natural (Fgt(S)) m (cochainsMap s)
  have h₅ := mapCone_isIso (Fgt(S)) m (alternatingCochains M)
  have h₆ := mapCone_isIso (Fgt(S)) m (alternatingCochains M')
  rw [Functor.map_comp, Functor.map_comp] at h₃
  rw [isIso_derivedReduction_map_iff]
  apply (quasiIso_map_iff_of_preservesHomology ((reduction m).map (cochainsMap s)) (Fgt(S))).mp
  let i := asIso (mapCone (Fgt(S)) m (alternatingCochains M)) ≪≫
    (reduction m).mapIso (asIso (groupCochains t))
  let i' := asIso (mapCone (Fgt(S)) m (alternatingCochains M')) ≪≫
    (reduction m).mapIso (asIso (groupCochains t'))
  refine (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk i i' ?_)).mpr hg
  change (mapCone (Fgt(S)) m _ ≫ (reduction m).map (groupCochains t)) ≫ _ =
    _ ≫ mapCone (Fgt(S)) m _ ≫ (reduction m).map (groupCochains t')
  exact (Category.assoc _ _ _).trans ((congrArg (mapCone (Fgt(S)) m _ ≫ ·) h₃.symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (reduction m).map (groupCochains t'))
      h₄.symm).trans (Category.assoc _ _ _))))

end Groups

section Under

variable {S : Type u} [CommRing S] {P : CosimplicialObject (CommAlgCat.{u} S)}
  {Q Q' : CosimplicialObject CommRingCat.{u}}

/-- A ring map compatible with the structure maps, as a map of `S`-algebras. -/
@[expose] def algebraHom {A A' : CommAlgCat.{u} S} (f : A →+* A')
    (h : ∀ s, f (algebraMap S A s) = algebraMap S A' s) : A ⟶ A' :=
  CommAlgCat.ofHom { f with commutes' := h }

/-- A ring under an `S`-algebra, as an `S`-algebra. -/
@[expose] def underAlgebra {A : CommAlgCat.{u} S} {E : CommRingCat.{u}} (f : A →+* E) :
    CommAlgCat.{u} S :=
  letI := (f.comp (algebraMap S A)).toAlgebra
  CommAlgCat.of S E

/-- A cosimplicial ring under a cosimplicial `S`-algebra, as a cosimplicial `S`-algebra. -/
@[expose] def underAlgebras (l : P ⋙ Rng(S) ⟶ Q) : CosimplicialObject (CommAlgCat.{u} S) where
  obj a := underAlgebra (A := P.obj a) (l.app a).hom
  map {a b} θ := algebraHom (A := underAlgebra (A := P.obj a) (l.app a).hom)
    (A' := underAlgebra (A := P.obj b) (l.app b).hom) (Q.map θ).hom
      fun s => (RingHom.congr_fun (congrArg CommRingCat.Hom.hom
          (l.naturality θ)) (algebraMap S (P.obj a) s)).symm.trans
            (congrArg (l.app b).hom ((P.map θ).hom.commutes s))
  map_id a := CommAlgCat.hom_ext (AlgHom.ext fun x =>
    RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Q.map_id a)) x)
  map_comp θ τ := CommAlgCat.hom_ext (AlgHom.ext fun x =>
    RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Q.map_comp θ τ)) x)

/-- The structure map of the cosimplicial `S`-algebra. -/
theorem underAlgebras_algebraMap (l : P ⋙ Rng(S) ⟶ Q) (a : SimplexCategory) (s : S) :
    algebraMap S ((underAlgebras l).obj a) s = (l.app a).hom (algebraMap S (P.obj a) s) := rfl

/-- The structure map as a map of cosimplicial `S`-algebras. -/
@[expose] def toUnder (l : P ⋙ Rng(S) ⟶ Q) : P ⟶ underAlgebras l where
  app a := algebraHom (A := P.obj a) (A' := (underAlgebras l).obj a) (l.app a).hom fun _ => rfl
  naturality _ _ θ := CommAlgCat.hom_ext (AlgHom.ext fun x =>
    RingHom.congr_fun (congrArg CommRingCat.Hom.hom (l.naturality θ)) x)

/-- A map of cosimplicial rings under `P` as a map of cosimplicial `S`-algebras. -/
@[expose] def underMap (l : P ⋙ Rng(S) ⟶ Q) (l' : P ⋙ Rng(S) ⟶ Q') (g : Q ⟶ Q')
    (h : l ≫ g = l') : underAlgebras l ⟶ underAlgebras l' where
  app a := algebraHom (A := (underAlgebras l).obj a) (A' := (underAlgebras l').obj a)
    (g.app a).hom fun s => RingHom.congr_fun
      (congrArg CommRingCat.Hom.hom (NatTrans.congr_app h a)) (algebraMap S (P.obj a) s)
  naturality _ _ θ := CommAlgCat.hom_ext (AlgHom.ext fun x =>
    RingHom.congr_fun (congrArg CommRingCat.Hom.hom (g.naturality θ)) x)

/-- The underlying cosimplicial group is that of the cosimplicial ring. -/
@[expose] def underGroups (l : P ⋙ Rng(S) ⟶ Q) :
    (underAlgebras l ⋙ Mdl(S)) ⋙ Fgt(S) ≅ Q ⋙ Grp :=
  NatIso.ofComponents (fun a => Iso.refl (AddCommGrpCat.of (Q.obj a))) (fun _ => rfl)

/-- A ring endomorphism compatible with a semilinear endomorphism of `P` is semilinear. -/
@[expose] def underSemilinear (φ : S →+* S) (l : P ⋙ Rng(S) ⟶ Q) (F : P ⋙ Rng(S) ⟶ P ⋙ Rng(S))
    (hF : ∀ a s, (F.app a).hom (algebraMap S (P.obj a) s) = algebraMap S (P.obj a) (φ s))
    (g : Q ⟶ Q) (h : F ≫ l = l ≫ g) :
    underAlgebras l ⋙ Mdl(S) ⟶ (underAlgebras l ⋙ Mdl(S)) ⋙ U φ where
  app a := ModuleCat.ofHom (X := ↑((underAlgebras l).obj a))
    (Y := ↑((U φ).obj ((underAlgebras l ⋙ Mdl(S)).obj a)))
    { toFun := (g.app a).hom
      map_add' := map_add _
      map_smul' := fun s x => by
        have hs : (g.app a).hom (algebraMap S ((underAlgebras l).obj a) s) =
            algebraMap S ((underAlgebras l).obj a) (φ s) :=
          (RingHom.congr_fun (congrArg CommRingCat.Hom.hom (NatTrans.congr_app h a))
            (algebraMap S (P.obj a) s)).symm.trans (congrArg (l.app a).hom (hF a s))
        have e₁ := (congrArg (g.app a).hom (Algebra.smul_def s x)).trans
          (map_mul (g.app a).hom (algebraMap S ((underAlgebras l).obj a) s) x)
        have e₂ := Algebra.smul_def (A := (underAlgebras l).obj a) (φ s) ((g.app a).hom x)
        exact e₁.trans ((congrArg (· * (g.app a).hom x) hs).trans e₂.symm) }
  naturality _ _ θ := ModuleCat.hom_ext (LinearMap.ext fun x =>
    RingHom.congr_fun (congrArg CommRingCat.Hom.hom (g.naturality θ)) x)

private theorem localized_of_ring {C E : Type u} [CommRing C] [Algebra S C] [CommRing E]
    [Algebra S E] [Algebra C E] [IsScalarTower S C E] (e : S)
    [IsLocalization.Away (algebraMap S C e) E] (f : C →ₗ[S] E) (hf : ∀ x, f x = algebraMap C E x) :
    IsLocalizedModule (Submonoid.powers e) f := by
  have : IsLocalization (Algebra.algebraMapSubmonoid C (Submonoid.powers e)) E := by
    have h : Algebra.algebraMapSubmonoid C (Submonoid.powers e) =
        Submonoid.powers (algebraMap S C e) := Submonoid.map_powers _ _
    rw [h]
    infer_instance
  have h : f = (IsScalarTower.toAlgHom S C E).toLinearMap := LinearMap.ext hf
  rw [h]
  infer_instance

/-- If `l` is the localization at `e` in every degree, the structure map is a localization of
modules in every degree. -/
theorem toUnder_localized (l : P ⋙ Rng(S) ⟶ Q) (e : S)
    (h : ∀ a, @IsLocalization.Away (P.obj a) _ (algebraMap S (P.obj a) e) (Q.obj a) _
      (l.app a).hom.toAlgebra) (a : SimplexCategory) :
    IsLocalizedModule (Submonoid.powers e)
      ((Functor.whiskerRight (toUnder l) Mdl(S)).app a).hom := by
  let E := (underAlgebras l).obj a
  let : Algebra (P.obj a) E := (l.app a).hom.toAlgebra
  have : IsScalarTower S (P.obj a) E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsLocalization.Away (algebraMap S (P.obj a) e) E := h a
  exact localized_of_ring (C := P.obj a) (E := E) e ((toUnder l).app a).hom.toLinearMap
    fun _ => rfl

end Under

end Masullo.ADIV.PrimeComparison.ElementInversion
