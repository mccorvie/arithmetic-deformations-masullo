module

public import Masullo.PartII.Chapter3.Crystals.CompletionBridge
public import Mathlib.CategoryTheory.Monoidal.Braided.Transport
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Kaehler.Polynomial

/-! Complete (2026-12-13), II.3.4.1.3, pp. 182–184, `2:thm:crystal-fibre`,
lines 15099–15202. Change of residue base on the factorial PD fibre. -/

public section
noncomputable section
namespace Masullo.ADIV.CompletionBridge

open AlgebraicGeometry CategoryTheory Crystalline GlobalCris TaylorIdentification Opposite
open scoped AlgebraicGeometry TensorProduct MonoidalCategory
universe u

section Algebra

variable {S T R : Type u} [CommRing S] [CommRing T] [CommRing R]
  [Algebra S R] [Algebra T R]

private theorem utb314_map (e : S ≃+* T)
    (he : ∀ s, algebraMap T R (e s) = algebraMap S R s) :
    ∃ l : KaehlerDifferential S R →ₗ[R] KaehlerDifferential T R,
      ∀ r, l (KaehlerDifferential.D S R r) = KaehlerDifferential.D T R r := by
  let := e.toRingHom.toAlgebra
  have : IsScalarTower S T R := IsScalarTower.of_algebraMap_eq fun s => (he s).symm
  exact ⟨KaehlerDifferential.map S T R R, KaehlerDifferential.map_D S T R R⟩

private theorem utb314_ext (l : KaehlerDifferential S R →ₗ[R] KaehlerDifferential S R)
    (h : ∀ r, l (KaehlerDifferential.D S R r) = KaehlerDifferential.D S R r) :
    l = LinearMap.id := by
  apply Derivation.liftKaehlerDifferential_unique
  exact Derivation.ext h

private theorem utb314_omega (e : S ≃+* T)
    (he : ∀ s, algebraMap T R (e s) = algebraMap S R s) :
    ∃ l : KaehlerDifferential S R ≃ₗ[R] KaehlerDifferential T R,
      ∀ r, l (KaehlerDifferential.D S R r) = KaehlerDifferential.D T R r := by
  obtain ⟨l, hl⟩ := utb314_map e he
  obtain ⟨k, hk⟩ := utb314_map (R := R) e.symm fun t => by
    rw [← he, e.apply_symm_apply]
  exact ⟨LinearEquiv.ofLinearMap l k
    (utb314_ext _ fun r => by rw [LinearMap.comp_apply, hk, hl])
    (utb314_ext _ fun r => by rw [LinearMap.comp_apply, hl, hk]), hl⟩

private theorem utb314_etale (e : S ≃+* T)
    (he : ∀ s, algebraMap T R (e s) = algebraMap S R s)
    {d : ℕ} (t : Fin d → R) (ht : (MvPolynomial.aeval (R := S) t).toRingHom.Etale) :
    (MvPolynomial.aeval (R := T) t).toRingHom.Etale := by
  let φ := MvPolynomial.mapEquiv (Fin d) e.symm
  have h : (MvPolynomial.aeval (R := T) t).toRingHom =
      (MvPolynomial.aeval (R := S) t).toRingHom.comp φ.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        φ, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, MvPolynomial.mapEquiv_apply,
        MvPolynomial.map_C, MvPolynomial.aeval_C]
      rw [← he, e.apply_symm_apply]
    · intro i
      simp [φ]
  rw [h]
  exact RingHom.Etale.stableUnderComposition _ _ (.of_bijective φ.bijective) ht

private theorem utb314_commute {Ω Ω' : Type u} [AddCommGroup Ω] [AddCommGroup Ω']
    [Module R Ω] [Module R Ω'] {M L : Type u} [AddCommGroup M] [AddCommGroup L]
    [Module R M] [Module R L] (b : M →ₗ[R] L)
    (l : Ω ≃ₗ[R] Ω')
    (z : M ⊗[R] Ω) :
    b.rTensor _ (l.lTensor M z) = l.lTensor L (b.rTensor _ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul => simp only [LinearEquiv.lTensor_tmul, LinearMap.rTensor_tmul]
  | add _ _ ha hb => simp only [map_add, ha, hb]

end Algebra

section Transport
attribute [local instance_reducible] Chart.base Chart.sections

variable {X : Scheme.{u}} {R S : Type u} [CommRing R] [CommRing S]
  {f : X ⟶ Spec (CommRingCat.of R)} {f' : X ⟶ Spec (CommRingCat.of S)}

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The native zero PD base of a
scheme over the original residue ring. -/
@[expose] def uncompletedSituation (f : X ⟶ Spec (CommRingCat.of R)) : Situation.{u} :=
  residuePDSituation (B := botDPRing R) f (RingHom.id _) bot_le

attribute [local instance_reducible] uncompletedSituation residuePDSituation
local notation "Old" => uncompletedSituation f
local notation "New" => uncompletedSituation f'

variable (g : Spec (CommRingCat.of R) ≅ Spec (CommRingCat.of S))

private theorem utb314_base : (uncompletedSituation f).f = f := by
  change f ≫ Spec.map (𝟙 _) = f
  rw [Spec.map_id, Category.comp_id]

private theorem utb314_triangle (h : f ≫ g.hom = f') : (Old).f ≫ g.hom = (New).f := by
  rw [utb314_base, utb314_base]
  exact h

/-- Pull the affine base open back along the isomorphism, retaining the open of X. -/
@[expose, instance_reducible] def residueChart (h : f ≫ g.hom = f') (c : Chart (New)) : Chart (Old) where
  U := c.U
  V := ⟨g.hom ⁻¹ᵁ c.V.1, IsAffineOpen.preimage (Y := Spec (CommRingCat.of S)) c.V.2 g.hom⟩
  «over» := by
    change c.U.1 ≤ ((Old).f ≫ g.hom) ⁻¹ᵁ c.V.1
    rw [utb314_triangle g h]
    exact c.over

local notation "P" => residueChart g

private def utb314_ring (h : f ≫ g.hom = f') (c : Chart (New)) :
    c.A ≃+* (P h c).A :=
  (asIso (g.hom.app c.V.1)).commRingCatIsoToRingEquiv

private theorem utb314_alg (h : f ≫ g.hom = f') (c : Chart (New)) (a : c.A) :
    algebraMap (P h c).A (P h c).base.R (utb314_ring g h c a) =
      algebraMap c.A c.base.R a := by
  have he := Scheme.Hom.comp_appLE (Old).f g.hom c.V.1 c.U.1 (P h c).over
  have aux {Y Z : Scheme.{u}} {i j : Y ⟶ Z} (e : i = j)
      {V : Z.Opens} {U : Y.Opens} (hi : U ≤ i ⁻¹ᵁ V) (hj : U ≤ j ⁻¹ᵁ V) :
      i.appLE V U hi = j.appLE V U hj := by subst j; rfl
  exact ConcreteCategory.congr_hom
    (he.symm.trans (aux (utb314_triangle g h) _ c.over)) a

/-- Change of constants on relative differentials, from the new chart to the old. -/
def residueDifferential (h : f ≫ g.hom = f') (c : Chart (New)) :=
  (@utb314_omega c.A (P h c).A c.base.R _ _ c.base.commRing c.base.alg (P h c).base.alg
    (utb314_ring g h c) (utb314_alg g h c)).choose

/-- Values on exact forms characterize this linear equivalence by the universal property. -/
theorem residueDifferential_apply (h : f ≫ g.hom = f') (c : Chart (New)) (r : c.base.R) :
    residueDifferential g h c (KaehlerDifferential.D c.A c.base.R r) =
      KaehlerDifferential.D (P h c).A (P h c).base.R r :=
  (@utb314_omega c.A (P h c).A c.base.R _ _ c.base.commRing c.base.alg (P h c).base.alg
    (utb314_ring g h c) (utb314_alg g h c)).choose_spec r

variable {M L : X.Modules}

private theorem utb314_D (h : f ≫ g.hom = f') (c : Chart (New)) (r : c.base.R) :
    (residueDifferential g h c).symm (KaehlerDifferential.D (P h c).A (P h c).base.R r) =
      KaehlerDifferential.D c.A c.base.R r :=
  (residueDifferential g h c).symm_apply_eq.mpr (residueDifferential_apply g h c r).symm

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Rebase a connection along the
residue isomorphism by applying the inverse change of constants to the form factor. -/
@[expose] def residueConnection (h : f ≫ g.hom = f')
    (d : ZariskiConnection (H := Old) M) : ZariskiConnection (H := New) M where
  nabla c :=
    { toAddMonoidHom := ((residueDifferential g h c).symm.lTensor
        (c.sections M)).toLinearMap.toAddMonoidHom.comp (d.nabla (P h c)).toAddMonoidHom
      leibniz' := by
        intro a m
        let l := (residueDifferential g h c).symm.lTensor (c.sections M)
        change l (d.nabla (P h c) (a • m)) =
          a • l (d.nabla (P h c) m) + m ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R a
        rw [TauCeti.ModuleConnection.leibniz, map_add, map_smul]
        exact congrArg (_ + ·) ((LinearEquiv.lTensor_tmul _ _ _ _).trans
          (congrArg (fun w => m ⊗ₜ[c.base.R] w) (utb314_D g h c a))) }
  laws := by
    constructor
    intro a b i j
    obtain ⟨e, he, hd⟩ := d.laws.restrict (a := P h a) (b := P h b) i
      (g.hom.preimage_mono j)
    let l := (residueDifferential g h a).symm.lTensor (a.sections M)
    let k := (residueDifferential g h b).lTensor (b.sections M)
    refine ⟨l.toLinearMap.toAddMonoidHom.comp (e.comp k.toLinearMap.toAddMonoidHom), ?_, ?_⟩
    · intro m r
      change l (e (k (m ⊗ₜ[b.base.R] KaehlerDifferential.D b.A b.base.R r))) = _
      simp only [k, LinearEquiv.lTensor_tmul, residueDifferential_apply]
      refine (congrArg l (he m r)).trans ?_
      exact (LinearEquiv.lTensor_tmul (a.sections M) (residueDifferential g h a).symm
        (M.val.map (homOfLE i).op m) _).trans
          (congrArg (fun w => (show a.sections M from M.val.map (homOfLE i).op m) ⊗ₜ[a.base.R] w)
            (utb314_D g h a (X.presheaf.map (homOfLE i).op r)))
    · intro m
      change l (e (k (k.symm (d.nabla (P h b) m)))) = l (d.nabla (P h a) _)
      rw [k.apply_symm_apply, hd]

private theorem utb314_coord (h : f ≫ g.hom = f') {d : ZariskiConnection (H := Old) M}
    {c : Chart (New)} {n : ℕ} {t : Fin n → c.base.R}
    {θ : Fin n → (c.sections M →+ c.sections M)} (hd : InCoordinates d (P h c) t θ) :
    InCoordinates (residueConnection g h d) c t θ := by
  intro m
  change (residueDifferential g h c).symm.lTensor (c.sections M) (d.nabla (P h c) m) = _
  rw [hd m, map_sum]
  exact Finset.sum_congr rfl fun j _ => (LinearEquiv.lTensor_tmul _ _ _ _).trans
    (congrArg (fun w => θ j m ⊗ₜ[c.base.R] w) (utb314_D g h c (t j)))

/-- Integrability is preserved with the original commuting coordinate operators. -/
theorem residueConnection_integrable (h : f ≫ g.hom = f') {d : ZariskiConnection (H := Old) M}
    (hd : GlobalCris.Integrable d) : GlobalCris.Integrable (residueConnection g h d) := by
  intro c n t ht
  obtain ⟨θ, he, hc⟩ := hd (P h c) n t
    (@utb314_etale c.A (P h c).A c.base.R _ _ _ c.base.alg (P h c).base.alg
      (utb314_ring g h c) (utb314_alg g h c) n t ht)
  exact ⟨θ, utb314_coord g h he, hc⟩

/-- The same iterates witness factorial divisibility on each frame. -/
theorem residueConnection_quasiNilpotent (h : f ≫ g.hom = f') {d : ZariskiConnection (H := Old) M}
    (hd : QuasiNilpotent (H := Old) M d) : QuasiNilpotent (H := New) M (residueConnection g h d) := by
  intro c n t ht
  obtain ⟨θ, he, hc⟩ := hd (P h c) n t
    (@utb314_etale c.A (P h c).A c.base.R _ _ _ c.base.alg (P h c).base.alg
      (utb314_ring g h c) (utb314_alg g h c) n t ht)
  exact ⟨θ, utb314_coord g h he, hc⟩

/-- A horizontal sheaf map remains horizontal after change of constants. -/
theorem residueConnection_horizontal (h : f ≫ g.hom = f') {d : ZariskiConnection (H := Old) M}
    {d' : ZariskiConnection (H := Old) L} {b : M ⟶ L} (hb : IsHorizontal d d' b) :
    IsHorizontal (residueConnection g h d) (residueConnection g h d') b := by
  intro c m
  let u : c.sections M ⟶ c.sections L := b.val.app (op c.U.1)
  exact (utb314_commute u.hom (residueDifferential g h c).symm (d.nabla (P h c) m)).trans
    (congrArg ((residueDifferential g h c).symm.lTensor (c.sections L)) (hb (P h c) m))

private theorem utb314_round_aux (d : ZariskiConnection (H := Old) M)
    (c : Chart (Old)) (V : (Old).S.scheme.affineOpens) (hv : V = c.V)
    (ho : c.U.1 ≤ (Old).f ⁻¹ᵁ V.1) :
    let b : Chart (Old) := ⟨V, c.U, ho⟩
    ∀ l : @KaehlerDifferential b.A c.base.R _ _ b.base.alg →ₗ[c.base.R] KaehlerDifferential c.A c.base.R,
    (∀ r, l (KaehlerDifferential.D b.A b.base.R r) = KaehlerDifferential.D c.A c.base.R r) →
    ∀ m, l.lTensor (c.sections M) (d.nabla b m) = d.nabla c m := by
  subst V
  intro b l hl m
  rw [utb314_ext l hl]
  exact LinearMap.lTensor_id_apply ..

/-- Changing constants and changing back recovers the exact original connection. -/
theorem residueConnection_inverse (h : f ≫ g.hom = f') (k : f' ≫ g.inv = f)
    (d : ZariskiConnection (H := Old) M) :
    residueConnection g.symm k (residueConnection g h d) = d := by
  suffices eq : ∀ c, (residueConnection g.symm k (residueConnection g h d)).nabla c =
      d.nabla c by
    have ext {x y : ZariskiConnection (H := Old) M} (e : ∀ c, x.nabla c = y.nabla c) :
        x = y := by
      rcases x with ⟨⟨x⟩, hx⟩
      rcases y with ⟨⟨y⟩, hy⟩
      obtain rfl : x = y := funext e
      rfl
    exact ext eq
  intro c
  apply TauCeti.ModuleConnection.ext
  intro m
  let a := residueChart g.symm k c
  let b := P h a
  have hv : b.V = c.V := by
    apply Subtype.ext
    let U : (Spec (CommRingCat.of R)).Opens := c.V.1
    change g.hom ⁻¹ᵁ g.inv ⁻¹ᵁ U = U
    rw [← Scheme.Hom.comp_preimage, g.hom_inv_id, Scheme.Hom.id_preimage]
  let l := (residueDifferential g h a).symm.trans (residueDifferential g.symm k c).symm
  refine (LinearMap.lTensor_comp_apply (c.sections M)
    (residueDifferential g.symm k c).symm.toLinearMap
    (residueDifferential g h a).symm.toLinearMap (d.nabla b m)).symm.trans ?_
  exact utb314_round_aux d c b.V hv b.over l.toLinearMap (fun r =>
    (congrArg (residueDifferential g.symm k c).symm (utb314_D g h a r)).trans
      (utb314_D g.symm k c r)) m

end Transport

section Bridge

variable {A : Type u} [CommRing A] {G : AllOrders.Prism A} (N : AllOrders.Normalized G)
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f]

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The residue isomorphism on spectra. -/
@[expose] def residueIso :
    Spec (CommRingCat.of (A ⧸ G.I)) ≅
      Spec (CommRingCat.of (AdicCompletion G.I A ⧸ (completedGlobalPrism N).I)) :=
  asIso (Spec.map (completedSpecialFibreEquiv N).toCommRingCatIso.hom)

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The original smooth scheme over
the residue of the completed normalized prism. -/
@[expose, reducible] def completedCrystalSpace : CrystalSpace.{u} :=
  (completedNormalization N).space (f ≫ (residueIso N).hom)

local notation "B" => completedCrystalSpace N f

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Crystallinity for the completed charts. -/
theorem completedCrystalSpace_isICrystalline (hc : G.IsICrystalline) :
    (B).prism.IsICrystalline := completed_isICrystalline N hc

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Connections on the original
special fibre, tested for finite projectivity over every affine open of X. -/
structure UncompletedTaylorBundle (_N : AllOrders.Normalized G)
    (f : X ⟶ Spec (CommRingCat.of (A ⧸ G.I))) [Smooth f] where
  sheaf : X.Modules
  conn : ZariskiConnection (H := uncompletedSituation f) sheaf
  qc : sheaf.IsQuasicoherent
  integrable : GlobalCris.Integrable conn
  quasiNilpotent : QuasiNilpotent (H := uncompletedSituation f) sheaf conn
  finite (U : X.Opens) (_ : IsAffineOpen U) :
    Module.Finite Γ(X, U) (sheaf.val.obj (op U)) ∧
      Module.Projective Γ(X, U) (sheaf.val.obj (op U))

local notation "Bundles" => UncompletedTaylorBundle N f

/-- Horizontal sheaf maps on the original special fibre. -/
instance instUncompletedTaylorCategory : Category (Bundles) where
  Hom M L := { b : M.sheaf ⟶ L.sheaf // IsHorizontal M.conn L.conn b }
  id M := ⟨𝟙 M.sheaf, fun _ _ => LinearMap.rTensor_id_apply ..⟩
  comp b c := ⟨b.val ≫ c.val, b.property.comp c.property⟩
  id_comp b := Subtype.ext (Category.id_comp b.val)
  comp_id b := Subtype.ext (Category.comp_id b.val)
  assoc b c d := Subtype.ext (Category.assoc b.val c.val d.val)

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The change of constants fixes
the sheaf and all horizontal morphisms. -/
@[expose] def toCompleted : (Bundles) ⥤ TaylorBundle (B) where
  obj M :=
    { sheaf := M.sheaf
      conn := residueConnection (residueIso N) (f := f) rfl M.conn
      qc := M.qc
      integrable := residueConnection_integrable (residueIso N) (f := f) rfl M.integrable
      quasiNilpotent := residueConnection_quasiNilpotent (residueIso N) (f := f) rfl M.quasiNilpotent
      finite C := M.finite C.U C.affine }
  map b := ⟨b.val, residueConnection_horizontal (residueIso N) (f := f) rfl b.property⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The presentation test gives finite projectivity on every affine open. -/
theorem taylorBundle_finite {Y : CrystalSpace.{u}} (M : TaylorBundle Y)
    (U : Y.scheme.Opens) (hU : IsAffineOpen U) :
    Module.Finite Γ((specialFibreSituation Y).X, U) (M.sheaf.val.obj (op U)) ∧
      Module.Projective Γ((specialFibreSituation Y).X, U) (M.sheaf.val.obj (op U)) := by
  let _ := Y.smooth
  obtain ⟨C, rfl⟩ := diagonalChart_exists (f := Y.toBase) Y.normalization U hU
  exact M.finite C

/-- The inverse residue isomorphism recovers the original base map. -/
theorem residueIso_inverse : (f ≫ (residueIso N).hom) ≫ (residueIso N).inv = f := by
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The inverse change of constants uses the inverse isomorphism of spectra. -/
@[expose] def fromCompleted : TaylorBundle (B) ⥤ (Bundles) where
  obj M :=
    { sheaf := M.sheaf
      conn := residueConnection (residueIso N).symm (residueIso_inverse N f) M.conn
      qc := M.qc
      integrable := residueConnection_integrable (residueIso N).symm (residueIso_inverse N f)
        M.integrable
      quasiNilpotent := residueConnection_quasiNilpotent (residueIso N).symm (residueIso_inverse N f)
        M.quasiNilpotent
      finite := taylorBundle_finite M }
  map b := ⟨b.val, residueConnection_horizontal (residueIso N).symm (residueIso_inverse N f)
    b.property⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The identity is horizontal for equal connections. -/
theorem horizontal_identity_of_eq {H : Situation.{u}} {M : H.X.Modules}
    {d d' : ZariskiConnection (H := H) M} (e : d = d') :
    IsHorizontal d d' (𝟙 M) := by
  subst d'
  exact fun _ _ => LinearMap.rTensor_id_apply ..

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The two changes of constants
are inverse via the identity maps on the sheaves. -/
@[expose] def uncompletedBundleEquivalence : (Bundles) ≌ TaylorBundle (B) where
  functor := toCompleted N f
  inverse := fromCompleted N f
  unitIso := NatIso.ofComponents (fun M =>
    let e := residueConnection_inverse (residueIso N) (f := f) rfl (residueIso_inverse N f) M.conn
    { hom := ⟨𝟙 M.sheaf, horizontal_identity_of_eq e.symm⟩
      inv := ⟨𝟙 M.sheaf, horizontal_identity_of_eq e⟩
      hom_inv_id := Subtype.ext (Category.id_comp _)
      inv_hom_id := Subtype.ext (Category.id_comp _) })
    (fun b => Subtype.ext ((Category.comp_id b.val).trans (Category.id_comp b.val).symm))
  counitIso := NatIso.ofComponents (fun M =>
    let e := residueConnection_inverse (residueIso N).symm (residueIso_inverse N f) rfl M.conn
    { hom := ⟨𝟙 M.sheaf, horizontal_identity_of_eq e⟩
      inv := ⟨𝟙 M.sheaf, horizontal_identity_of_eq e.symm⟩
      hom_inv_id := Subtype.ext (Category.id_comp _)
      inv_hom_id := Subtype.ext (Category.id_comp _) })
    (fun b => Subtype.ext ((Category.comp_id b.val).trans (Category.id_comp b.val).symm))
  functor_unitIso_comp M := Subtype.ext (Category.id_comp (𝟙 M.sheaf))

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Every original connection
has an identified Taylor lift on the factorial PD diagonals, unique up to
unique isomorphism acting identically on that very sheaf with connection. -/
theorem uncompleted_taylorFibre_exists_unique (hc : G.IsICrystalline) (D : AdicCharts (B))
    (M : Bundles) :
    let d := ((toCompleted N f).obj M).conn
    ∃ T, ∃ a : TaylorIdentification D M.sheaf d T,
      ∀ ⦃T'⦄ (a' : TaylorIdentification D M.sheaf d T'),
        ∃! e : T ≅ T', a.InducesIdentity a' e.hom := by
  let L := (toCompleted N f).obj M
  exact taylorFibre_exists_unique D (completedCrystalSpace_isICrystalline N f hc)
    L.sheaf L.conn L.qc L.integrable L.quasiNilpotent L.finite

attribute [local instance] finiteCartesian_isMonoidal

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Choose Taylor identifications using
crystallinity after completion. -/
@[expose] def uncompletedTaylorModel (hc : G.IsICrystalline) (D : AdicCharts (B)) :
    TaylorModel D :=
  (taylorModel_exists D (completedCrystalSpace_isICrystalline N f hc)).some

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Equivalence with finite cartesian
modules on the first adic level, i.e. the factorially completed PD diagonals. -/
theorem uncompleted_taylorModel_equivalence (hc : G.IsICrystalline) (D : AdicCharts (B)) :
    (toCompleted N f ⋙ (uncompletedTaylorModel N f hc D).functor).IsEquivalence := by
  let F := uncompletedTaylorModel N f hc D
  have := F.isEquivalence
  exact inferInstanceAs ((uncompletedBundleEquivalence N f).functor ⋙ F.functor).IsEquivalence

open Monoidal

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. Change of constants and the
composite Taylor equivalence preserve tensor products and symmetry in both
directions, with monoidal units and counits. The tensor on the native
category takes the ordinary tensor connection back along the inverse base map. -/
theorem uncompleted_taylorModel_symmetricMonoidalEquivalence (hc : G.IsICrystalline)
    (D : AdicCharts (B)) :
    let F := uncompletedTaylorModel N f hc D
    let E := uncompletedBundleEquivalence N f
    letI := F.monoidal
    letI := F.symmetric
    letI : F.equivalence.functor.Braided := F.braided
    letI := F.inverseSymmetry
    letI := transport E.symm
    letI : SymmetricCategory (Bundles) := Transported.instSymmetricCategory E.symm
    letI : E.functor.Braided :=
      show (equivalenceTransported E.symm).inverse.Braided from inferInstance
    letI : E.inverse.Braided :=
      show (equivalenceTransported E.symm).functor.Braided from inferInstance
    letI : (E.trans F.equivalence).functor.Braided :=
      show (E.functor ⋙ F.equivalence.functor).Braided from inferInstance
    letI : (E.trans F.equivalence).inverse.Braided :=
      show (F.equivalence.inverse ⋙ E.inverse).Braided from inferInstance
    E.IsMonoidal ∧ (E.trans F.equivalence).IsMonoidal := by
  let F := uncompletedTaylorModel N f hc D
  let E := uncompletedBundleEquivalence N f
  let := F.monoidal
  let := F.symmetric
  let _ : F.equivalence.functor.Braided := F.braided
  let := F.inverseSymmetry
  have := F.symmetricMonoidalEquivalence.1
  let := transport E.symm
  let _ : SymmetricCategory (Bundles) := Transported.instSymmetricCategory E.symm
  let _ : E.functor.Braided :=
    show (equivalenceTransported E.symm).inverse.Braided from inferInstance
  let _ : E.inverse.Braided :=
    show (equivalenceTransported E.symm).functor.Braided from inferInstance
  have hE : E.IsMonoidal :=
    show (equivalenceTransported E.symm).symm.IsMonoidal from inferInstance
  exact ⟨hE, Equivalence.isMonoidal_trans E F.equivalence⟩

attribute [local instance_reducible] Chart.base Chart.sections uncompletedSituation
  residuePDSituation specialFibreSituation

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The transported unit on the
original scheme carries the ordinary relative differential. -/
theorem uncompletedUnit_nabla (D : AdicCharts (B)) (c : Chart (uncompletedSituation f))
    (r : c.base.R) :
    ((fromCompleted N f).obj (TaylorModel.unit D)).conn.nabla c r =
      (1 : c.base.R) ⊗ₜ[c.base.R] KaehlerDifferential.D c.A c.base.R r := by
  let g := (residueIso N).symm
  let h := residueIso_inverse N f
  let a := residueChart g h c
  let l := (residueDifferential g h c).symm
  have he := (TaylorModel.unitData D).nabla a r
  exact (congrArg (l.lTensor c.base.R) he).trans
    ((LinearEquiv.lTensor_tmul _ _ _ _).trans
      (congrArg (fun w => (1 : c.base.R) ⊗ₜ[c.base.R] w) (utb314_D g h c r)))

attribute [local instance] CrystalSpace.smooth specialFibre_smooth

/-- Paper: Complete Theorem II.3.4.1.3, p. 182. The tensor transported back to the
original scheme obeys the tensor Leibniz formula on every affine chart. -/
theorem uncompletedTensor_nabla {D : AdicCharts (B)} (F : TaylorModel D)
    (M L : TaylorBundle (B)) (c : Chart (uncompletedSituation f))
    (x : c.sections M.sheaf) (y : c.sections L.sheaf) :
    let a : Chart (specialFibreSituation (B)) :=
      residueChart (residueIso N).symm (residueIso_inverse N f) c
    let p : c.sections M.sheaf →ₗ[c.base.R] c.sections L.sheaf →ₗ[c.base.R]
        c.sections (F.tensor M L).sheaf := (F.product M L).pair (selfChart a)
    let Ω := KaehlerDifferential c.A c.base.R
    let U := fromCompleted N f
    (U.obj (F.tensor M L)).conn.nabla c (p x y) =
      (p.flip y).rTensor Ω ((U.obj M).conn.nabla c x) +
        (p x).rTensor Ω ((U.obj L).conn.nabla c y) := by
  intro a p Ω U
  let l := (residueDifferential (residueIso N).symm (residueIso_inverse N f) c).symm
  let k := l.lTensor (c.sections (F.tensor M L).sheaf)
  exact (congrArg k (F.tensor_nabla M L a x y)).trans
    ((k.map_add _ _).trans (congrArg₂ (· + ·)
      (utb314_commute (p.flip y) l (M.conn.nabla a x)).symm
      (utb314_commute (p x) l (L.conn.nabla a y)).symm))

end Bridge

section Cyclotomic
open Polynomial

/-- Paper: Complete Example II.1.2.2.1, p. 141. The characteristic-p
identity Φₚ = (X − 1)^(p − 1) bounds the exceptional primes by r. -/
theorem cyclotomicPrism_isICrystalline (G : AllOrders.Prism (Polynomial ℤ))
    (hJ : ∀ n, G.J n = Ideal.span {cyclotomic n ℤ}) : G.IsICrystalline := by
  intro r _
  have hs : {p : Nat.Primes | p.val ≤ r}.Finite :=
    (Set.finite_le_nat r).of_injOn (f := fun p : Nat.Primes => p.val)
      (fun _ hx => hx) fun _ _ _ _ he => Subtype.ext he
  refine hs.subset fun p hp => ?_
  change p.val ≤ r
  by_contra! h
  have : Fact p.val.Prime := ⟨p.property⟩
  apply hp
  rw [hJ, ← G.J_one, hJ, Ideal.span_singleton_le_iff_mem]
  let φ := Int.castRingHom (ZMod p.val)
  have hk : RingHom.ker (mapRingHom φ) = Ideal.span {(p.val : Polynomial ℤ)} := by
    rw [Polynomial.ker_mapRingHom, ZMod.ker_intCastRingHom, Ideal.map_span,
      Set.image_singleton, map_natCast]
  have hd : cyclotomic p.val ℤ - cyclotomic 1 ℤ ^ (p.val - 1) ∈
      Ideal.span {(p.val : Polynomial ℤ)} := by
    rw [← hk, RingHom.mem_ker, map_sub, map_pow, sub_eq_zero]
    simp only [coe_mapRingHom, map_cyclotomic]
    simpa only [one_mul] using cyclotomic_mul_prime_eq_pow_of_not_dvd
      (ZMod p.val) (n := 1) p.property.not_dvd_one
  have ht : cyclotomic 1 ℤ ^ (p.val - 1) ∈ Ideal.span {cyclotomic 1 ℤ} ^ r :=
    Ideal.pow_le_pow_right (show r ≤ p.val - 1 by omega)
      (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton _)) _)
  simpa only [sub_add_cancel] using Submodule.add_mem_sup hd ht

private theorem utb314_incomplete (I : Ideal (Polynomial ℤ))
    (hI : I = Ideal.span {X - 1}) : ¬ IsAdicComplete I (Polynomial ℤ) := by
  intro h
  apply Polynomial.not_isUnit_X (R := ℤ)
  apply Ideal.isUnit_of_sub_one_mem_jacobson
  apply IsAdicComplete.le_jacobson I
  rw [hI]
  exact Ideal.subset_span (Set.mem_singleton _)

private theorem utb314_line :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ)))) := by
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).2
  exact RingHom.smooth_algebraMap.mpr (show Algebra.Smooth ℤ (Polynomial ℤ) from {})

private theorem utb314_dt : KaehlerDifferential.D ℤ (Polynomial ℤ) X ≠ 0 := by
  intro h
  have he := congrArg (KaehlerDifferential.polynomialEquiv ℤ) h
  rw [KaehlerDifferential.polynomialEquiv_D, derivative_X, map_zero] at he
  exact one_ne_zero he

private theorem utb314_dt_chart {S R : Type} [CommRing S] [CommRing R] [Algebra S R]
    (a : S ≃+* ℤ) (b : R ≃+* Polynomial ℤ) :
    KaehlerDifferential.D S R (b.symm X) ≠ 0 := by
  have ha : ∀ s, algebraMap ℤ R (a s) = algebraMap S R s := by
    intro s
    obtain ⟨z, rfl⟩ := a.symm.surjective s
    rw [a.apply_symm_apply]
    have hz : a.symm z = (z : S) := by simp
    rw [hz, map_intCast, algebraMap_int_eq]
    rfl
  obtain ⟨l, hl⟩ := utb314_map a ha
  intro h
  have h₁ := (hl (b.symm X)).symm.trans ((congrArg l h).trans (map_zero l))
  let := b.toRingHom.toAlgebra
  have h₂ := congrArg (KaehlerDifferential.map ℤ ℤ R (Polynomial ℤ)) h₁
  rw [KaehlerDifferential.map_D, map_zero] at h₂
  change KaehlerDifferential.D ℤ (Polynomial ℤ) (b (b.symm X)) = 0 at h₂
  rw [b.apply_symm_apply] at h₂
  exact utb314_dt h₂

private theorem utb314_line_unit {G : AllOrders.Prism (Polynomial ℤ)}
    (N : AllOrders.Normalized G) (e : (Polynomial ℤ ⧸ G.I) ≃+* ℤ)
    (f : Spec (CommRingCat.of (Polynomial ℤ)) ⟶ Spec (CommRingCat.of (Polynomial ℤ ⧸ G.I)))
    [Smooth f] (D : AdicCharts (completedCrystalSpace N f)) :
    ∃ c : Chart (uncompletedSituation f), c.U.1 = ⊤ ∧ c.V.1 = ⊤ ∧
      ∃ r : c.base.R, ((fromCompleted N f).obj (TaylorModel.unit D)).conn.nabla c r ≠ 0 := by
  let c : Chart (uncompletedSituation f) :=
    ⟨⟨⊤, isAffineOpen_top (Spec (CommRingCat.of (Polynomial ℤ ⧸ G.I)))⟩,
      ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of (Polynomial ℤ)))⟩, fun _ _ => trivial⟩
  let a : c.A ≃+* ℤ :=
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℤ ⧸ G.I))).commRingCatIsoToRingEquiv.trans e
  let b : c.base.R ≃+* Polynomial ℤ :=
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℤ))).commRingCatIsoToRingEquiv
  refine ⟨c, rfl, rfl, b.symm X, ?_⟩
  rw [uncompletedUnit_nabla]
  intro h
  have he := congrArg (TensorProduct.lid c.base.R (KaehlerDifferential c.A c.base.R)) h
  rw [TensorProduct.lid_tmul, one_smul] at he
  exact utb314_dt_chart a b (he.trans (map_zero
    (TensorProduct.lid c.base.R (KaehlerDifferential c.A c.base.R))))

/-- Paper: Complete Example II.1.2.2.1, p. 141 and Theorem II.3.4.1.3,
p. 182. The cyclotomic prism is genuinely incomplete. Both Spec ℤ and the
affine line admit the Taylor equivalence over its original residue ring.
The structure sheaf connection on the line is nonzero on the whole chart. -/
theorem uncompleted_taylorBridge_witness :
    ∃ G : AllOrders.Prism (Polynomial ℤ),
      (∀ n, G.J n = Ideal.span {cyclotomic n ℤ}) ∧
      (∀ n (hn : n ≠ 0), G.psi n hn X = X ^ n) ∧
      G.I = Ideal.span {X - 1} ∧ ¬ IsAdicComplete G.I (Polynomial ℤ) ∧
      ∃ (N : AllOrders.Normalized G) (hc : G.IsICrystalline)
        (e : (Polynomial ℤ ⧸ G.I) ≃+* ℤ),
      let f := Spec.map e.toCommRingCatIso.hom
      let g := Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ))) ≫ f
      ∃ (hf : Smooth f) (hg : Smooth g),
        letI := hf
        letI := hg
        ∃ (D : AdicCharts (completedCrystalSpace N f))
          (D' : AdicCharts (completedCrystalSpace N g)),
          Nonempty (UncompletedTaylorBundle N f) ∧
          (toCompleted N f ⋙ (uncompletedTaylorModel N f hc D).functor).IsEquivalence ∧
          (toCompleted N g ⋙ (uncompletedTaylorModel N g hc D').functor).IsEquivalence ∧
          ∃ c : Chart (uncompletedSituation g), c.U.1 = ⊤ ∧ c.V.1 = ⊤ ∧
            ∃ r : c.base.R,
              ((fromCompleted N g).obj (TaylorModel.unit D')).conn.nabla c r ≠ 0 := by
  obtain ⟨G, hJ, hψ, ⟨N⟩⟩ := PartII.Chapter2.exists_cyclotomicPrism
  have hI : G.I = Ideal.span {X - 1} := by rw [← G.J_one, hJ, cyclotomic_one]
  have hc := cyclotomicPrism_isICrystalline G hJ
  let e := (Ideal.quotEquivOfEq (show G.I = Ideal.span {X - C (1 : ℤ)} by
    rw [map_one, hI])).trans (quotientSpanXSubCAlgEquiv (1 : ℤ)).toRingEquiv
  let f := Spec.map e.toCommRingCatIso.hom
  let g := Spec.map (CommRingCat.ofHom (algebraMap ℤ (Polynomial ℤ))) ≫ f
  have hf : Smooth f := by unfold f; infer_instance
  have hg : Smooth g := by
    have := utb314_line
    unfold g
    infer_instance
  let D := adicCharts _ (completedCrystalSpace_isICrystalline N f hc)
  let D' := adicCharts _ (completedCrystalSpace_isICrystalline N g hc)
  exact ⟨G, hJ, hψ, hI, utb314_incomplete _ hI, N, hc, e, hf, hg, D, D',
    ⟨(fromCompleted N f).obj (TaylorModel.unit D)⟩,
    uncompleted_taylorModel_equivalence N f hc D,
    uncompleted_taylorModel_equivalence N g hc D', utb314_line_unit N e g D'⟩

end Cyclotomic
end Masullo.ADIV.CompletionBridge
