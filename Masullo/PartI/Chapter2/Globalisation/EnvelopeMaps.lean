module

public import Masullo.PartI.Chapter2.Globalisation.EnvelopeFiltrations
import Masullo.PartI.Chapter2.Globalisation.EnvelopeMaps_Imports

/-! # Maps of presentations and the envelope (Complete §I.2.3.5, pp. 68–69)

The prime-power Adams algebra `F` and its ideals `G_n F`, `H_n F` are functorial in the presentation
(`mapF`), multiplication `B ⟶ F` is natural (`toF_natural`), and the isomorphisms of Theorem I.2.3.5.1
commute with all maps of presentations (`change_quotients`, `change_H`). -/

public section
noncomputable section
namespace Masullo.Complete.Globalisation

open CategoryTheory Masullo.ADII Masullo.ADII.Hab Masullo.ADII.ToricPresentation
open scoped Pointwise

local notation "S" => Polynomial ℤ
local notation "P[" n "]" => MvPolynomial (Fin n) S

variable {e k l : ℕ} {R R' R'' : Type} [CommRing R] [Algebra S R] [CommRing R'] [Algebra S R']
  [CommRing R''] [Algebra S R'']

/-! ### Maps of presentations -/

section Maps

variable {U : ToricPresentation e R} {V : ToricPresentation k R'} {W : ToricPresentation l R''}

/-- Paper: Complete Theorem I.2.3.5.1 (proof), p. 69. The map `F ⟶ F'` induced by a map of
presentations: it acts on each fraction through its numerator. -/
@[expose] def mapF (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) : FV U →+* FV V :=
  (g.adamsMap.comp (inclF U).toRingHom).codRestrict (V.toAmbient.primePowerAlgebra V.J)
    (fun z => g.adamsMap_mem_primePowerAlgebra z.2)

theorem inclF_mapF (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (z : FV U) :
    inclF V (mapF g z) = g.adamsMap (inclF U z) := rfl

theorem mapF_algebraMap (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (x : P[e]) :
    mapF g (algebraMap P[e] (FV U) x) = algebraMap P[k] (FV V) (g.toRingHom x) :=
  inclF_injective V ((inclF_mapF g _).trans ((congrArg g.adamsMap ((inclF U).commutes x)).trans
    ((g.adamsMap_algebraMap x).trans ((inclF V).commutes _).symm)))

/-- The two maps of tensor products attached to a map of presentations agree. -/
theorem fractionalMap_eq_tensorMap (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) :
    fractionalMap g = g.tensorMap :=
  g.exists_tensorMap.unique (fractionalMap_includeFraction g) g.tensorMap_includeFraction

/-- Paper: Complete Theorem I.2.3.5.1, p. 68. Multiplication `B ⟶ F` commutes with all maps of
presentations, in particular with the substitutions `X_{b,v} ↦ X_{θ(b),u^*v}` of the charts. -/
theorem toF_natural (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (b : U.toAmbient.Bf U.J) : toF V (fractionalMap g b) = mapF g (toF U b) := by
  apply inclF_injective V
  rw [inclF_mapF, inclF_toF, inclF_toF, fractionalMap_eq_tensorMap]
  exact g.multiplication_natural b

/-- A map of presentations preserves the filtration `H_n F`. -/
theorem mapF_HF (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (n : ℕ) :
    HF U n ≤ (HF V n).comap (mapF g) := by
  intro z hz
  obtain ⟨b, rfl⟩ := (toF_bijective U).2 z
  have hb : b ∈ U.fractional.H n := by rw [← HF_comap]; exact hz
  have h := fractionalMap_H g n hb
  rw [← HF_comap] at h
  change mapF g (toF U b) ∈ HF V n
  rw [← toF_natural]
  exact h

private theorem i23_id_apply (U : ToricPresentation e R) (x : P[e]) :
    (PresentationMap.id U.toAmbient U.J).toRingHom x = x := by
  change TauCeti.PreLambdaHom.id _ x = x
  rw [TauCeti.PreLambdaHom.coe_id, id_eq]

private theorem i23_comp_apply (f : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (g : PresentationMap V.toAmbient V.J W.toAmbient W.J) (x : P[e]) :
    (g.comp f).toRingHom x = g.toRingHom (f.toRingHom x) := by
  change (g.toPreLambdaHom.comp f.toPreLambdaHom).toRingHom x = _
  simp only [TauCeti.PreLambdaHom.coe_toRingHom, TauCeti.PreLambdaHom.comp_apply]

theorem mapF_id (U : ToricPresentation e R) (z : FV U) :
    mapF (PresentationMap.id U.toAmbient U.J) z = z := by
  have h : (PresentationMap.id U.toAmbient U.J).adamsMap = RingHom.id _ := by
    refine IsLocalization.ringHom_ext (adamsDenoms P[e]) (RingHom.ext fun x => ?_)
    rw [RingHom.comp_apply, PresentationMap.adamsMap_algebraMap, i23_id_apply]
    rfl
  exact inclF_injective U ((inclF_mapF _ z).trans (congrArg (fun f => f (inclF U z)) h))

theorem mapF_comp (f : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (g : PresentationMap V.toAmbient V.J W.toAmbient W.J) (z : FV U) :
    mapF (g.comp f) z = mapF g (mapF f z) := by
  have h : (g.comp f).adamsMap = g.adamsMap.comp f.adamsMap := by
    refine IsLocalization.ringHom_ext (adamsDenoms P[e]) (RingHom.ext fun x => ?_)
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
      PresentationMap.adamsMap_algebraMap, PresentationMap.adamsMap_algebraMap,
      PresentationMap.adamsMap_algebraMap, i23_comp_apply]
  apply inclF_injective W
  rw [inclF_mapF, inclF_mapF, inclF_mapF, h]
  rfl

end Maps

/-! ### The order ideals are functorial -/

section i23Swp_Order

open scoped TensorProduct

variable {U : ToricPresentation e R} {V : ToricPresentation k R'}

/-- The map `T_n(U) ⟶ T_n(V)` of rational coefficient rings induced by a map of presentations. -/
private noncomputable def i23Swp_Tmap (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (n : ℕ) :
    U.toPresentation.T n →+* V.toPresentation.T n :=
  (rationalMap (Ideal.quotientMap (V.toPresentation.a ^ n) g.toRingHom
    (Ideal.map_le_iff_le_comap.mp (by
      have ha : U.toPresentation.a.map g.toRingHom ≤ V.toPresentation.a :=
        Ideal.map_le_iff_le_comap.mpr g.carries
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono ha n)))).toRingHom

private theorem i23Swp_Tmap_toT (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (n : ℕ)
    (x : P[e]) :
    i23Swp_Tmap g n (U.toPresentation.toT n x) = V.toPresentation.toT n (g.toRingHom x) :=
  Algebra.TensorProduct.map_tmul _ _ _ _

private theorem i23Swp_adamsTaylor_natural (g : PresentationMap U.toAmbient U.J V.toAmbient V.J)
    (n : ℕ) (y : Localization (adamsDenoms P[e])) :
    adamsTaylor V n (g.adamsMap y) = i23Swp_Tmap g n (adamsTaylor U n y) := by
  have h : (adamsTaylor V n).comp g.adamsMap = (i23Swp_Tmap g n).comp (adamsTaylor U n) := by
    refine IsLocalization.ringHom_ext (adamsDenoms P[e]) (RingHom.ext fun x => ?_)
    simp only [RingHom.comp_apply, PresentationMap.adamsMap_algebraMap, adamsTaylor_algebraMap,
      i23Swp_Tmap_toT]
  exact RingHom.congr_fun h y

private theorem i23Swp_mapF_orderF (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (n : ℕ) :
    orderF U n ≤ (orderF V n).comap (mapF g) := by
  intro z hz
  rw [Ideal.mem_comap, mem_orderF_iff, inclF_mapF, i23Swp_adamsTaylor_natural,
    (mem_orderF_iff U n z).mp hz, map_zero]

private theorem i23Swp_mapF_GF (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) (n : ℕ) :
    GF U n ≤ (GF V n).comap (mapF g) := by
  cases n with
  | zero => exact le_of_eq Ideal.comap_top.symm
  | succ n =>
    intro z hz
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz
    refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨mapF g y, i23Swp_mapF_orderF g _ hy, ?_⟩
    rw [smul_eq_mul, smul_eq_mul, map_mul, mapF_algebraMap, g.over]

end i23Swp_Order

/-! ### The quotient squares of Theorem I.2.3.5.1 for arbitrary maps of presentations -/

/-- Paper: Complete Theorem I.2.3.5.1, (I.2.3.5.1), p. 68. For every map `g` of presentations and every
`m ≤ n`, the isomorphisms `B/G_n B ≃ F/G_n F` and `B/G_m B' ≃ F/G_m F'` (`quotG`) commute with the
maps induced by `g`: the map of presentations carries `G_n B` into `G_m B'` and `G_n F` into `G_m F'`,
and the resulting square of quotients commutes. This is stated at differing precisions `m ≤ n`, so
it covers a coface (change of presentation) followed by a reduction in precision. -/
theorem change_quotients {e k : ℕ} {R R' : Type} [CommRing R] [Algebra S R]
    [CommRing R'] [Algebra S R'] {U : ToricPresentation e R} {V : ToricPresentation k R'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) {m n : ℕ} (h : m ≤ n) :
    ∃ (hb : U.fractional.G n ≤ (V.fractional.G m).comap (fractionalMap g))
      (hf : GF U n ≤ (GF V m).comap (mapF g)),
      (quotG V m).comp (Ideal.quotientMap _ _ hb) =
        (Ideal.quotientMap _ _ hf).comp (quotG U n) := by
  have hb : U.fractional.G n ≤ (V.fractional.G m).comap (fractionalMap g) := by
    intro z hz
    have hz' : toF U z ∈ GF U n := by
      rw [← Ideal.mem_comap, GF_comap]
      exact hz
    have h2 : toF V (fractionalMap g z) ∈ GF V m := by
      rw [toF_natural]
      exact GF_antitone V h (i23Swp_mapF_GF g n hz')
    show fractionalMap g z ∈ V.fractional.G m
    rw [← GF_comap V m]
    exact h2
  have hf : GF U n ≤ (GF V m).comap (mapF g) := fun z hz => GF_antitone V h (i23Swp_mapF_GF g n hz)
  refine ⟨hb, hf, RingHom.ext fun x => ?_⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [RingHom.comp_apply, RingHom.comp_apply, Ideal.quotientMap_mk, quotG_mk, quotG_mk,
    Ideal.quotientMap_mk, toF_natural]

/-- Paper: Complete Theorem I.2.3.5.1, (I.2.3.5.1), p. 68. The same for the ideals `H_n`: for every map
`g` of presentations and every `m ≤ n` the isomorphisms `B/H_n B ≃ F/H_n F` (`quotH`) commute with the
maps induced by `g`. -/
theorem change_H {e k : ℕ} {R R' : Type} [CommRing R] [Algebra S R]
    [CommRing R'] [Algebra S R'] {U : ToricPresentation e R} {V : ToricPresentation k R'}
    (g : PresentationMap U.toAmbient U.J V.toAmbient V.J) {m n : ℕ} (h : m ≤ n) :
    ∃ (hb : U.fractional.H n ≤ (V.fractional.H m).comap (fractionalMap g))
      (hf : HF U n ≤ (HF V m).comap (mapF g)),
      (quotH V m).comp (Ideal.quotientMap _ _ hb) =
        (Ideal.quotientMap _ _ hf).comp (quotH U n) := by
  have hb : U.fractional.H n ≤ (V.fractional.H m).comap (fractionalMap g) :=
    fun z hz => V.fractional.H_antitone h (fractionalMap_H g n hz)
  have hf : HF U n ≤ (HF V m).comap (mapF g) := fun z hz => HF_antitone V h (mapF_HF g n hz)
  refine ⟨hb, hf, RingHom.ext fun x => ?_⟩
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [RingHom.comp_apply, RingHom.comp_apply, Ideal.quotientMap_mk, quotH_mk, quotH_mk,
    Ideal.quotientMap_mk, toF_natural]

end Masullo.Complete.Globalisation
