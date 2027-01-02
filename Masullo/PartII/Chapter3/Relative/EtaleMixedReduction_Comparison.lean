module

public import Masullo.PartII.Chapter3.Relative.EtaleMixedReduction_Systems
public import Masullo.PartII.Chapter3.Relative.EtaleMixedReduction_Special
public import Masullo.PartII.Chapter3.Relative.EtaleMixedReduction_Families

/-!
# The special fibre of the mixed diagonal

Complete, Part II, proof of Theorem II.3.5.2.2, p. 189. Let `X → Y → Spec A₀` be smooth. The variables
of the base charts and of the mixed charts form presentations of smooth `A₀`-algebras, so that
both have divided power levels `D/(r! J^{[r]})` on the special fibre.

* `mixedSmooth`, `baseSmooth`, `baseToMixedSmooth`: these presentations with all substitutions, and
  the inclusion of the variables of the base.
* `specialSystem`: the rings of the special fibre as a system of levels.
* `specialReduction`: the reduction modulo `I` as a map of systems. It is natural in the base chart,
  the fibre chart, both simplicial degrees and the order.
* `reductionTower_families`, `reductionTower_regular`: over an `I`-crystalline prism the target
  is, on compatible families in the order, the reduction of the source modulo `I`.
-/

public section
noncomputable section

namespace Masullo.PartII.Chapter3.EtaleMixed

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Masullo.PartII.Chapter2
open scoped CategoryTheory.Prod

universe u

variable {A : Type u} [CommRing A] {G : ADIV.AllOrders.Prism A} {X Y : Scheme.{u}}
variable (g : Y ⟶ Spec (CommRingCat.of (A ⧸ G.I))) (f : X ⟶ Y)

section Presentations

variable {g} in
/-- The ring `Γ(U)` of a base chart as an algebra over `A₀`. -/
@[expose] def chartFunctions (C : Chart g) : CommAlgCat.{u} (A ⧸ G.I) :=
  letI := (chartScalars g C.U).toAlgebra
  CommAlgCat.of (A ⧸ G.I) C.U.left.unop

variable {g} in
/-- The labels of a base chart generate `Γ(U)`. -/
theorem chartFunctions_adjoin (C : Chart g) (a : ℕ) : Algebra.adjoin (A ⧸ G.I)
    (Set.range (fun i : C.Variables a => (show chartFunctions C from i.2.val))) = ⊤ := by
  rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top]
  intro z
  obtain ⟨x, hx⟩ := C.generates z
  refine ⟨MvPolynomial.rename (fun v => ((0 : Fin (a + 1)), v)) x, ?_⟩
  exact (MvPolynomial.eval₂Hom_rename (algebraMap (A ⧸ G.I) (chartFunctions C)) _ _ x).trans hx

variable [Smooth g]

variable {g} in
/-- Paper: Complete Definition II.1.6.1.1, p. 155. The variables `T_{i,v}` of a base chart form a smooth
presentation of `Γ(U)` over `A₀`. -/
@[expose] def chartPresentation (C : Chart g) (a : ℕ) :
    ADIV.AllOrders.Presentation G (chartFunctions C) (C.Variables a) where
  finite := inferInstanceAs (Finite (Fin (a + 1) × C.V))
  gen i := i.2.val
  adjoin := chartFunctions_adjoin C a
  smooth := etaleAlgebra_smooth g C.U

/-- Paper: Complete Definition II.1.6.1.1, p. 155. The smooth presentations of the base charts, with all
substitutions. -/
@[expose] def baseSmooth : Chart g × SimplexCategory ⥤ SmoothFrame G where
  obj i := ⟨chartFunctions i.1, i.1.Variables i.2.len, chartPresentation i.1 i.2.len⟩
  map {i j} s :=
    { functions :=
        letI := (chartScalars g i.1.U).toAlgebra
        letI := (chartScalars g j.1.U).toAlgebra
        CommAlgCat.ofHom (X := i.1.U.left.unop) (Y := j.1.U.left.unop)
          { s.1.base.left.unop.hom with
            commutes' := fun c => RingHom.congr_fun (chartScalars_comp g s.1.base) c }
      map := Chart.substitute s.1 s.2
      gen := fun _ => rfl }
  map_id _ := SmoothFrame.hom_ext rfl rfl
  map_comp _ _ := SmoothFrame.hom_ext rfl rfl

variable [Smooth f]

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The smooth presentations of the mixed charts by the
variables `T_{i,v}`, `Z_{j,w}`, with all substitutions. -/
@[expose] def mixedSmooth :
    (MixedChart g f × SimplexCategory) × SimplexCategory ⥤ SmoothFrame G where
  obj i := ⟨i.1.1.functions, i.1.1.Variables i.1.2.len i.2.len,
    i.1.1.presentation i.1.2.len i.2.len⟩
  map {i j} s :=
    { functions :=
        letI := (chartScalars (fibreStructure f i.1.1.base) i.1.1.fibre.U).toAlgebra
        letI := (chartScalars (fibreStructure f j.1.1.base) j.1.1.fibre.U).toAlgebra
        CommAlgCat.ofHom (X := i.1.1.fibre.U.left.unop) (Y := j.1.1.fibre.U.left.unop)
          { s.1.1.pull.hom with
            commutes' := fun c => RingHom.congr_fun (MixedChart.pull_scalars s.1.1) c }
      map := MixedChart.substitute s.1.1 s.1.2 s.2
      gen := fun q => by
        rcases q with q | q
        · exact (ConcreteCategory.congr_hom
            (MixedChart.baseFunctions_naturality s.1.1) q.2.val).symm
        · rfl }
  map_id _ := SmoothFrame.hom_ext rfl (funext fun q => by rcases q with q | q <;> rfl)
  map_comp _ _ := SmoothFrame.hom_ext rfl (funext fun q => by rcases q with q | q <;> rfl)

/-- Paper: Complete Definition II.3.5.2.1, p. 187. The inclusion of the variables `T_{i,v}`, as a map of
smooth presentations over `Γ(U) → Γ(W)`, natural in all substitutions. -/
@[expose] def baseToMixedSmooth : baseIndex g f ⋙ baseSmooth g ⟶ mixedSmooth g f where
  app i :=
    { functions :=
        letI := (chartScalars g i.1.1.base.U).toAlgebra
        letI := (chartScalars (fibreStructure f i.1.1.base) i.1.1.fibre.U).toAlgebra
        CommAlgCat.ofHom (X := i.1.1.base.U.left.unop) (Y := i.1.1.fibre.U.left.unop)
          { i.1.1.baseFunctions.hom with
            commutes' := fun c => RingHom.congr_fun i.1.1.baseFunctions_scalars c }
      map := i.1.1.inBase i.1.2.len i.2.len
      gen := fun _ => rfl }
  naturality _ _ s := SmoothFrame.hom_ext (CommAlgCat.hom_ext (AlgHom.ext fun x =>
    (ConcreteCategory.congr_hom (MixedChart.baseFunctions_naturality s.1.1) x).symm)) rfl

/-- The frames of the smooth presentations of the base charts are the given ones. -/
theorem baseSmooth_toFrame : baseSmooth g ⋙ SmoothFrame.toFrame = baseFrame g := by rfl

/-- The frames of the smooth presentations of the mixed charts are the given ones. -/
theorem mixedSmooth_toFrame : mixedSmooth g f ⋙ SmoothFrame.toFrame = mixedFrame g f := by rfl

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The rings `D/(r! J^{[r]})` of the base charts and
`L/(r! H^{[r]})` of the mixed charts on the special fibre, with the structure map `D → L`. -/
@[expose] def specialSystem : LevelSystem g f where
  base := Functor.prod (baseSmooth g) (𝟭 _) ⋙ specialLevels G
  total := Functor.prod (mixedSmooth g f) (𝟭 _) ⋙ specialLevels G
  str := Functor.whiskerRight (NatTrans.prod (baseToMixedSmooth g f) (𝟙 (𝟭 ℕ+ᵒᵈ))) (specialLevels G)

variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

/-- Paper: Complete Theorem II.3.5.2.2, p. 188. The reduction of the mixed diagonals modulo `I`, as a
map of systems from the rings `F/G_r` to the rings of the special fibre. It is natural in the base
chart, the fibre chart, both simplicial degrees and the order `r`. -/
@[expose] def specialReduction : LevelSystem.Hom (mixedSystem g f N k) (specialSystem g f) where
  base := Functor.whiskerLeft (Functor.prod (baseSmooth g) (𝟭 _)) (frameReduction N k)
  total := Functor.whiskerLeft (Functor.prod (mixedSmooth g f) (𝟭 _)) (frameReduction N k)
  w i := (frameReduction N k).naturality
    (((baseToMixedSmooth g f).app i.1, 𝟙 i.2) :
      ((baseSmooth g).obj ((baseIndex g f).obj i.1), i.2) ⟶ ((mixedSmooth g f).obj i.1, i.2))

end Presentations

/-! ### Compatible families -/

section Towers

variable {J : Type*} [Category* J] (Φ : J ⥤ SmoothFrame G) (i : J)
variable (N : ADIV.AllOrders.Normalized G) (k : ADIV.AllOrders.Choice)

/-- The reduction of the tower of a presentation in a diagram of presentations. -/
@[expose] def reductionTower :
    (Functor.curry.obj (Functor.prod Φ (𝟭 _) ⋙ Functor.prod SmoothFrame.toFrame (𝟭 _) ⋙
      frameLevels N k)).obj i ⟶
    (Functor.curry.obj (Functor.prod Φ (𝟭 _) ⋙ specialLevels G)).obj i :=
  (Functor.curry.map (Functor.whiskerLeft (Functor.prod Φ (𝟭 _)) (frameReduction N k))).app i

private theorem source_map {r r' : ℕ+ᵒᵈ} (s : r ⟶ r')
    (z : FrameAlgebra N k (SmoothFrame.toFrame.obj (Φ.obj i))) :
    (((Functor.curry.obj (Functor.prod Φ (𝟭 _) ⋙ Functor.prod SmoothFrame.toFrame (𝟭 _) ⋙
      frameLevels N k)).obj i).map s).hom (Ideal.Quotient.mk (frameIdeal N k
        (SmoothFrame.toFrame.obj (Φ.obj i)) (OrderDual.ofDual r)) z) =
      Ideal.Quotient.mk (frameIdeal N k (SmoothFrame.toFrame.obj (Φ.obj i)) (OrderDual.ofDual r')) z := by
  refine congrArg (Ideal.Quotient.mk (frameIdeal N k (SmoothFrame.toFrame.obj (Φ.obj i))
    (OrderDual.ofDual r'))) ?_
  exact (congrArg (fun t => frameMap N k (SmoothFrame.toFrame.map t) z) (Φ.map_id i)).trans
    (frameMap_id N k _ z)

private theorem target_map {r r' : ℕ+ᵒᵈ} (s : r ⟶ r') (z : SpecialEnvelope (Φ.obj i)) :
    (((Functor.curry.obj (Functor.prod Φ (𝟭 _) ⋙ specialLevels G)).obj i).map s).hom
        (Ideal.Quotient.mk (specialIdeal (Φ.obj i) (OrderDual.ofDual r)) z) =
      Ideal.Quotient.mk (specialIdeal (Φ.obj i) (OrderDual.ofDual r')) z := by
  refine congrArg (Ideal.Quotient.mk (specialIdeal (Φ.obj i) (OrderDual.ofDual r'))) ?_
  exact (congrArg (fun t => specialMap t z) (Φ.map_id i)).trans (specialMap_id _ z)

/-- The transition maps of the rings `F/G_r` of a diagram of presentations are surjective. -/
theorem frameLevels_surjective {r r' : ℕ+ᵒᵈ} (s : r ⟶ r') : Function.Surjective
    (((Functor.curry.obj (Functor.prod Φ (𝟭 _) ⋙ Functor.prod SmoothFrame.toFrame (𝟭 _) ⋙
      frameLevels N k)).obj i).map s).hom := fun y => by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨_, source_map Φ i N k s z⟩

/-- The transition maps of the rings `D/(r! J^{[r]})` of a diagram of presentations are surjective. -/
theorem specialLevels_surjective {r r' : ℕ+ᵒᵈ} (s : r ⟶ r') : Function.Surjective
    (((Functor.curry.obj (Functor.prod Φ (𝟭 _) ⋙ specialLevels G)).obj i).map s).hom := fun y => by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨_, target_map Φ i s z⟩

private theorem source_family {x : ∀ r, ((Functor.curry.obj (Functor.prod Φ (𝟭 _) ⋙
      Functor.prod SmoothFrame.toFrame (𝟭 _) ⋙ frameLevels N k)).obj i).obj r}
    (z : ℕ+ → FrameAlgebra N k (SmoothFrame.toFrame.obj (Φ.obj i)))
    (hz : ∀ r, Ideal.Quotient.mk (frameIdeal N k (SmoothFrame.toFrame.obj (Φ.obj i)) r) (z r) =
      x (OrderDual.toDual r)) :
    x ∈ Family _ ↔ CompatibleFamily (frameIdeal N k (SmoothFrame.toFrame.obj (Φ.obj i))) z := by
  have e {r r' : ℕ+ᵒᵈ} (s : r ⟶ r') := (congrArg (((Functor.curry.obj (Functor.prod Φ (𝟭 _) ⋙
    Functor.prod SmoothFrame.toFrame (𝟭 _) ⋙ frameLevels N k)).obj i).map s).hom
      (hz (OrderDual.ofDual r))).symm.trans (source_map Φ i N k s (z (OrderDual.ofDual r)))
  refine ⟨fun h r m hr => ?_, fun h r r' s => ?_⟩
  · have s : OrderDual.toDual m ⟶ OrderDual.toDual r := homOfLE hr
    exact Ideal.Quotient.eq.mp ((e s).symm.trans ((h s).trans (hz r).symm))
  · exact (e s).trans ((Ideal.Quotient.eq.mpr (h (leOfHom s))).trans (hz (OrderDual.ofDual r')))

private theorem target_family {x : ∀ r, ((Functor.curry.obj (Functor.prod Φ (𝟭 _) ⋙
      specialLevels G)).obj i).obj r} (z : ℕ+ → SpecialEnvelope (Φ.obj i))
    (hz : ∀ r, Ideal.Quotient.mk (specialIdeal (Φ.obj i) r) (z r) = x (OrderDual.toDual r)) :
    x ∈ Family _ ↔ CompatibleFamily (specialIdeal (Φ.obj i)) z := by
  have e {r r' : ℕ+ᵒᵈ} (s : r ⟶ r') := (congrArg (((Functor.curry.obj (Functor.prod Φ (𝟭 _) ⋙
    specialLevels G)).obj i).map s).hom (hz (OrderDual.ofDual r))).symm.trans
      (target_map Φ i s (z (OrderDual.ofDual r)))
  refine ⟨fun h r m hr => ?_, fun h r r' s => ?_⟩
  · have s : OrderDual.toDual m ⟶ OrderDual.toDual r := homOfLE hr
    exact Ideal.Quotient.eq.mp ((e s).symm.trans ((h s).trans (hz r).symm))
  · exact (e s).trans ((Ideal.Quotient.eq.mpr (h (leOfHom s))).trans (hz (OrderDual.ofDual r')))

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. If `I` is generated by `h`, then over an `I`-crystalline
prism the compatible families in `D/(r! J^{[r]})` are those in `F/G_r` modulo `h`. -/
theorem reductionTower_families (hG : G.IsICrystalline) (h : A) (hI : G.I = Ideal.span {h}) :
    ReducesFamilies h (reductionTower Φ i N k) where
  lift y hy := by
    choose y₀ h₀ using fun r : ℕ+ => Ideal.Quotient.mk_surjective
      (I := specialIdeal (Φ.obj i) r) (y (OrderDual.toDual r))
    obtain ⟨x, hx, hxy⟩ := frameReduction_lift (N := N) (k := k) hG (Φ.obj i) y₀
      ((target_family Φ i y₀ h₀).mp hy)
    refine ⟨fun r => Ideal.Quotient.mk (frameIdeal N k (SmoothFrame.toFrame.obj (Φ.obj i))
      (OrderDual.ofDual r)) (x (OrderDual.ofDual r)),
        (source_family Φ i N k x fun _ => rfl).mpr hx, fun r => ?_⟩
    exact (Ideal.Quotient.eq.mpr (hxy (OrderDual.ofDual r))).trans (h₀ (OrderDual.ofDual r))
  zero r := (congrArg (Ideal.Quotient.mk (specialIdeal (Φ.obj i) (OrderDual.ofDual r)))
    (specialEnvelope_algebraMap (Φ.obj i) (hI ▸ Ideal.mem_span_singleton_self h))).trans (map_zero _)
  kernel x hx hx₀ := by
    choose x₀ h₀ using fun r : ℕ+ => Ideal.Quotient.mk_surjective
      (I := frameIdeal N k (SmoothFrame.toFrame.obj (Φ.obj i)) r) (x (OrderDual.toDual r))
    obtain ⟨z, hz, hzx⟩ := frameReduction_kernel hG h hI (Φ.obj i) x₀
      ((source_family Φ i N k x₀ h₀).mp hx) fun r => Ideal.Quotient.eq_zero_iff_mem.mp
        ((congrArg ((reductionTower Φ i N k).app (OrderDual.toDual r)).hom (h₀ r)).trans
          (hx₀ (OrderDual.toDual r)))
    refine ⟨fun r => Ideal.Quotient.mk (frameIdeal N k (SmoothFrame.toFrame.obj (Φ.obj i))
      (OrderDual.ofDual r)) (z (OrderDual.ofDual r)),
        (source_family Φ i N k z fun _ => rfl).mpr hz, fun r => ?_⟩
    exact (Ideal.Quotient.eq.mpr (hzx (OrderDual.ofDual r))).trans (h₀ (OrderDual.ofDual r))

/-- Paper: Complete Theorem II.1.5.3.2, p. 154. A regular generator `h` of `I` is a nonzerodivisor on
compatible families in `F/G_r`. -/
theorem reductionTower_regular (h : A) (hh : IsLeftRegular h) (hI : G.I = Ideal.span {h}) :
    RegularFamilies h ((Functor.curry.obj (Functor.prod Φ (𝟭 _) ⋙
      Functor.prod SmoothFrame.toFrame (𝟭 _) ⋙ frameLevels N k)).obj i) := by
  intro x hx hx₀ r
  choose x₀ h₀ using fun r : ℕ+ => Ideal.Quotient.mk_surjective
    (I := frameIdeal N k (SmoothFrame.toFrame.obj (Φ.obj i)) r) (x (OrderDual.toDual r))
  have hm := frameReduction_regular (N := N) (k := k) h hh hI (Φ.obj i) x₀
    ((source_family Φ i N k x₀ h₀).mp hx) (fun r => Ideal.Quotient.eq_zero_iff_mem.mp
      ((congrArg (h • ·) (h₀ r)).trans (hx₀ (OrderDual.toDual r)))) (OrderDual.ofDual r)
  exact (h₀ (OrderDual.ofDual r)).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hm)

end Towers

end Masullo.PartII.Chapter3.EtaleMixed
