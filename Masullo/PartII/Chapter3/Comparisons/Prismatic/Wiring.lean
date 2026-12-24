module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.CrystallineBridge
public import Masullo.Foundations.PrismaticSite.Wiring
public import Masullo.Foundations.PrismaticSite.EtaleDescent

/-!
# Safe Phase 5 wiring of `CrystallineBridge` to signed `bs_4_12` and tree theorems

Wires the `CrystallineBridge` base-change, chart, and affine-comparison theorems using
only the owner-signed `bs_4_12` and the tree theorems `bs_3_12_flat_refinement`,
`bs_3_12_sheaf_and_acyclic`, and `bs_4_4_etale_descent`.
Nothing is wired to `bs_5_2`, `bs_9_1_fixedDescent`, `bs_9_1`, or `bs_17_2`.
-/

public section
noncomputable section

namespace Masullo.ADIV.PrimeComparison.Prismatic

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open Masullo.Foundations.ChartSite Masullo.Foundations.PrismaticSite
open Crystalline Crystalline.GlobalCrystallineSituation Crystalline.GlobalCrystallineSituation.SmallSite

attribute [local instance] HasDerivedCategory.standard

universe u

/-- Paper: BS Corollary 3.12, p. 33. For any diagram `d` of pointed tests and any injective
resolution `I` of `deltaO P Y`, the augmentation map `prismAugmentation d I` is an isomorphism. -/
theorem prismAugmentation_isIso_of_bs_3_12
    {p : ℕ} [Fact p.Prime] {P : BP.{u} p} {Y : PadicFormalTarget P}
    {D : Type (u+1)} [SmallCategory D] (d : D ⥤ (Site P Y)ᵒᵖ)
    (I : CochainComplex.InjectiveResolution
      ((CochainComplex.singleFunctor _ 0).obj (deltaO P Y))) :
    IsIso (prismAugmentation d I) := by
  unfold prismAugmentation augmentResolution
  let m : ((CochainComplex.singleFunctor _ 0).obj (d ⋙ deltaPre P Y)) ⟶
      ((prismEval d).mapHomologicalComplex (.up ℤ)).obj I.cocomplex :=
    (CochainComplex.singleFunctor _ 0).map
        (Functor.whiskerLeft d
          ((sheafificationAdjunction (flatTopology P Y) _).unit.app (deltaPre P Y))) ≫
      ((prismEval d).mapCochainComplexSingleFunctor 0).inv.app (deltaO P Y) ≫
      ((prismEval d).mapHomologicalComplex (.up ℤ)).map I.ι
  have hqi : QuasiIso m := by
    rw [HomologicalComplex.quasiIso_iff_evaluation]
    intro i
    let E := (evaluation D (ModuleCat.{u+1} (ULift.{u+1} P.obj.carrier))).obj i
    have hcomp :
        (E.mapHomologicalComplex (.up ℤ)).map m =
          (E.mapCochainComplexSingleFunctor 0).hom.app (d ⋙ deltaPre P Y) ≫
          ((CochainComplex.singleFunctor _ 0).map
              (((sheafificationAdjunction (flatTopology P Y) _).unit.app (deltaPre P Y)).app (d.obj i)) ≫
            ((sheafToPresheaf (flatTopology P Y) _ ⋙
                (evaluation _ _).obj (d.obj i)).mapCochainComplexSingleFunctor 0).inv.app (deltaO P Y) ≫
            ((sheafToPresheaf (flatTopology P Y) _ ⋙
                (evaluation _ _).obj (d.obj i)).mapHomologicalComplex (.up ℤ)).map I.ι) := by
      apply HomologicalComplex.hom_ext
      intro k
      simp only [m, E, Functor.mapHomologicalComplex_map_f, HomologicalComplex.comp_f]
      cases k with
      | ofNat n =>
        cases n with
        | zero => rfl
        | succ n =>
          exact (E.map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _
            (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero n)))).eq_of_src _ _
      | negSucc n =>
        exact (E.map_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _
          (Int.negSucc_ne_zero n))).eq_of_src _ _
    rw [hcomp]
    have h2 := (bs_3_12_sheaf_and_acyclic P Y).2 I (d.obj i)
    exact @quasiIso_comp _ _ _ _ _ _ _ _ _ _ _ _ _ inferInstance h2
  let mPlus : inDegreeZero (d ⋙ deltaPre P Y) ⟶
      (prismEval d).mapCochainComplexPlus.obj ⟨I.cocomplex, I.boundedBelow⟩ :=
    ObjectProperty.homMk m
  have : IsIso (DerivedCategory.Plus.Q.map mPlus) := by
    have : IsIso (DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map mPlus)) :=
      (DerivedCategory.isIso_Q_map_iff_quasiIso _ m).mpr hqi
    exact isIso_of_reflects_iso _ DerivedCategory.Plus.ι
  exact DerivedCategory.Plus.ι.map_isIso ((derivedLimit _ D).map (DerivedCategory.Plus.Q.map mPlus))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208; BS Theorem 1.8(5), p. 4, Corollary 3.12, p. 33,
and Construction 4.4 / 7.6. Wired `chart_baseChange` discharging `IsCocontinuous`,
`HasEtaleDescent`, and completed affine base change. -/
theorem chart_baseChange_wired
    {l : ℕ} [Fact l.Prime] {P Q : BP.{u} l} (a : P ⟶ Q)
    (X : PadicFormalTarget P) (hsX : SmoothPadic P X) (V : FormalEt X)
    (hsV : SmoothPadic P ((forgetEt X).obj V)) (haV : AffinePadic P ((forgetEt X).obj V)) :
    letI := instCocontinuous_of_bs_3_12 a
    IsIso ((complete Q).map ((ext a).map
        (deltaEtRestriction P X V (bs_4_4_etale_descent P X hsX)) ≫
      rawBC a ((forgetEt X).obj V))) := by
  let := instCocontinuous_of_bs_3_12 a
  exact chart_baseChange a X V (bs_4_4_etale_descent P X hsX)
    (bs_4_12 a ((forgetEt X).obj V) hsV haV)

/-- Paper: Complete Theorem II.3.8.2.1, p. 208; BS Theorem 1.8(5), p. 4, and Corollary 3.12, p. 33.
Wired `completedBC_diagram` discharging `IsCocontinuous` and completed affine base change on
every object of a diagram of smooth affine targets. -/
theorem completedBC_diagram_wired
    {l : ℕ} [Fact l.Prime] {P Q : BP.{u} l} (a : P ⟶ Q)
    {D : Type*} [Category* D]
    (U : D ⥤ (PadicFormalTarget P)ᵒᵖ)
    (hs : ∀ i, SmoothPadic P (U.obj i).unop)
    (ha : ∀ i, AffinePadic P (U.obj i).unop) :
    letI := instCocontinuous_of_bs_3_12 a
    IsIso (Functor.whiskerLeft U (Functor.whiskerRight (rawBCNat a) (complete Q))) := by
  let := instCocontinuous_of_bs_3_12 a
  exact completedBC_diagram a U (fun i => bs_4_12 a (U.obj i).unop (hs i) (ha i))

/-- Paper: Complete Theorem II.3.8.2.1, p. 208, equation (II.3.8.2.4).
Wired `affineFrobenius` discharging `IsCocontinuous`, `IsIso (prismAugmentation d I)`,
and completed base change `h4` via `bs_3_12_*` and `bs_4_12`. The crystalline comparison
isomorphism `h5` remains an explicit hypothesis (not wired to `bs_5_2`). -/
theorem affineFrobenius_wired
    (p : Nat.Primes) [Fact p.val.Prime]
    {S : Type u} [CommRing S] [DeltaRing p.val S]
    (P : Prism p.val S) (hc : P.IsCrystalline)
    [Algebra (DividedPowers.IntegersAtPrime p.val) S]
    (γ : DividedPowers (Ideal.span {(p.val : S)}))
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    [Smooth g] [IsAffine Z]
    (hsV : SmoothPadic (cbase P hc) (PadicFormalTarget.ofScheme (cbase P hc) g))
    (haV : AffinePadic (cbase P hc) (PadicFormalTarget.ofScheme (cbase P hc) g))
    {D : Type (u+1)} [SmallCategory D]
    (d : D ⥤ (Site (cbase P hc) (twistedOver P hc g))ᵒᵖ)
    (t : D ⥤ (CrystallineThickening (CrystallineTower.site p γ g))ᵒᵖ)
    (I : CochainComplex.InjectiveResolution
      ((CochainComplex.singleFunctor _ 0).obj (deltaO (cbase P hc) (twistedOver P hc g))))
    (η : FrobeniusReduction p P hc γ g d t)
    [IsIso (crysAugmentation p γ g t)]
    (h5 : IsIso (letI := prismAugmentation_isIso_of_bs_3_12 d I
      crysMap p P hc γ g d t I η)) :
    letI := instCocontinuous_of_bs_3_12 (crysEnd (cbase P hc) (cbase_crystalline p P hc))
    ∃ e : (complete (cbase P hc)).obj
        ((ext (crysEnd (cbase P hc) (cbase_crystalline p P hc))).obj
          (RGammaDelta (cbase P hc) (PadicFormalTarget.ofScheme (cbase P hc) g))) ≅
        RGammaDelta (cbase P hc) (twistedOver P hc g),
      e.hom ≫ (completeUnit (cbase P hc)).app _ =
        (complete (cbase P hc)).map
          (rawBC (crysEnd (cbase P hc) (cbase_crystalline p P hc))
            (PadicFormalTarget.ofScheme (cbase P hc) g)) ∧
      Pretriangulated.IsDerivedLimit (CrystallineTower.tower p γ g)
        ((complete (cbase P hc)).obj
          ((ext (crysEnd (cbase P hc) (cbase_crystalline p P hc))).obj
            (RGammaDelta (cbase P hc) (PadicFormalTarget.ofScheme (cbase P hc) g)))) := by
  let := instCocontinuous_of_bs_3_12 (crysEnd (cbase P hc) (cbase_crystalline p P hc))
  let := prismAugmentation_isIso_of_bs_3_12 d I
  exact affineFrobenius p P hc γ g d t I η
    (bs_4_12 (crysEnd (cbase P hc) (cbase_crystalline p P hc)) _ hsV haV) h5

/-- Paper: Complete Theorem II.3.8.2.1, p. 208, equation (II.3.8.2.3).
Wired `affineComparison` discharging `IsCocontinuous`, `IsIso (prismAugmentation d I)`,
and completed base change `h4` via `bs_3_12_*` and `bs_4_12`. The crystalline comparison
isomorphism `h5` remains an explicit hypothesis (not wired to `bs_5_2`). -/
theorem affineComparison_wired
    (p : Nat.Primes) [Fact p.val.Prime]
    {S : Type u} [CommRing S] [DeltaRing p.val S]
    (P : Prism p.val S) (hc : P.IsCrystalline)
    [Algebra (DividedPowers.IntegersAtPrime p.val) S]
    (γ : DividedPowers (Ideal.span {(p.val : S)}))
    {Z : Scheme.{u}} (g : Z ⟶ Spec (CommRingCat.of (S ⧸ Ideal.span {(p.val : S)})))
    [Smooth g] [IsAffine Z]
    {T : BP.{u} p.val} (a : T ⟶ cbase P hc)
    (X : PadicFormalTarget T) (hsX : SmoothPadic T X) (haX : AffinePadic T X)
    (j : bc a X ≅ twistedOver P hc g)
    {K : DerivedCategory (ModuleCat.{u+1} T.obj.carrier)} (α : RGammaDelta T X ≅ K)
    (hs : IsIso ((completeUnit (cbase P hc)).app ((ext a).obj K)))
    {D : Type (u+1)} [SmallCategory D]
    (d : D ⥤ (Site (cbase P hc) (twistedOver P hc g))ᵒᵖ)
    (t : D ⥤ (CrystallineThickening (CrystallineTower.site p γ g))ᵒᵖ)
    (I : CochainComplex.InjectiveResolution
      ((CochainComplex.singleFunctor _ 0).obj (deltaO (cbase P hc) (twistedOver P hc g))))
    (η : FrobeniusReduction p P hc γ g d t)
    [IsIso (crysAugmentation p γ g t)]
    (h5 : IsIso (letI := prismAugmentation_isIso_of_bs_3_12 d I
      crysMap p P hc γ g d t I η)) :
    letI := instCocontinuous_of_bs_3_12 a
    letI := prismAugmentation_isIso_of_bs_3_12 d I
    let M := RGammaDelta (cbase P hc) (twistedOver P hc g)
    let C := crystallineSections p γ g (Ideal.mem_span_singleton_self _)
    ∃! r : ((ext a).obj K ≅ M) × (M ≅ C),
      r.1.hom = (ext a).map α.inv ≫ rawBC a X ≫ (deltaFunctor (cbase P hc)).map j.inv.op ∧
      r.2.hom = crysMap p P hc γ g d t I η ∧
      Pretriangulated.IsDerivedLimit (CrystallineTower.tower p γ g) ((ext a).obj K) := by
  let := instCocontinuous_of_bs_3_12 a
  let := prismAugmentation_isIso_of_bs_3_12 d I
  exact affineComparison p P hc γ g a X j α hs d t I η (bs_4_12 a X hsX haX) h5

end Masullo.ADIV.PrimeComparison.Prismatic

end
end
