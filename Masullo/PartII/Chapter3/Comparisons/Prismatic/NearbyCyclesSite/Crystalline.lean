module

public import Masullo.PartII.Chapter3.Comparisons.Prismatic.NearbyCyclesSite.Fixed
public import TauCeti.RingTheory.Perfectoid.Integral.Basic
import TauCeti.RingTheory.Prismatic.Crystalline

/-!
# Crystalline test for the generic fibre and fixed points

Here p vanishes on the formal base. The valuation test admits the empty
cover and inverting an equation modulo pʳ kills every module.
-/

public section
noncomputable section
namespace Masullo.Foundations.PrismaticSite

open CategoryTheory CategoryTheory.Limits TauCeti
attribute [local instance] HasDerivedCategory.standard
universe u

section

variable {C : Type*} [Category* C] [Abelian C]

private theorem zeroComplex {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex C c)
    (h : ∀ i, IsZero (K.X i)) : IsZero K := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply HomologicalComplex.hom_ext
  intro i
  exact (h i).eq_of_src _ _

private theorem zeroCone {A B : CochainComplex C ℤ} (f : A ⟶ B) (ha : IsZero A) (hb : IsZero B) :
    IsZero (CochainComplex.mappingCone f) := by
  refine zeroComplex _ fun i => (CochainComplex.mappingCone.isZero_X_iff f i).mpr ⟨?_, ?_⟩
  · exact (HomologicalComplex.eval C (.up ℤ) (i + 1)).map_isZero ha
  · exact (HomologicalComplex.eval C (.up ℤ) i).map_isZero hb

private theorem zeroFibre {A B : CochainComplex C ℕ} (f : A ⟶ B) (ha : IsZero A)
    (hb : IsZero B) (m : ℕ) :
    IsZero (finiteFibre m (HomologicalComplex.extendMap f ComplexShape.embeddingUpNat)) := by
  let E := ComplexShape.embeddingUpNat.extendFunctor C
  exact (shiftFunctor _ (-1 : ℤ)).map_isZero (zeroCone (reduceMap m (E.map f))
    (zeroCone _ (E.map_isZero ha) (E.map_isZero ha))
    (zeroCone _ (E.map_isZero hb) (E.map_isZero hb)))

end

variable {p : ℕ} [Fact p.Prime] {P : BP.{u} p} (X : PadicFormalTarget P)

theorem crystalline_residue (hc : P.obj.prism.IsCrystalline) :
    (p : P.obj.carrier ⧸ P.obj.prism.ideal) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk P.obj.prism.ideal), Ideal.Quotient.eq_zero_iff_mem,
    P.obj.prism.isCrystalline_iff.mp hc]
  exact Ideal.subset_span (Set.mem_singleton _)

/-- There are no analytic points on the generic fibre in characteristic p. -/
theorem JAdic_crystalline (hc : P.obj.prism.IsCrystalline) : JAdic (eta X) = ⊤ := by
  refine le_antisymm le_top ?_
  intro U s _
  rw [← Sieve.generate_sieve s]
  apply Precoverage.generate_mem_toGrothendieck
  intro V _ _ _ hp _ _ x
  let T := (ULift.down U.unop).obj.obj
  let q := x.comp (algebraMap (P.obj.carrier ⧸ P.obj.prism.ideal) T)
  exact (hp ((map_natCast q p).symm.trans
    ((congrArg q (crystalline_residue hc)).trans (map_zero q)))).elim

instance instRmuStarAdditive : (RmuStar X).Additive := by
  unfold RmuStar
  have := (derivedReflection (genericAdj X)).isRightAdjoint
  have : (genericSections X).rightDerivedFunctor.Additive :=
    Functor.additive_of_preserves_binary_products _
  infer_instance

theorem Rpsi_crystalline (hp : DeltaRing.IsPerfect p P.obj.carrier)
    (hc : P.obj.prism.IsCrystalline) (hs : SmoothPadic P X) (r : ℕ+) :
    IsZero (Rpsi P hp X hs r) := by
  apply (RmuStar X).map_isZero
  apply (DerivedCategory.singleFunctor _ 0).map_isZero
  apply (IsZero.iff_id_eq_zero _).mpr
  exact (Sheaf.isTerminalOfEqTop (JAdic_crystalline X hc) _).hom_ext _ _

theorem zero_mem_denominators (hc : P.obj.prism.IsCrystalline) : 0 ∈ denominators P := by
  intro B _ f hp o ho
  have hu := gen_mem_finiteDenoms P.obj.prism (Prism.Orientation.crystalline hc) B f hp o ho
  rw [Prism.Orientation.crystalline_gen, map_natCast] at hu
  obtain ⟨n, hn⟩ := hp
  change IsUnit (f 0)
  rw [map_zero, ← hn]
  exact hu.pow _

private theorem zeroLaurent (hc : P.obj.prism.IsCrystalline)
    (K : CochainComplex (Sheaf (flatTopology P X)
      (ModuleCat.{u+1} (ULift.{u+1} P.obj.carrier))) ℕ) :
    IsZero (((laurentFamilies X _ (denominators P)).mapHomologicalComplex (.up ℕ)).obj K) := by
  refine zeroComplex _ fun n => (IsZero.iff_id_eq_zero _).mpr ?_
  apply NatTrans.ext
  funext V
  apply AddCommGrpCat.ext
  intro x
  let M := ((modelSections X (ULift.{u+1} P.obj.carrier)).obj (K.X n)).obj V
  have h : Subsingleton (LocalizedModule (denominators P) M) :=
    LocalizedModule.subsingleton_iff.mpr fun m => ⟨0, zero_mem_denominators hc, zero_smul _ m⟩
  exact h.elim _ _

/-- The fixed point complex vanishes even before restriction or sheafification. -/
theorem fixedPresheaf_crystalline (hc : P.obj.prism.IsCrystalline) (r : ℕ+) :
    IsZero (fixedPresheaf P X r) := by
  unfold fixedPresheaf
  apply zeroFibre
  · exact (biprod_isZero_iff _ _).mpr ⟨zeroLaurent X hc _, zeroLaurent X hc _⟩
  · exact (biprod_isZero_iff _ _).mpr ⟨zeroLaurent X hc _, zeroLaurent X hc _⟩

theorem fixedAt_crystalline (hc : P.obj.prism.IsCrystalline) (hs : SmoothPadic P X)
    (r : ℕ+) (o : P.obj.prism.Orientation) : IsZero (fixedAt P X hs r o) :=
  (formalSheaf X).mapDerivedCategory.map_isZero
    (DerivedCategory.Q.map_isZero (fixedPresheaf_crystalline X hc r))

/-- For any perfect crystalline prism the actual residue ring is perfectoid. -/
theorem crystalline_perfectoid (hp : DeltaRing.IsPerfect p P.obj.carrier)
    (hc : P.obj.prism.IsCrystalline) :
    Perfectoid.IsIntegralPerfectoid p (P.obj.carrier ⧸ P.obj.prism.ideal) := by
  apply (Perfectoid.isIntegralPerfectoid_iff_perfectRing_of_natCast_eq_zero
    (crystalline_residue hc)).mpr
  let I := P.obj.prism.ideal
  let e := hp.frobeniusEquiv
  have he : I = I.map e.toRingHom := by
    rw [show I = _ from P.obj.prism.isCrystalline_iff.mp hc, Ideal.map_span,
      Set.image_singleton, map_natCast]
  let q := Ideal.quotientEquiv I I e he
  have hq : (fun x : P.obj.carrier ⧸ I => x ^ p) = ⇑q := by
    funext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    erw [Ideal.quotientEquiv_mk I I e he a, hp.frobeniusEquiv_apply,
      sub_eq_iff_eq_add.mp (DeltaRing.frobenius_sub_pow (p := p) a), map_add,
      map_mul, map_natCast, show (p : P.obj.carrier ⧸ I) = 0 from crystalline_residue hc, zero_mul, zero_add, map_pow]
  exact ⟨hq.symm ▸ q.bijective⟩

/-- The p-adic integers realize all arithmetic assumptions at every prime.
The residue ring is nonzero. -/
theorem exists_crystalline_base (p : ℕ) [Fact p.Prime] :
    ∃ Q : BP.{0} p, Q.obj.prism.IsCrystalline ∧ DeltaRing.IsPerfect p Q.obj.carrier ∧
      Nontrivial (Q.obj.carrier ⧸ Q.obj.prism.ideal) := by
  let Q : BP.{0} p := ⟨PrismCat.of (Prism.padicInt (p := p)), Prism.isBounded_padicInt⟩
  refine ⟨Q, Prism.isCrystalline_padicInt, isPerfect_padicInt, ?_⟩
  have : Nontrivial Q.obj.carrier := inferInstanceAs (Nontrivial (PadicInt p))
  obtain ⟨m, hm⟩ := Ideal.exists_maximal Q.obj.carrier
  exact Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top hm.ne_top
    (Q.obj.prism.ideal_le_jacobson.trans (Ring.jacobson_le_of_isMaximal m)))

end Masullo.Foundations.PrismaticSite
