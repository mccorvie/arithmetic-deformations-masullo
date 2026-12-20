module

public import Masullo.PartII.Chapter2.UncompletedCrystals.EdgeAlgebra
public import Masullo.PartII.Chapter2.UncompletedCrystals.IdealTensor
public import Masullo.PartII.Chapter2.UncompletedCrystals.Transport
public import Masullo.PartII.Chapter2.UncompletedCrystals.TransportMonoidal
public import Masullo.PartII.Chapter2.UncompletedCrystals.Invertible
public import Masullo.PartII.Chapter2.UncompletedCrystals.Connection
public import Masullo.PartII.Chapter2.UncompletedCrystals.ConnectionTransport
public import Masullo.PartII.Chapter2.UncompletedCrystals.Stratify
public import Masullo.PartII.Chapter2.UncompletedCrystals.StratifyMonoidal
public import Masullo.PartII.Chapter2.UncompletedCrystals.LevelRings
public import Masullo.PartII.Chapter2.UncompletedCrystals.SiteCrystals
public import Masullo.PartII.Chapter2.UncompletedCrystals.EtaleDeRham
public import Masullo.PartII.Chapter2.UncompletedCrystals.Witnesses

/-!
# Crystals on the site without completion: stratifications and connections

Complete, Part II, §II.2.2 'Crystals and connections on the successive quotients', pp. 160–163
(§II.2.2.1 `2:prop:fac-crystals`, §II.2.2.2 `2:def:crystal-strat` and `2:thm:crystal-connection`).

The base is the unified uncompleted all-orders base `Masullo.ADIV.AllOrders` of Part II, Chapter 1
and the site of `Masullo.PartII.Chapter2.UncompletedSite`; nothing is redefined. This module only
re-exports the submodules of `Masullo/PartII/Chapter2/UncompletedCrystals/`, all in the namespace
`Masullo.PartII.Chapter2`:

* the algebraic engine, for an arbitrary index category `K` and diagram of rings
  `O : ((K × SimplexCategory)ᵒᵖ)ᵒᵖ ⥤ CommRingCat`: `EdgeAlgebra`, `IdealTensor` (the modules
  `p^*N` and `H ⊗_{S,p} N`), `Transport`, `TransportMonoidal`, `Invertible` (systems with a
  transport, their tensor product and invertibility), `Connection`, `ConnectionTransport`
  (Definition II.2.2.2.1 and the transport/connection dictionary of Theorem II.2.2.2.2), `Stratify`,
  `StratifyMonoidal` (cartesian modules ↦ stratified systems ↦ systems with connection, as tensor
  functors);
* `LevelRings`: the engine instantiated on `K = Chart f × ℕ+ᵒᵈ` and the rings `B^a_{U,V,r}`,
  through the whole charts of the site (`levelRings`, `chartLevelRing_eq`, `chartLevelMap_eq`);
* `SiteCrystals`: finite locally free crystals on `𝒫_fac(X/A)` (`IsFacCrystal`) and their
  stratification and connection (`facStratification`, `facConnection`), with the clauses (c1), (c2)
  of Proposition II.2.2.1.1 and Theorem II.2.2.2.2 and the formula (c3) `∇v = ε(1 ⊗ v) - 1 ⊗ v`;
* `EtaleDeRham`: the clauses (c3), (c4) of Proposition II.2.2.1.1 for an `I`-crystalline base: the
  module with connection on the small étale site of `X` induced by the crystal (`EtaleMIC`,
  `Induces`) and the comparison of cohomology with its étale de Rham hypercohomology (II.2.2.1.2);
* `Witnesses`: joint non-vacuity witnesses for the trivial rank one crystal over the integral prism,
  for the stratified system and for the module with connection on `X`.
-/
