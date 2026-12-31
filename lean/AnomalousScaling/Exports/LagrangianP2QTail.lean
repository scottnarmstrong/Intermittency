module

public import Algsuperdiff.Section5.Support.SiteFamilyFive
public import Algsuperdiff.Section5.Support.SiteFamilyFiveIndep
public import Algsuperdiff.Section5.Support.SiteTailCalibration
public import Algsuperdiff.Section5.Support.SiteTailCalibrationV2
public import Algsuperdiff.Section5.Provider.SiteTailsV2
public import Algsuperdiff.Section5.Provider.PercolationScaleTail
public import Algsuperdiff.Frozen.Section4.S5ErrorMomentBound
public import Algsuperdiff.Frozen.Section4.S5RegularityMomentBoundV2
public import Algsuperdiff.Section5.Support.PercolationScaleV2

/-!
# Tails of the events at the sites, for *Lagrangian intermittency*

Public imports, for `LagrangianIntermittency`, of the ingredients of the bound for the probability of the
complement of `Q` in the proof of ABK26 Proposition 5.2. No statement is repeated here. Each import, with
what it provides:

* `Algsuperdiff.Section5.Support.SiteFamilyFive`: the site events `siteBadEventFive`, the
  threshold constant `siteThresholdConst` (with `siteThresholdConst_pos`,
  `siteThresholdConst_mul_geometric`), and the cover `compl_qEvent_subset_iUnion_siteBadEventFive`
  of the complement of `qEvent`.
* `Algsuperdiff.Section5.Support.SiteFamilyFiveIndep`: the shifted site events
  `shiftedSiteBadEventFive`, their measurability and separated independence
  (`measurableSet_shiftedSiteBadEventFive`, `sepIndep_shiftedSiteBadEventFive`).
* `Algsuperdiff.Section5.Support.SiteTailCalibration` and `…SiteTailCalibrationV2`: the
  calibration of the constants against the accuracy floor
  (`one_le_siteThresholdConst_mul_of_epsLowerV2`,
  `inv_siteThresholdConst_le_siteEpsLowerConstV2`, `siteEpsLowerConstV2`).
* `Algsuperdiff.Section5.Provider.SiteTailsV2`: the per-site tails
  `measureReal_siteBadEventFive_le_v2`, `measureReal_shiftedSiteBadEventFive_le_of_epsLower_v2`
  and the constants `siteTailConstV2` (with `siteTailConstV2_pos`, `_le_error`, `_le_range`,
  `_le_regularity`, `_le_shell`).
* `Algsuperdiff.Section5.Provider.PercolationScaleTail`: the geometric-series bound
  `tsum_exp_mul_three_pow_le` for the sum over the scales `L`.
* `Algsuperdiff.Frozen.Section4.S5ErrorMomentBound` and `…S5RegularityMomentBoundV2`: the moment
  theorems `Algsuperdiff.Frozen.Section4.s5_error_moment_bound` and
  `Algsuperdiff.Frozen.Section4.s5_regularity_moment_bound_v2`, which give the hypotheses
  `hmomE` and `hmomX` of the site tails (as in `percolation_GF_v2_provider`).
* `Algsuperdiff.Section5.Support.PercolationScaleV2`: `exists_measurable_scale_ae_crossing_v2`,
  whose proof (through `percolation_GF_v2_provider`) uses all of the above.
-/
