import Lean.Replay
import Lean.Util.CollectAxioms

/-! Replay the project declarations in a fresh environment with only library imports.
The command takes the empty-start build directory as its sole argument. -/

open Lean

private def localModule (n : Name) : Bool :=
  (`Angles).isPrefixOf n || n == `Conventions

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "expected a build directory"
  initSearchPath (← findSysroot)
  let mut libs : Array Import := #[]
  let mut modules : NameSet := {}
  let mut required : NameSet := {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut proofs := 0
  let mut repeats := 0
  let root := System.FilePath.mk dir
  let files ← (root / "Angles").readDir
  let mut entries : Array (Name × System.FilePath) := #[]
  for fn in (files.qsort fun a b => a.fileName < b.fileName) do
    unless fn.path.extension == some "olean" do continue
    let mod := ("Angles." ++ fn.fileName.dropRight 6).toName
    entries := entries.push (mod, fn.path)
  entries := entries.push (`Conventions, root / "Conventions.olean")
  for (mod, path) in entries do
    modules := modules.insert mod
    let (data, _) ← readModuleData path
    for dep in data.imports do
      if localModule dep.module then
        required := required.insert dep.module
      else if !libs.any (fun i => i.module == dep.module) then
        libs := libs.push dep
    for c in data.constants do
      match c with
      | .thmInfo _ => proofs := proofs+1
      | .defnInfo _ | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
      | _ => throw <| IO.userError s!"unexpected declaration {c.name}"
      if let some prev := decls[c.name]? then
        let .thmInfo a := c | throw <| IO.userError s!"repeated non-theorem {c.name}"
        let .thmInfo b := prev | throw <| IO.userError s!"type conflict for {c.name}"
        unless a.type.equal b.type && a.levelParams == b.levelParams && a.value.equal b.value do
          throw <| IO.userError s!"inconsistent theorems {c.name}"
        repeats := repeats+1
        continue
      decls := decls.insert c.name c
  for m in required do
    unless modules.contains m do throw <| IO.userError s!"missing dependency {m}"
  let base ← importModules libs {} (trustLevel := 0)
  for name in base.header.moduleNames do
    if localModule name then throw <| IO.userError s!"library contains {name}"
  for (name, _) in decls do
    if base.contains name then throw <| IO.userError s!"name already present {name}"
  let verified ← Lean.Environment.replay decls base
  for (name, _) in decls do
    unless verified.contains name do throw <| IO.userError s!"missing declaration {name}"
  for key in [`Sato.Curve, `Sato.Curve.good, `Sato.Curve.Valid,
      `Sato.Region, `Sato.Window, `Sato.edge,
      `Sato.mass, `Sato.hit, `Sato.deg,
      `Sato.character, `Sato.coef, `Sato.T,
      `Sato.cutoff, `Sato.pool, `Sato.primes,
      `Sato.P, `Sato.S, `Sato.err,
      `Sato.pulse, `Sato.hinge, `Sato.jump,
      `Sato.box, `Sato.mainTerm, `Sato.sumPowers,
      `Sato.raw, `Sato.riesz, `Sato.sixth,
      `Sato.price, `Sato.normal, `Sato.plain,
      `Sato.ticket, `Sato.bases, `Sato.powerCount,
      `Sato.idx, `Sato.width, `Sato.levels,
      `Sato.Budget, `Sato.Fixed, `Sato.exponents,
      `Sato.highCount, `Sato.multiplicityAt, `Sato.aboveTwo,
      `Sato.arch, `Sato.once, `Sato.residue,
      `Sato.Smooth, `Sato.Flat, `Sato.band,
      `Sato.curtain, `Sato.jetBound, `Sato.primSin,
      `Sato.primCos, `Sato.ramp, `Sato.Piece,
      `Sato.Test, `Sato.leftRamp, `Sato.rightRamp,
      `Sato.outer, `Sato.inner, `Sato.action,
      `Sato.coeffC, `Sato.weight, `Sato.neighborhood,
      `Sato.LocalCount, `Sato.Wide, `Sato.kernel] do
    unless decls.contains key do throw <| IO.userError s!"missing definition {key}"
  for key in [`Sato.shell, `Sato.phase, `Sato.phInt,
      `Sato.packet, `Sato.innerGram, `Sato.entry,
      `Sato.rho, `Sato.mode, `Sato.primitive,
      `Sato.twice, `Sato.wave, `Sato.strand,
      `Sato.Z, `Sato.heightLog, `Sato.Density,
      `Sato.localScale, `Sato.tariff, `Sato.bandPrice,
      `Sato.remCost, `Sato.basin, `Sato.outerBand,
      `Sato.smoothZero, `Sato.rest, `Sato.model,
      `Sato.Coefficients, `Sato.Expansion, `Sato.Expansion.Valid,
      `Sato.Analytic, `Sato.WeakZero, `Sato.zeroDefect,
      `Sato.rawC, `Sato.badLog, `Sato.thrown,
      `Sato.primaryC, `Sato.selbergC, `Sato.lowScale,
      `Sato.scale, `Sato.Regular, `Sato.tone,
      `Sato.pairing, `Sato.projection, `Sato.sineKernel,
      `Sato.quotient, `Sato.expansion, `Sato.angularC,
      `Sato.variance, `Sato.bulk, `Sato.cost,
      `Sato.blocks, `Sato.pieces, `Sato.peak,
      `Sato.levelCost, `Sato.charge, `Sato.total,
      `Sato.values, `Sato.worst, `Sato.rms,
      `Sato.Maximum, `Sato.maxC, `Sato.orient,
      `Sato.distance, `Sato.front, `Sato.back,
      `Sato.cap, `Sato.lowerCap, `Sato.upperCap] do
    unless decls.contains key do throw <| IO.userError s!"missing definition {key}"
  for key in [`Sato.Radius, `Sato.critical, `Sato.initial,
      `Sato.radius, `Sato.active, `Sato.radii,
      `Sato.devC, `Sato.energy, `Sato.deviation,
      `Sato.Small, `Sato.excess, `Sato.failSet,
      `Sato.failCost, `Sato.oneSide, `Sato.twoSides,
      `Sato.capPrimes, `Sato.twoSided, `Sato.scaleSet,
      `Sato.exceptional, `Sato.scaleC, `Sato.exceptionalC,
      `Sato.signed, `Sato.defect, `Sato.atEnd,
      `Sato.target, `Sato.near, `Sato.initialNear,
      `Sato.hasSign, `Sato.emptyAt, `Sato.forbidden,
      `Sato.voidC, `Sato.signPrimes, `Sato.nodes,
      `Sato.line, `Sato.gap, `Sato.gapSum,
      `Sato.indices, `Sato.selected, `Sato.starts,
      `Sato.gapC, `Sato.layer, `Sato.DegreeInput,
      `Sato.waveTerm, `Sato.fifthC, `Sato.reflect,
      `Sato.oddWave, `Sato.cubic, `Sato.damp,
      `Sato.prefixValues, `Sato.prefixMaximum, `Sato.maximalTerm,
      `Sato.absoluteEnvelope, `Sato.finiteEnvelope, `Sato.Article.selected,
      `Sato.Article.weighted, `Sato.Article.ratios, `Sato.Article.strong,
      `Sato.Article.common, `Sato.Article.estimate, `Sato.Article.bothTraces,
      `Sato.Article.counts, `Sato.Article.ofSign, `Sato.Article.withEnds,
      `Sato.Article.squares, `Sato.Article.internalSquares] do
    unless decls.contains key do throw <| IO.userError s!"missing definition {key}"
  for key in [`Sato.T_one, `Sato.T_pos, `Sato.deg_one,
      `Sato.deg_pos, `Sato.edge_mem, `Sato.hit_one,
      `Sato.hit_zero, `Sato.hit_mem, `Sato.pulse_val,
      `Sato.pulse_int, `Sato.pulse_mul, `Sato.pulse_pair,
      `Sato.pulse_length, `Sato.pulse_integral, `Sato.pulse_mean,
      `Sato.box_mono, `Sato.mem_box, `Sato.riesz_sum,
      `Sato.raw_int, `Sato.raw_jump, `Sato.sixth_one,
      `Sato.sixth_pos, `Sato.sixth_power, `Sato.sixth_cube,
      `Sato.sixth_le, `Sato.price_positive, `Sato.normal_pos,
      `Sato.normal_mono, `Sato.normal_identity, `Sato.normal_common,
      `Sato.power_spacing, `Sato.ticket_lt, `Sato.powerCount_nn,
      `Sato.powerCount_cap, `Sato.width_one, `Sato.width_pos,
      `Sato.width_succ, `Sato.width_mem, `Sato.idx_mem,
      `Sato.idx_lt, `Sato.choose_level, `Sato.log_lower,
      `Sato.levels_bound, `Sato.level_bound, `Sato.index_cut,
      `Sato.cut_one, `Sato.Budget.relax, `Sato.Budget.const,
      `Sato.Budget.add, `Sato.Budget.scale, `Sato.Budget.div,
      `Sato.Budget.sum, `Sato.Budget.mono, `Sato.Budget.shift,
      `Sato.highCount_nn, `Sato.high_card, `Sato.high_cap,
      `Sato.base_card, `Sato.powerCount_int, `Sato.high_int,
      `Sato.high_mean, `Sato.log_gain_sixth, `Sato.grid_sqrt,
      `Sato.high_numeric, `Sato.high_meas, `Sato.high_energy] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Sato.mult_nn, `Sato.above_nn, `Sato.mult_sum,
      `Sato.above_sum, `Sato.mult_cost, `Sato.denom_pos,
      `Sato.arch_cont, `Sato.to_once, `Sato.arch_once,
      `Sato.arch_twice, `Sato.arch_bound, `Sato.res_cont,
      `Sato.res_bound, `Sato.curtain_nn, `Sato.Smooth.ct,
      `Sato.Smooth.df, `Sato.Smooth.sub, `Sato.Smooth.con,
      `Sato.flat_const, `Sato.flat_of_local, `Sato.Flat.sub,
      `Sato.iter_const, `Sato.Flat.zero, `Sato.step_smooth,
      `Sato.exists_jet_bound, `Sato.jetBound_one, `Sato.jetBound_pos,
      `Sato.jet_bound, `Sato.frequency_zero, `Sato.sine_primitive,
      `Sato.cosine_primitive, `Sato.primSin_deriv, `Sato.primCos_deriv,
      `Sato.primSin_zero, `Sato.primSin_pi, `Sato.primSin_ct,
      `Sato.primCos_ct, `Sato.ramp_smooth, `Sato.ramp_mem,
      `Sato.ramp_zero, `Sato.ramp_one, `Sato.ramp_order,
      `Sato.ramp_flat, `Sato.ramp_jet, `Sato.constant_piece,
      `Sato.ramp_piece, `Sato.Test.diff, `Sato.outer_range,
      `Sato.outer_one, `Sato.outer_major, `Sato.outer_test,
      `Sato.jet_deriv, `Sato.act_sin, `Sato.act_cos,
      `Sato.coef_first, `Sato.coef_fifth, `Sato.pool_mem,
      `Sato.prime_data, `Sato.mem_primes, `Sato.primes_iff,
      `Sato.pool_le, `Sato.log_pos_good, `Sato.log_pool,
      `Sato.prime_angle, `Sato.P_mono, `Sato.P_add] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Sato.S_add, `Sato.S_zero, `Sato.meas_P,
      `Sato.meas_S, `Sato.sin_nat_bound, `Sato.character_bound,
      `Sato.character_zero, `Sato.prime_unique, `Sato.S_short,
      `Sato.geometric_loss, `Sato.sine_pair, `Sato.primSin_estimate,
      `Sato.sin_distance, `Sato.sin_at_band, `Sato.edge_band,
      `Sato.curtain_pos, `Sato.curtain_vanish, `Sato.band_int,
      `Sato.band_cost, `Sato.curtain_cost, `Sato.area_bound,
      `Sato.area_abs, `Sato.coef_mass, `Sato.coef_hit,
      `Sato.normal_range, `Sato.coef_mass_range, `Sato.mass_error,
      `Sato.jet_sine_est, `Sato.jet_est, `Sato.coeffC_one,
      `Sato.coeffC_pos, `Sato.low_coefficient, `Sato.high_coefficient,
      `Sato.weight_nn, `Sato.weight_plateau, `Sato.weight_decay,
      `Sato.weight_degree, `Sato.coef_min, `Sato.weighted_coef,
      `Sato.sum_split, `Sato.reciprocal_squares, `Sato.reciprocal_two,
      `Sato.weight_first, `Sato.weight_after, `Sato.weight_total,
      `Sato.kernel_nn, `Sato.kernel_sym, `Sato.frequency_size,
      `Sato.shell_size, `Sato.kernel_row, `Sato.kernel_sum,
      `Sato.phase_norm, `Sato.phase_cont, `Sato.phase_add,
      `Sato.phase_pair, `Sato.phase_deriv, `Sato.phase_integral,
      `Sato.packet_cont, `Sato.packet_sq, `Sato.packet_shift,
      `Sato.innerGram_cont, `Sato.doubleGram, `Sato.log_five,
      `Sato.packet_cover, `Sato.major_entry, `Sato.gram_squares] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Sato.log_squares, `Sato.log_packet, `Sato.rho_ne,
      `Sato.shift_ne, `Sato.rho_norm, `Sato.primitive_deriv,
      `Sato.twice_deriv, `Sato.short_cauchy, `Sato.Budget.shift_five,
      `Sato.Budget.short_average, `Sato.mode_cont, `Sato.wave_cont,
      `Sato.strand_cont, `Sato.Z_cont, `Sato.Z_integral,
      `Sato.wave_packet, `Sato.strand_packet, `Sato.Budget.continuous_mono,
      `Sato.low_packet, `Sato.low_budget, `Sato.high_packet,
      `Sato.high_budget, `Sato.height_eq, `Sato.T_height,
      `Sato.cond_height, `Sato.degree_log, `Sato.height_uniform,
      `Sato.log_gain, `Sato.localScale_nn, `Sato.Density.band,
      `Sato.weighted_cauchy, `Sato.weighted_squares, `Sato.square_three,
      `Sato.square_pair, `Sato.tariff_pos, `Sato.tariff_total,
      `Sato.price_step, `Sato.price_total, `Sato.norm_packet_sum,
      `Sato.sum_budget, `Sato.Z_split, `Sato.Z_divide,
      `Sato.Z_all, `Sato.outer_budget, `Sato.inner_budget,
      `Sato.zero_budget, `Sato.real_deriv, `Sato.rest_deriv,
      `Sato.model_cont, `Sato.model_jump, `Sato.Expansion.Valid.weak,
      `Sato.sumPowers_mul, `Sato.pulse_mul_int, `Sato.raw_mul_int,
      `Sato.raw_pair, `Sato.WeakZero.slice, `Sato.WeakZero.pair,
      `Sato.weak_energy, `Sato.Budget.const_four, `Sato.model_budget,
      `Sato.raw_budget, `Sato.badLog_nn, `Sato.badLog_sum,
      `Sato.thrown_cost, `Sato.prime_pulse, `Sato.removed] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Sato.removed_bound, `Sato.absorb_pair, `Sato.deduction,
      `Sato.primaryC_one, `Sato.selberg, `Sato.selbergC_one,
      `Sato.through_cutoff, `Sato.analytic_fixed, `Sato.inner_range,
      `Sato.inner_one, `Sato.inner_zero, `Sato.inner_minor,
      `Sato.inner_test, `Sato.low_one, `Sato.scale_one,
      `Sato.low_le, `Sato.scale_bound, `Sato.balance,
      `Sato.low_compare, `Sato.high_compare, `Sato.tone_ct,
      `Sato.tone_reg, `Sato.tone_zero, `Sato.coef_pairing,
      `Sato.pairing_congr, `Sato.pairing_nonneg, `Sato.pairing_symm,
      `Sato.pairing_scale, `Sato.pair_integrable, `Sato.pairing_sub,
      `Sato.pairing_sum, `Sato.cos_integral, `Sato.degree_sine,
      `Sato.pairing_tones, `Sato.projection_reg, `Sato.projection_pair,
      `Sato.pairing_projection_tone, `Sato.pairing_sub_left, `Sato.finite_bessel,
      `Sato.sine_vanish, `Sato.kernel_reg, `Sato.kernel_identity,
      `Sato.tone_two, `Sato.recurrence, `Sato.kernel_telescope,
      `Sato.cos_slope_ne, `Sato.slope_ct, `Sato.quotient_reg,
      `Sato.quotient_eval, `Sato.expansion_pair, `Sato.pairing_eval,
      `Sato.bounded_tone_limit, `Sato.expansion_limit, `Sato.scaled_coefficient,
      `Sato.coef_tail, `Sato.fin_cut, `Sato.expansion_delta,
      `Sato.expansion_error, `Sato.cutoff_error, `Sato.primes_card,
      `Sato.prime_mass, `Sato.prime_cut_error, `Sato.centered_expansion,
      `Sato.finite_transfer, `Sato.angularC_one, `Sato.angularC_pos] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Sato.variance_nonneg, `Sato.combine_variance, `Sato.angular_variance,
      `Sato.bulk_nn, `Sato.cost_nn, `Sato.bulk_le,
      `Sato.pay, `Sato.cost_point, `Sato.choose_test,
      `Sato.sandwich_variance, `Sato.scale_charge, `Sato.blocks_zero,
      `Sato.blocks_succ, `Sato.blocks_nonneg, `Sato.pieces_nn,
      `Sato.pieces_succ, `Sato.prefix_join, `Sato.bits,
      `Sato.peak_nn, `Sato.prefix_point, `Sato.pieces_cost,
      `Sato.prefix_cost, `Sato.meas_peak, `Sato.levelCost_nn,
      `Sato.total_nn, `Sato.charge_nn, `Sato.pointwise_level,
      `Sato.pointwise_all, `Sato.right_open_measurable, `Sato.right_lt,
      `Sato.primes_right, `Sato.P_right, `Sato.moving_sup_measurable,
      `Sato.budget_rms, `Sato.values_inhabited, `Sato.values_measurable,
      `Sato.maximum_of_bound, `Sato.cut_logs, `Sato.weighted_cost,
      `Sato.budget_level, `Sato.budget_total, `Sato.budget_charge,
      `Sato.maximal_discrepancy, `Sato.common_discrepancy, `Sato.original_maximum,
      `Sato.cap_bounds, `Sato.cap_window, `Sato.cap_length,
      `Sato.cap_edge, `Sato.cap_mass, `Sato.cap_self,
      `Sato.cap_angle, `Sato.cap_inclusion, `Sato.sign_cos,
      `Sato.sin_half, `Sato.sharp_cos, `Sato.cubic_mass,
      `Sato.Radius.lower, `Sato.Radius.upper, `Sato.Radius.resolution,
      `Sato.cap_support, `Sato.lower_in, `Sato.upper_in,
      `Sato.cap_plateau, `Sato.critical_pos, `Sato.critical_range] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Sato.initial_pos, `Sato.initial_identity, `Sato.initial_small,
      `Sato.initial_le, `Sato.initial_inverse, `Sato.radius_valid,
      `Sato.select_radius, `Sato.select_active, `Sato.critical_square,
      `Sato.plateau_sine, `Sato.lower_mass, `Sato.cap_upper_cubic,
      `Sato.upper_mass, `Sato.devC_pos, `Sato.energy_cost,
      `Sato.deviation_measurable, `Sato.smooth_average, `Sato.Small.finite,
      `Sato.Small.relax, `Sato.Small.union, `Sato.Small.sum,
      `Sato.no_excess, `Sato.quadratic_markov, `Sato.fixed_excess,
      `Sato.lower_excess, `Sato.two_sides_excess, `Sato.positive_sum,
      `Sato.longer, `Sato.lower_window, `Sato.upper_window,
      `Sato.weighted_windows, `Sato.sum_cap, `Sato.capPrimes_iff,
      `Sato.from_weights, `Sato.count_both, `Sato.ratio_sum,
      `Sato.scaleC_pos, `Sato.dyadic_cost, `Sato.scale_small,
      `Sato.exceptional_size, `Sato.all_counts, `Sato.signed_formula,
      `Sato.sign_of_angle, `Sato.defect_positive, `Sato.defect_le,
      `Sato.witnesses, `Sato.simultaneous_near, `Sato.near_original,
      `Sato.eventually_lengths, `Sato.nonempty_threshold, `Sato.voidC_pos,
      `Sato.fixed_radius, `Sato.support_strict, `Sato.zero_trace,
      `Sato.empty_excluded, `Sato.empty_size, `Sato.signs_iff,
      `Sato.nodes_start, `Sato.nodes_stop, `Sato.nodes_entry,
      `Sato.nodes_full, `Sato.nodes_strict, `Sato.line_bounds,
      `Sato.line_sorted, `Sato.open_gap, `Sato.selected_long] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Sato.starts_excluded, `Sato.disjoint_starts, `Sato.packing,
      `Sato.packed_cost, `Sato.layer_nn, `Sato.layer_cover,
      `Sato.gaps_total, `Sato.gap_range, `Sato.gapC_pos,
      `Sato.squared_gaps, `Sato.original_gaps, `Sato.empty_list,
      `Sato.singleton_list, `Sato.all_degrees, `Sato.theorem1,
      `Sato.theorem2, `Sato.theorem3, `Sato.product_jet1,
      `Sato.product_jet2, `Sato.product_jet3, `Sato.product_jet4,
      `Sato.product_jet5, `Sato.fifth_formula, `Sato.norm_jets_trig,
      `Sato.smooth_sin, `Sato.waveTerm_ct, `Sato.waveTerm_zero,
      `Sato.waveTerm_high, `Sato.waveTerm_cost, `Sato.reflected,
      `Sato.wave_periodic, `Sato.wave_odd, `Sato.reflection_flat,
      `Sato.reflect_smooth, `Sato.wave_smooth, `Sato.wave_jets,
      `Sato.term_point, `Sato.fifth_derivative, `Sato.wave_agrees,
      `Sato.periodic_fifth, `Sato.cubic_decay, `Sato.damp_sum,
      `Sato.cubic_nn, `Sato.cubic_total, `Sato.real_prefix,
      `Sato.positive_prime_bound, `Sato.prefix_elementary, `Sato.maximalTerm_nn,
      `Sato.prefix_dominates, `Sato.cubic_major, `Sato.term_major,
      `Sato.term_sum, `Sato.envelope_converges, `Sato.envelope_measurable,
      `Sato.finite_envelope, `Sato.absolute_envelope, `Sato.Article.selected_spec,
      `Sato.Article.selected_eq, `Sato.Article.weighted_eq, `Sato.Article.ratios_eq,
      `Sato.Article.read_maximum, `Sato.Article.discrepancy, `Sato.Article.read_traces,
      `Sato.Article.read_counts, `Sato.Article.near_hasse, `Sato.Article.sign_spec] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Sato.Article.sign_eq, `Sato.Article.ends_eq, `Sato.Article.squares_eq,
      `Sato.Article.sublist, `Sato.Article.sign_gaps] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  let task : Lean.CollectAxioms.M Unit := do
    for (name, _) in decls do
      Lean.CollectAxioms.collect name
  let (_, s) := (task.run verified).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  unless s.axioms.size == allowed.size && allowed.all s.axioms.contains do
    throw <| IO.userError s!"unexpected foundation list {s.axioms}"
  IO.println s!"Kernel replay OK for {modules.toList.length} modules, {decls.size} distinct declarations and {proofs} theorem entries. Exact repeats = {repeats}."
  IO.println "All replayed declarations together use [propext, Classical.choice, Quot.sound]."
