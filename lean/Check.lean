import Conventions

/-! Public definitions, theorem signatures and the dependencies of each named proof. -/

#print Sato.Curve
#print Sato.Curve.good
#print Sato.Curve.Valid
#print Sato.Region
#print Sato.Window
#print Sato.edge
#print Sato.mass
#print Sato.hit
#print Sato.deg
#print Sato.character
#print Sato.coef
#print Sato.T
#print Sato.cutoff
#print Sato.pool
#print Sato.primes
#print Sato.P
#print Sato.S
#print Sato.err
#print Sato.pulse
#print Sato.hinge
#print Sato.jump
#print Sato.box
#print Sato.mainTerm
#print Sato.sumPowers
#print Sato.raw
#print Sato.riesz
#print Sato.sixth
#print Sato.price
#print Sato.normal
#print Sato.plain
#print Sato.ticket
#print Sato.bases
#print Sato.powerCount
#print Sato.idx
#print Sato.width
#print Sato.levels
#print Sato.Budget
#print Sato.Fixed
#print Sato.exponents
#print Sato.highCount
#print Sato.multiplicityAt
#print Sato.aboveTwo
#print Sato.arch
#print Sato.once
#print Sato.residue
#print Sato.Smooth
#print Sato.Flat
#print Sato.band
#print Sato.curtain
#print Sato.jetBound
#print Sato.primSin
#print Sato.primCos
#print Sato.ramp
#print Sato.Piece
#print Sato.Test
#print Sato.leftRamp
#print Sato.rightRamp
#print Sato.outer
#print Sato.inner
#print Sato.action
#print Sato.coeffC
#print Sato.weight
#print Sato.neighborhood
#print Sato.LocalCount
#print Sato.Wide
#print Sato.kernel
#print Sato.shell
#print Sato.phase
#print Sato.phInt
#print Sato.packet
#print Sato.innerGram
#print Sato.entry
#print Sato.rho
#print Sato.mode
#print Sato.primitive
#print Sato.twice
#print Sato.wave
#print Sato.strand
#print Sato.Z
#print Sato.heightLog
#print Sato.Density
#print Sato.localScale
#print Sato.tariff
#print Sato.bandPrice
#print Sato.remCost
#print Sato.basin
#print Sato.outerBand
#print Sato.smoothZero
#print Sato.rest
#print Sato.model
#print Sato.Coefficients
#print Sato.Expansion
#print Sato.Expansion.Valid
#print Sato.Analytic
#print Sato.WeakZero
#print Sato.zeroDefect
#print Sato.rawC
#print Sato.badLog
#print Sato.thrown
#print Sato.primaryC
#print Sato.selbergC
#print Sato.lowScale
#print Sato.scale
#print Sato.Regular
#print Sato.tone
#print Sato.pairing
#print Sato.projection
#print Sato.sineKernel
#print Sato.quotient
#print Sato.expansion
#print Sato.angularC
#print Sato.variance
#print Sato.bulk
#print Sato.cost
#print Sato.blocks
#print Sato.pieces
#print Sato.peak
#print Sato.levelCost
#print Sato.charge
#print Sato.total
#print Sato.values
#print Sato.worst
#print Sato.rms
#print Sato.Maximum
#print Sato.maxC
#print Sato.orient
#print Sato.distance
#print Sato.front
#print Sato.back
#print Sato.cap
#print Sato.lowerCap
#print Sato.upperCap
#print Sato.Radius
#print Sato.critical
#print Sato.initial
#print Sato.radius
#print Sato.active
#print Sato.radii
#print Sato.devC
#print Sato.energy
#print Sato.deviation
#print Sato.Small
#print Sato.excess
#print Sato.failSet
#print Sato.failCost
#print Sato.oneSide
#print Sato.twoSides
#print Sato.capPrimes
#print Sato.twoSided
#print Sato.scaleSet
#print Sato.exceptional
#print Sato.scaleC
#print Sato.exceptionalC
#print Sato.signed
#print Sato.defect
#print Sato.atEnd
#print Sato.target
#print Sato.near
#print Sato.initialNear
#print Sato.hasSign
#print Sato.emptyAt
#print Sato.forbidden
#print Sato.voidC
#print Sato.signPrimes
#print Sato.nodes
#print Sato.line
#print Sato.gap
#print Sato.gapSum
#print Sato.indices
#print Sato.selected
#print Sato.starts
#print Sato.gapC
#print Sato.layer
#print Sato.DegreeInput
#print Sato.waveTerm
#print Sato.fifthC
#print Sato.reflect
#print Sato.oddWave
#print Sato.cubic
#print Sato.damp
#print Sato.prefixValues
#print Sato.prefixMaximum
#print Sato.maximalTerm
#print Sato.absoluteEnvelope
#print Sato.finiteEnvelope
#print Sato.Article.selected
#print Sato.Article.weighted
#print Sato.Article.ratios
#print Sato.Article.strong
#print Sato.Article.common
#print Sato.Article.estimate
#print Sato.Article.bothTraces
#print Sato.Article.counts
#print Sato.Article.ofSign
#print Sato.Article.withEnds
#print Sato.Article.squares
#print Sato.Article.internalSquares

#check Sato.T_one
#check Sato.T_pos
#check Sato.deg_one
#check Sato.deg_pos
#check Sato.edge_mem
#check Sato.hit_one
#check Sato.hit_zero
#check Sato.hit_mem
#check Sato.pulse_val
#check Sato.pulse_int
#check Sato.pulse_mul
#check Sato.pulse_pair
#check Sato.pulse_length
#check Sato.pulse_integral
#check Sato.pulse_mean
#check Sato.box_mono
#check Sato.mem_box
#check Sato.riesz_sum
#check Sato.raw_int
#check Sato.raw_jump
#check Sato.sixth_one
#check Sato.sixth_pos
#check Sato.sixth_power
#check Sato.sixth_cube
#check Sato.sixth_le
#check Sato.price_positive
#check Sato.normal_pos
#check Sato.normal_mono
#check Sato.normal_identity
#check Sato.normal_common
#check Sato.power_spacing
#check Sato.ticket_lt
#check Sato.powerCount_nn
#check Sato.powerCount_cap
#check Sato.width_one
#check Sato.width_pos
#check Sato.width_succ
#check Sato.width_mem
#check Sato.idx_mem
#check Sato.idx_lt
#check Sato.choose_level
#check Sato.log_lower
#check Sato.levels_bound
#check Sato.level_bound
#check Sato.index_cut
#check Sato.cut_one
#check Sato.Budget.relax
#check Sato.Budget.const
#check Sato.Budget.add
#check Sato.Budget.scale
#check Sato.Budget.div
#check Sato.Budget.sum
#check Sato.Budget.mono
#check Sato.Budget.shift
#check Sato.highCount_nn
#check Sato.high_card
#check Sato.high_cap
#check Sato.base_card
#check Sato.powerCount_int
#check Sato.high_int
#check Sato.high_mean
#check Sato.log_gain_sixth
#check Sato.grid_sqrt
#check Sato.high_numeric
#check Sato.high_meas
#check Sato.high_energy
#check Sato.mult_nn
#check Sato.above_nn
#check Sato.mult_sum
#check Sato.above_sum
#check Sato.mult_cost
#check Sato.denom_pos
#check Sato.arch_cont
#check Sato.to_once
#check Sato.arch_once
#check Sato.arch_twice
#check Sato.arch_bound
#check Sato.res_cont
#check Sato.res_bound
#check Sato.curtain_nn
#check Sato.Smooth.ct
#check Sato.Smooth.df
#check Sato.Smooth.sub
#check Sato.Smooth.con
#check Sato.flat_const
#check Sato.flat_of_local
#check Sato.Flat.sub
#check Sato.iter_const
#check Sato.Flat.zero
#check Sato.step_smooth
#check Sato.exists_jet_bound
#check Sato.jetBound_one
#check Sato.jetBound_pos
#check Sato.jet_bound
#check Sato.frequency_zero
#check Sato.sine_primitive
#check Sato.cosine_primitive
#check Sato.primSin_deriv
#check Sato.primCos_deriv
#check Sato.primSin_zero
#check Sato.primSin_pi
#check Sato.primSin_ct
#check Sato.primCos_ct
#check Sato.ramp_smooth
#check Sato.ramp_mem
#check Sato.ramp_zero
#check Sato.ramp_one
#check Sato.ramp_order
#check Sato.ramp_flat
#check Sato.ramp_jet
#check Sato.constant_piece
#check Sato.ramp_piece
#check Sato.Test.diff
#check Sato.outer_range
#check Sato.outer_one
#check Sato.outer_major
#check Sato.outer_test
#check Sato.jet_deriv
#check Sato.act_sin
#check Sato.act_cos
#check Sato.coef_first
#check Sato.coef_fifth
#check Sato.pool_mem
#check Sato.prime_data
#check Sato.mem_primes
#check Sato.primes_iff
#check Sato.pool_le
#check Sato.log_pos_good
#check Sato.log_pool
#check Sato.prime_angle
#check Sato.P_mono
#check Sato.P_add
#check Sato.S_add
#check Sato.S_zero
#check Sato.meas_P
#check Sato.meas_S
#check Sato.sin_nat_bound
#check Sato.character_bound
#check Sato.character_zero
#check Sato.prime_unique
#check Sato.S_short
#check Sato.geometric_loss
#check Sato.sine_pair
#check Sato.primSin_estimate
#check Sato.sin_distance
#check Sato.sin_at_band
#check Sato.edge_band
#check Sato.curtain_pos
#check Sato.curtain_vanish
#check Sato.band_int
#check Sato.band_cost
#check Sato.curtain_cost
#check Sato.area_bound
#check Sato.area_abs
#check Sato.coef_mass
#check Sato.coef_hit
#check Sato.normal_range
#check Sato.coef_mass_range
#check Sato.mass_error
#check Sato.jet_sine_est
#check Sato.jet_est
#check Sato.coeffC_one
#check Sato.coeffC_pos
#check Sato.low_coefficient
#check Sato.high_coefficient
#check Sato.weight_nn
#check Sato.weight_plateau
#check Sato.weight_decay
#check Sato.weight_degree
#check Sato.coef_min
#check Sato.weighted_coef
#check Sato.sum_split
#check Sato.reciprocal_squares
#check Sato.reciprocal_two
#check Sato.weight_first
#check Sato.weight_after
#check Sato.weight_total
#check Sato.kernel_nn
#check Sato.kernel_sym
#check Sato.frequency_size
#check Sato.shell_size
#check Sato.kernel_row
#check Sato.kernel_sum
#check Sato.phase_norm
#check Sato.phase_cont
#check Sato.phase_add
#check Sato.phase_pair
#check Sato.phase_deriv
#check Sato.phase_integral
#check Sato.packet_cont
#check Sato.packet_sq
#check Sato.packet_shift
#check Sato.innerGram_cont
#check Sato.doubleGram
#check Sato.log_five
#check Sato.packet_cover
#check Sato.major_entry
#check Sato.gram_squares
#check Sato.log_squares
#check Sato.log_packet
#check Sato.rho_ne
#check Sato.shift_ne
#check Sato.rho_norm
#check Sato.primitive_deriv
#check Sato.twice_deriv
#check Sato.short_cauchy
#check Sato.Budget.shift_five
#check Sato.Budget.short_average
#check Sato.mode_cont
#check Sato.wave_cont
#check Sato.strand_cont
#check Sato.Z_cont
#check Sato.Z_integral
#check Sato.wave_packet
#check Sato.strand_packet
#check Sato.Budget.continuous_mono
#check Sato.low_packet
#check Sato.low_budget
#check Sato.high_packet
#check Sato.high_budget
#check Sato.height_eq
#check Sato.T_height
#check Sato.cond_height
#check Sato.degree_log
#check Sato.height_uniform
#check Sato.log_gain
#check Sato.localScale_nn
#check Sato.Density.band
#check Sato.weighted_cauchy
#check Sato.weighted_squares
#check Sato.square_three
#check Sato.square_pair
#check Sato.tariff_pos
#check Sato.tariff_total
#check Sato.price_step
#check Sato.price_total
#check Sato.norm_packet_sum
#check Sato.sum_budget
#check Sato.Z_split
#check Sato.Z_divide
#check Sato.Z_all
#check Sato.outer_budget
#check Sato.inner_budget
#check Sato.zero_budget
#check Sato.real_deriv
#check Sato.rest_deriv
#check Sato.model_cont
#check Sato.model_jump
#check Sato.Expansion.Valid.weak
#check Sato.sumPowers_mul
#check Sato.pulse_mul_int
#check Sato.raw_mul_int
#check Sato.raw_pair
#check Sato.WeakZero.slice
#check Sato.WeakZero.pair
#check Sato.weak_energy
#check Sato.Budget.const_four
#check Sato.model_budget
#check Sato.raw_budget
#check Sato.badLog_nn
#check Sato.badLog_sum
#check Sato.thrown_cost
#check Sato.prime_pulse
#check Sato.removed
#check Sato.removed_bound
#check Sato.absorb_pair
#check Sato.deduction
#check Sato.primaryC_one
#check Sato.selberg
#check Sato.selbergC_one
#check Sato.through_cutoff
#check Sato.analytic_fixed
#check Sato.inner_range
#check Sato.inner_one
#check Sato.inner_zero
#check Sato.inner_minor
#check Sato.inner_test
#check Sato.low_one
#check Sato.scale_one
#check Sato.low_le
#check Sato.scale_bound
#check Sato.balance
#check Sato.low_compare
#check Sato.high_compare
#check Sato.tone_ct
#check Sato.tone_reg
#check Sato.tone_zero
#check Sato.coef_pairing
#check Sato.pairing_congr
#check Sato.pairing_nonneg
#check Sato.pairing_symm
#check Sato.pairing_scale
#check Sato.pair_integrable
#check Sato.pairing_sub
#check Sato.pairing_sum
#check Sato.cos_integral
#check Sato.degree_sine
#check Sato.pairing_tones
#check Sato.projection_reg
#check Sato.projection_pair
#check Sato.pairing_projection_tone
#check Sato.pairing_sub_left
#check Sato.finite_bessel
#check Sato.sine_vanish
#check Sato.kernel_reg
#check Sato.kernel_identity
#check Sato.tone_two
#check Sato.recurrence
#check Sato.kernel_telescope
#check Sato.cos_slope_ne
#check Sato.slope_ct
#check Sato.quotient_reg
#check Sato.quotient_eval
#check Sato.expansion_pair
#check Sato.pairing_eval
#check Sato.bounded_tone_limit
#check Sato.expansion_limit
#check Sato.scaled_coefficient
#check Sato.coef_tail
#check Sato.fin_cut
#check Sato.expansion_delta
#check Sato.expansion_error
#check Sato.cutoff_error
#check Sato.primes_card
#check Sato.prime_mass
#check Sato.prime_cut_error
#check Sato.centered_expansion
#check Sato.finite_transfer
#check Sato.angularC_one
#check Sato.angularC_pos
#check Sato.variance_nonneg
#check Sato.combine_variance
#check Sato.angular_variance
#check Sato.bulk_nn
#check Sato.cost_nn
#check Sato.bulk_le
#check Sato.pay
#check Sato.cost_point
#check Sato.choose_test
#check Sato.sandwich_variance
#check Sato.scale_charge
#check Sato.blocks_zero
#check Sato.blocks_succ
#check Sato.blocks_nonneg
#check Sato.pieces_nn
#check Sato.pieces_succ
#check Sato.prefix_join
#check Sato.bits
#check Sato.peak_nn
#check Sato.prefix_point
#check Sato.pieces_cost
#check Sato.prefix_cost
#check Sato.meas_peak
#check Sato.levelCost_nn
#check Sato.total_nn
#check Sato.charge_nn
#check Sato.pointwise_level
#check Sato.pointwise_all
#check Sato.right_open_measurable
#check Sato.right_lt
#check Sato.primes_right
#check Sato.P_right
#check Sato.moving_sup_measurable
#check Sato.budget_rms
#check Sato.values_inhabited
#check Sato.values_measurable
#check Sato.maximum_of_bound
#check Sato.cut_logs
#check Sato.weighted_cost
#check Sato.budget_level
#check Sato.budget_total
#check Sato.budget_charge
#check Sato.maximal_discrepancy
#check Sato.common_discrepancy
#check Sato.original_maximum
#check Sato.cap_bounds
#check Sato.cap_window
#check Sato.cap_length
#check Sato.cap_edge
#check Sato.cap_mass
#check Sato.cap_self
#check Sato.cap_angle
#check Sato.cap_inclusion
#check Sato.sign_cos
#check Sato.sin_half
#check Sato.sharp_cos
#check Sato.cubic_mass
#check Sato.Radius.lower
#check Sato.Radius.upper
#check Sato.Radius.resolution
#check Sato.cap_support
#check Sato.lower_in
#check Sato.upper_in
#check Sato.cap_plateau
#check Sato.critical_pos
#check Sato.critical_range
#check Sato.initial_pos
#check Sato.initial_identity
#check Sato.initial_small
#check Sato.initial_le
#check Sato.initial_inverse
#check Sato.radius_valid
#check Sato.select_radius
#check Sato.select_active
#check Sato.critical_square
#check Sato.plateau_sine
#check Sato.lower_mass
#check Sato.cap_upper_cubic
#check Sato.upper_mass
#check Sato.devC_pos
#check Sato.energy_cost
#check Sato.deviation_measurable
#check Sato.smooth_average
#check Sato.Small.finite
#check Sato.Small.relax
#check Sato.Small.union
#check Sato.Small.sum
#check Sato.no_excess
#check Sato.quadratic_markov
#check Sato.fixed_excess
#check Sato.lower_excess
#check Sato.two_sides_excess
#check Sato.positive_sum
#check Sato.longer
#check Sato.lower_window
#check Sato.upper_window
#check Sato.weighted_windows
#check Sato.sum_cap
#check Sato.capPrimes_iff
#check Sato.from_weights
#check Sato.count_both
#check Sato.ratio_sum
#check Sato.scaleC_pos
#check Sato.dyadic_cost
#check Sato.scale_small
#check Sato.exceptional_size
#check Sato.all_counts
#check Sato.signed_formula
#check Sato.sign_of_angle
#check Sato.defect_positive
#check Sato.defect_le
#check Sato.witnesses
#check Sato.simultaneous_near
#check Sato.near_original
#check Sato.eventually_lengths
#check Sato.nonempty_threshold
#check Sato.voidC_pos
#check Sato.fixed_radius
#check Sato.support_strict
#check Sato.zero_trace
#check Sato.empty_excluded
#check Sato.empty_size
#check Sato.signs_iff
#check Sato.nodes_start
#check Sato.nodes_stop
#check Sato.nodes_entry
#check Sato.nodes_full
#check Sato.nodes_strict
#check Sato.line_bounds
#check Sato.line_sorted
#check Sato.open_gap
#check Sato.selected_long
#check Sato.starts_excluded
#check Sato.disjoint_starts
#check Sato.packing
#check Sato.packed_cost
#check Sato.layer_nn
#check Sato.layer_cover
#check Sato.gaps_total
#check Sato.gap_range
#check Sato.gapC_pos
#check Sato.squared_gaps
#check Sato.original_gaps
#check Sato.empty_list
#check Sato.singleton_list
#check Sato.all_degrees
#check Sato.theorem1
#check Sato.theorem2
#check Sato.theorem3
#check Sato.product_jet1
#check Sato.product_jet2
#check Sato.product_jet3
#check Sato.product_jet4
#check Sato.product_jet5
#check Sato.fifth_formula
#check Sato.norm_jets_trig
#check Sato.smooth_sin
#check Sato.waveTerm_ct
#check Sato.waveTerm_zero
#check Sato.waveTerm_high
#check Sato.waveTerm_cost
#check Sato.reflected
#check Sato.wave_periodic
#check Sato.wave_odd
#check Sato.reflection_flat
#check Sato.reflect_smooth
#check Sato.wave_smooth
#check Sato.wave_jets
#check Sato.term_point
#check Sato.fifth_derivative
#check Sato.wave_agrees
#check Sato.periodic_fifth
#check Sato.cubic_decay
#check Sato.damp_sum
#check Sato.cubic_nn
#check Sato.cubic_total
#check Sato.real_prefix
#check Sato.positive_prime_bound
#check Sato.prefix_elementary
#check Sato.maximalTerm_nn
#check Sato.prefix_dominates
#check Sato.cubic_major
#check Sato.term_major
#check Sato.term_sum
#check Sato.envelope_converges
#check Sato.envelope_measurable
#check Sato.finite_envelope
#check Sato.absolute_envelope
#check Sato.Article.selected_spec
#check Sato.Article.selected_eq
#check Sato.Article.weighted_eq
#check Sato.Article.ratios_eq
#check Sato.Article.read_maximum
#check Sato.Article.discrepancy
#check Sato.Article.read_traces
#check Sato.Article.read_counts
#check Sato.Article.near_hasse
#check Sato.Article.sign_spec
#check Sato.Article.sign_eq
#check Sato.Article.ends_eq
#check Sato.Article.squares_eq
#check Sato.Article.sublist
#check Sato.Article.sign_gaps

#print axioms Sato.T_one
#print axioms Sato.T_pos
#print axioms Sato.deg_one
#print axioms Sato.deg_pos
#print axioms Sato.edge_mem
#print axioms Sato.hit_one
#print axioms Sato.hit_zero
#print axioms Sato.hit_mem
#print axioms Sato.pulse_val
#print axioms Sato.pulse_int
#print axioms Sato.pulse_mul
#print axioms Sato.pulse_pair
#print axioms Sato.pulse_length
#print axioms Sato.pulse_integral
#print axioms Sato.pulse_mean
#print axioms Sato.box_mono
#print axioms Sato.mem_box
#print axioms Sato.riesz_sum
#print axioms Sato.raw_int
#print axioms Sato.raw_jump
#print axioms Sato.sixth_one
#print axioms Sato.sixth_pos
#print axioms Sato.sixth_power
#print axioms Sato.sixth_cube
#print axioms Sato.sixth_le
#print axioms Sato.price_positive
#print axioms Sato.normal_pos
#print axioms Sato.normal_mono
#print axioms Sato.normal_identity
#print axioms Sato.normal_common
#print axioms Sato.power_spacing
#print axioms Sato.ticket_lt
#print axioms Sato.powerCount_nn
#print axioms Sato.powerCount_cap
#print axioms Sato.width_one
#print axioms Sato.width_pos
#print axioms Sato.width_succ
#print axioms Sato.width_mem
#print axioms Sato.idx_mem
#print axioms Sato.idx_lt
#print axioms Sato.choose_level
#print axioms Sato.log_lower
#print axioms Sato.levels_bound
#print axioms Sato.level_bound
#print axioms Sato.index_cut
#print axioms Sato.cut_one
#print axioms Sato.Budget.relax
#print axioms Sato.Budget.const
#print axioms Sato.Budget.add
#print axioms Sato.Budget.scale
#print axioms Sato.Budget.div
#print axioms Sato.Budget.sum
#print axioms Sato.Budget.mono
#print axioms Sato.Budget.shift
#print axioms Sato.highCount_nn
#print axioms Sato.high_card
#print axioms Sato.high_cap
#print axioms Sato.base_card
#print axioms Sato.powerCount_int
#print axioms Sato.high_int
#print axioms Sato.high_mean
#print axioms Sato.log_gain_sixth
#print axioms Sato.grid_sqrt
#print axioms Sato.high_numeric
#print axioms Sato.high_meas
#print axioms Sato.high_energy
#print axioms Sato.mult_nn
#print axioms Sato.above_nn
#print axioms Sato.mult_sum
#print axioms Sato.above_sum
#print axioms Sato.mult_cost
#print axioms Sato.denom_pos
#print axioms Sato.arch_cont
#print axioms Sato.to_once
#print axioms Sato.arch_once
#print axioms Sato.arch_twice
#print axioms Sato.arch_bound
#print axioms Sato.res_cont
#print axioms Sato.res_bound
#print axioms Sato.curtain_nn
#print axioms Sato.Smooth.ct
#print axioms Sato.Smooth.df
#print axioms Sato.Smooth.sub
#print axioms Sato.Smooth.con
#print axioms Sato.flat_const
#print axioms Sato.flat_of_local
#print axioms Sato.Flat.sub
#print axioms Sato.iter_const
#print axioms Sato.Flat.zero
#print axioms Sato.step_smooth
#print axioms Sato.exists_jet_bound
#print axioms Sato.jetBound_one
#print axioms Sato.jetBound_pos
#print axioms Sato.jet_bound
#print axioms Sato.frequency_zero
#print axioms Sato.sine_primitive
#print axioms Sato.cosine_primitive
#print axioms Sato.primSin_deriv
#print axioms Sato.primCos_deriv
#print axioms Sato.primSin_zero
#print axioms Sato.primSin_pi
#print axioms Sato.primSin_ct
#print axioms Sato.primCos_ct
#print axioms Sato.ramp_smooth
#print axioms Sato.ramp_mem
#print axioms Sato.ramp_zero
#print axioms Sato.ramp_one
#print axioms Sato.ramp_order
#print axioms Sato.ramp_flat
#print axioms Sato.ramp_jet
#print axioms Sato.constant_piece
#print axioms Sato.ramp_piece
#print axioms Sato.Test.diff
#print axioms Sato.outer_range
#print axioms Sato.outer_one
#print axioms Sato.outer_major
#print axioms Sato.outer_test
#print axioms Sato.jet_deriv
#print axioms Sato.act_sin
#print axioms Sato.act_cos
#print axioms Sato.coef_first
#print axioms Sato.coef_fifth
#print axioms Sato.pool_mem
#print axioms Sato.prime_data
#print axioms Sato.mem_primes
#print axioms Sato.primes_iff
#print axioms Sato.pool_le
#print axioms Sato.log_pos_good
#print axioms Sato.log_pool
#print axioms Sato.prime_angle
#print axioms Sato.P_mono
#print axioms Sato.P_add
#print axioms Sato.S_add
#print axioms Sato.S_zero
#print axioms Sato.meas_P
#print axioms Sato.meas_S
#print axioms Sato.sin_nat_bound
#print axioms Sato.character_bound
#print axioms Sato.character_zero
#print axioms Sato.prime_unique
#print axioms Sato.S_short
#print axioms Sato.geometric_loss
#print axioms Sato.sine_pair
#print axioms Sato.primSin_estimate
#print axioms Sato.sin_distance
#print axioms Sato.sin_at_band
#print axioms Sato.edge_band
#print axioms Sato.curtain_pos
#print axioms Sato.curtain_vanish
#print axioms Sato.band_int
#print axioms Sato.band_cost
#print axioms Sato.curtain_cost
#print axioms Sato.area_bound
#print axioms Sato.area_abs
#print axioms Sato.coef_mass
#print axioms Sato.coef_hit
#print axioms Sato.normal_range
#print axioms Sato.coef_mass_range
#print axioms Sato.mass_error
#print axioms Sato.jet_sine_est
#print axioms Sato.jet_est
#print axioms Sato.coeffC_one
#print axioms Sato.coeffC_pos
#print axioms Sato.low_coefficient
#print axioms Sato.high_coefficient
#print axioms Sato.weight_nn
#print axioms Sato.weight_plateau
#print axioms Sato.weight_decay
#print axioms Sato.weight_degree
#print axioms Sato.coef_min
#print axioms Sato.weighted_coef
#print axioms Sato.sum_split
#print axioms Sato.reciprocal_squares
#print axioms Sato.reciprocal_two
#print axioms Sato.weight_first
#print axioms Sato.weight_after
#print axioms Sato.weight_total
#print axioms Sato.kernel_nn
#print axioms Sato.kernel_sym
#print axioms Sato.frequency_size
#print axioms Sato.shell_size
#print axioms Sato.kernel_row
#print axioms Sato.kernel_sum
#print axioms Sato.phase_norm
#print axioms Sato.phase_cont
#print axioms Sato.phase_add
#print axioms Sato.phase_pair
#print axioms Sato.phase_deriv
#print axioms Sato.phase_integral
#print axioms Sato.packet_cont
#print axioms Sato.packet_sq
#print axioms Sato.packet_shift
#print axioms Sato.innerGram_cont
#print axioms Sato.doubleGram
#print axioms Sato.log_five
#print axioms Sato.packet_cover
#print axioms Sato.major_entry
#print axioms Sato.gram_squares
#print axioms Sato.log_squares
#print axioms Sato.log_packet
#print axioms Sato.rho_ne
#print axioms Sato.shift_ne
#print axioms Sato.rho_norm
#print axioms Sato.primitive_deriv
#print axioms Sato.twice_deriv
#print axioms Sato.short_cauchy
#print axioms Sato.Budget.shift_five
#print axioms Sato.Budget.short_average
#print axioms Sato.mode_cont
#print axioms Sato.wave_cont
#print axioms Sato.strand_cont
#print axioms Sato.Z_cont
#print axioms Sato.Z_integral
#print axioms Sato.wave_packet
#print axioms Sato.strand_packet
#print axioms Sato.Budget.continuous_mono
#print axioms Sato.low_packet
#print axioms Sato.low_budget
#print axioms Sato.high_packet
#print axioms Sato.high_budget
#print axioms Sato.height_eq
#print axioms Sato.T_height
#print axioms Sato.cond_height
#print axioms Sato.degree_log
#print axioms Sato.height_uniform
#print axioms Sato.log_gain
#print axioms Sato.localScale_nn
#print axioms Sato.Density.band
#print axioms Sato.weighted_cauchy
#print axioms Sato.weighted_squares
#print axioms Sato.square_three
#print axioms Sato.square_pair
#print axioms Sato.tariff_pos
#print axioms Sato.tariff_total
#print axioms Sato.price_step
#print axioms Sato.price_total
#print axioms Sato.norm_packet_sum
#print axioms Sato.sum_budget
#print axioms Sato.Z_split
#print axioms Sato.Z_divide
#print axioms Sato.Z_all
#print axioms Sato.outer_budget
#print axioms Sato.inner_budget
#print axioms Sato.zero_budget
#print axioms Sato.real_deriv
#print axioms Sato.rest_deriv
#print axioms Sato.model_cont
#print axioms Sato.model_jump
#print axioms Sato.Expansion.Valid.weak
#print axioms Sato.sumPowers_mul
#print axioms Sato.pulse_mul_int
#print axioms Sato.raw_mul_int
#print axioms Sato.raw_pair
#print axioms Sato.WeakZero.slice
#print axioms Sato.WeakZero.pair
#print axioms Sato.weak_energy
#print axioms Sato.Budget.const_four
#print axioms Sato.model_budget
#print axioms Sato.raw_budget
#print axioms Sato.badLog_nn
#print axioms Sato.badLog_sum
#print axioms Sato.thrown_cost
#print axioms Sato.prime_pulse
#print axioms Sato.removed
#print axioms Sato.removed_bound
#print axioms Sato.absorb_pair
#print axioms Sato.deduction
#print axioms Sato.primaryC_one
#print axioms Sato.selberg
#print axioms Sato.selbergC_one
#print axioms Sato.through_cutoff
#print axioms Sato.analytic_fixed
#print axioms Sato.inner_range
#print axioms Sato.inner_one
#print axioms Sato.inner_zero
#print axioms Sato.inner_minor
#print axioms Sato.inner_test
#print axioms Sato.low_one
#print axioms Sato.scale_one
#print axioms Sato.low_le
#print axioms Sato.scale_bound
#print axioms Sato.balance
#print axioms Sato.low_compare
#print axioms Sato.high_compare
#print axioms Sato.tone_ct
#print axioms Sato.tone_reg
#print axioms Sato.tone_zero
#print axioms Sato.coef_pairing
#print axioms Sato.pairing_congr
#print axioms Sato.pairing_nonneg
#print axioms Sato.pairing_symm
#print axioms Sato.pairing_scale
#print axioms Sato.pair_integrable
#print axioms Sato.pairing_sub
#print axioms Sato.pairing_sum
#print axioms Sato.cos_integral
#print axioms Sato.degree_sine
#print axioms Sato.pairing_tones
#print axioms Sato.projection_reg
#print axioms Sato.projection_pair
#print axioms Sato.pairing_projection_tone
#print axioms Sato.pairing_sub_left
#print axioms Sato.finite_bessel
#print axioms Sato.sine_vanish
#print axioms Sato.kernel_reg
#print axioms Sato.kernel_identity
#print axioms Sato.tone_two
#print axioms Sato.recurrence
#print axioms Sato.kernel_telescope
#print axioms Sato.cos_slope_ne
#print axioms Sato.slope_ct
#print axioms Sato.quotient_reg
#print axioms Sato.quotient_eval
#print axioms Sato.expansion_pair
#print axioms Sato.pairing_eval
#print axioms Sato.bounded_tone_limit
#print axioms Sato.expansion_limit
#print axioms Sato.scaled_coefficient
#print axioms Sato.coef_tail
#print axioms Sato.fin_cut
#print axioms Sato.expansion_delta
#print axioms Sato.expansion_error
#print axioms Sato.cutoff_error
#print axioms Sato.primes_card
#print axioms Sato.prime_mass
#print axioms Sato.prime_cut_error
#print axioms Sato.centered_expansion
#print axioms Sato.finite_transfer
#print axioms Sato.angularC_one
#print axioms Sato.angularC_pos
#print axioms Sato.variance_nonneg
#print axioms Sato.combine_variance
#print axioms Sato.angular_variance
#print axioms Sato.bulk_nn
#print axioms Sato.cost_nn
#print axioms Sato.bulk_le
#print axioms Sato.pay
#print axioms Sato.cost_point
#print axioms Sato.choose_test
#print axioms Sato.sandwich_variance
#print axioms Sato.scale_charge
#print axioms Sato.blocks_zero
#print axioms Sato.blocks_succ
#print axioms Sato.blocks_nonneg
#print axioms Sato.pieces_nn
#print axioms Sato.pieces_succ
#print axioms Sato.prefix_join
#print axioms Sato.bits
#print axioms Sato.peak_nn
#print axioms Sato.prefix_point
#print axioms Sato.pieces_cost
#print axioms Sato.prefix_cost
#print axioms Sato.meas_peak
#print axioms Sato.levelCost_nn
#print axioms Sato.total_nn
#print axioms Sato.charge_nn
#print axioms Sato.pointwise_level
#print axioms Sato.pointwise_all
#print axioms Sato.right_open_measurable
#print axioms Sato.right_lt
#print axioms Sato.primes_right
#print axioms Sato.P_right
#print axioms Sato.moving_sup_measurable
#print axioms Sato.budget_rms
#print axioms Sato.values_inhabited
#print axioms Sato.values_measurable
#print axioms Sato.maximum_of_bound
#print axioms Sato.cut_logs
#print axioms Sato.weighted_cost
#print axioms Sato.budget_level
#print axioms Sato.budget_total
#print axioms Sato.budget_charge
#print axioms Sato.maximal_discrepancy
#print axioms Sato.common_discrepancy
#print axioms Sato.original_maximum
#print axioms Sato.cap_bounds
#print axioms Sato.cap_window
#print axioms Sato.cap_length
#print axioms Sato.cap_edge
#print axioms Sato.cap_mass
#print axioms Sato.cap_self
#print axioms Sato.cap_angle
#print axioms Sato.cap_inclusion
#print axioms Sato.sign_cos
#print axioms Sato.sin_half
#print axioms Sato.sharp_cos
#print axioms Sato.cubic_mass
#print axioms Sato.Radius.lower
#print axioms Sato.Radius.upper
#print axioms Sato.Radius.resolution
#print axioms Sato.cap_support
#print axioms Sato.lower_in
#print axioms Sato.upper_in
#print axioms Sato.cap_plateau
#print axioms Sato.critical_pos
#print axioms Sato.critical_range
#print axioms Sato.initial_pos
#print axioms Sato.initial_identity
#print axioms Sato.initial_small
#print axioms Sato.initial_le
#print axioms Sato.initial_inverse
#print axioms Sato.radius_valid
#print axioms Sato.select_radius
#print axioms Sato.select_active
#print axioms Sato.critical_square
#print axioms Sato.plateau_sine
#print axioms Sato.lower_mass
#print axioms Sato.cap_upper_cubic
#print axioms Sato.upper_mass
#print axioms Sato.devC_pos
#print axioms Sato.energy_cost
#print axioms Sato.deviation_measurable
#print axioms Sato.smooth_average
#print axioms Sato.Small.finite
#print axioms Sato.Small.relax
#print axioms Sato.Small.union
#print axioms Sato.Small.sum
#print axioms Sato.no_excess
#print axioms Sato.quadratic_markov
#print axioms Sato.fixed_excess
#print axioms Sato.lower_excess
#print axioms Sato.two_sides_excess
#print axioms Sato.positive_sum
#print axioms Sato.longer
#print axioms Sato.lower_window
#print axioms Sato.upper_window
#print axioms Sato.weighted_windows
#print axioms Sato.sum_cap
#print axioms Sato.capPrimes_iff
#print axioms Sato.from_weights
#print axioms Sato.count_both
#print axioms Sato.ratio_sum
#print axioms Sato.scaleC_pos
#print axioms Sato.dyadic_cost
#print axioms Sato.scale_small
#print axioms Sato.exceptional_size
#print axioms Sato.all_counts
#print axioms Sato.signed_formula
#print axioms Sato.sign_of_angle
#print axioms Sato.defect_positive
#print axioms Sato.defect_le
#print axioms Sato.witnesses
#print axioms Sato.simultaneous_near
#print axioms Sato.near_original
#print axioms Sato.eventually_lengths
#print axioms Sato.nonempty_threshold
#print axioms Sato.voidC_pos
#print axioms Sato.fixed_radius
#print axioms Sato.support_strict
#print axioms Sato.zero_trace
#print axioms Sato.empty_excluded
#print axioms Sato.empty_size
#print axioms Sato.signs_iff
#print axioms Sato.nodes_start
#print axioms Sato.nodes_stop
#print axioms Sato.nodes_entry
#print axioms Sato.nodes_full
#print axioms Sato.nodes_strict
#print axioms Sato.line_bounds
#print axioms Sato.line_sorted
#print axioms Sato.open_gap
#print axioms Sato.selected_long
#print axioms Sato.starts_excluded
#print axioms Sato.disjoint_starts
#print axioms Sato.packing
#print axioms Sato.packed_cost
#print axioms Sato.layer_nn
#print axioms Sato.layer_cover
#print axioms Sato.gaps_total
#print axioms Sato.gap_range
#print axioms Sato.gapC_pos
#print axioms Sato.squared_gaps
#print axioms Sato.original_gaps
#print axioms Sato.empty_list
#print axioms Sato.singleton_list
#print axioms Sato.all_degrees
#print axioms Sato.theorem1
#print axioms Sato.theorem2
#print axioms Sato.theorem3
#print axioms Sato.product_jet1
#print axioms Sato.product_jet2
#print axioms Sato.product_jet3
#print axioms Sato.product_jet4
#print axioms Sato.product_jet5
#print axioms Sato.fifth_formula
#print axioms Sato.norm_jets_trig
#print axioms Sato.smooth_sin
#print axioms Sato.waveTerm_ct
#print axioms Sato.waveTerm_zero
#print axioms Sato.waveTerm_high
#print axioms Sato.waveTerm_cost
#print axioms Sato.reflected
#print axioms Sato.wave_periodic
#print axioms Sato.wave_odd
#print axioms Sato.reflection_flat
#print axioms Sato.reflect_smooth
#print axioms Sato.wave_smooth
#print axioms Sato.wave_jets
#print axioms Sato.term_point
#print axioms Sato.fifth_derivative
#print axioms Sato.wave_agrees
#print axioms Sato.periodic_fifth
#print axioms Sato.cubic_decay
#print axioms Sato.damp_sum
#print axioms Sato.cubic_nn
#print axioms Sato.cubic_total
#print axioms Sato.real_prefix
#print axioms Sato.positive_prime_bound
#print axioms Sato.prefix_elementary
#print axioms Sato.maximalTerm_nn
#print axioms Sato.prefix_dominates
#print axioms Sato.cubic_major
#print axioms Sato.term_major
#print axioms Sato.term_sum
#print axioms Sato.envelope_converges
#print axioms Sato.envelope_measurable
#print axioms Sato.finite_envelope
#print axioms Sato.absolute_envelope
#print axioms Sato.Article.selected_spec
#print axioms Sato.Article.selected_eq
#print axioms Sato.Article.weighted_eq
#print axioms Sato.Article.ratios_eq
#print axioms Sato.Article.read_maximum
#print axioms Sato.Article.discrepancy
#print axioms Sato.Article.read_traces
#print axioms Sato.Article.read_counts
#print axioms Sato.Article.near_hasse
#print axioms Sato.Article.sign_spec
#print axioms Sato.Article.sign_eq
#print axioms Sato.Article.ends_eq
#print axioms Sato.Article.squares_eq
#print axioms Sato.Article.sublist
#print axioms Sato.Article.sign_gaps
