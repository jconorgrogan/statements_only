module

import Zetacheck.AbsoluteShtuka

/-! The whitelist applies transitively to every declaration in the structural module,
including generated declarations. The explicit reports below identify the public results. -/

open Lean in
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Zetacheck.AbsoluteShtuka
    | throwError "Missing structural module"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in env.header.moduleData[idx.toNat]!.constNames do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on unapproved axiom {ax}"

#print axioms AlpogeRecon.FrobeniusLifts
#print axioms AlpogeRecon.HasseSchmidt
#print axioms AlpogeRecon.Clears
#print axioms AlpogeRecon.derivedDen
#print axioms AlpogeRecon.derivedDen_clears
#print axioms AlpogeRecon.derivedDen_pos
#print axioms AlpogeRecon.derivedDen_min
#print axioms AlpogeRecon.gramMetric
#print axioms AlpogeRecon.AbsoluteShtuka
#print axioms AlpogeRecon.stepanov_count
#print axioms AlpogeRecon.product_formula_slope
#print axioms AlpogeRecon.det_slope_inequality
#print axioms AlpogeRecon.det_slope_inequality_log
#print axioms AlpogeRecon.IsRealFiltration
#print axioms AlpogeRecon.adicFiltration
#print axioms AlpogeRecon.instAdicRealFiltration
#print axioms AlpogeRecon.gaussFiltration
#print axioms AlpogeRecon.flowRescale
#print axioms AlpogeRecon.flowRescale_isRealFiltration
#print axioms AlpogeRecon.flowRescale_comp
#print axioms AlpogeRecon.flowRescale_one
#print axioms AlpogeRecon.log_prod_nat
#print axioms AlpogeRecon.twisted_product_formula_comparison
#print axioms AlpogeRecon.eq_zero_of_negative_budget
#print axioms AlpogeRecon.sub_pow_card_mem
#print axioms AlpogeRecon.natCast_dvd_of_map_zmod
#print axioms AlpogeRecon.poly_frob_lift
#print axioms AlpogeRecon.prime_dvd_choose_of_dvd
#print axioms AlpogeRecon.poly_frob_const
#print axioms AlpogeRecon.polyLifts
#print axioms AlpogeRecon.polyHS
#print axioms AlpogeRecon.polyHS_D_one_X
#print axioms AlpogeRecon.polySize
#print axioms AlpogeRecon.polySize_eq
#print axioms AlpogeRecon.binom_term_le
#print axioms AlpogeRecon.polySize_cauchy
#print axioms AlpogeRecon.fixedBy
#print axioms AlpogeRecon.stab
#print axioms AlpogeRecon.mem_fixedBy_iff
#print axioms AlpogeRecon.fixedBy_sup
#print axioms AlpogeRecon.fixedBy_antitone
#print axioms AlpogeRecon.quotient_exponent_nonneg
#print axioms AlpogeRecon.compositum_exponent_nonneg
#print axioms AlpogeRecon.gram_change_log
#print axioms AlpogeRecon.quotient_gram_slope
#print axioms AlpogeRecon.negGram_not_posDef
#print axioms AlpogeRecon.mulPrime_index
#print axioms AlpogeRecon.mulPrime_index_ne_one
#print axioms AlpogeRecon.integralOrder
#print axioms AlpogeRecon.two_mul_mem_integralOrder
#print axioms AlpogeRecon.cubic_mem_integralOrder
#print axioms AlpogeRecon.cubic_jet_not_mem
#print axioms AlpogeRecon.integralOrder_clears
#print axioms AlpogeRecon.integralOrder_den_one
#print axioms AlpogeRecon.pIntegral
#print axioms AlpogeRecon.padicNorm_det_le_one
#print axioms AlpogeRecon.AbsoluteShtuka.legIndex
#print axioms AlpogeRecon.AbsoluteShtuka.metric
#print axioms AlpogeRecon.AbsoluteShtuka.herm
#print axioms AlpogeRecon.AbsoluteShtuka.den
#print axioms AlpogeRecon.AbsoluteShtuka.den_clears
#print axioms AlpogeRecon.AbsoluteShtuka.den_pos
#print axioms AlpogeRecon.AbsoluteShtuka.den_min
#print axioms AlpogeRecon.AbsoluteShtuka.vol
#print axioms AlpogeRecon.AbsoluteShtuka.vol_eq
#print axioms AlpogeRecon.AbsoluteShtuka.vol_one
#print axioms AlpogeRecon.AbsoluteShtuka.G_det_ne_zero
#print axioms AlpogeRecon.AbsoluteShtuka.vol_ratio
#print axioms AlpogeRecon.AbsoluteShtuka.mem_legs_iff_legIndex
#print axioms AlpogeRecon.AbsoluteShtuka.local_carrying
#print axioms AlpogeRecon.AbsoluteShtuka.local_vol_ratio
#print axioms AlpogeRecon.AbsoluteShtuka.frob_det_ne_zero
#print axioms AlpogeRecon.AbsoluteShtuka.range_index_eq
#print axioms AlpogeRecon.AbsoluteShtuka.legIndex_eq_natAbs_det
#print axioms AlpogeRecon.AbsoluteShtuka.legIndex_pos
#print axioms AlpogeRecon.AbsoluteShtuka.padicNorm_natAbs
#print axioms AlpogeRecon.AbsoluteShtuka.padicNorm_pow
#print axioms AlpogeRecon.AbsoluteShtuka.padicNorm_frob_det
#print axioms AlpogeRecon.AbsoluteShtuka.gram_posDef
#print axioms AlpogeRecon.AbsoluteShtuka.herm_pos_def
#print axioms AlpogeRecon.AbsoluteShtuka.frob_fermat
#print axioms AlpogeRecon.AbsoluteShtuka.frob_gram_slope
#print axioms AlpogeRecon.AbsoluteShtuka.frob_isUnit_off_legs
#print axioms AlpogeRecon.AbsoluteShtuka.expandedSection
#print axioms AlpogeRecon.AbsoluteShtuka.expandedSection_injective
#print axioms AlpogeRecon.AbsoluteShtuka.jetMatrix
#print axioms AlpogeRecon.AbsoluteShtuka.jetMatrix_entry_le
#print axioms AlpogeRecon.AbsoluteShtuka.jetMatrix_entry_growth
#print axioms AlpogeRecon.AbsoluteShtuka.jetMatrix_dvd_det_of_frob
#print axioms AlpogeRecon.AbsoluteShtuka.jetMatrix_dvd_det_off_legs
#print axioms AlpogeRecon.shtuka_jet_slope_comparison
#print axioms AlpogeRecon.RatHeightLe
#print axioms AlpogeRecon.log_nat_factorization
#print axioms AlpogeRecon.rational_product_formula
#print axioms AlpogeRecon.shtuka_twist_slope_comparison
#print axioms AlpogeRecon.leg_cost_le_of_local_dvd
#print axioms AlpogeRecon.short_columns_sandwich
#print axioms AlpogeRecon.LegTwist
#print axioms AlpogeRecon.instOneLegTwist
#print axioms AlpogeRecon.LegTwist.isDiv
#print axioms AlpogeRecon.LegTwist.div
#print axioms AlpogeRecon.LegTwist.one_isDiv
#print axioms AlpogeRecon.LegTwist.div_isDiv
#print axioms AlpogeRecon.polySize_add
#print axioms AlpogeRecon.polySize_zsmul
#print axioms AlpogeRecon.polySize_eval_zero_le
#print axioms AlpogeRecon.polynomialOrderShtuka
#print axioms AlpogeRecon.polyFlowShtuka
#print axioms AlpogeRecon.instNonemptyAbsoluteShtukaOne
#print axioms AlpogeRecon.polyFlow_legs
#print axioms AlpogeRecon.polyFlow_legIndex
#print axioms AlpogeRecon.polyFlow_den
#print axioms AlpogeRecon.polySize_eval_one_le
#print axioms AlpogeRecon.polyFlow_jet_det_two
#print axioms AlpogeRecon.polyFlow_jet_slope_two
#print axioms AlpogeRecon.polyFlow_jet_X
#print axioms AlpogeRecon.integralOrderShtuka
#print axioms AlpogeRecon.integralOrderShtuka_den_one
#print axioms AlpogeRecon.onePrimeLegShtuka
#print axioms AlpogeRecon.onePrimeLeg_legIndex
#print axioms AlpogeRecon.onePrimeLeg_legs
#print axioms AlpogeRecon.onePrimeLeg_vol_ratio
#print axioms AlpogeRecon.false_leg_impossible
#print axioms AlpogeRecon.onePrimeLeg_height
#print axioms AlpogeRecon.onePrimeLeg_tight
#print axioms AlpogeRecon.ZetaPackage
#print axioms AlpogeRecon.DiophPackage
#print axioms AlpogeRecon.ConjecturalBridges
#print axioms AlpogeRecon.zetaPackage_of_bridges
#print axioms AlpogeRecon.diophPackage_of_bridges
