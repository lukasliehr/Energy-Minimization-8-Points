import ThomsonNegative.Certificate.Bridges.All2

noncomputable section
namespace ThomsonNegative.Certificate.Bridges
open ThomsonNegative.Structure
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false
def rawEntry_5_00_00 : SparseEntry := [(0,3),(1,30),(2,-20),(3,-5),(4,-180),(5,300),(6,-120),(7,-100),(8,340),(9,20),(10,10),(11,-690),(12,510),(13,210),(14,-450),(15,96),(16,-300),(17,-40),(18,990),(19,30),(20,-510),(21,30),(22,-10),(23,-600),(24,540),(26,300),(31,-220),(32,130),(33,-240),(34,-120),(35,-140),(36,20),(37,100),(38,40),(39,-40),(40,5),(41,450),(42,150),(43,-450),(53,-45),(54,-4),(55,20),(56,70),(57,30),(58,-25),(59,-100),(60,-25),(61,50),(62,60),(63,-35),(64,-10),(65,10),(66,-1)]
theorem rawEntry_5_00_00_data : ∀r : Fin 102, RawData.coefficient 5 r.val 0 0=sparseCoefficient rawEntry_5_00_00 r := by decide +kernel
theorem rawEntry_5_00_00_coordinates : sparsePolynomial 3 rawEntry_5_00_00=termsCoordinates 0 0 qTerms5 := by
  norm_num only [qTerms5,termsCoordinates,termCoordinates,orbitCoordinates]
  simp only [← powerTable00_eq,← powerTable01_eq,← powerTable02_eq,← powerTable03_eq,← powerTable04_eq,← powerTable05_eq,← powerTable06_eq,← powerTable07_eq,← powerTable08_eq,← powerTable09_eq,← powerTable10_eq,← powerTable11_eq,← powerTable12_eq]
  apply MvPolynomial.funext
  intro x
  simp only [rawEntry_5_00_00, Fin.isValue, Int.reduceNeg, sparsePolynomial, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, coordinateMonomial, pow_zero, mul_one, pow_one, one_mul, Int.cast_one, one_div, add_zero, zero_add, map_add, MvPolynomial.eval_C, map_mul, MvPolynomial.eval_X, map_pow, MvPolynomial.C_neg, MvPolynomial.C_1, MvPolynomial.C_0, neg_mul, neg_add_rev, neg_sub, map_neg, map_sub, Int.cast_zero, zero_mul, mul_zero, map_zero, map_one, neg_neg, sub_zero, zero_sub, neg_zero, fullTag_000, fullTag_001, fullTag_002, fullTag_003, fullTag_004, fullTag_005, fullTag_006, fullTag_007, fullTag_008, fullTag_009, fullTag_010, fullTag_011, fullTag_012, fullTag_013, fullTag_014, fullTag_015, fullTag_016, fullTag_017, fullTag_018, fullTag_019, fullTag_020, fullTag_021, fullTag_022, fullTag_023, fullTag_024, fullTag_025, fullTag_026, fullTag_027, fullTag_028, fullTag_029, fullTag_030, fullTag_031, fullTag_032, fullTag_033, fullTag_034, fullTag_035, fullTag_036, fullTag_037, fullTag_038, fullTag_039, fullTag_040, fullTag_041, fullTag_042, fullTag_043, fullTag_044, fullTag_045, fullTag_046, fullTag_047, fullTag_048, fullTag_049, fullTag_050, fullTag_051, fullTag_052, fullTag_053, fullTag_054, fullTag_055, fullTag_056, fullTag_057, fullTag_058, fullTag_059, fullTag_060, fullTag_061, fullTag_062, fullTag_063, fullTag_064, fullTag_065, fullTag_066, fullTag_067, fullTag_068, fullTag_069, fullTag_070, fullTag_071, fullTag_072, fullTag_073, fullTag_074, fullTag_075, fullTag_076, fullTag_077, fullTag_078, fullTag_079, fullTag_080, fullTag_081, fullTag_082, fullTag_083, fullTag_084, fullTag_085, fullTag_086, fullTag_087, fullTag_088, fullTag_089, fullTag_090, fullTag_091, fullTag_092, fullTag_093, fullTag_094, fullTag_095, fullTag_096, fullTag_097, fullTag_098, fullTag_099, fullTag_100, fullTag_101, powerTable00, powerTable01, powerTable02, powerTable03, powerTable04, powerTable05, powerTable06, powerTable07, powerTable08, powerTable09, powerTable10, powerTable11, powerTable12]
  ring
theorem rawEntry_5_00_00_physical : invariantSubst (rawCoordinate 5 0 0)=kernelRPolynomial 5 0 0 := by
  rw [rawCoordinate_sparse 5 0 0 rawEntry_5_00_00 rawEntry_5_00_00_data]
  change invariantSubst (sparsePolynomial 3 rawEntry_5_00_00)=_
  rw [rawEntry_5_00_00_coordinates]
  simpa using (rawMoment_from_terms 5 0 0 qTerms5 qTerms5_eq)
def rawEntry_5_00_01 : SparseEntry := [(1,1),(2,30),(4,30),(6,-5),(7,180),(8,30),(9,-90),(11,430),(12,-10),(13,-40),(14,-20),(15,10),(16,441),(17,246),(18,-69),(19,-252),(20,-33),(21,63),(23,830),(24,155),(25,40),(26,-435),(27,-80),(28,-25),(29,55),(30,-10),(31,1440),(33,-300),(34,-450),(36,150),(41,825),(42,-105),(43,-105),(44,105),(45,120),(46,-60),(47,-180),(48,-135),(49,135),(50,45),(51,-45),(52,5),(53,-75),(55,375),(56,75),(57,-225),(67,23),(68,-8),(69,-93),(70,8),(71,-1),(72,125),(73,95),(74,-55),(75,-165),(76,-33),(77,77),(78,77),(79,-44),(80,-11),(81,11),(82,-1)]
theorem rawEntry_5_00_01_data : ∀r : Fin 102, RawData.coefficient 5 r.val 0 1=sparseCoefficient rawEntry_5_00_01 r := by decide +kernel
theorem rawEntry_5_00_01_coordinates : sparsePolynomial 3 rawEntry_5_00_01=termsCoordinates 0 1 qTerms5 := by
  norm_num only [qTerms5,termsCoordinates,termCoordinates,orbitCoordinates]
  simp only [← powerTable00_eq,← powerTable01_eq,← powerTable02_eq,← powerTable03_eq,← powerTable04_eq,← powerTable05_eq,← powerTable06_eq,← powerTable07_eq,← powerTable08_eq,← powerTable09_eq,← powerTable10_eq,← powerTable11_eq,← powerTable12_eq]
  apply MvPolynomial.funext
  intro x
  simp only [rawEntry_5_00_01, Fin.isValue, Int.reduceNeg, sparsePolynomial, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, coordinateMonomial, pow_zero, mul_one, pow_one, one_mul, Int.cast_one, one_div, add_zero, zero_add, map_add, MvPolynomial.eval_C, map_mul, MvPolynomial.eval_X, map_pow, MvPolynomial.C_neg, MvPolynomial.C_1, MvPolynomial.C_0, neg_mul, neg_add_rev, neg_sub, map_neg, map_sub, Int.cast_zero, zero_mul, mul_zero, map_zero, map_one, neg_neg, sub_zero, zero_sub, neg_zero, fullTag_000, fullTag_001, fullTag_002, fullTag_003, fullTag_004, fullTag_005, fullTag_006, fullTag_007, fullTag_008, fullTag_009, fullTag_010, fullTag_011, fullTag_012, fullTag_013, fullTag_014, fullTag_015, fullTag_016, fullTag_017, fullTag_018, fullTag_019, fullTag_020, fullTag_021, fullTag_022, fullTag_023, fullTag_024, fullTag_025, fullTag_026, fullTag_027, fullTag_028, fullTag_029, fullTag_030, fullTag_031, fullTag_032, fullTag_033, fullTag_034, fullTag_035, fullTag_036, fullTag_037, fullTag_038, fullTag_039, fullTag_040, fullTag_041, fullTag_042, fullTag_043, fullTag_044, fullTag_045, fullTag_046, fullTag_047, fullTag_048, fullTag_049, fullTag_050, fullTag_051, fullTag_052, fullTag_053, fullTag_054, fullTag_055, fullTag_056, fullTag_057, fullTag_058, fullTag_059, fullTag_060, fullTag_061, fullTag_062, fullTag_063, fullTag_064, fullTag_065, fullTag_066, fullTag_067, fullTag_068, fullTag_069, fullTag_070, fullTag_071, fullTag_072, fullTag_073, fullTag_074, fullTag_075, fullTag_076, fullTag_077, fullTag_078, fullTag_079, fullTag_080, fullTag_081, fullTag_082, fullTag_083, fullTag_084, fullTag_085, fullTag_086, fullTag_087, fullTag_088, fullTag_089, fullTag_090, fullTag_091, fullTag_092, fullTag_093, fullTag_094, fullTag_095, fullTag_096, fullTag_097, fullTag_098, fullTag_099, fullTag_100, fullTag_101, powerTable00, powerTable01, powerTable02, powerTable03, powerTable04, powerTable05, powerTable06, powerTable07, powerTable08, powerTable09, powerTable10, powerTable11, powerTable12]
  ring
theorem rawEntry_5_00_01_physical : invariantSubst (rawCoordinate 5 0 1)=kernelRPolynomial 5 0 1 := by
  rw [rawCoordinate_sparse 5 0 1 rawEntry_5_00_01 rawEntry_5_00_01_data]
  change invariantSubst (sparsePolynomial 3 rawEntry_5_00_01)=_
  rw [rawEntry_5_00_01_coordinates]
  simpa using (rawMoment_from_terms 5 0 1 qTerms5 qTerms5_eq)
theorem rawEntry_5_01_00_data : ∀r : Fin 102, RawData.coefficient 5 r.val 1 0=sparseCoefficient rawEntry_5_00_01 r := by decide +kernel
theorem rawEntry_5_01_00_physical : invariantSubst (rawCoordinate 5 1 0)=kernelRPolynomial 5 1 0 := by
  have hh : rawCoordinate 5 1 0=rawCoordinate 5 0 1 := by
    rw [rawCoordinate_sparse 5 1 0 rawEntry_5_00_01 rawEntry_5_01_00_data,rawCoordinate_sparse 5 0 1 rawEntry_5_00_01 rawEntry_5_00_01_data]
  rw [hh,rawEntry_5_00_01_physical]
  exact kernelRPolynomial_index_symm 5 0 1
def rawEntry_5_01_01 : SparseEntry := [(2,-2),(3,1),(4,90),(7,-40),(8,40),(9,20),(10,-5),(11,480),(13,-240),(16,930),(17,-140),(18,120),(19,150),(20,-60),(21,-60),(22,10),(23,312),(24,624),(26,-624),(28,156),(31,2420),(32,-80),(33,-240),(34,-1050),(35,280),(36,80),(37,-230),(38,-20),(39,80),(40,-10),(41,1620),(42,-600),(43,1200),(45,300),(46,-600),(53,15),(54,110),(55,1130),(56,-680),(57,-300),(58,65),(59,740),(60,5),(61,-250),(62,-300),(63,175),(64,50),(65,-50),(66,5),(67,600),(68,150),(69,-600),(71,300),(83,-21),(84,-12),(85,-8),(86,120),(87,-24),(88,-234),(89,36),(90,-28),(91,240),(92,180),(93,-105),(94,-252),(95,-42),(96,112),(97,96),(98,-54),(99,-12),(100,12),(101,-1)]
theorem rawEntry_5_01_01_data : ∀r : Fin 102, RawData.coefficient 5 r.val 1 1=sparseCoefficient rawEntry_5_01_01 r := by decide +kernel
theorem rawEntry_5_01_01_coordinates : sparsePolynomial 3 rawEntry_5_01_01=termsCoordinates 1 1 qTerms5 := by
  norm_num only [qTerms5,termsCoordinates,termCoordinates,orbitCoordinates]
  simp only [← powerTable00_eq,← powerTable01_eq,← powerTable02_eq,← powerTable03_eq,← powerTable04_eq,← powerTable05_eq,← powerTable06_eq,← powerTable07_eq,← powerTable08_eq,← powerTable09_eq,← powerTable10_eq,← powerTable11_eq,← powerTable12_eq]
  apply MvPolynomial.funext
  intro x
  simp only [rawEntry_5_01_01, Fin.isValue, Int.reduceNeg, sparsePolynomial, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, coordinateMonomial, pow_zero, mul_one, pow_one, one_mul, Int.cast_one, one_div, add_zero, zero_add, map_add, MvPolynomial.eval_C, map_mul, MvPolynomial.eval_X, map_pow, MvPolynomial.C_neg, MvPolynomial.C_1, MvPolynomial.C_0, neg_mul, neg_add_rev, neg_sub, map_neg, map_sub, Int.cast_zero, zero_mul, mul_zero, map_zero, map_one, neg_neg, sub_zero, zero_sub, neg_zero, fullTag_000, fullTag_001, fullTag_002, fullTag_003, fullTag_004, fullTag_005, fullTag_006, fullTag_007, fullTag_008, fullTag_009, fullTag_010, fullTag_011, fullTag_012, fullTag_013, fullTag_014, fullTag_015, fullTag_016, fullTag_017, fullTag_018, fullTag_019, fullTag_020, fullTag_021, fullTag_022, fullTag_023, fullTag_024, fullTag_025, fullTag_026, fullTag_027, fullTag_028, fullTag_029, fullTag_030, fullTag_031, fullTag_032, fullTag_033, fullTag_034, fullTag_035, fullTag_036, fullTag_037, fullTag_038, fullTag_039, fullTag_040, fullTag_041, fullTag_042, fullTag_043, fullTag_044, fullTag_045, fullTag_046, fullTag_047, fullTag_048, fullTag_049, fullTag_050, fullTag_051, fullTag_052, fullTag_053, fullTag_054, fullTag_055, fullTag_056, fullTag_057, fullTag_058, fullTag_059, fullTag_060, fullTag_061, fullTag_062, fullTag_063, fullTag_064, fullTag_065, fullTag_066, fullTag_067, fullTag_068, fullTag_069, fullTag_070, fullTag_071, fullTag_072, fullTag_073, fullTag_074, fullTag_075, fullTag_076, fullTag_077, fullTag_078, fullTag_079, fullTag_080, fullTag_081, fullTag_082, fullTag_083, fullTag_084, fullTag_085, fullTag_086, fullTag_087, fullTag_088, fullTag_089, fullTag_090, fullTag_091, fullTag_092, fullTag_093, fullTag_094, fullTag_095, fullTag_096, fullTag_097, fullTag_098, fullTag_099, fullTag_100, fullTag_101, powerTable00, powerTable01, powerTable02, powerTable03, powerTable04, powerTable05, powerTable06, powerTable07, powerTable08, powerTable09, powerTable10, powerTable11, powerTable12]
  ring
theorem rawEntry_5_01_01_physical : invariantSubst (rawCoordinate 5 1 1)=kernelRPolynomial 5 1 1 := by
  rw [rawCoordinate_sparse 5 1 1 rawEntry_5_01_01 rawEntry_5_01_01_data]
  change invariantSubst (sparsePolynomial 3 rawEntry_5_01_01)=_
  rw [rawEntry_5_01_01_coordinates]
  simpa using (rawMoment_from_terms 5 1 1 qTerms5 qTerms5_eq)
end ThomsonNegative.Certificate.Bridges
