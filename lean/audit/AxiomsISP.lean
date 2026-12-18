import ISP.Main
/-! `#print axioms` for the stated results (expected: propext, Classical.choice, Quot.sound). -/
#print axioms ISP.lem_gaps_a
#print axioms ISP.lem_gaps_b
#print axioms ISP.thmD
#print axioms ISP.thmD_fin
#print axioms ISP.prop_matrices
#print axioms ISP.prop_dichotomy
#print axioms ISP.cor_needtransitive
#print axioms ISP.lem_graph
#print axioms ISP.prop_jordan
#print axioms ISP.thm_visibility
#print axioms ISP.prop_split
#print axioms ISP.prop_certificate
#print axioms ISP.prop_V
#print axioms ISP.prop_addtop_a
#print axioms ISP.prop_addtop_b
#print axioms ISP.lem_disjoint
#print axioms ISP.thm_pentagon
#print axioms ISP.lem_hotel
#print axioms ISP.thmA_first
#print axioms ISP.thmB
#print axioms ISP.thm_nec
#print axioms ISP.cor_nec_abcd
#print axioms ISP.cor_nec_e
#print axioms ISP.cor_nec_qn
#print axioms ISP.thmE
#print axioms ISP.thmD_nec
#print axioms ISP.cor_products_gen
#print axioms ISP.thmA_second
universe w
example : ISP.stmt_thmD.{w} := ISP.thmD.{w}
example : ISP.stmt_thmD_fin.{w} := ISP.thmD_fin.{w}
example : ISP.stmt_prop_matrices.{w} := ISP.prop_matrices.{w}
example : ISP.stmt_prop_dichotomy.{w} := ISP.prop_dichotomy.{w}
example : ISP.stmt_cor_needtransitive.{w} := ISP.cor_needtransitive.{w}
example : ISP.stmt_lem_gaps_a.{w} := ISP.lem_gaps_a.{w}
example : ISP.stmt_lem_gaps_b.{w} := ISP.lem_gaps_b.{w}
example : ISP.stmt_lem_graph.{w} := ISP.lem_graph.{w}
example : ISP.stmt_prop_jordan.{w} := ISP.prop_jordan.{w}
example : ISP.stmt_thm_visibility.{w} := ISP.thm_visibility.{w}
example : ISP.stmt_prop_split.{w} := ISP.prop_split.{w}
example : ISP.stmt_prop_certificate.{w} := ISP.prop_certificate.{w}
example : ISP.stmt_prop_V.{w} := ISP.prop_V.{w}
example : ISP.stmt_prop_addtop_a.{w} := ISP.prop_addtop_a.{w}
example : ISP.stmt_prop_addtop_b.{w} := ISP.prop_addtop_b.{w}
example : ISP.stmt_lem_disjoint.{w} := ISP.lem_disjoint.{w}
example : ISP.stmt_thm_pentagon.{w} := ISP.thm_pentagon.{w}
example : ISP.stmt_lem_hotel.{w} := ISP.lem_hotel.{w}
example : ISP.stmt_thmA_first := ISP.thmA_first
example : ISP.stmt_thmB := ISP.thmB
example : ISP.stmt_thm_nec.{w} := ISP.thm_nec.{w}
example : ISP.stmt_cor_nec_abcd.{w} := ISP.cor_nec_abcd.{w}
example : ISP.stmt_cor_nec_e.{w} := ISP.cor_nec_e.{w}
example : ISP.stmt_cor_nec_qn.{w} := ISP.cor_nec_qn.{w}
example : ISP.stmt_thmE.{w} := ISP.thmE.{w}
example : ISP.stmt_thmD_nec := ISP.thmD_nec
example : ISP.stmt_cor_products_gen.{w} := ISP.cor_products_gen.{w}
example : ISP.stmt_thmA_second := ISP.thmA_second
