import ISP.ThmD
import ISP.Matrices
import ISP.Dichotomy
import ISP.Graph
import ISP.Jordan
import ISP.Sec67
import ISP.PropV
import ISP.AddTop
import ISP.Disjoint
import ISP.Pentagon
import ISP.HotelDouglas
import ISP.HotelBands
import ISP.HotelSecular
import ISP.HotelAssembly
import ISP.ThmAB
import ISP.NecA
import ISP.NecFull
import ISP.CorNec
import ISP.CorNecE
import ISP.SpecSep
import ISP.Products
import ISP.ProductsAttain

/-!
# The formalized results, assembled

Lemma 2.1 and Theorem C are in `ISP/ThmD.lean`, Proposition 2.2 in `ISP/Mat*.lean`; Proposition 2.3
and Corollary 2.4 (`ISP/Dichotomy.lean`) are proved there from Lemma 2.1 and Proposition 2.2.
Lemma 4.1 is in `ISP/Graph.lean`, Proposition 4.3 in `ISP/Jordan*.lean`, and Theorem 6.2 and
Propositions 7.1, 7.2 in `ISP/Sec67.lean`. Proposition 5.1 is in `ISP/PropV.lean`, Proposition 5.2
in `ISP/AddTop*.lean`, Lemma 6.5 in `ISP/Disjoint*.lean`,
Theorem 6.7 (general form) in `ISP/Pentagon*.lean`. Lemma 6.3 is assembled below from the auxiliary
facts of `ISP/Spec5.lean`, proved in `ISP/HotelDouglas.lean`, `ISP/HotelBands.lean`, `ISP/HotelSecular*.lean` and
`ISP/HotelForm.lean`, `ISP/HotelAssembly.lean`; Theorem A (first part) and Theorem B for an operator with the
properties of §3 are in `ISP/ThmAB.lean`, and Theorem B is assembled below. The results of §8 of version 2
(Theorem 8.1, Corollary 8.2, the necessity part of Theorem 8.4, and Theorem E of its introduction) are in `ISP/NecA.lean`, `ISP/NecB.lean`,
`ISP/NecFull.lean`, `ISP/CorNecAux.lean`, `ISP/CorNec.lean`, `ISP/CorNecEAux.lean` and `ISP/CorNecE.lean`, and are
assembled below. Corollary 4.5 (general form) and the second part of Theorem A are in `ISP/SpecSep*.lean`,
`ISP/Products*.lean` and `ISP/ProductsAttain.lean`, and are assembled below.
-/

namespace ISP

universe u

/-- **Proposition 2.3** (dichotomy). -/
theorem prop_dichotomy : stmt_prop_dichotomy.{u} :=
  prop_dichotomy_of lem_gaps_a lem_gaps_b prop_matrices

/-- **Corollary 2.4**. -/
theorem cor_needtransitive : stmt_cor_needtransitive.{u} :=
  cor_needtransitive_of lem_gaps_a lem_gaps_b prop_matrices

/-- **Lemma 6.3** (a Hilbert hotel for operator ranges). -/
theorem lem_hotel : stmt_lem_hotel.{u} :=
  hotel_assembly douglas bands secular

/-- **Theorem B** (the pentagon) for an operator on `ℓ²` with the properties of §3 (`PropsA5S`). -/
theorem thmB : stmt_thmB :=
  thmB_of_hotel lem_hotel.{0}

/-- **Theorem 8.1** (version 2): one-dimensional gaps. -/
theorem thm_nec : stmt_thm_nec.{u} :=
  thm_nec_of thm_nec_a (thm_nec_b_of_a thm_nec_a)

/-- **Corollary 8.2** (a)–(d) (version 2). -/
theorem cor_nec_abcd : stmt_cor_nec_abcd.{u} :=
  cor_nec_abcd_of thm_nec

/-- **Corollary 8.2**(e) (version 2). -/
theorem cor_nec_e : stmt_cor_nec_e.{u} :=
  cor_nec_e_of thm_nec

/-- **Corollary 8.2**, last sentence (version 2). -/
theorem cor_nec_qn : stmt_cor_nec_qn.{u} :=
  cor_nec_qn_of thm_nec

/-- **Theorem E** (one-dimensional gaps; version 2). -/
theorem thmE : stmt_thmE.{u} :=
  thmE_of thm_nec

/-- **Theorem 8.4** (version 2; Theorem D), necessity. -/
theorem thmD_nec : stmt_thmD_nec :=
  thmD_nec_of thm_nec.{0}

/-- **Corollary 4.5**, general form. -/
theorem cor_products_gen : stmt_cor_products_gen.{u} :=
  cor_products_gen_of (cor_products_lat_of spec_sep)

/-- **Theorem A**, second part, for a quasinilpotent operator with the properties of §3. -/
theorem thmA_second : stmt_thmA_second :=
  thmA_second_of cor_products_gen.{0}

end ISP
