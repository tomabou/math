import GMP.Stable.Order
import GMP.Stable.Hits

namespace GMP.Reduction.ArrayCode.Exact

open Cost

variable {n m : ℕ} (G : Instance (Fin n) (Fin m))

theorem flag_price {ps : List (Fin m)} {ids : Array ℕ}
    (hs : ps.Pairwise (Earlier (digits G))) (perm : ps.Perm (List.finRange m))
    (ids_eq : ids.toList = ps.map Fin.val) :
    (flagLabels (encode G) ids).2 = 5 + 109*m + 3*G.retained.card := by
  have len := perm.length_eq.trans List.length_finRange
  have sz : ids.size = m := by rw [← Array.length_toList,ids_eq,List.length_map,len]
  have test (i) (hi : i < ps.length) :
      (survivor (encode G).2 ids i).1 = true ↔ ps[i] ∈ G.retained := by
    rw [survivor_eq G ids_eq hi]
    exact decide_eq_true_iff.trans (retained_iff G hs perm hi)
  have price (i) (hi : i < m) : (survivor (encode G).2 ids i).2 = 103 := by
    rw [survivor_eq G ids_eq (show i < ps.length by omega)]
  simp only [flagLabels,Cost.bind,size,sz]
  rw [mark_cost _ _ _ _ _ price,hits_perm perm test]
  omega

theorem labels_price :
    (labels (encode G)).2 = 77 + 44*n + 460*m + 3*G.retained.card := by
  have h := flag_price G (sort_order G (List.pairwise_lt_finRange m))
    (sort_perm G _) (order_spec G).1
  rw [labels,Cost.bind_cost,order_price,h]
  omega

theorem vertices_price {bits : Array ℕ} (h : Represents G.retained bits) :
    (vertices (encode G) bits).2 = 5 + 3*n + 32*m + 12*G.retained.card := by
  simp only [vertices,Cost.bind,size,show (encode G).1 = n from rfl,encode_size]
  rw [mark_cost _ _ _ _ 5 (fun _ _ => rfl),slots,hits_marked h]
  omega

theorem flags_price :
    (flags (encode G)).2 = 83 + 47*n + 492*m + 15*G.retained.card := by
  simp only [flags,together,Cost.bind,keep,labels_price,vertices_price G (labels_spec G).1]
  omega

theorem numbered_price {bits : Cells}
    (hl : Represents G.retained bits.1) (hv : Represents G.active bits.2) :
    (numbered bits).2 =
      15 + 12*m + 12*n + 6*G.retained.card + 6*G.active.card := by
  simp only [numbered,together,keep,Cost.bind,number_cost,hl.size,hv.size,
    hits_marked hl,hits_marked hv]
  omega

theorem layout_price :
    (layout (encode G)).2 =
      99 + 59*n + 504*m + 21*G.retained.card + 6*G.active.card := by
  obtain ⟨hl,hv,_⟩ := flags_spec G
  rw [layout,Cost.bind_cost,flags_price,numbered_price G hl hv]
  omega

theorem write_price {d : Tables} (hl : Indexed G.retained d.1) :
    (writeGraph (encode G) d).2 = 6 + 80*G.retained.card := by
  simp only [writeGraph,Cost.bind,Cost.mul,ret,hl.card]
  rw [tab_cost _ _ 13 (fun _ => rfl)]
  omega

/-- The exact cost of the complete simplification, including labels,
both numberings and the four rewritten endpoint cells per retained pair. -/
theorem compress_price :
    (compress (encode G)).2 =
      106 + 59*n + 504*m + 101*G.retained.card + 6*G.active.card := by
  rw [compress,Cost.bind_cost,layout_price,write_price G (layout_spec G).1]
  omega

end GMP.Reduction.ArrayCode.Exact
