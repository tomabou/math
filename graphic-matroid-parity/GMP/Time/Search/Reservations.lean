import GMP.Time.Search.Suffix

/-!
# The reservation count (JR)

Every distinct reservation maps injectively to one of three copies of
the vertex set times the set of binary ranks. This includes pending
reservations, by completing the union forest with later joins.
-/

namespace GMP.Search

open Finset Reservation

namespace LocalGraph

variable {T : MergeTree} {G : LocalGraph T} {S : Finset Reservation}
variable {e f : Reservation}

private theorem high_unique (h : G.Ledger S) (he : e ∈ S) (hf : f ∈ S)
    (hx : e.x = f.x) {d : Reservation → ℕ} (hpos : ∀ u ∈ S, 0 < d u)
    (hg : ∀ u, Previous S e u → 2*d u ≤ d e)
    (hg' : ∀ u, Previous S f u → 2*d u ≤ d f)
    (hs : Nat.log 2 (d e) = Nat.log 2 (d f)) : e = f := by
  by_contra hn
  rcases le_total e.issued f.issued with ht | ht
  · have hlt := (h.high_order he hf hx hn ht).1
    exact hs.not_lt (rank_lt (hpos e he) (hg' e ⟨he,hx,hlt⟩))
  · have hlt := (h.high_order hf he hx.symm (Ne.symm hn) ht).1
    exact hs.symm.not_lt (rank_lt (hpos f hf) (hg f ⟨hf,hx.symm,hlt⟩))

open Classical in
/-- The three charges, interpreted on the completed union tree. -/
noncomputable def ticket (S : Finset Reservation) (e : Reservation) : ℕ × ℕ × ℕ :=
  if Grows S e then (0,e.x,Nat.log 2 e.release.width)
  else if Extends S e then (1,e.x,Nat.log 2 e.suffix)
  else (2,e.y,Nat.log 2 e.suffix)

theorem Ledger.inj (h : G.Ledger S) : Set.InjOn (ticket S) ↑S := by
  intro e he f hf eq
  change e ∈ S at he
  change f ∈ S at hf
  by_cases hew : Grows S e
  · by_cases hfw : Grows S f
    · simp only [ticket,hew,hfw,ite_true,Prod.mk.injEq,true_and] at eq
      exact high_unique h he hf eq.1 (d := fun v => v.release.width)
        (fun u hu => (h.issued u hu).sizes.1) hew hfw eq.2
    · by_cases hfs : Extends S f <;> simp [ticket,hew,hfw,hfs] at eq
  · by_cases hes : Extends S e
    · by_cases hfw : Grows S f
      · simp [ticket,hew,hes,hfw] at eq
      · by_cases hfs : Extends S f
        · simp only [ticket,hew,hes,hfw,hfs,ite_true,ite_false,Prod.mk.injEq,true_and] at eq
          exact high_unique h he hf eq.1 (d := suffix)
            (fun u hu => (h.issued u hu).suffix_pos) hes hfs eq.2
        · simp [ticket,hew,hes,hfw,hfs] at eq
    · by_cases hfw : Grows S f
      · simp [ticket,hew,hes,hfw] at eq
      · by_cases hfs : Extends S f
        · simp [ticket,hew,hes,hfw,hfs] at eq
        · simp only [ticket,hew,hes,hfw,hfs,ite_false,Prod.mk.injEq,true_and] at eq
          exact h.low_unique he hf eq.1 (h.remaining hew hes) (h.remaining hfw hfs) eq.2

theorem Ledger.maps (h : G.Ledger S) : Set.MapsTo (ticket S) ↑S
    ↑(range 3 ×ˢ (range T.count ×ˢ range (Nat.log 2 T.count + 1))) := by
  intro e he
  have hi := h.issued e he
  obtain ⟨_,hw,hx,hy⟩ := hi.sizes
  have hw' := Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) hw)
  have hs : Nat.log 2 e.suffix < Nat.log 2 T.count + 1 :=
    Nat.lt_succ_of_le (Nat.log_mono_right (hi.cross.1.tail_le.trans hw))
  unfold ticket
  split_ifs <;> simp only [mem_coe, mem_product, mem_range] <;> omega

/-- JR. The bound is independent of the order of high keys and of which
unions were performed. Only the two-pointer issuance rule is required. -/
theorem Ledger.reservation_bound (h : G.Ledger S) :
    S.card ≤ 3 * (T.count * (Nat.log 2 T.count + 1)) := by
  have hle := Finset.card_le_card_of_injOn (ticket S) h.maps h.inj
  simpa only [card_product, card_range] using hle

end LocalGraph

end GMP.Search
