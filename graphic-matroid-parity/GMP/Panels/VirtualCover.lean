import GMP.Panels.VirtualInject

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}

theorem cover_first (r : ℕ) (small : r < a.positions.size)
    (e : (GMP.Shell.Layout.main a.positions m (2*k+1) r).kind ≠ 0) :
    ∃ v : h.Tile, h.slotId v = r := by
  dsimp only [GMP.Shell.Layout.main] at e
  split at e
  · exact (e rfl).elim
  · next nz =>
    split at e
    · next src =>
      let x := Names.decode n m r
      have eq : num x = r := num_decode (Nat.pos_of_ne_zero nz) (h.positions.size ▸ small)
      rw [← eq] at src
      obtain ⟨z,eq'⟩ := (h.source_iff x).mp src
      exact ⟨.inl z,(congrArg num eq').symm.trans eq⟩
    · split at e
      · next own =>
        split at e
        · next pass =>
          obtain ⟨up,parity,odd⟩ := pass
          let p : Fin m := ⟨r/2,by omega⟩
          have eq : num (.inl (p,false) : Node n m) = r := by
            change 2*(r/2)+1 = _
            omega
          rw [← eq] at own odd
          let q : h.Loose := ⟨p,(h.external false).mp own⟩
          exact ⟨.inr ⟨.inr q,1,none,⟨odd,Nat.zero_lt_one,le_rfl⟩,trivial⟩,eq⟩
        exact (e rfl).elim
      · next own =>
        split at e
        · next pass =>
          obtain ⟨scan,pos,odd⟩ := pass
          obtain ⟨i,_,hi,_,_,eq,_⟩ := h.owner_scan r small scan own
          let J : h.Peak := ⟨i,h.peak_iff.mpr hi⟩
          obtain ⟨x,key,rx⟩ := h.scan_at (J := J) small scan eq
          rw [eq] at odd
          exact ⟨.inr ⟨.inl J,_,some x,⟨odd,Nat.pos_of_ne_zero pos,h.scan_bound key⟩,key⟩,
            rx.symm⟩
        exact (e rfl).elim

theorem depth_owner {H u : ℕ} (lim : u ≤ a.positions.size) (nz : H ≠ 0)
    (pos : 0 < GMP.Shell.Layout.depth a.positions (2*k+1) H u) :
    ∃ J : h.Peak, H = h.topID J := by
  induction u with
  | zero => rw [GMP.Shell.Layout.depth] at pos; omega
  | succ u ih =>
    rw [GMP.Shell.Layout.depth] at pos
    split at pos
    · next hit =>
      obtain ⟨i,_,hi,_,_,eq,_⟩ := h.owner_scan u lim hit.2 (hit.1 ▸ nz)
      exact ⟨⟨i,h.peak_iff.mpr hi⟩,hit.1.symm.trans eq⟩
    exact ih (by omega) pos

theorem slot_cover {r : ℕ} (small : r < h.rawSlots.size)
    (e : (readAt h.rawSlots r).kind ≠ 0) : ∃ v : h.Tile, h.slotId v = r := by
  by_cases le : r < a.positions.size
  · rw [h.prepared.physical.primary _ le] at e
    exact h.cover_first _ le e
  obtain ⟨H,hH,j,hj,up,rfl⟩ := h.prepared.physical.cover _ (Nat.le_of_not_gt le) small
  rw [h.prepared.physical.zero _ hH _ hj up,GMP.Shell.Layout.extra] at e
  split at e
  · next pass =>
    obtain ⟨nz,top,odd⟩ := pass
    obtain ⟨J,rfl⟩ := h.depth_owner le_rfl nz (hj.trans_le top)
    exact ⟨.inr ⟨.inl J,j,none,⟨odd,hj,top⟩,trivial⟩,rfl⟩
  exact (e rfl).elim

end GMP.Panels.FrozenChart

