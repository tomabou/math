import GMP.Panels.VirtualPeers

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
variable {b c : Bool} {r w : Row n m}

def shellAt (J : h.Peak) (j : ℕ) (r : Row n m) :=
  ∃ q, h.copy (.inl J) j q ∧ h.loc (.inl J) j (second r) q = r ∧
    h.readyAt (.inl J) j (second r)

def unitAt (J : h.Peak) (j : ℕ) (x : Node n m) (r : Row n m) :=
  h.scanned J j x ∧ h.loc (.inl J) j (second r) (some x) = r ∧
  h.readyAt (.inl J) j (second r)

def zeroRow (J : h.Peak) (j : ℕ) := firstId (h.zeroSlot J j)

theorem zero_loc (l : h.present (.inl J) j) :
    (h.loc (.inl J) j b none).val = h.zeroRow J j + b.toNat :=
  h.loc_value l (h.copy_none _ _) _

theorem record_fields (J : h.Peak) (j : ℕ) (q : Option (Node n m)) :
    let m := h.record (.inl J) j q
    m.shell = h.topID J ∧ m.step = j ∧ m.zeroId = h.zeroRow J j := by
  cases q <;> simp only [record,h.shell_record] <;>
    exact (ordered_props _ _ _ _ _ _ _ _).2.2.2

theorem shell_info (live : h.present (.inl J) j) (e : h.copy (.inl J) j q)
    (ok : h.unpack r = some (.inr ⟨.inl J,j,q,live,e⟩)) :
    3 ≤ (h.word r).kind ∧ (h.word r).shell = h.topID J ∧ (h.word r).step = j ∧
      (h.word r).zeroId = h.zeroRow J j := by
  rw [h.word_of ok,h.record_kind]
  exact ⟨by cases q <;> simp [species],h.record_fields J j q⟩

theorem series_iff {w : Row n m} :
    w ∈ h.series g j b ↔ ∃ q, h.copy g j q ∧ h.loc g j b q = w := by
  simp only [series,List.mem_map,h.copiesAt_mem]

theorem same_loc (t : h.readyAt g j b) (e : h.copy g j q) :
    h.same (h.loc g j b q) w ↔ ∃ q', h.copy g j q' ∧ h.loc g j b q' = w := by
  rw [← h.mem_order,h.order_loc t e,h.series_iff]

theorem peer_cases (same : h.same r w) :
    r = w ∨ ∃ J j, h.shellAt J j r ∧ h.shellAt J j w ∧ second r = second w := by
  rw [← h.mem_order,order] at same
  rcases read : h.unpack r with _|z|⟨J|p,j,q,l,e⟩ <;> rw [read] at same
  · exact .inl (List.mem_singleton.mp same).symm
  · exact .inl (List.mem_singleton.mp same).symm
  · obtain ⟨q',e',rfl⟩ := h.series_iff.mp same
    refine .inr ⟨J,j,⟨q,e,h.at_loc read,h.ready read⟩,?_,(h.loc_side l e').symm⟩
    exact ⟨q',e',by rw [h.loc_side l e'],by rw [h.loc_side l e']; exact h.ready read⟩
  obtain ⟨q',e',rfl⟩ := h.series_iff.mp same
  have eq : q = q' := by cases q <;> cases q' <;> trivial
  exact .inl (eq ▸ (h.at_loc read).symm)

theorem same_level (same : h.same r w) : h.rank r = h.rank w := by
  rcases h.peer_cases same with rfl|⟨J,j,⟨q,e,eq,t⟩,⟨q',e',eq',t'⟩,_⟩
  · rfl
  exact ((congrArg h.rank eq).symm.trans (h.loc_rank t e)).trans
    ((h.loc_rank t' e').symm.trans (congrArg h.rank eq'))

theorem shell_at (hr : 3 ≤ (h.word r).kind) : ∃ J j, h.shellAt J j r := by
  rcases read : h.unpack r with _|z|⟨J|p,j,q,l,e⟩
  · rw [h.empty_word (h.unpack_empty.mp read)] at hr
    exact (Nat.not_succ_le_zero _ hr).elim
  · rw [h.word_of read,h.record_kind] at hr
    exact (Nat.not_succ_le_self _ hr).elim
  · exact ⟨J,j,q,e,h.at_loc read,h.ready read⟩
  rw [h.word_of read,h.record_kind] at hr
  exact (show ¬3 ≤ 1 by decide) hr |>.elim

end GMP.Panels.FrozenChart
