import GMP.Panels.VirtualEligible
import GMP.Panels.Boot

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

open Commit
variable {bits : Array Bool}

def book (bits : Array Bool) : Commit.Book :=
  ((h.pack.1.1,h.pack.2.1.1),h.pack.2.1.2,bits)

theorem second_nat (r : Row n m) : (second r).toNat = r.val%2 := by
  rw [second]
  by_cases e : r.val%2 = 1 <;> simp [e]
  omega

theorem shell_at_info (e : h.shellAt J j r) :
    3 ≤ (h.word r).kind ∧ (h.word r).shell = h.topID J ∧ (h.word r).step = j ∧
      (h.word r).zeroId = h.zeroRow J j := by
  obtain ⟨q,m,eq,t⟩ := e
  exact h.shell_info t.1 m ((congrArg h.unpack eq).symm.trans (h.loc_read t m))

theorem shell_at_order (e : h.shellAt J j r) :
    h.order r = h.series (.inl J) j (second r) := by
  obtain ⟨q,m,eq,t⟩ := e
  exact (congrArg h.order eq).symm.trans (h.order_loc t m)

theorem shell_at_ready (e : h.shellAt J j r) : h.present (.inl J) j := by
  obtain ⟨_,_,_,t⟩ := e
  exact t.1

theorem zero_positive (J : h.Peak) (j : ℕ) : 0 < h.zeroRow J j := by
  have above := h.zero_above J j
  rw [h.positions.size] at above
  unfold zeroRow firstId
  unfold Tree.capacity at above
  omega

theorem zero_inside (live : h.present (.inl J) j) :
    h.zeroRow J j + 1 < h.pack.1.1.size := by
  rw [h.row_count]
  have e := h.zero_bound (J := J) live.2.1 live.2.2
  unfold numRows zeroRow firstId
  omega

theorem book_lists (bits : Array Bool) (high : 3 ≤ (h.word r).kind) :
    (h.book bits).Lists r (h.order r) := by
  obtain ⟨J,j,live⟩ := h.shell_at high
  have ex := h.shell_at_ready live
  have eq := (h.shell_at_info live).2.2.2
  apply Commit.Book.lists _ _ _ h.prepared.siblings
  · change 0 < (h.word r).zeroId ∧ (h.word r).zeroId + 1 < _
    rw [eq]
    exact ⟨h.zero_positive _ _,h.zero_inside ex⟩
  change _ = (GMP.Shell.Siblings.order _ _ (h.word r).zeroId).map _
  rw [eq,h.shell_at_order live,h.series_eq ex,second_nat]

theorem small_single (small : (h.word r).kind < 3) : h.order r = [r] := by
  rw [order]
  rcases read : h.unpack r with _|z|⟨J|p,j,q,l,e⟩
  · rfl
  · rfl
  · exact (Nat.not_lt_of_ge (h.shell_info l e read).1 small).elim
  have eq : q = none := by cases q <;> trivial
  subst q
  have one : h.copiesAt (.inr p) j = [none] := by
    have f : h.itinerary.filter (fun x => decide (h.copy (.inr p) j (some x))) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x _
      rw [decide_eq_true_eq]
      exact id
    rw [copiesAt,f]
    rfl
  exact (show h.series (.inr p) j (second r) = [r] by
    rw [series,one,List.map_singleton]
    exact congrArg (fun x => [x]) (h.at_loc read))

end GMP.Panels.FrozenChart
