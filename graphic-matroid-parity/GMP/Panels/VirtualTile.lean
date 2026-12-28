import GMP.Panels.VirtualBound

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

def index : h.Group → ℕ → Option (Node n m) → ℕ
  | .inr p, _, _ => num (h.first (.inr p))
  | .inl _, _, some x => num x
  | .inl J, j, none => h.zeroSlot J j

def slotId : h.Tile → ℕ
  | .inl z => num (unitRow m (2*m+n) z.val)
  | .inr d => h.index d.group d.step d.key

def record : h.Group → ℕ → Option (Node n m) → GMP.Shell.Meta
  | .inr p, _, _ => GMP.Shell.Layout.direct a.positions (num (h.first (.inr p)))
  | .inl J, j, some x =>
      GMP.Shell.Layout.shellRecord a.positions m (2*k+1) (h.topID J) j (num x) 3
  | .inl J, j, none =>
      GMP.Shell.Layout.shellRecord a.positions m (2*k+1) (h.topID J) j 0 4

def info : h.Tile → GMP.Shell.Meta
  | .inl z => GMP.Shell.Layout.source (num (unitRow m (2*m+n) z.val))
  | .inr d => h.record d.group d.step d.key

theorem direct_index (p : h.Loose) : num (h.first (.inr p)) = 2*p.val.val+1 := rfl

theorem direct_raw (p : h.Loose) :
    GMP.Shell.Layout.owner a.positions (2*p.val.val+1) = 0 :=
  (h.external (p := p.val) false).mpr p.property

theorem direct_record (p : h.Loose) :
    GMP.Shell.Layout.direct a.positions (num (h.first (.inr p))) =
      GMP.Shell.Layout.ordered 1 (2*p.val.val+1) (h.level (.inl (p.val,false)))
        (2*p.val.val+2) (h.birth (.inr p)+1) 0 0 0 := by
  rw [h.direct_end]
  rfl

theorem shell_record (J : h.Peak) (j x kind : ℕ) :
    GMP.Shell.Layout.shellRecord a.positions m (2*k+1) (h.topID J) j x kind =
      GMP.Shell.Layout.ordered kind (if j = 1 then h.topID J else 0)
      (2*k+2-(h.birth (.inl J)+j)) x (h.birth (.inl J)+j)
      (h.topID J) j (firstId (h.zeroSlot J j)) := by
  rw [GMP.Shell.Layout.shellRecord,h.peak_birth]
  unfold topID
  rw [h.height (h.peak J)]
  rfl

theorem raw_main {r : ℕ} (raw : r = num x) : r < numRecords n m := by
  rw [raw]
  exact Nat.lt_add_right _ (Names.bound x)

theorem raw_bound (v : h.Tile) : h.slotId v < numRecords n m := by
  rcases v with z | ⟨J|p,j,_|x,live,copy⟩
  · exact raw_main (x := unitRow m (2*m+n) z.val) rfl
  · exact h.zero_bound (J := J) live.2.1 live.2.2
  · exact raw_main (x := x) rfl
  · exact raw_main (x := h.first (.inr p)) rfl
  · exact False.elim copy

theorem meta_active (v : h.Tile) : (h.info v).kind ≠ 0 := by
  rcases v with z | ⟨J|p,j,_|x,live,copy⟩
  · exact Nat.succ_ne_zero _
  · simp only [info,record,h.shell_record,GMP.Shell.Layout.ordered]
    split <;> exact Nat.succ_ne_zero _
  · simp only [info,record,h.shell_record,GMP.Shell.Layout.ordered]
    split <;> exact Nat.succ_ne_zero _
  · simp only [info,record,h.direct_record,GMP.Shell.Layout.ordered]
    split <;> exact Nat.succ_ne_zero _
  · exact False.elim copy

end GMP.Panels.FrozenChart
