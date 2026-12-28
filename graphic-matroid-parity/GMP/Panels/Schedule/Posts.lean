import GMP.Panels.Schedule.Ledger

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

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

attribute [local irreducible] charts pack

open Commit


variable {bits : Array Bool} {xs : List (Row n m)} {ε : Bool}

theorem untouched (off : ∀ J, i ≠ h.topID J) (bits : Array Bool)
    (xs : List (Row n m)) (w : Commit.Policy) (u : Ledger) :
    terminal (logs (h.book bits) w u xs) i = terminal u i := by
  induction xs generalizing u with
  | nil => rfl
  | cons r xs ih =>
    rw [logs,ih,h.book_info,Commit.record]
    split
    · rfl
    next high =>
      obtain ⟨J,_,eq⟩ := h.shell_owner (Nat.le_of_not_gt high)
      exact terminal_there (fun e => off J (e.symm.trans eq))

theorem write_iff :
    Journal.Writes (h.book bits) (h.topID J) r ↔ h.belongs J r := by
  rw [Journal.Writes,h.book_info]
  constructor
  · rintro ⟨hi,eq⟩
    obtain ⟨K,mem,top⟩ := h.shell_owner (Nat.le_of_not_gt hi)
    exact h.id_inj (top.symm.trans eq.symm) ▸ mem
  rintro ⟨⟨g,j,q,l,m⟩,read,eq⟩
  change g = .inl J at eq
  subst g
  have info := h.shell_info l m read
  exact ⟨Nat.not_lt_of_ge info.1,info.2.1.symm⟩

theorem step_of (read : h.unpack r = some (.inr d)) (g : d.group = .inl J) :
    ((h.book bits).info r.val).step = d.step := by
  rw [h.book_info]
  obtain ⟨g',j,q,l,m⟩ := d
  change g' = .inl J at g
  subst g'
  exact (h.shell_info l m read).2.2.1

theorem close_iff (read : h.unpack r = some (.inr d)) (g : d.group = .inl J) :
    closing (ε,k+1) ((h.book bits).info r.val) = true ↔
      ε = false ∨ h.base J.val + d.step = k+1 := by
  have band : h.rank r = k+1 ↔ h.base J.val + d.step = k+1 := by
    rw [h.degree read,h.central_band,altitude,g,h.peak_birth]
  rw [closing,h.book_info]
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  exact or_congr Iff.rfl band

theorem terminal_name (read : h.unpack r = some (.inr d)) (g : d.group = .inl J)
    (key : d.key = some x) : firstName r.val = 2*num x := by
  rw [h.name_at read,slotId,g,key,index]

end GMP.Panels.FrozenChart
