import GMP.Panels.SignalPermission
import GMP.Panels.SignalInitial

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

def realToken (r : Row n m) : h.Badge :=
  if (h.word r).kind < 3 then h.token r else h.genuineToken r

def namesAt : Commit.Names (numRows n m) h.Badge := ⟨h.token,h.realToken⟩

theorem real_row (r : Row n m) : (h.realToken r).row = r := by
  rw [realToken]
  split <;> rfl

theorem real_low (low : h.rank r = 0) : h.realToken r = h.token r := by
  rw [realToken,h.basic low]; split <;> rfl

theorem shell_rank (high : 3 ≤ (h.word r).kind) : 0 < h.rank r := by
  obtain ⟨J,j,⟨q,e,eq,t⟩⟩ := h.shell_at high
  exact (h.index_bounds t.1).1.trans_eq ((h.loc_rank t e).symm.trans (congrArg h.rank eq))

theorem real_flag (high : 3 ≤ (h.word r).kind) : (h.realToken r).actual = true := by
  rw [realToken,ite_eq_right (Nat.not_lt_of_ge high)]
  exact h.actual (h.shell_rank high)

theorem real_encoding (read : h.unpack r = some (.inr d)) :
    h.encoding d.group d.key (h.realToken r).actual = h.encoding d.group d.key true := by
  obtain ⟨J|p,j,q,l,e⟩ := d
  · rw [h.real_flag (h.shell_info l e read).1]
  rfl

theorem true_encoding (read : h.unpack r = some (.inr d)) :
    h.upperPort (h.realToken r) =
      h.north d.group d.step (second r) (h.encoding d.group d.key true) ∧
    h.lowerPort (h.realToken r) =
      h.south d.group d.step (second r) (h.encoding d.group d.key true) := by
  rw [upperPort,lowerPort,h.real_row,upper,lowerFace,read]
  simp only [h.real_encoding read, and_self]

noncomputable def keyAt (r : Row n m) : Option (Node n m) :=
  match h.unpack r with
  | some (.inr d) => d.key
  | _ => none

theorem key_read (read : h.unpack r = some (.inr d)) : h.keyAt r = d.key := by
  rw [keyAt,read]

theorem key_loc (t : h.readyAt g j b) (e : h.copy g j q) :
    h.keyAt (h.loc g j b q) = q := h.key_read (h.loc_read t e)

theorem earlier_order (t : h.readyAt g j b) :
    (h.series g j b).Pairwise fun i u => h.keyOrder (h.keyAt i) (h.keyAt u) := by
  rw [series,List.pairwise_map]
  apply (h.copiesAt_sorted _ _).imp_of_mem
  intro x y mx my e
  rwa [h.key_loc t (h.copiesAt_mem.mp mx),h.key_loc t (h.copiesAt_mem.mp my)]

theorem ordered (r : Row n m) :
    (h.order r).Pairwise fun i u => h.keyOrder (h.keyAt i) (h.keyAt u) := by
  rcases read : h.unpack r with _|z|d
  · simp [order,read]
  · simp [order,read]
  rw [order,read]
  exact h.earlier_order (h.ready read)

end GMP.Panels.FrozenChart

