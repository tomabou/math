import FastLDMI.HI.History

/-!
# Canonical doubled prices

The base value of an assigned vertex is twice its level minus the
current round. An entrance has the opposite value to its parent.
An unseen vertex has base value one. The stored zone lengths add a
charge for each containing zone.
-/
namespace FastLDMI.HI
open LDMI Finset Ledger
variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] {B C : Board T I R K} {d : ℕ} {e a i x : V T I R}
    {H : Finset (V T I R)} {L : Ledger (V T I R)}
    {j : R}

namespace Board

def base (B : Board T I R K) (d : ℕ) (x : V T I R) : ℤ :=
  if x ∈ B.assigned then 2 * (B.level x : ℤ) - d
  else if x ∈ B.heads then (d : ℤ) - 2 * B.level (B.parent x) else 1

def price (B : Board T I R K) (L : Ledger (V T I R)) (d : ℕ) (x : V T I R) : ℤ :=
  B.base d x + charge (cuts L) x

def delta (B : Board T I R K) (x : V T I R) : ℤ :=
  if x ∈ B.assigned then -1 else if x ∈ B.heads then 1 else 0

theorem base_label (h : x ∈ B.assigned) : B.base d x = 2 * (B.level x : ℤ) - d :=
  if_pos h

theorem base_head (h : x ∈ B.heads) : B.base d x = (d : ℤ) - 2 * B.level (B.parent x) := by
  rw [base,if_neg (B.mem_head.mp h).2,if_pos h]

theorem base_free (h : x ∉ B.known) (n : x ∉ B.assigned) : B.base d x = 1 := by
  simp [base,n,h]

theorem delta_label (h : x ∈ B.assigned) : B.delta x = -1 := if_pos h

theorem delta_head (h : x ∈ B.heads) : B.delta x = 1 := by
  rw [delta,if_neg (B.mem_head.mp h).2,if_pos h]

theorem updated (B : Board T I R K) (L : Ledger (V T I R)) (d : ℕ) :
    B.price (Ledger.tick L) (d+1) = move (B.price L d) B.delta (pulse L) := by
  funext x
  rw [price,charge_tick,move,price,base,base,delta]
  split_ifs <;> omega

end Board

variable [Field K]

omit [Fintype T] in
theorem Safe.congr {A : Mat (V T I R) K} {k : Finset R} {Z D : CutList (V T I R)}
    {p q : V T I R → ℤ} (s : Safe A k Z p d)
    (good : ∀ u ∈ D, ProperCut k u.1)
    (dist : ∀ i j, CutList.dist D i j = CutList.dist Z i j)
    (eq : q = p) : Safe A k D q d := by
  subst q
  exact ⟨good,s.terminal,s.real,fun i h => (s.auxiliary _ h).trans (dist _ _).symm,
    fun i j e => (dist _ _).le.trans (s.lower _ _ e)⟩

theorem Forest.unknown (h : Forest B d) (n : x ∉ B.known) : B.base d x = 1 :=
  Board.base_free n (fun m => n (h.marked m))

theorem Atlas.free_price (a : Atlas B L) (h : Forest B d) (n : x ∉ B.assigned) :
    B.price L d x = B.base d x := by
  rw [Board.price,(a.clear h n).charge_zero,add_zero]

variable [Fintype I] [Fintype R]

namespace Event
variable (s : Event B d C H e a)
include s

theorem assigned_price (m : x ∈ B.assigned) : C.base d x = B.base d x := by
  rw [Board.base_label (s.advance.includeLabels m),Board.base_label m,s.advance.level _ m]

theorem outside_price (n : x ∉ H) : C.base d x = B.base d x := by
  by_cases l : x ∈ B.assigned
  · exact s.assigned_price l
  have off : x ∉ C.assigned := fun h => n (mem_of_mem_erase (s.claim.newly h l))
  have known : x ∈ C.known ↔ x ∈ B.known := by rw [s.claim.cover]; simp [n]
  by_cases k : x ∈ B.known
  · have head := B.mem_head.mpr ⟨k,l⟩
    rw [Board.base_head (C.mem_head.mpr ⟨known.mpr k,off⟩),Board.base_head head,
      s.claim.parent n,s.advance.level _ (s.advance.old.live (s.advance.old.outer _ head).parent)]
  rw [Board.base_free (mt known.mp k) off,Board.base_free k l]

theorem price_unchanged (m : x ∈ B.assigned ∨ x ∉ H) :
    C.price (add L H e) d x = B.price L d x := by
  rw [Board.price,Board.price,charge_add]
  exact congrArg (· + charge (cuts L) x) (m.elim s.assigned_price s.outside_price)

end Event

namespace Publication
variable {u v c f : V T I R} {X Y : Finset (V T I R)}
  (p : Publication B C d u v X Y c f)
include p

theorem switched (m : x ∈ X) : C.base d x = B.base d x := by
  rw [Board.base_label (p.layout.assignedX m),Board.base_head (p.heads m)]
  have := p.levels _ m
  omega

end Publication
end FastLDMI.HI
