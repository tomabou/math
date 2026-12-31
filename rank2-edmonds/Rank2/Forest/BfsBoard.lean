import Rank2.Forest.BfsResult
import Rank2.Rules

/-! Register-level layout, including the actual pointer writes used to
construct the adjacency lists. There is no lookup of a host-side list
inside the program. -/
set_option autoImplicit false
namespace Rank2.Forest.Bfs
open Graph
variable {m d : ℕ}

namespace Device
open Code Run

abbrev Site (m : ℕ) := Addr (Fin m)
abbrev Plug (d : ℕ) := Both Flag (Site d)
abbrev Input (m d : ℕ) := Table (Fin d) (Both Flag (Both (Site m) (Site m)))
abbrev H (m d : ℕ) := Table (Fin m) (Plug d)
abbrev N (d : ℕ) := Table (Fin d) (Plug d)
abbrev Links (m d : ℕ) := Both (H m d) (N d)
abbrev TicketW (m : ℕ) := Both Flag (Both (Site m) (Both (Site m) Index))
abbrev Labels (m : ℕ) := Table (Fin m) (TicketW m)
abbrev Queue (m : ℕ) := Table (Fin m) (Site m)
abbrev Board (m : ℕ) :=
  Both (Labels m) (Both (Queue m) (Both Index (Both Index Index)))

def card (a : Ticket m) := (a.seen,a.root,a.parent,a.depth)

def board (s : Scan m) :=
  (fun i => card (s.label i),s.queue,s.front,s.back,s.next)

theorem update_card (f : Fin m → Ticket m) (v : Fin m) (x : Ticket m) :
    (fun i => card (Function.update f v x i)) = Function.update (fun i => card (f i)) v (card x) := by
  funext i
  by_cases he : i = v <;> simp [he]

def initialBoard (m : ℕ) : Code (Input m d) (Board m) :=
  .pair (.tab fun i => .pair (.flag false) (.pair (.addr i) (.pair (.addr i) (.number 0))))
    (.pair (.tab fun i => .addr i) (.pair (.number 0) (.pair (.number 0) (.number 0))))

def blank (m d : ℕ) [NeZero d] : Code (Input m d) (Links m d) :=
  .pair (.tab fun _ => .pair (.flag false) (.addr 0))
    (.tab fun _ => .pair (.flag false) (.addr 0))

def install (i : Fin d) : Code (Both (Input m d) (Links m d)) (Links m d) :=
  let H : Code (Both (Input m d) (Links m d)) (H m d) := .seq .snd .fst
  let N : Code (Both (Input m d) (Links m d)) (N d) := .seq .snd .snd
  let item : Code (Both (Input m d) (Links m d))
      (Both Flag (Both (Site m) (Site m))) := .atIdx .fst i
  let u := (item.seq .snd).seq .fst
  .cond (item.seq .fst)
    (.pair (.write H u (.pair (.flag true) (.addr i)))
      (.write N (.addr i) (.read H u)))
    .snd

def arrange [NeZero d] : List (Fin d) → Code (Input m d) (Links m d)
  | [] => blank m d
  | i :: l => .keep (arrange l) (install i)

variable {K : Type} [Field K] [DecidableEq K] (g : K → ℕ) (e : Cables m d)

theorem initialBoard_ok :
    Meets ((initialBoard m).run g e) (board (Scan.start m)) (9*m+3) 0 := by
  have h₁ := Code.tab_meets (h := g) (A := Input m d) (B := TicketW m) (x := e)
    (p := fun i => .pair (.flag false) (.pair (.addr i) (.pair (.addr i) (.number 0))))
    (v := fun i => (false,i,i,0)) (w := 4) (b := 0) (fun _ => ⟨rfl,le_rfl,le_rfl⟩)
  have h₂ := Code.tab_meets (h := g) (A := Input m d) (B := Site m) (x := e)
    (p := fun i => .addr i) (v := id) (w := 1) (b := 0) (fun _ => ⟨rfl,le_rfl,le_rfl⟩)
  have h₃ : Meets (((Code.number (A := Input m d) 0).pair
      (.pair (.number 0) (.number 0))).run g e) (0,0,0) 3 0 := ⟨rfl,le_rfl,le_rfl⟩
  exact (pair_meets h₁ (pair_meets h₂ h₃)).weaken (by rw [Fintype.card_fin]; omega) le_rfl

theorem blank_ok [NeZero d] :
    Meets ((blank m d).run g e) (empty m d) (4*m+4*d) 0 := by
  have h (k : ℕ) := Code.tab_meets (h := g) (A := Input m d) (B := Plug d)
    (ι := Fin k) (x := e) (w := 2) (b := 0)
    (p := fun _ => .pair (.flag false) (.addr 0))
    (v := fun _ => (false,0)) (fun _ => ⟨rfl,le_rfl,le_rfl⟩)
  exact (pair_meets (h m) (h d)).weaken (by simp; omega) le_rfl

theorem install_ok (i : Fin d) (z : Heads m d × Next d) :
    Meets ((install i).run g (e,z)) (wire e i z) 13 0 := by
  cases he : (e i).1 <;>
    simp [install,wire,Code.atIdx,Code.run,Run.Meets,Run.bind,Run.pure,Run.step,he]

theorem arrange_ok [NeZero d] (l : List (Fin d)) :
    Meets ((arrange l).run g e) (l.foldr (wire e) (empty m d)) (4*m+4*d+13*l.length) 0 := by
  induction l with
  | nil => simpa [arrange] using blank_ok g e
  | cons i l ih =>
    exact (keep_meets ih (install_ok g e i _)).weaken (by rw [List.length_cons]; omega) le_rfl

theorem links_ok [NeZero d] :
    Meets ((arrange (List.finRange d)).run g e) (lists e) (4*m+17*d) 0 :=
  (arrange_ok g e _).weaken (by rw [List.length_finRange]; omega) le_rfl

end Device

end Rank2.Forest.Bfs
