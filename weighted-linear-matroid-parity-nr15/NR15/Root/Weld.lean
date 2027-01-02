import NR15.Root.Visit

/-! One round of back-edge contraction. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.World
open NR53 NR15.Run NR15.Run.Forest Finset Trail
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ}
  {t : Trial K L} {a : I → Finset I} {k l u m : ℕ} {r : Mem ℕ}
  {w : World} {g : Report} {p q : Option I}

def order (w : World) : ℕ × ℕ :=
  let i := w.front
  let j := w.2.1.down.1.top
  if size w.1.1 j ≤ size w.1.1 i then (i,j) else (j,i)

theorem cases_order (w : World) :
    Endpoints w.2.1 w.order.1 w.order.2 ∧
    size w.1.1 w.order.2 ≤ size w.1.1 w.order.1 := by
  unfold order
  dsimp
  split
  · exact ⟨Or.inl ⟨rfl,rfl⟩,by assumption⟩
  exact ⟨Or.inr ⟨rfl,rfl⟩,le_of_not_ge (by assumption)⟩

def splice (w : World) (k l : ℕ) (g : Report) : World :=
  (Desk.weld w.1 k l g,w.2.1.fold k,todo w,Trail.next w.2.1 (goal w))

theorem Valid.deep (v : Valid t a e w r) (d : goal w ≠ 0) : 2 ≤ level w := by
  have h := (v.pending d).1
  unfold level
  omega

theorem Valid.both (v : Valid t a e w r) (d : goal w ≠ 0) (y : (cell w).1 = true)
    (b : Endpoints w.2.1 k l) : (w.1.2 k).1 = true := by
  have n : 2 ≤ w.2.1.1.1 := v.deep d
  rcases b.side with h|h <;> rw [h]
  · exact y
  exact v.intact (w.2.1.1.1-1-1) (by omega)

theorem Valid.splice (v : Valid t a e w r) (d : goal w ≠ 0) (y : (cell w).1 = true)
    (b : Endpoints w.2.1 k l) (h : size w.1.1 l ≤ size w.1.1 k)
    (u : Cell.Rep t a e (fib e r k) (w.1.2 k) p)
    (z : Cell.Rep t a e (fib e r l) (w.1.2 l) q)
    (j : Report.Valid t e p q g) : Valid t a e (World.splice w k l g) (redirect r l k) := by
  have n : 2 ≤ w.2.1.1.1 := v.deep d
  have x := u.combine z (v.both d y b) (v.both d y b.symm) j
    (v.pending.force v.route d b v.trail v.desk)
    (v.pending.force v.route d b.symm v.trail v.desk)
  refine ⟨v.desk.weld (b.isRoot v.trail n) (b.symm.isRoot v.trail n) (b.ne v.trail n)
    h ⟨_,x⟩,b.clean v.trail n,v.route.fold b v.trail,v.pending.fold b v.trail,
    v.intact.weld v.trail b g,v.legal,?_⟩
  intro S u
  rcases v.seek S u with q|⟨_,s⟩
  · exact Or.inl q
  right
  exact ⟨Nat.succ_pos _,b.both.mpr ⟨s,(v.pending.round v.route d u).mp s⟩⟩

def focus (w : World) := w.1.2 w.order.1
def loser (w : World) := w.1.2 w.order.2

theorem Valid.ready (v : Valid t a e w r) (d : goal w ≠ 0) :
    Cell.Good t a e (fib e r w.order.1) (focus w) ∧
    Cell.Good t a e (fib e r w.order.2) (loser w) := by
  have b := (cases_order w).1
  exact ⟨v.desk.data _ (b.isRoot v.trail (v.deep d)),
    v.desk.data _ (b.symm.isRoot v.trail (v.deep d))⟩

end NR15.Root.DNS.World
