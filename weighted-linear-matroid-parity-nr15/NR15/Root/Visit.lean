import NR15.Root.World

/-! One pending demand is tested against the current partition. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.World
open NR53 NR15.Run NR15.Run.Forest Finset Trail
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {i j : I} {S T C D M : Finset I} {e : I → ℕ}
  {t : Trial K L} {a : I → Finset I} {k l u m : ℕ} {r : Mem ℕ}
  {s : Trail} {x : Desk} {z : Stack} {w : World}

def waiting (w : World) := (cell w).2.2
def replace (w : World) (y : Cell) : World :=
  (Desk.edit w.1 (front w) y,w.2.1,todo w,0)
def extend (w : World) (k : ℕ) : World := (w.1,w.2.1.up k,todo w,0)
def loop (w : World) (k : ℕ) : World := (w.1,w.2.1,todo w,w.2.1.2 k)
def visit (w : World) (k : ℕ) : World :=
  if k = front w then replace w (cell w).trim
  else if (w.1.2 k).1 = false then replace w (cell w).kill
  else if w.2.1.2 k = 0 then extend w k else loop w k

theorem Valid.pendingTop (v : Valid t a e w r) (n : 0 < level w)
    (g : 0 < (waiting w).1) : ∃ i, e i = (waiting w).top := by
  obtain ⟨_,_,_,_,m,_⟩ := v.here n
  obtain ⟨i,_,u⟩ := m.head g
  exact ⟨i,u⟩

theorem Valid.replace (v : Valid t a e w r) {y : Cell}
    (h : Cell.Good t a e (fib e r (front w)) y) : Valid t a e (World.replace w y) r :=
  ⟨v.desk.edit h,v.trail,v.route,inactive _ _ _ _,v.intact.edit v.trail y,v.legal,v.seek⟩

theorem Valid.extend (v : Valid t a e w r) (n : 0 < level w)
    (b : (cell w).1 = true) (h : root e r k) (d : w.2.1.2 k = 0)
    (g : t.Forces (fib e r (front w)) (fib e r k)) : Valid t a e (World.extend w k) r := by
  have f (S) := g.link (S:=S) (v.trail.top n).live
  refine ⟨v.desk,v.trail.up h d,v.route.up (fun _ => f),inactive _ _ _ _,
    v.intact.up (fun _ => b) _,v.legal,?_⟩
  intro S z
  rcases v.seek S z with q|⟨_,a⟩
  · exact Or.inl q
  right
  refine ⟨Nat.succ_pos _,?_⟩
  change Takes e r (w.2.1.up k) S
  unfold Takes
  rw [up_top]
  exact f S z a

theorem Valid.visit (v : Valid t a e w r) (n : 0 < level w)
    (b : (cell w).1 = true) (g : 0 < (waiting w).1)
    (q : k = r (waiting w).top) : Valid t a e (World.visit w k) r := by
  obtain ⟨i,y⟩ := v.pendingTop n g
  rw [← y] at q
  have k₀ := q.symm ▸ v.desk.find i
  have m : i ∈ fib e r k := mem_fib.mpr q.symm
  have h := (v.here n).edge (v.desk.data k k₀) g y v.desk.injective m
  unfold World.visit
  split
  · subst k
    exact v.replace ((v.here n).trim v.desk.injective g y (mem_fib.mpr (by assumption)))
  next d =>
    split
    next a =>
      apply v.replace
      apply (v.here n).kill
      exact fun S z u => (v.desk.data k k₀).none a z (h.link (v.trail.top n).live z u)
    split
    next e => exact v.extend n b k₀ e h
    next e =>
      exact ⟨v.desk,v.trail,v.route,Route.enter v.trail n d e h,v.intact,v.legal,v.seek⟩

end NR15.Root.DNS.World
