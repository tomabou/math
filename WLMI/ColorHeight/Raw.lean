import WLMI.BodyHeight.RealTrace
import WLMI.BodyHeight.Lengths
import WLMI.Circuits.Slots

/-! # Bounding real operands in the erased expression interpreter

All results hold for any input value to the interpreter, even when its shape
is incorrect. In particular no asymptotic assumption about the slot assignment
or the stage enters the operand bounds.
-/
noncomputable section
namespace WLMI.ColorHeight
open History Twin WeightBits BodyHeight Journal Design
variable {N k b : ℕ} {X Y Z : Type} {a c d : Twin.Tree}

def Checked (b : ℕ) (j : Journal X) : Prop :=
  ∀ e ∈ j.events, RealGuard b e.1 e.2

theorem Checked.done (x : X) : Checked b (.done x) := by
  intro e he
  cases he

theorem Checked.next {j : Journal X} {f : X → Journal Y} (h : Checked b j)
    (g : ∀ y, Checked b (f y)) : Checked b (j.bind f) := by
  intro e he
  rw [events_bind] at he
  exact (List.mem_append.mp he).elim (h _) (g _ _)

theorem Checked.delay {f : Unit → Journal X} (m : ℕ) (h : Checked b (f ())) :
    Checked b (pay m f) := by
  intro e he
  rw [ev_delay] at he
  exact h _ he

theorem Checked.tab {f : Fin N → Journal X} (h : ∀ i, Checked b (f i)) :
    Checked b (fill N f) := by
  induction N with
  | zero => rw [fill]; apply delay; exact .done _
  | succ N ih =>
    rw [fill]
    apply delay
    apply (h _).next
    intro y
    apply next (ih (fun i => h i.succ))
    exact fun _ => .done _

theorem Checked.down {f : Fin N → Y → Journal Y} (hf : ∀ i x, Checked b (f i x))
    (m : ℕ) (h : m ≤ N) (x : Y) : Checked b (Journal.countdown f m h x) := by
  induction m generalizing x with
  | zero => rw [Journal.countdown]; exact .done _
  | succ m ih =>
    rw [Journal.countdown]
    apply delay
    apply (hf _ _).next
    intro; apply ih

def Safe (b : ℕ) (a : Twin.Tree) : Prop := ∀ x, Checked b (observe a x)

def Plain (o : Instruction) := o ≠ .rtimes ∧ o ≠ .rinv

theorem Plain.guard {o : Instruction} (h : Plain o) (x : V) : RealGuard b o x := by
  intro hn
  cases o <;> first | exact trivial | exact False.elim (h.1 rfl) |
    exact False.elim (h.2 rfl) | exact False.elim (hn rfl)

theorem Safe.of_atoms (h : Atoms Plain a) : Safe b a :=
  fun x e he => (h.seen x e he).guard e.2

theorem Safe.atom {o : Instruction} (h : Plain o) : Safe b (.atom o) :=
  of_atoms h

theorem Safe.seq (ha : Safe b a) (hc : Safe b c) : Safe b (.seq a c) :=
  fun x => (ha x).next hc

theorem Safe.pair (ha : Safe b a) (hc : Safe b c) : Safe b (.pair a c) := by
  intro x
  rw [observe]
  apply (ha x).next
  intro y
  apply (hc x).next
  intro z
  exact Checked.delay _ (.done _)

theorem Safe.branch (hc : Safe b c) (ha : Safe b a) (hd : Safe b d) :
    Safe b (.branch c a d) := by
  intro x
  rw [observe]
  apply (hc _).next
  intro t
  apply Checked.delay
  split
  · exact ha _
  · exact hd _

theorem Safe.table (hc : Safe b c) : Safe b (.table N c) := by
  intro x
  rw [observe]
  apply Checked.next
  · apply Checked.tab; intro; exact hc _
  · intro; exact .done _

theorem Safe.fold (ha : Safe b a) (hc : Safe b c) : Safe b (.fold N a c) := by
  intro x
  rw [observe]
  apply Checked.delay
  rw [Journal.fold]
  apply (ha _).next
  intro
  apply Checked.down
  intro i z
  exact hc _

theorem Safe.step {o : Instruction} (ha : Safe b a)
    (ho : ∀ x, RealGuard b o (out a x)) : Safe b (.seq a (.atom o)) := by
  intro x e he
  change e ∈ ev (.seq a (.atom o)) x at he
  rw [ev_seq,ev_atom] at he
  rcases List.mem_append.mp he with h|h
  · exact ha _ _ h
  · rw [List.mem_singleton] at h
    subst e
    exact ho _

theorem out_branch (c a d : Twin.Tree) (x : V) :
    out (.branch c a d) x = if (out c x).flag then out a x else out d x := by
  unfold out
  rw [observe,result_bind,out_delay]
  split <;> rfl

end WLMI.ColorHeight
