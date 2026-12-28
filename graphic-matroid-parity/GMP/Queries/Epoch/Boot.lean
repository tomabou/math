import GMP.Queries.Epoch.Bank

/-!
# Initialization at the first snapshot

The pool is live but empty. Each initial record will enter by
the same paid mutation code as every subsequent insertion.
-/

namespace GMP.Queries.Epoch

open GMP.Cost Stack Keys.Index
open Keys (Bit)

variable {W X Z : Type} {f : Program X Z} {L : Protocol W X Z}
  {m h B A T : ℕ} {u : W} {z : Z} {P : X → Prop}

def Program.boot (f : Program X Z) (b : X) (p : ℕ × Z) : Run (Cell X f.state × Z) :=
  Cost.bind (frame (Pool.init b) (p,p.1)) fun s =>
  Cost.bind (frame f.device.reserve (s.2,s.1)) fun t =>
  f.device.wake ((t.1,t.2.1),t.2.2)

theorem Program.boot_checked (f : Program X Z) (sc : Scalar Bit X) (b : X) :
    Checked Bit (f.boot b) := by
  certify_cost [Pool.init_checked sc b,f.checks.reserve,f.checks.wake]

theorem Supports.boot (s : Supports f L m h B A T T) (a : L.active u z P)
    (start : L.date u = 0) (b : X) :
    let c := f.boot b (m,z)
    c.1.2 = z ∧ ∃ k, s.bank u c.1.1 0 k ∧ c.2+k ≤ 10+14*m+2*(B*f.price h) := by
  have run := s.runs a
  have init := run.reserve
  have wake := run.wake (by rw [start]; exact dvd_zero _)
  rw [s.size,s.bill,start] at init wake
  obtain ⟨eq,off,tm⟩ := init
  obtain ⟨pool,cost⟩ := Pool.init_spec m b
  let state := ((Pool.init b m).1,(f.device.reserve (m,z)).1.1)
  have idle : (s.status u).off state 0 0 := by
    unfold Status.off
    rw [s.size]
    exact ⟨pool,off⟩
  obtain ⟨back,i,fresh,price⟩ := wake state 0 0 idle (Pool.empty _) (by simp [On])
  have p := s.compact.start 0
  have e := (s.compact.toRegular.entry s.width).trans s.compact.all
  simp only [Program.boot,Cost.bind,frame,eq,cost]
  refine ⟨back,i+s.ledger.left T (L.date u),⟨i,fresh,rfl⟩,?_⟩
  simp only [Fee.eval,Multiset.card_zero,Nat.zero_mul,Nat.add_zero,start] at price ⊢
  unfold state at price
  omega

end GMP.Queries.Epoch
