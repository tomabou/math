import FastLDMI.Window.Spool.Flow

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Conform
noncomputable section
namespace Spool
open MM Queue Session
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {C H J : Finset V} {m g : V → V} {q : V → ℤ}
  {l t : ℤ} {f : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N' L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e N : ℕ}
  {d : MM.Bank} {ε α : ℝ} {c u : Bool} {R T : V → Prop}
  {a p : Slot V K} {s s' : Live V K}
/-- Cumulative charged work less the funds reserved for the current
flush. The reserve is always covered by the charges already paid. -/
def bill (s : Live V K) (n b e : ℕ) := total s n b e - s.debt n b e

theorem debt (s : Live V K) (n b e : ℕ) :
    bill s n b e + s.debt n b e = total s n b e := by
  apply Nat.sub_add_cancel
  refine fare_mono _ _ _ (Nat.zero_le _) ?_
  simp [Live.events]; omega

theorem emit_paid (y : Session.Raised s s' a c n b) (e : ℕ) :
    bill s n b (e+600) + (100*(n+1)*(2*b+1)+12) ≤ bill s' n b (e+600) := by
  have i := y.payment e
  rw [← debt s,← debt s'] at i
  omega

theorem tick_paid (y : Session.Change c s [] n b e ⟨s',N⟩) :
    bill s n b e + N ≤ bill s' n b e := by
  have i := y.payment
  dsimp at i
  rw [← debt s,← debt s'] at i
  omega

structure Home (c : Bool) (m : V → V) (n b : ℕ) (s : Live V K) : Prop where
  good : Live.Good n b s
  past : ∀ p ∈ s.events, Scope c m p.zone

theorem Home.free (q : Home c m n b s) (R : V → Prop) : Free c m R n b s :=
  ⟨q.good.hot,q.past,fun i _ => q.good.order.top i⟩

theorem Free.step (q : Free c m R v.len b s) (cfg : Batched.Batch d ε α N v.len b)
    (u : Bool) :
    let z := Session.tick u v d cfg.pos s
    Home c m v.len b z.value ∧ z.value.events = s.events ∧
      z.value.table u = s.table u ∧ z.value.turns b = s.turns b+1 ∧
      bill s v.len b (Session.rate α ε N) + z.cost ≤ bill z.value v.len b (Session.rate α ε N) := by
  have m' := Session.tick_ok u cfg q.hot
  have w : (Session.tick u v d cfg.pos s).value.events = s.events := m'.events
  exact ⟨⟨m'.good,w.symm ▸ q.past⟩,w,m'.table,m'.turns,tick_paid m'⟩

theorem begin_ok (u c : Bool) (v : Axis V) (m : V → V) (h : 0 < b) (X : Matrix V V K) (e : ℕ) :
    let z := Live.start v X
    Home c m v.len b z.value ∧ z.value.events = [] ∧
      z.value.table u = X ∧ z.value.turns b = 0 ∧ bill z.value v.len b (e+600) = 0 ∧
      z.cost ≤ fare v.len b (e+600) 1 0 := by
  obtain ⟨q,r,k,t,w,h'⟩ := Live.start_ok u v h X e
  refine ⟨⟨q,by rw [r]; simp⟩,r,k,t,?_,h'⟩
  rw [bill,w,Session.total,r,t]
  exact fare_zero _ _ _

theorem Home.end_ok (q : Home c m v.len b s) (cfg : Batched.Batch d ε α N v.len b)
    (w : s.turns b ≤ b*b) (h : s.events.length ≤ 10*(v.len+1)) (u : Bool) :
    let z := Session.discharge u v d cfg.pos s
    let r := Session.rate α ε N
    z.value.1 = s.table u ∧
      bill s v.len b r + z.cost ≤ 64*r*(v.len+1)^2*b ∧
      ∀ X, (z.value.2 X).Ensures (· = X*(Queue.forward s.events)⁻¹)
        (4+32*r*(v.len+1)^2*b) := by
  obtain ⟨k,y,a⟩ := Session.discharge_ok u cfg q.good w h
  refine ⟨k,?_,a⟩
  let r := Session.rate α ε N
  have x := total_bound q.good w cfg.width h r
  rw [←debt s] at x
  have i := block_price v.len b r cfg.pos 0 1 cfg.width (by omega) (Nat.zero_le _)
  apply le_trans _ (show 32*r*(v.len+1)^2*b + 32*r*(v.len+1)^2*b ≤ 64*r*(v.len+1)^2*b by
    exact le_of_eq (by ring))
  dsimp only [r] at x i ⊢
  omega

end Spool

end
end FastLDMI.Gliding
