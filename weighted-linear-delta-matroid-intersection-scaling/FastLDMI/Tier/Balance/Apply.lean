import FastLDMI.Tier.Balance.Fuel

/-! # The final return to old coordinates with a single ordinary transition -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Balance
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak WeakPrice RestorePrice
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {R : Matrix V V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}

variable {w l : ℤ} {k : V → V}

variable {g₁ g₂ : V → V} {q₁ q₂ : V → ℤ}

variable {X₀ X₁ : Matrix V V K}

variable {u₀ u₁ u₂ : Point V K}

variable {ξ : Base V K} {w₀ w₁ w₂ : Tiny.Work V K}

variable {v : Axis V}

variable {s : ℕ} {α β : RestorePrice.Jobs V K} {ρ : RestorePrice.Move V}


variable {r₀ r₁ : Moment V} {c₀ c₁ : Cut V} {T : Agenda V} {H : Sequence ξ s T} 
variable {d₀ d₁ : Groups V}

variable {p₀ : V → Option (Cut V)} {u d₂ : V → V}


open Pulse
variable [DecidableEq K]

structure Parameters (H : Sequence ξ s T) (v : Axis V) (n : ℕ) : Prop where
  size : v.len ≤ n
  length : T.choices.length ≤ 3*n
  wide : 10*s ≤ n
  room : Tiny.seats ξ.mate
  slack : Budgeted ξ s

def Done (ξ : Base V K) (m s : ℕ) (x : Store V K) (L : Polar.Change V K)
    (y : Store V K) := ∃ M A, Tiny.Transition m s ξ.Q ξ.bank x y L M A

theorem ended (o : Original ξ x L) (y : Ready ξ m s (H.jobs (finish T)) w₀ 0)
    (v : Axis V) (h : v.len ≤ n) :
    (WeakPrice.finish v T.last.key w₀).Ensures (Done ξ m s x L) (100*(n+1)^2) := by
  obtain ⟨M,A,r,d⟩ := y
  simp only [Sequence.jobs,finish,H.top,H.stop,Paid] at r d
  rw [H.top,o.roots]
  exact (finish_ok v h o r d).post fun _ t => ⟨_,_,t⟩

theorem solved (svc : Gliding.Weak.Service n κ alg) (p : Parameters H v n)
    (o : Original ξ x L) (u : Shuttle ξ.mate τ)
    (w : Bottom ξ m ((s:ℤ)+debit (depth v.len) s) w₀) :
    (solve alg v ξ.mate ξ.bank.owner ξ.low.m τ T ξ.reads s w₀
      (depth v.len) (finish T)).Ensures
      (fun w => Ready ξ m s (H.jobs (finish T)) w 0)
      (solveFee n κ s (depth v.len)) := by
  have h : ∀ i, ξ.top.m (ξ.top.m i) = ξ.top.m i := by
    rw [o.roots];exact fun i => o.cache.fixed _ trivial
  have y : Inputs H v n τ := ⟨p.size,p.length,p.wide,p.room,u,p.slack⟩
  exact solve_ok svc y (H.correct h) (first_small (le_of_eq v.length_eq.symm) _ _) w (by omega)

def restore (alg : Algorithm V K) (v : Axis V) (σ : V → V) (owner : V → Option V)
    (g : V → V) (T : Agenda V) (X : Matrix V V K) (s : ℕ) (w : Tiny.Work V K) := do
  let d ← fuel v
  let τ ← arrange v σ
  let r ← ref T.last
  let k ← ref r.key
  let t ← tab v fun _ => ref r
  let f ← ref (Groups.mk k t)
  let y ← solve alg v σ owner g τ T X s w d f
  WeakPrice.finish v k y

def fee (n κ s : ℕ) := 100+160*n+solveFee n κ s (depth n)+100*(n+1)^2

private theorem credit (h : v.len ≤ n) :
    19+v.len*31+1+(26+v.len*111+1+(2+(2+(4+v.len*(1+4)+1+
      (2+(solveFee n κ s (depth v.len)+1+100*(n+1)^2)))))) ≤ fee n κ s := by
  have t := Nat.mul_le_mul_right (bodyFee n κ s) (depth_mono h)
  unfold fee solveFee; omega

theorem restore_ok (svc : Gliding.Weak.Service n κ alg) (p : Parameters H v n)
    (o : Original ξ x L) (w : Bottom ξ m ((s:ℤ)+debit (depth v.len) s) w₀) :
    (restore alg v ξ.mate ξ.bank.owner ξ.low.m T ξ.reads s w₀).Ensures
      (Done ξ m s x L) (fee n κ s) := by
  unfold restore
  refine Ensures.mono ?_ (credit p.size)
  refine Pulse.fixed (fuel_val v) (fuel_time v) ?_
  refine Pulse.after_time (arrange_time ..) ?_
  refine Pulse.local_read (Pulse.local_read ?_)
  have t : (tab v fun _ => ref T.last).time ≤ 4+v.len*(1+4) :=
    tab_le v (n:=1) (fun _ => le_rfl)
  refine Pulse.after_time t (Pulse.local_read ?_)
  refine (solved svc p o (arrange_value v p.room) w).then_do ?_
  exact fun _ h => ended o h v p.size
end
end FastLDMI.Tier.Balance
