import FastLDMI.ClosedPricing.Targets

/-! Use the same recursive input, the same child state, and the resulting store on the way back up. -/

namespace FastLDMI.ClosedPricing
open LDMI Gliding Arbor Tier
open scoped Matrix
noncomputable section

variable {V T I K : Type}
variable [DecidableEq V] [Field K] [DecidableEq K]

def solve (β : MM.Bank) (v : Axis V) (σ : V → V) (owner : V → Option V)
    (g τ : V → V) (T : Balance.Agenda V) (X : Matrix V V K) (s : ℕ)
    (w : Tiny.Work V K) : ℕ → Balance.Groups V → Pulse (Tiny.Work V K)
  | 0,d => do
    let _ ← Pulse.ref 0
    let e ← Balance.words v d
    let k ← Pulse.ref d.key
    restoreAll β v σ owner k e X s w
  | k+1,d => do
    let _ ← Pulse.minus (k+1) 1
    let o ← Balance.dispatch v g T d
    let h ← Pulse.fst o
    let r ← Pulse.snd o
    let w' ← solve β v σ owner g τ T X s w k h
    let e ← Balance.words v d
    let i ← Pulse.ref h.key
    let j ← Pulse.ref d.key
    level β v σ owner i j τ r e X s w'

theorem solve_eq (β : MM.Bank) (v : Axis V) (σ : V → V) (owner : V → Option V)
    (g τ : V → V) (T : Balance.Agenda V) (X : Matrix V V K) (s : ℕ)
    (w : Tiny.Work V K) (k : ℕ) (d : Balance.Groups V) :
    solve β v σ owner g τ T X s w k d =
      Balance.solve (Gliding.Weak.program β) v σ owner g τ T X s w k d := by
  induction k generalizing d with
  | zero => simp only [solve,Balance.solve,restoreAll_eq]
  | succ k ih => simp only [solve,Balance.solve,ih,level_eq]

/-- The key is kept in its register while the pair containing the key
and tick table is stored. The two pulse operations are enter and bind. -/
def groupRead : List Steps.Event := [.load,.load]
def groupWrite : List Steps.Event := [.allocate,.store,.store]

def initial (v : Axis V) (T : Balance.Agenda V) :
    Pulse ((V → V) × Balance.Groups V) :=
  let r := T.last
  let k := r.key
  let t := Pulse.tab v fun _ => Pulse.ref r
  Pulse.invoke (MM.Result.mk (k,⟨k,t.val⟩) (groupRead.length+t.time+groupWrite.length))

omit [DecidableEq V] in
theorem initial_eq {A : Type} (v : Axis V) (T : Balance.Agenda V)
    (f : (V → V) → Balance.Groups V → Pulse A) :
    (do let a ← initial v T
        f a.1 a.2) =
    (do let r ← Pulse.ref T.last
        let k ← Pulse.ref r.key
        let t ← Pulse.tab v fun _ => Pulse.ref r
        let d ← Pulse.ref (Balance.Groups.mk k t)
        f k d) := by
  apply ClosedActions.bill_injective
  simp only [ClosedActions.bill,initial,Pulse.bind_time,Pulse.bind_val,Pulse.invoke,
    Pulse.ref_time,Pulse.ref_val,groupRead,groupWrite,List.length_cons,List.length_nil]
  congr 1
  omega

def balance (β : MM.Bank) (v : Axis V) (σ : V → V) (owner : V → Option V)
    (g : V → V) (T : Balance.Agenda V) (X : Matrix V V K) (s : ℕ)
    (w : Tiny.Work V K) := do
  let d ← Balance.fuel v
  let τ ← Tier.Weak.arrange v σ
  let a ← initial v T
  let y ← solve β v σ owner g τ T X s w d a.2
  WeakPrice.finish v a.1 y

theorem balance_eq (β : MM.Bank) (v : Axis V) (σ : V → V) (owner : V → Option V)
    (g : V → V) (T : Balance.Agenda V) (X : Matrix V V K) (s : ℕ)
    (w : Tiny.Work V K) :
    balance β v σ owner g T X s w =
      Balance.restore (Gliding.Weak.program β) v σ owner g T X s w := by
  let wrap (d : ℕ) (τ : V → V) (k : V → V) (f : Balance.Groups V) := do
    let y ← solve β v σ owner g τ T X s w d f
    WeakPrice.finish v k y
  have h (d : ℕ) (τ : V → V) := initial_eq v T (wrap d τ)
  simp only [wrap,solve_eq] at h
  simp only [balance,Balance.restore,solve_eq,h]

end
end FastLDMI.ClosedPricing
