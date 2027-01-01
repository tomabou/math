import FastLDMI.Tier.RestorePrice.Assemble

/-! # A complete charged first pass including all contacts of one parallel level -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.RestorePrice
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak WeakPrice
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

variable {s : ℕ} {α β : Jobs V K} {ρ : Move V}



open Pulse

def contact (alg : Algorithm V K) (v : Axis V) (w : Tiny.Work V K)
    (σ : V → V) (owner : V → Option V) (g k τ : V → V) (ρ : Move V) (s : ℕ) := do
  let x ← ref w.output
  let q ← ref x.q
  let X ← ref w.links
  let r ← assemble v g τ ρ q X
  let h ← Pulse.fst r
  let o ← Pulse.snd r
  let p ← Pulse.fst o
  let F ← Pulse.snd o
  let a ← plus s s
  let b ← plus a a
  let w' ← WeakPrice.call alg v w σ owner h p F b
  combine v g k w'

def contactFee (n κ s : ℕ) := callFee n κ (4*s) + 256*(n+1)^2

private theorem credit :
    2+(2+(2+(100*(n+1)^2+1+(2+1+(2+1+(2+1+(2+1+(3+1+(3+1+
      (callFee n κ (4*s)+1+80*(n+1)^2)))))))))) ≤ contactFee n κ s := by
  unfold contactFee
  linarith [Nat.zero_le (n^2),Nat.zero_le n]

theorem contact_ok (svc : Gliding.Weak.Service n κ alg) (v : Axis V) (v₀ : v.len ≤ n)
    (z : Branch ξ s α β ρ) (u : Shuttle ξ.mate τ) (r : Budgeted ξ s)
    (d : Ready ξ m δ β w₀ 0) (l : (8:ℤ)*s ≤ δ) (a : 4*s ≤ n) :
    (contact alg v w₀ ξ.mate ξ.bank.owner β.key α.key τ ρ s).Ensures
      (fun w => Ready ξ m (δ-8*s) α w (10*s)) (contactFee n κ s) := by
  obtain ⟨M,A,t,y⟩ := d
  have h := call_ok svc v v₀ t (z.request u t y r) (by omega) a
  unfold contact
  refine Ensures.mono ?_ credit
  refine Pulse.local_read (Pulse.local_read (Pulse.local_read ?_))
  refine Pulse.fixed (assemble_val _ _ _ _ _ _) (assemble_time _ _ _ _ _ _ v₀) ?_
  refine Pulse.fixed (p:=Pulse.fst _) rfl le_rfl ?_
  refine Pulse.fixed (p:=Pulse.snd _) rfl le_rfl ?_
  refine Pulse.fixed (p:=Pulse.fst _) rfl le_rfl ?_
  refine Pulse.fixed (p:=Pulse.snd _) rfl le_rfl ?_
  refine Pulse.fixed (p:=Pulse.plus _ _) rfl le_rfl ?_
  have e : (Pulse.plus (s+s) (s+s)).val = 4*s := by change s+s+(s+s) = _; omega
  refine Pulse.fixed e le_rfl ?_
  refine h.then_do ?_
  intro y' h'
  exact ⟨by rw [combine_val]; exact z.reduced u t y h',combine_time_total _ _ _ _ v₀⟩
end
end FastLDMI.Tier.RestorePrice
