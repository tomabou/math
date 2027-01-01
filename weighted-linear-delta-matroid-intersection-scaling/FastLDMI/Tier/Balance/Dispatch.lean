import FastLDMI.Tier.Balance.Classify

/-! # Quadratic-time subdivision of every active group -/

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

def splitCode (v : Axis V) (p : V → Option (Cut V)) (d : Groups V) := do
  let g ← ref d.key
  let f ← tab v (sideCode v p g)
  let u ← represent v g f false
  let w ← represent v g f true
  classify v p u w d f

def Proper (H : Sequence ξ s T) (d : Groups V) (n : ℕ)
    (o : Groups V × RestorePrice.Move V) :=
  Correct H o.1 ∧ Small ξ.low.m o.1.key n ∧
    RestorePrice.Branch ξ s (H.jobs d) (H.jobs o.1) o.2

theorem splitCode_ok (v : Axis V) (z : Correct H d₀) (a : Small ξ.low.m d₀.key (n+1))
    (q : Chosen T ξ.low.m d₀.key p₀) :
    (splitCode v p₀ d₀).Ensures (Proper H d₀ n) (52+v.len*144) := by
  have t : (tab v (sideCode v p₀ d₀.key)).val = side p₀ d₀.key := funext (sideCode_val v p₀ d₀.key)
  unfold splitCode
  have c : 2+(4+v.len*(28+4)+1+(8+v.len*30+1+(8+v.len*30+1+(27+v.len*52)))) ≤
      52+v.len*144 := by omega
  refine Ensures.mono ?_ c
  refine Pulse.local_read ?_
  refine Pulse.fixed t (tab_le v (sideCode_time v _ _)) ?_
  refine Pulse.after_time (represent_time ..) ?_
  refine Pulse.after_time (represent_time ..) ?_
  refine ⟨?_,classify_time ..⟩
  rw [classify_val]
  have y := SplitAt.mk z q (represent_ok v p₀ d₀.key false) (represent_ok v p₀ d₀.key true)
  exact ⟨y.result,next_small y a,y.branch⟩

def dispatch (v : Axis V) (g : V → V) (T : Agenda V) (d : Groups V) := do
  let k ← ref d.key
  let L ← ref T.choices
  let p ← choose v g k L
  splitCode v p d

private theorem quota (v₀ : v.len ≤ n) (l : T.choices.length ≤ 3*n) :
    2+(2+(22+v.len*54+T.choices.length*(31+v.len*104)+1+(52+v.len*144))) ≤
      400*(n+1)^2 := by
  linarith [Nat.mul_le_mul l v₀,Nat.zero_le n,Nat.zero_le (n*n)]

theorem dispatch_ok (v : Axis V) (v₀ : v.len ≤ n) (l : T.choices.length ≤ 3*n)
    (z : Correct H d₀) (a : Small ξ.low.m d₀.key (b+1)) :
    (dispatch v ξ.low.m T d₀).Ensures (Proper H d₀ b) (400*(n+1)^2) := by
  unfold dispatch
  refine Ensures.mono ?_ (quota v₀ l)
  refine Pulse.local_read (Pulse.local_read ?_)
  refine Pulse.after_time (choose_time ..) ?_
  exact splitCode_ok v z a (choose_ok v _ _ T)
end
end FastLDMI.Tier.Balance
