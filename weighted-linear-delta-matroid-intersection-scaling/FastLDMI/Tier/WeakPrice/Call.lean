import FastLDMI.Tier.WeakPrice.External

/-! # A complete paid lowering operation on the three work arrays -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.WeakPrice
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {z : Store V K} {R : Matrix V V K} {f u : Action V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}

variable {w l : ℤ} {k : V → V}

variable {g₁ g₂ : V → V} {q₁ q₂ : V → ℤ}

variable {X₀ X₁ : Matrix V V K}

variable {u₀ u₁ u₂ : Point V K}

variable {ξ : Base V K} {w₀ w₁ w₂ : Tiny.Work V K}

variable {v : Axis V}


open Pulse

structure Ticket (ξ : Base V K) (g : V → V) (w : Tiny.Work V K) (A : Matrix V V K)
    (k : V → V) (p : V → ℤ) (F : Matrix V V K) (b : ℕ) : Prop where
  slots : SameReal ξ.mate g k
  data : Test w.output ξ.mate k p F b
  support : Supported ξ.low ξ.mate k ξ.cross (F*A) p

def Moved (ξ : Base V K) (m : ℕ) (δ : ℤ) (g : V → V) (w : Tiny.Work V K)
    (M : Polar.Change V K) (A : Matrix V V K) (k : V → V)
    (p : V → ℤ) (F : Matrix V V K) (b : ℕ) (w' : Tiny.Work V K) :=
  ∃ N B, Answer ξ.Q w.output w'.output M N k p F b B ∧ Zone ξ m (δ-2*b) g w' N (B*A)

def call (alg : Algorithm V K) (v : Axis V) (w : Tiny.Work V K)
    (σ : V → V) (owner : V → Option V) (k : V → V) (p : V → ℤ) (F : Matrix V V K)
    (b : ℕ) := do
  let x ← ref w.output
  let o ← perform alg v x σ owner k p F b
  update v w o

def callFee (n κ b : ℕ) := Gliding.Weak.charge n (8*κ+1024) b

private theorem cash {i : ℕ} (w : i ≤ n) :
    2+(fare n κ b+1+(10+(speed i (allowance n κ b)+1+(allowance n κ b+1+1)))) ≤
      callFee n κ b := by
  have p : (n+1)^2 ≤ (n+1)^2 * Numeric.Dispatch.root b :=
    Nat.le_mul_of_pos_right _ (Numeric.Dispatch.root_pos _)
  unfold fare speed allowance callFee Gliding.Weak.charge
  linarith [Nat.mul_le_mul w w,Nat.zero_le (n^2)]

theorem call_ok (svc : Gliding.Weak.Service n κ alg) (v : Axis V) (v₀ : v.len ≤ n)
    (z : Zone ξ m δ g w₀ M A) (u : Ticket ξ g w₀ A k p F b)
    (l : (2:ℤ)*b ≤ δ) (a : b ≤ n) :
    (call alg v w₀ ξ.mate ξ.bank.owner k p F b).Ensures
      (Moved ξ m δ g w₀ M A k p F b) (callFee n κ b) := by
  have c := z.sweep.rename ξ.blank ξ.alternating u.slots
  have h := c.query u.data u.support z.normal z.clear l
  have t := perform_ok svc h v v₀ a
  have e : ξ.Q.mate = ξ.mate := ξ.mates
  rw [e] at t
  unfold call
  refine Ensures.mono ?_ (cash v₀)
  refine Pulse.local_read ?_
  refine t.then_do ?_
  rintro o ⟨d,y,p,N,B,b₀,h₀,f⟩
  have r := update_ok f w₀ v
  refine ⟨?_,r.2⟩
  rw [show (update v w₀ o).val = _ from r.1]
  exact ⟨N,B,h₀,z.turn u.slots h₀ b₀ d y p⟩

end
end FastLDMI.Tier.WeakPrice
