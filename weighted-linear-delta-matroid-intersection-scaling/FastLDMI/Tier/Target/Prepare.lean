import FastLDMI.Tier.Target.Place

/-! # Quadratic schedule construction and enumeration of free test seats -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Target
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



variable {η : Words V} {D₀ D₁ D₂ : List (V × V)} {σ₀ : Slots V}

variable {Φ : V → Finset V}

variable {r₀ : Layout V} {d₀ : ℕ}


open Pulse

def queueCode (v : Axis V) (Φ : V → Finset V) (d₀ : ℕ) :=
  roll v.indices ref (Layout.empty V) (place v Φ d₀)

theorem queueCode_val (v : Axis V) (Φ : V → Finset V) (d₀ : ℕ) :
    (queueCode v Φ d₀).val = queue v Φ d₀ v.indices := by
  simp only [queueCode,roll_val,ref_val,place_val,queue]

theorem queueCode_time (v : Axis V) (Φ : V → Finset V) (d₀ : ℕ) :
    (queueCode v Φ d₀).time ≤ 3+v.len*(1+(48+v.len*53)+6) :=
  roll_le v.indices (Layout.empty V) _ (n:=1) (fun _ => le_rfl) (place_time v Φ d₀)

structure Available (σ : V → V) (l : List V) : Prop where
  distinct : l.Nodup
  slots : ∀ i ∈ l, σ i = i
  card : l.length = (singles σ).card

theorem available (v : Axis V) (σ : V → V) :
    Available σ (collect v (singles σ)).val := by
  obtain ⟨a,b,c⟩ := Tiny.collect_card v (singles σ)
  exact ⟨a,fun i t => in_singles.mp ((b i).mp t),c⟩

variable [DecidableEq K]

def prepare (v : Axis V) (σ g : V → V) (η : Words V) (X : Matrix V V K) := do
  let F ← index v σ g η X
  let d ← screen v σ false
  let n ← tally v d
  let l ← collect v d
  let a ← queueCode v F n
  Pulse.join a l

private theorem setup (h : v.len ≤ n) :
    100*(n+1)^2+1+(4+v.len*15+1+(3+v.len*21+1+(3+v.len*27+1+
      (3+v.len*(1+(48+v.len*53)+6)+1+4)))) ≤ 200*(n+1)^2 := by
  linarith [Nat.mul_le_mul h h,Nat.zero_le (n*n)]

theorem prepare_ok (v : Axis V) (h : v.len ≤ n) (f : Frame ξ α η)
    (y : Tiny.seats ξ.mate) :
    (prepare v ξ.mate α.key η ξ.reads).Ensures
      (fun o => Plan ξ α o.1 ∧ Available ξ.mate o.2) (200*(n+1)^2) := by
  unfold prepare
  refine Ensures.mono ?_ (setup h)
  refine Pulse.after_time (index_time v _ _ _ _ h) ?_
  refine Pulse.fixed (screen_neg ..) (screen_time ..) ?_
  refine Pulse.fixed (tally_val ..) (tally_time ..) ?_
  refine Pulse.after_time (collect_le ..) ?_
  refine Pulse.fixed (queueCode_val ..) (queueCode_time ..) ?_
  exact ⟨⟨queue_plan v (index_exact v f) f y,available v _⟩,le_rfl⟩
end
end FastLDMI.Tier.Target
