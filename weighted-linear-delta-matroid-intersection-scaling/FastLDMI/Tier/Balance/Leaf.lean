import FastLDMI.Tier.Balance.Dispatch

/-! # Starting a one-component owner with the actual bottom repair -/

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


def Bottom (ξ : Base V K) (m : ℕ) (δ : ℤ) :=
  Tiny.Result m δ ξ.Q ξ.bank ξ.low ξ.L ξ.full ξ.reads

theorem relabel (w : Zone ξ m δ g w₀ M A) (v : Merges g k) (u : Merges k g)
    (l : Merges k ξ.top.m) (t : Clean ξ.mate k) : Zone ξ m δ k w₀ M A := by
  have zero : Sectional.enter g k w₀.links = 0 := by
    ext i j
    by_contra n
    exact n (enter_between v _ _ _ (u (enter_align v _ n)))
  have r : Respects (-w₀.output.q) w₀.output.q (Sectional.enter g k w₀.links) := by
    rw [zero];exact fun _ _ n => (n rfl).elim
  have h := w.merge v l t r
  simp only [WeakPrice.union,WeakPrice.join,zero,zero_add] at h
  exact h

theorem leaf_ready (z : Correct H d₀) (y : Small ξ.low.m d₀.key 0)
    (w : Bottom ξ m δ w₀) : Ready ξ m δ (H.jobs d₀) w₀ s := by
  obtain ⟨M,A,p,r,t⟩ := w
  have u := start_zone (ξ:=ξ) p r t
  refine ⟨M,A,relabel u z.first (last_small z y) z.last z.clean,?_⟩
  intro i h j n
  rw [Matrix.mul_apply] at n
  obtain ⟨l,_,a⟩ := exists_ne_zero_of_sum_ne_zero n
  obtain ⟨b,c⟩ := mul_ne_zero_iff.mp a
  have f := p.above c
  have g : ((H.jobs d₀).tip i).q j ≤ ξ.low.q l + s := (z.sound.drift i).upper b
  omega

theorem relax (v₀ : Ready ξ m δ α w₀ l) (u : w ≤ δ) :
    Ready ξ m w α w₀ l := by
  obtain ⟨M,A,v,r⟩ := v₀
  exact ⟨M,A,v.relax u,r⟩

open Pulse

def words (v : Axis V) (d : Groups V) := do
  let t ← ref d.tick
  let a ← tab v fun i => do
    let r ← Pulse.read t i
    ref r.rows
  let b ← tab v fun i => do
    let r ← Pulse.read t i
    ref r.price
  ref (Target.Words.mk a b)

theorem words_val (v : Axis V) (d : Groups V) : (words v d).val = d.words := rfl

theorem words_time (v : Axis V) (d : Groups V) :
    (words v d).time ≤ 13+v.len*18 := by
  have w := tab_le v (p:=fun i => do
    let r ← Pulse.read d.tick i
    ref r.rows) (n:=5) (fun _ => le_rfl)
  have h := tab_le v (p:=fun i => do
    let r ← Pulse.read d.tick i
    ref r.price) (n:=5) (fun _ => le_rfl)
  simp only [words,bind_time,ref_time,ref_val]; omega
end
end FastLDMI.Tier.Balance
