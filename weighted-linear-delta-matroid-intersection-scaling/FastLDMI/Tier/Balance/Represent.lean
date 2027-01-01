import FastLDMI.Tier.Balance.Choose

/-! # Assigning physical representative keys to both sides -/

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

def sideCode (v : Axis V) (p : V → Option (Cut V)) (k : V → V) (i : V) := do
  let h ← Pulse.read k i
  let o ← Pulse.read p h
  Pulse.cases o (fun _ => ref false) (fun e => do
    let r ← ref e.tick
    let j ← ref e.head
    let g ← ref r.key
    eqTag v g i j)

theorem sideCode_val (v : Axis V) (p : V → Option (Cut V)) (k : V → V) (i : V) :
    (sideCode v p k i).val = side p k i := by
  simp only [sideCode,bind_val,Pulse.read,Pulse.cases,side]
  cases p (k i) <;> rfl

theorem sideCode_time (v : Axis V) (p : V → Option (Cut V)) (k : V → V) (i : V) :
    (sideCode v p k i).time ≤ 28 := by
  simp only [sideCode,bind_time,Pulse.read,Pulse.cases]
  cases p (k i) <;> simp only [bind_time,ref_time,eqTag_time] <;> decide

def offer (k : V → V) (f : V → Bool) (b : Bool) (i : V) (u : V → V) := do
  let a ← Pulse.read f i
  let h ← Pulse.read k i
  let q ← Pulse.xor a b
  test q (fun _ => ref u) (fun _ => Pulse.put u h i)

theorem offer_val (k : V → V) (f : V → Bool) (b : Bool) (i : V) (u : V → V) (h : V) :
    (offer k f b i u).val h = if k i = h ∧ f i = b then i else u h := by
  simp only [offer,bind_val,Pulse.read,Pulse.xor,decide_eq_true_eq,test_val,ref_val,Pulse.put]
  by_cases t : f i = b
  · by_cases e : k i = h
    · subst h; simp [t]
    simp [Function.update_of_ne (Ne.symm e),e,t]
  simp [t]

theorem offer_time (k : V → V) (f : V → Bool) (b : Bool) (i : V) (u : V → V) :
    (offer k f b i u).time ≤ 18 := by
  simp only [offer,bind_time,Pulse.read,Pulse.xor,test_time,ref_time,Pulse.put]
  split <;> decide

def represent (v : Axis V) (k : V → V) (f : V → Bool) (b : Bool) := do
  let a ← tab v ref
  roll v.indices ref a (offer k f b)

theorem represent_time (v : Axis V) (k : V → V) (f : V → Bool) (b : Bool) :
    (represent v k f b).time ≤ 8+v.len*30 := by
  have h := tab_le v (p:=ref) (n:=1) (fun _ => le_rfl)
  have r := roll_le (p:=ref) v.indices (tab v ref).val _ (n:=1)
    (fun _ => le_rfl) (offer_time k f b)
  change _ ≤ 3+v.len*(1+18+6) at r
  simp only [represent,bind_time];omega

theorem rolled (k : V → V) (f : V → Bool) (b : Bool) (h : V) (l : List V) (x : V → V)
    (u : ∃ i ∈ l, k i = h ∧ f i = b) :
    let r := (roll l ref x (offer k f b)).val h
    k r = h ∧ f r = b := by
  induction l with
  | nil => simp at u
  | cons i l ih =>
    change k ((offer k f b i (roll l ref x (offer k f b)).val).val h) = h ∧
      f ((offer k f b i (roll l ref x (offer k f b)).val).val h) = b
    rw [offer_val]
    split
    · assumption
    rename_i e
    apply ih
    obtain ⟨j,r,y⟩ := u
    rcases List.mem_cons.mp r with rfl|r
    · exact (e y).elim
    exact ⟨j,r,y⟩

theorem represent_ok (v : Axis V) (p : V → Option (Cut V)) (k : V → V) (b : Bool) :
    Leads p k b (represent v k (side p k) b).val := by
  rintro h ⟨i,r,a⟩
  exact rolled k _ _ h v.indices (tab v ref).val ⟨i,v.contains i,r,a⟩
end
end FastLDMI.Tier.Balance
