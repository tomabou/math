import FastLDMI.Tier.Balance.Candidate

/-! # A deterministic scan for one cut per active owner -/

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

def decideAt (t a : V → ℕ) (e : Cut V) (p : V → Option (Cut V)) (h : V) := do
  let m ← Pulse.read t h
  let r ← Pulse.read a h
  let b ← fairCode m r
  test b (fun _ => ref (some e)) (fun _ => Pulse.read p h)

def visit (v : Axis V) (g k : V → V) (t : V → ℕ) (e : Cut V) (p : V → Option (Cut V)) := do
  let a ← candidate v g k e
  tab v (decideAt t a e p)

theorem decideAt_time (t a : V → ℕ) (e : Cut V) (p : V → Option (Cut V)) (h : V) :
    (decideAt t a e p h).time ≤ 41 := by
  have y := fairCode_time (t h) (a h)
  simp only [decideAt,bind_time,Pulse.read,ref_time,test_time]
  split <;> omega

theorem visit_time (v : Axis V) (g k : V → V) (t : V → ℕ) (e : Cut V) (p : V → Option (Cut V)) :
    (visit v g k t e p).time ≤ 24+v.len*104 := by
  have y := candidate_time v g k e
  have z := tab_le v (decideAt_time t (candidate v g k e).val e p)
  simp only [visit,bind_time];omega

theorem visit_yes (v : Axis V) (a : good g k h c₀) (p : V → Option (Cut V)) :
    (visit v g k (mass g k) c₀ p).val h = some c₀ := by
  simp only [visit,bind_val,tab_val,decideAt,test_val,Pulse.read,ref_val,
    candidate_val]
  exact if_pos ((fairCode_val ..).mpr a)

theorem visit_no (v : Axis V) (a : ¬good g k h c₀) (p : V → Option (Cut V)) :
    (visit v g k (mass g k) c₀ p).val h = p h := by
  simp only [visit,bind_val,tab_val,decideAt,test_val,Pulse.read,ref_val,
    candidate_val]
  exact if_neg (mt (fairCode_val ..).mp a)

def choose (v : Axis V) (g k : V → V) (es : List (Cut V)) := do
  let t ← total v g k
  let p ← tab v fun _ => ref none
  roll es ref p (visit v g k t)

theorem choose_prop (v : Axis V) (g k : V → V) (es : List (Cut V)) (h : V) :
    (∀ e, (choose v g k es).val h = some e → e ∈ es ∧ good g k h e) ∧
    ((choose v g k es).val h = none → ¬∃ e ∈ es, good g k h e) := by
  simp only [choose,bind_val,total_val]
  induction es with
  | nil => simp [roll,tab_val]
  | cons i l ih =>
    let p := (roll l ref (tab v fun _ => ref none).val (visit v g k (mass g k))).val
    change (∀ e, (visit v g k (mass g k) i p).val h = some e → _) ∧
      ((visit v g k (mass g k) i p).val h = none → _)
    by_cases t : good g k h i
    · rw [visit_yes v t];simp [t]
    rw [visit_no v t]
    refine ⟨fun e r => ⟨List.mem_cons_of_mem _ (ih.1 e r).1,(ih.1 e r).2⟩,?_⟩
    rintro n ⟨e,r,y⟩
    rcases List.mem_cons.mp r with rfl|q
    · exact t y
    exact ih.2 n ⟨e,q,y⟩

theorem choose_ok (v : Axis V) (g k : V → V) (T : Agenda V) :
    Chosen T g k (choose v g k T.choices).val :=
  ⟨fun h => (choose_prop v g k _ h).1,fun h => (choose_prop v g k _ h).2⟩

theorem choose_time (v : Axis V) (g k : V → V) (es : List (Cut V)) :
    (choose v g k es).time ≤ 22+v.len*54+es.length*(31+v.len*104) := by
  have a := total_time v g k
  have b := tab_le v (p:=fun _ => ref (none : Option (Cut V))) (n:=1) (fun _ => le_rfl)
  have r := roll_le (p:=ref) es (tab v fun _ => ref none).val _ (n:=1)
    (fun _ => le_rfl) (visit_time v g k (total v g k).val)
  simp only [choose,bind_time];linarith
end
end FastLDMI.Tier.Balance
