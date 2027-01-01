import FastLDMI.Tier.Target.Prepare

/-! # Distributing the requested rows over vacant singleton slots -/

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

def load (v : Axis V) : List V → List (V × V) → Pulse (Slots V)
  | [],_ => do
    let _ ← ref false
    tab v fun _ => ref none
  | _::_,[] => do
    let _ ← ref true
    let _ ← ref false
    tab v fun _ => ref none
  | i::l,h::r => do
    let _ ← ref true
    let _ ← ref true
    let a ← ref i
    let b ← ref h
    let _ ← ref l
    let _ ← ref r
    let u ← load v l r
    let z ← ref (some b)
    Pulse.put u a z

theorem load_time (v : Axis V) (l : List V) (D : List (V × V)) :
    (load v l D).time ≤ 8+v.len*5+l.length*20 := by
  have a := tab_le v (p:=fun _ => ref (none : Option (V × V))) (n:=1) (fun _ => le_rfl)
  rw [show 1+4=5 from rfl] at a
  induction l generalizing D with
  | nil => simp only [load,bind_time,ref_time,List.length_nil];omega
  | cons i l ih =>
    cases D with
    | nil => simp only [load,bind_time,ref_time,List.length_cons];omega
    | cons j r =>
      simp only [load,bind_time,bind_val,ref_time,ref_val,Pulse.put,List.length_cons]
      have := ih r; omega

theorem assign (v : Axis V) (l : List V) (D : List (V × V))
    (a : l.Nodup) (b : D.length ≤ l.length) :
    (∀ i z, (load v l D).val i = some z → i ∈ l ∧ z ∈ D) ∧
      ∀ z ∈ D, ∃ i, (load v l D).val i = some z := by
  induction l generalizing D with
  | nil =>
    cases D with
    | nil => exact ⟨fun _ _ r => by contradiction,by simp⟩
    | cons => simp at b
  | cons i l ih =>
    cases D with
    | nil => exact ⟨fun _ _ r => by contradiction,by simp⟩
    | cons z D =>
      obtain ⟨u,w⟩ := List.nodup_cons.mp a
      obtain ⟨c,d⟩ := ih D w (by simpa using b)
      simp only [load,bind_val,ref_val,Pulse.put]
      constructor
      · intro j o r
        by_cases t : j = i
        · subst j
          rw [Function.update_self,Option.some.injEq] at r
          subst o; exact ⟨List.mem_cons_self,List.mem_cons_self⟩
        rw [Function.update_of_ne t] at r
        exact ⟨List.mem_cons_of_mem _ (c _ _ r).1,List.mem_cons_of_mem _ (c _ _ r).2⟩
      intro h r
      rcases List.mem_cons.mp r with rfl|q
      · exact ⟨i,Function.update_self ..⟩
      obtain ⟨j,y⟩ := d _ q
      exact ⟨j,by rw [Function.update_of_ne (show j ≠ i from fun p => u (p ▸ (c _ _ y).1)),y]⟩

theorem Available.load (v : Axis V) {l : List V} (p : Available σ l)
    (b : D₀.length ≤ (singles σ).card) : Loaded σ D₀ (Target.load v l D₀).val := by
  obtain ⟨a,d⟩ := assign v l D₀ p.distinct (by rw [p.card];exact b)
  refine ⟨?_,fun _ _ t => d _ t⟩
  intro i h j r
  exact ⟨p.slots _ (a _ _ r).1,(a _ _ r).2⟩
end
end FastLDMI.Tier.Target
