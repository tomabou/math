import FastLDMI.Balance.Account

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.River
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {g : Grove.Code.Result V K} {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {Y : Matrix W V K}

open Crest Pulse
variable {v : Axis V} {w : Axis W} {Z : Matrix V W K} {ρ : List (Event V K)}
open Rise
variable {T : MM.Seed} {R β c y₀ u₀ v₀ : ℕ} {J : Finset V}
    {Z₀ : Matrix V W K} {fast : Bool}

variable {e₀ : Current.Entry V K} {l₀ l₁ l₂ : List (Current.Entry V K)} {x₀ : Store V K}
    {U : Type} [DecidableEq U] [Fintype U] {e : U → V} {Y₀ Y₁ : Matrix V V K}
    {g₀ : V → K} {f' : V → K}
variable {S : V → Answer V K} {Y₂ : V → Matrix V V K} {F : V → Store V K}


open Atlas
variable {X₀ X₁ X₂ X₃ : Ink V K} {H : Matrix V V K} {I : Finset V}
    {x₁ x₂ x₃ : Store V K}
variable [DecidableEq K]


variable {A₀ : Type}

def chain (l r : List A₀) := roll l ref r Pulse.cons

theorem chain_val (l r : List A₀) : (chain l r).val = l ++ r := by
  rw [chain,roll_val]
  induction l with
  | nil => rfl
  | cons i l h => rw [List.foldr_cons,List.cons_append,← h]; rfl

theorem chain_time (l r : List A₀) : (chain l r).time ≤ 3+l.length*12 :=
  roll_le (n:=1) (m:=5) l r Pulse.cons (fun _ => le_rfl) (fun _ _ => le_rfl)

def cut (l : List A₀) : List A₀ → Pulse (List A₀ × List A₀)
  | [] => do
    let _ ← ref false
    Pulse.join [] l
  | [_] => do
    let _ ← ref true
    let _ ← ref false
    Pulse.join [] l
  | _ :: _ :: r => do
    let _ ← ref true
    let _ ← ref true
    let _ ← ref r
    inspect l (fun _ => Pulse.join [] []) (fun i t => do
      let u ← cut t r
      let b ← Pulse.fst u
      let s ← Pulse.cons i b
      let e ← Pulse.snd u
      Pulse.join s e)

theorem cut_ok (l r : List A₀) (m : r.length ≤ 2*l.length) :
    (cut l r).val = (l.take (r.length/2),l.drop (r.length/2)) ∧
    (cut l r).time ≤ 8+r.length*20 := by
  induction r using List.twoStepInduction generalizing l with
  | nil => simp [cut,Pulse.join]
  | singleton => simp [cut,Pulse.join]
  | cons_cons x y r ih =>
    cases l with
    | nil => simp at m
    | cons i l =>
      simp only [List.length_cons] at m
      obtain ⟨g,d⟩ := ih l (by omega)
      constructor
      · simp [cut,inspect,Pulse.join,Pulse.cons,Pulse.fst,Pulse.snd,g,
          show (r.length+1+1)/2 = r.length/2+1 by omega]
      simp only [cut,inspect,bind_time,ref_time,Pulse.join,Pulse.cons,Pulse.fst,Pulse.snd,
        List.length_cons];omega

structure Halves (l : List A₀) (n : ℕ) (p : List A₀ × List A₀) : Prop where
  split : p.1 ++ p.2 = l
  left : 0 < p.1.length
  right : 0 < p.2.length
  left_le : p.1.length ≤ 2^n
  right_le : p.2.length ≤ 2^n

theorem halves {l : List A₀} (a : 1 < l.length) (b : l.length ≤ 2^(n+1)) :
    Halves l n (cut l l).val := by
  rw [(cut_ok _ _ (by omega)).1]
  rw [pow_succ] at b
  constructor
  · exact List.take_append_drop _ _
  all_goals simp only [List.length_take,List.length_drop];omega


end
end FastLDMI.River
