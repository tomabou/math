import FastLDMI.Global.Passage.Sheet

/-! # Single-pass gathering of an adaptive input stream in reverse order -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Passage
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault Windowed Strip Payout
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ A₁ A₂ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}

open Delivery
variable {R₀ R₁ : Register V W K} {F₀ F₁ : Matrix W V K} {r₀ : W}
    {cell : Spoke.Cell V K} {gift : Gift V W K} {Z : Info V K} {buckets : Finset ℕ}
    {G : Depot.Grid V W} {pool : List W}

variable {c₀ : Settings V W}

variable {S₁ S₂ : Script V W K} {R₂ : Register V W K} {F₂ : Matrix W V K}

variable {phase : Bool} {solver : Solver K}

variable {left right mid : Option (Node V K)} {blocks : List (Script V W K)} {δ : ℕ}

variable {stream : Feed.Stream (Plan V W K) W K}

def dispatch (A : Matrix W W K) :
    Script V W K → Feed.Stream (Plan V W K) W K → Pulse (Feed.Stream (Plan V W K) W K)
  | [], carry => do
    let _ ← ref false
    ref carry
  | b::S, carry => do
    let _ ← ref true
    let _ ← ref S
    let y ← ref b.run
    Pulse.cases y (fun _ => ref carry) fun p => do
      let u ← Slate.send A p
      let a ← Pulse.cons u carry
      dispatch A S a

theorem dispatch_ok (z : ∀ b ∈ S, Indexed c₀ b) (g : ∀ b ∈ S, ¬ Leaf b.toNode)
    (P : Input V K) (F : Matrix W V K) (acc : Feed.Stream (Plan V W K) W K) :
    (dispatch (Tape.table F P.mat)ᵀ S acc).Ensures
      (· = (mail c₀.d P F S).reverse ++ acc)
      (3+S.length*50+tally (wing c₀.v) S*18) := by
  induction S generalizing acc with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons b S ih =>
    obtain ⟨t,z⟩ := List.forall_mem_cons.mp z
    obtain ⟨r,g⟩ := List.forall_mem_cons.mp g
    obtain ⟨p,e⟩ := t.branch r
    have v := plan_data t r e
    have a := Slate.sent_time (Tape.table F P.mat)ᵀ p
    rw [v.1] at a
    have u : (Slate.send (Tape.table F P.mat)ᵀ p).val = Slate.packet c₀.d P F p := by
      rw [Slate.sent,v.2.2];rfl
    have l := ih z g (Slate.packet c₀.d P F p :: acc)
    rw [mail_cons _ _ _ e,List.reverse_cons,List.append_assoc]
    simp only [dispatch,Ensures,bind_val,bind_time,ref_time,ref_val,e,
      Pulse.cases,Pulse.cons,u,tally_cons,List.length_cons,add_mul]
    exact ⟨l.1,by have := l.2; omega⟩

end
end FastLDMI.Global.Passage
