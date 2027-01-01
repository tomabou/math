import FastLDMI.Global.Cache.Memory

/-! # First installation and its exact debt at activation -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Cache
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault Windowed Strip Payout Passage Lineup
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
variable {q₀ : Device V W} {U₀ Z₀ : Matrix W W K}
variable {R₃ : Register V W K} {F₃ : Matrix W V K}
variable {x₀ x₁ : Memory V W K}
    {q₁ : Device V W}

def start (q : Device V W) (solver : Solver K) (T : Store V K) (mate : V → V)
    (B : Matrix V V K) : Pulse (Memory V W K) := do
  let pr ← organize q T
  let S ← Pulse.fst pr
  let w ← Pulse.snd pr
  let k ← Slate.empty q.c.v false
  let a ← fresh q B
  let y ← Lineup.run true q solver mate k S a
  let z ← Pulse.join w y
  Pulse.join S z

def issue (q : Device V W) (β R H : ℕ) :=
  3200*(q.ω.len+1)^2 + Lineup.overhead q β R H

theorem start_ok (g : Driver q₀ solver β R N H) (s : Scene P T L N H) :
    let y := start q₀ solver T P.mate P.mat
    Correct q₀ P T y.val ∧
      y.time ≤ issue q₀ β R (H+N) + unitRate q₀ β R * amount q₀ y.val := by
  let v := q₀.c.v
  let k := Windowed.idle V
  let B := program q₀ T
  let E : Register V W K := fun _ _ => none
  let J := Windowed.initial q₀.c.d K
  have z := g.ok.basis
  have a : Whole v q₀.c.γ q₀.c.d univ T B := program_ok z s.view
  obtain ⟨R₀,F₀,u,w⟩ := sweep_up g.licensed s.good s.view (idle_cascade univ T) a
    (ready_idle q₀.c E T)
  have j := Lineup.run_ok a s.view w s.tall g.depth (idle_cascade univ T) g.ok u
  have t : Strip.spent k (debit q₀.c q₀.base R₀) = debit q₀.c q₀.base R₀ := by
    funext; rfl
  have bound : (start q₀ solver T P.mate P.mat).Ensures (· = image P B R₀ F₀)
      (issue q₀ β R (H+N) + unitRate q₀ β R * amount q₀ (image P B R₀ F₀)) := by
    unfold start
    apply Ensures.mono
    · apply Pulse.fixed (organize_val ..) (organize_time z s.view g.ok.size)
      apply after_time (n:=2) le_rfl
      apply after_time (n:=2) le_rfl
      apply Pulse.fixed (Slate.empty_val ..) (Slate.empty_time ..)
      apply Pulse.fixed (fresh_val ..) (fresh_time _ _ g.ok.size)
      apply Pulse.fixed j.1 j.2
      exact ⟨rfl,le_refl 9⟩
    change _ + 1 + (2+1+(2+1+(_+1+(_+1+(Lineup.cost _ _ _ _ k R₀ B + 1 + 9))))) ≤ _
    unfold Lineup.cost
    rw [t]
    simp only [amount,image,Cot.display,issue]
    have e := g.ok.size
    nlinarith only [e,Nat.pow_le_pow_left e 2,Nat.zero_le q₀.ω.len,Nat.zero_le (q₀.ω.len^2)]
  refine ⟨?_,?_⟩
  · rw [bound.1];exact ⟨_,_,_,a,w,rfl⟩
  rw [bound.1];exact bound.2

end
end FastLDMI.Global.Cache
