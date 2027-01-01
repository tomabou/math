import FastLDMI.Global.Passage.Send

/-! # Reading the inverse stage sequence from the stored register -/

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

def withdraw (R : Register V W K) (S : Script V W K) : Pulse (Pack W K) :=
  roll S (fun b => do
    let h ← ref b.hub
    let n ← ref b.n
    Slate.find R h n) [] (fun y z =>
      Pulse.cases y (fun _ => ref z) fun r => do
        let m ← ref r.pair
        Pulse.cases m (fun _ => ref z) fun t => do
          let u ← Pulse.snd t
          Pulse.cons u z)

theorem withdraw_time (R : Register V W K) (S : Script V W K) :
    (withdraw R S).time ≤ 3 + S.length*40 := by
  unfold withdraw
  apply roll_le (n:=11) (m:=23)
  · exact fun _ => le_rfl
  intro y z
  cases y with
  | none => change 3+1 ≤ 23;decide
  | some r =>
    cases r with
    | mk a p => cases p <;> simp only [Pulse.cases,Pulse.snd,Pulse.cons,bind_time,bind_val,ref_time,ref_val] <;> decide

theorem withdraw_val (z : ∀ b ∈ S, Indexed c₀ b)
    (g : ∀ b ∈ S, ∃ gift : Gift V W K, board R₀ b.toNode = some (save gift)) :
    (withdraw R₀ S).val = along false R₀ S := by
  unfold withdraw
  rw [roll_val]
  induction S with
  | nil => rfl
  | cons b S ih =>
    obtain ⟨t,z⟩ := List.forall_mem_cons.mp z
    obtain ⟨⟨y,k⟩,g⟩ := List.forall_mem_cons.mp g
    unfold board at k
    rw [List.foldr_cons,ih z g]
    simp only [bind_val,ref_val,Slate.find_val,t.1,k,
      along_cons,atStage,board]
    rfl

theorem Segment.lookup (s : Segment c₀ R₀ P b S right) :
    ∀ c ∈ b::S, ∃ gift : Gift V W K, board R₀ c.toNode = some (save gift) := by
  obtain ⟨t,w,e,F,X,k⟩ := s
  intro c p
  obtain ⟨Y,r⟩ := within_held k (within_cons e w _ p)
  have u := stages t w e _ p
  generalize c.toNode = A at r u ⊢
  cases r with
  | point | pair => exact (u trivial).elim
  | fork f => exact ⟨_,f.register⟩

end
end FastLDMI.Global.Passage
