import FastLDMI.Global.Lineup.Price

/-! # Dispatching to the direct leaf solver or the grouped solver -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Lineup
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault Windowed Strip Payout Passage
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

def lower (p : Bool) (P : Input V K) (R₀ : Register V W K) (F₀ : Matrix W V K)
    (R₁ : Register V W K) (F₁ : Matrix W V K) :=
  if p then Cot.display P R₁ F₁ else Cot.display P R₀ F₀

def upper (p : Bool) (P : Input V K) (R₀ : Register V W K) (F₀ : Matrix W V K)
    (R₁ : Register V W K) (F₁ : Matrix W V K) :=
  if p then Cot.display P R₀ F₀ else Cot.display P R₁ F₁

def Sync (p : Bool) (R R₀ : Register V W K) (S : Script V W K) :=
  if p then Passage.Follows R R₀ S else R = R₀

def act (p : Bool) (q : Device V W) (solver : Solver K) (mate : V → V)
    (b : Entry V W K) (S : Script V W K) (x : Cot.Physical V W K) := do
  let r ← Pulse.ref b.run
  Pulse.cases r (fun _ => Cot.run p q.c.v q.ω q.c.d mate b x) fun _ =>
    Pulse.test p (fun _ => create q solver b S x) (fun _ => retire q b S x)

theorem leaf_act (e : Sweep phase q₀.c q₀.ω solver P keep [b] R₀ F₀ R₁ F₁)
    (r : Indexed q₀.c b) (p : ¬ Windowed.Active keep b.toNode)
    (u : Leaf b.toNode) :
    (act phase q₀ solver P.mate b [] (lower phase P R₀ F₀ R₁ F₁)).Ensures
      (· = upper phase P R₀ F₀ R₁ F₁) (10+Cot.rate q₀.c.v q₀.ω) := by
  cases e with
  | cons z s =>
    cases s
    have y := z.action p
    have f := r.simple u
    cases phase <;> simp only [Windowed.Action,f,if_true,Bool.false_eq_true,if_false] at y
    · have t := y.2
      unfold Cot.Did at t
      simp only [act,lower,upper,bind_val,bind_time,ref_time,ref_val,f,Pulse.cases,
        Bool.false_eq_true,if_false,Ensures]
      exact ⟨t.1,by have := t.2;omega⟩
    unfold Cot.Did at y
    simp only [act,lower,upper,bind_val,bind_time,ref_time,ref_val,f,Pulse.cases,if_true,Ensures]
    exact ⟨y.1,by have := y.2;omega⟩

theorem chain_act (s : Segment q₀.c R₂ P b S right)
    (g : Adequate q₀ K β R) (h : depth b.toNode ≤ R*q₀.base)
    (z : Sweep phase q₀.c q₀.ω solver P keep (b::S) R₀ F₀ R₁ F₁)
    (r : Runnable q₀.c (b::S)) (k : ClearKeys keep (b::S))
    (t : Sync phase R₂ R₀ (b::S)) :
    (act phase q₀ solver P.mate b S (lower phase P R₀ F₀ R₁ F₁)).Ensures
      (· = upper phase P R₀ F₀ R₁ F₁) (10+Passage.charge q₀ β R b S R₂) := by
  obtain ⟨_,e⟩ := (r _ List.mem_cons_self).branch s.first
  cases phase
  · change R₂ = R₀ at t;subst R₂
    have y := retire_ok s g h z r k
    simp only [act,lower,upper,bind_val,bind_time,ref_time,ref_val,e,Pulse.cases,
      test_val,test_time,Bool.false_eq_true,if_false,Ensures]
    exact ⟨y.1,by have := y.2;omega⟩
  have y := create_ok s g h r (Passage.assembled s r g.basis z k t)
  simp only [act,lower,upper,bind_val,bind_time,ref_time,ref_val,e,Pulse.cases,
    test_val,test_time,if_true,Ensures]
  exact ⟨y.1,by have := y.2;omega⟩

end
end FastLDMI.Global.Lineup
