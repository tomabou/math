import FastLDMI.Global.Lineup.Context

/-! # Processing one contiguous block at the boundary of the retained forest -/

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

def piece (phase : Bool) (q : Device V W) (solver : Solver K) (mate : V → V)
    (keep : Mask V) (B : Script V W K) (x : Cot.Physical V W K) := do
  let l ← trim keep B
  Pulse.inspect l (fun _ => ref x) (act phase q solver mate · · x)

theorem work_piece {B : Script V W K} {X Y : Cot.Physical V W K}
    (e : (trim keep B).val = b::S)
    (t : (act phase q₀ solver m b S X).Ensures (· = Y) n) :
    (piece phase q₀ solver m keep B X).Ensures (· = Y) (8+B.length*30+n) := by
  unfold piece
  apply Ensures.mono
  · apply Pulse.fixed e (trim_time ..)
    exact ⟨t.1,Nat.add_le_add_left t.2 4⟩
  omega

theorem piece_ok (z : Sweep phase q₀.c q₀.ω solver P keep (b::S) R₀ F₀ R₁ F₁)
    (g : Adequate q₀ K β R) (c : Context q₀ R₂ P keep R (b::S))
    (t : Sync phase R₂ R₀ (b::S)) (u : Block q₀.c.v b S) :
    let y := piece phase q₀ solver P.mate keep (b::S) (lower phase P R₀ F₀ R₁ F₁)
    y.val = upper phase P R₀ F₀ R₁ F₁ ∧ y.time + 30 ≤ pay q₀ β R keep R₂ (b::S) := by
  have y := c.live _ List.mem_cons_self
  have d := c.closed _ List.mem_cons_self
  have h := minimum q₀ β R keep R₂ b S
  by_cases p : Windowed.Active keep b.toNode
  · obtain ⟨rfl,rfl⟩ := z.skipped (fun _ w => d _ (.self _) p _ (within_cons u.rest y _ w))
    have e := trim_cons (c.run _ List.mem_cons_self) keep S
    rw [if_pos (show keep _ _ from p)] at e
    have := trim_time keep (b::S)
    simp only [piece,lower,upper,ite_self,bind_time,bind_val,e,Pulse.inspect,ref_time,ref_val]
    exact ⟨trivial,by omega⟩
  obtain ⟨l,t',n,w,i,f,k,a⟩ := trimmed c.run u.rest y d p
  subst S
  have b₀ : b::l ⊆ b::(l++t') :=
    List.cons_subset_cons _ (List.subset_append_left ..)
  have s := c.within b₀
  rw [← List.cons_append] at z
  have v := Sweep_prefix (q₀:=q₀) z a
  by_cases x : Leaf b.toNode
  · obtain rfl := leaf_case x f
    have d := work_piece i (leaf_act v (s.run _ List.mem_cons_self) p x)
    have q := d.2
    unfold Cot.rate at q
    have m := g.size
    exact ⟨d.1,by omega⟩
  have r := adjusted u.first y k q₀ β R R₂ t'
  have l₀ : Segment q₀.c R₂ P b l n := ⟨x,y,f,s.saved _ List.mem_cons_self⟩
  have q := work_piece i (chain_act l₀ g (s.height _ List.mem_cons_self) v s.run k (t.within b₀))
  exact ⟨q.1,by have := q.2;omega⟩

end
end FastLDMI.Global.Lineup
