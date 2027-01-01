import FastLDMI.Global.Passage.Assemble

/-! # Cutting a block at the first key whose scope was preserved -/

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

def trim (keep : Mask V) (S : Script V W K) :=
  roll S Pulse.ref [] fun b z => do
    let h ← ref b.hub
    let n ← ref b.n
    let k ← Slate.find keep h n
    Pulse.test k (fun _ => Pulse.ref []) (fun _ => Pulse.cons b z)

theorem trim_time (keep : Mask V) (S : Script V W K) :
    (trim keep S).time ≤ 3+S.length*30 := by
  unfold trim
  apply roll_le (n:=1) (m:=23)
  · intro;exact le_rfl
  intro b z
  simp only [bind_time,ref_val,ref_time,Slate.find_time,Pulse.test_time,Pulse.cons]
  split <;> decide

theorem trim_cons (u : Indexed c₀ b) (keep : Mask V) (S : Script V W K) :
    (trim keep (b::S)).val =
      if keep b.hub b.scope.card then [] else b::(trim keep S).val := by
  simp only [trim,roll_val,List.foldr_cons,bind_val,ref_val,Slate.find_val,u.1,test_val,Pulse.cons]

def AllHeld (keep : Mask V) (S : Script V W K) :=
  ∀ b ∈ S, Windowed.Active keep b.toNode

theorem trimmed (u : Runnable c₀ (b::S)) (g : Chain c₀.v b S right)
    (y : Live P b.toNode) (z : ClosedUnder keep b.toNode)
    (p : ¬ Windowed.Active keep b.toNode) :
    ∃ l t n, S = l++t ∧ (trim keep (b::S)).val = b::l ∧
      Chain c₀.v b l n ∧ ClearKeys keep (b::l) ∧ AllHeld keep t := by
  induction g with
  | final x =>
    refine ⟨[],[],_,rfl,?_,.final x,?_,?_⟩
    · rw [trim_cons (u _ List.mem_cons_self),if_neg (show ¬keep _ _ from p)]
      rfl
    · intro c k;obtain rfl := List.mem_singleton.mp k;exact p
    exact fun _ g => by cases g
  | @cons b c S r e k f ih =>
    rw [trim_cons (u _ List.mem_cons_self),if_neg (show ¬keep _ _ from p)]
    have h := (Strip.same e y).2.2.1
    have x := h.live y
    obtain ⟨_,u⟩ := List.forall_mem_cons.mp u
    by_cases v : Windowed.Active keep c.toNode
    · rw [trim_cons (u _ List.mem_cons_self),if_pos (show keep _ _ from v)]
      refine ⟨[],c::S,_,rfl,rfl,.final e,?_,?_⟩
      · intro d k; obtain rfl := List.mem_singleton.mp k;exact p
      intro d t
      exact z _ h v _ (within_cons f x _ t)
    obtain ⟨l,t,n,w,j,a,m,g⟩ := ih u x (z.smaller h) v
    exact ⟨c::l,t,n,congrArg (List.cons _) w,congrArg (List.cons _) j,.cons e k a,
      List.forall_mem_cons.mpr ⟨p,m⟩,g⟩

end
end FastLDMI.Global.Lineup
