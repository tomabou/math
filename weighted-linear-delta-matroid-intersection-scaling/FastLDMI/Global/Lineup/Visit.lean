import FastLDMI.Global.Lineup.Piece

/-! # Two traversals of the same block partition -/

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

def visit (phase : Bool) (q : Device V W) (solver : Solver K) (mate : V → V) (keep : Mask V) :
    List (Script V W K) → Cot.Physical V W K → Pulse (Cot.Physical V W K)
  | [], x => do
    let _ ← ref false
    ref x
  | B::Bs,x => do
    let _ ← ref true
    let b ← ref B
    let _ ← ref Bs
    Pulse.test phase (fun _ => do
      let y ← visit phase q solver mate keep Bs x
      piece phase q solver mate keep b y) (fun _ => do
      let y ← piece phase q solver mate keep b x
      visit phase q solver mate keep Bs y)

theorem traverse (k : Blocks q₀.c.v S blocks)
    (z : Sweep phase q₀.c q₀.ω solver P keep S R₀ F₀ R₁ F₁)
    (g : Adequate q₀ K β R) (c : Context q₀ R₂ P keep R S)
    (t : Sync phase R₂ R₀ S) (u : (keys S).Nodup) :
    (visit phase q₀ solver P.mate keep blocks (lower phase P R₀ F₀ R₁ F₁)).Ensures
      (· = upper phase P R₀ F₀ R₁ F₁) (3+pay q₀ β R keep R₂ S) := by
  induction k generalizing R₀ F₀ with
  | nil =>
    cases z
    cases phase <;> exact ⟨rfl,Nat.le_add_right ..⟩
  | @cons b S T l p q ih =>
    obtain ⟨_,_,x,y⟩ := z.split
    have m := ih y (c.within (List.subset_append_right ..)) (t.next (q₀:=q₀) x u)
      (by rw [keys,List.map_append,List.nodup_append] at u;exact u.2.1)
    obtain ⟨v,w⟩ := piece_ok x g (c.within (List.subset_append_left ..))
      (t.within (List.subset_append_left ..)) p
    rw [pay_add]
    cases phase
    · simp only [visit,bind_val,bind_time,ref_val,ref_time,test_time,test_val,Bool.false_eq_true,
        if_false,Ensures,lower,upper] at v w m ⊢
      rw [v]
      exact ⟨m.1,by have := m.2; omega⟩
    simp only [visit,bind_val,bind_time,ref_val,ref_time,test_time,test_val,if_true,Ensures,
      lower,upper] at v w m ⊢
    rw [m.1]
    exact ⟨v,by have := m.2; omega⟩

def run (phase : Bool) (q : Device V W) (solver : Solver K) (mate : V → V) (keep : Mask V)
    (S : Script V W K) (x : Cot.Physical V W K) := do
  let b ← Strip.make S
  visit phase q solver mate keep b x

end
end FastLDMI.Global.Lineup
