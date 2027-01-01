import FastLDMI.Global.Payout.Prefix

/-! # Entry plans and support for unmarked openings -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Payout
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault Windowed Strip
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

open Finder.Pressure Finder.Shadow
variable {α θ : Wave W}

def Indexed (c₀ : Settings V W) (b : Entry V W K) :=
  b.n = b.scope.card ∧
    match b.tree with
    | .point | .pair .. => b.run = none
    | .fork l φ x _ => ∃ p, b.run = some p ∧
        Slate.Prepared c₀.v c₀.γ c₀.d b.scope b.hub x φ l p

theorem indexed (g : Outline c₀.v c₀.γ c₀.d n A S) :
    ∀ b ∈ S, Indexed c₀ b := by
  induction g with
  | point | pair =>
    intro b y
    obtain rfl := List.mem_singleton.mp y
    exact ⟨rfl,rfl⟩
  | fork _ _ p e _ ih =>
    intro b y
    rcases List.mem_cons.mp y with rfl|k
    · exact ⟨rfl,_,rfl,p⟩
    obtain ⟨i,t,z⟩ := List.mem_flatMap.mp k
    exact ih _ (e.1.2 ▸ List.mem_toFinset.mpr t) _ z

theorem plans (g : Whole c₀.v c₀.γ c₀.d E T S) :
    ∀ b ∈ S, Indexed c₀ b := by
  obtain ⟨l,w,t,r,rfl⟩ := g.layout
  intro b y
  obtain ⟨i,z,v⟩ := List.mem_flatMap.mp y
  exact indexed (r _ (t.2 ▸ List.mem_toFinset.mpr z)) _ v

theorem Indexed.simple (k : Indexed c₀ b) (y : Leaf b.toNode) : b.run = none := by
  have u := k.2
  cases e : b.tree <;> simp only [e,Leaf] at u y <;> first | assumption | contradiction

theorem Indexed.branch (k : Indexed c₀ b) (y : ¬ Leaf b.toNode) :
    ∃ p, b.run = some p := by
  have u := k.2
  cases e : b.tree <;> simp only [e,Leaf] at u y <;> try contradiction
  exact ⟨_,u.choose_spec.1⟩

theorem split_charge (z : Indexed c₀ b) (r : Live P b.toNode)
    (keep : Mask V) (D : Finset V) (N : ℕ) (R : Register V W K) :
    spent keep (debit c₀ N R) b ≤
      partBill D (debit c₀ N R) b + impulse c₀ N * fine D keep b := by
  by_cases q : Leaf b.toNode
  · simp [Strip.spent,debit,clear_leaf q]
  obtain ⟨p,w⟩ := z.branch q
  by_cases y : 0 < portion D b.scope
  · simp only [Strip.spent,partBill,if_pos y];split <;> omega
  have h : ¬ (b.scope ∩ D).Nonempty := fun u => y (card_pos.mpr u)
  simp only [Strip.spent,partBill,if_neg y,fine,retired,w,Option.isSome_some,if_true,if_neg h]
  split
  · exact Nat.zero_le _
  simpa using debit_bound c₀ N R r

theorem split_total (z : Whole c₀.v c₀.γ c₀.d E T S) (w : Forest P (inside E) T L)
    (keep : Mask V) (D : Finset V) (N : ℕ) (R : Register V W K) :
    tally (spent keep (debit c₀ N R)) S ≤
      tally (partBill D (debit c₀ N R)) S + impulse c₀ N * tally (fine D keep) S := by
  have u : ∀ b ∈ S, Indexed c₀ b ∧ Live P b.toNode :=
    fun _ p => ⟨plans z _ p,(z.locate p).2.live w⟩
  clear z
  induction S with
  | nil => exact Nat.zero_le _
  | cons b S ih =>
    obtain ⟨x,y⟩ := u b List.mem_cons_self
    rw [tally_cons,tally_cons,tally_cons,mul_add,add_add_add_comm]
    exact Nat.add_le_add (split_charge x y _ _ _ _) (ih (fun _ p => u _ (List.mem_cons_of_mem _ p)))

end
end FastLDMI.Global.Payout
