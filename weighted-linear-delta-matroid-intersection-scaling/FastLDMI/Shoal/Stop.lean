import FastLDMI.Shoal.Mark

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Shoal
open Arms Polar Port Gale Coast Star
open Arms.Portal
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d H : Finset V}
    {f g x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}

variable {l r : List V} {D E : List (Slot V K)}

open TF
variable {m : V → V} {n : ℕ} {F : Book V K n} {j₀ : Fin n → V}


/-- A terminal can be an entry of the multiple-start flag or a fresh
arm by itself. The left summand is exhausted first. -/
abbrev Stop (V : Type) (n : ℕ) := Fin n ⊕ V

namespace Stop

def ok (l : List V) : Stop V n → Prop
  | .inl _ => True
  | .inr i => i ∈ l

def rank (l : List V) : Stop V n → ℕ
  | .inl a => a.val
  | .inr i => n + l.idxOf i

def fromArm (j₀ : Fin n → V) : Stop V n → V := Sum.elim j₀ id
def side (F : Book V K n) : Stop V n → Finset V := Sum.elim F.pick (fun _ => ∅)
def col (F : Book V K n) : Stop V n → V → K := Sum.elim F.arm (unitVec K)

def part (p : V) (F : Book V K n) (j₀ : Fin n → V) (e : Stop V n) :=
  ({p,fromArm j₀ e} : Finset V) ∪ side F e

variable {e e' : Stop V n}

omit [Fintype V] in
theorem inj (z : ok l e) (d : rank l e = rank l e') : e = e' := by
  cases e <;> cases e' <;> simp only [rank,ok,Sum.inl.injEq,Sum.inr.injEq] at *
  · exact Fin.ext d
  · omega
  · omega
  exact (List.idxOf_inj z).mp (Nat.add_left_cancel d)

variable (z : Plan h q B A p H l r P t)
    (b : TJ.Many.Rule q B t ∅ m l B F j₀)
include z b

theorem trial (u : ok l e) : Trial h t l (fromArm j₀ e) (side F e) := by
  cases e with
  | inl a => exact Trial.many z b a
  | inr i => exact ⟨u,empty_subset _,Shape.none _⟩

theorem support (u : ok l e) :
    Coast.Real h (H ∪ t) (part p F j₀ e) := (Trial.ok z (trial z b u)).1

omit z b

theorem blank (m : V → V) (t : Finset V) (x : V → K) :
    TJ.blank (TJ.erased ∅ m t) x := by simp [TJ.blank,TJ.erased]

include z b

theorem down (u : ok l e) (w : x ⬝ᵥ col F e ≠ 0) :
    ∃ e', ok l e' ∧ rank l e' ≤ rank l e ∧
      x ⬝ᵥ axis B (fromArm j₀ e') (side F e') ≠ 0 := by
  cases e with
  | inr i =>
    refine ⟨.inr i,u,le_rfl,?_⟩
    simpa [axis,col,fromArm,side] using w
  | inl a =>
    obtain ⟨k,v⟩ := Book.exists_first (F := F) (r := x) (fun o => w (o a))
    have n := (b.pick k).1
    refine ⟨.inl k,trivial,show k.val ≤ a.val from le_of_not_gt
      (fun h => w (v.1 a h)),?_⟩
    change x ⬝ᵥ axis B (j₀ k) (F.pick k) ≠ 0
    rw [axis,if_neg n.nonempty.ne_empty]
    exact ((n.broken z.tail.clean).signal _ _).mp (b.first x (blank _ _ _) k v)

end Stop


end
end FastLDMI.Shoal
