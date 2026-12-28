import GMP.Time.Search.CliffDrive

/-!
# A recorded zone and a jump-table specification
-/

namespace GMP.Search.Cliff

open GMP.Cost GMP.Queries.Digit

variable {E : Type}

def box (p : Strip) (e : E) (i : ℕ) (a : Log) : State E :=
  (((e,p.columns,p.owner),p.node i),a)

structure Oracle.Valid (a : Oracle E) (p : Strip) (e : E) : Prop where
  jump : ∀ i h, h < p.columns → ∃ d,
    a.jump (e,p.node i,h) = (p.node (i+2^h),d) ∧ d ≤ a.rate
  read : ∀ i < p.length, ∃ d,
    a.read (e,p.node i) = (p.score i,d) ∧ d ≤ a.rate

theorem pass_spec (p : Strip) (e : E) (i j k : ℕ) (a : Log) (z : Zone) :
    ∃ b d, pass (box p e i a,p.node j,p.score k,z) = (box p e j b,d) ∧
      b.toList = a.toList ++ p.only k z ∧ d ≤ 6 := by
  by_cases h : (p.score k).2 = p.owner
  · refine ⟨a.push z,6,?_,?_,le_rfl⟩
    · simp [box,pass,branch,Cost.eq,h,Cost.frame,Cost.appendCell]
    simp [Strip.only,h]
  exact ⟨a,2,by simp [box,pass,branch,Cost.eq,h,ret],by simp [Strip.only,h],by decide⟩

namespace Strip

def moves (p : Strip) (i h : ℕ) :=
  i+2^h < p.length ∧ (p.score i).1 = (p.score (i+2^h)).1

def next (p : Strip) (i h : ℕ) :=
  if i+2^h < p.length ∧ (p.score i).1 = (p.score (i+2^h)).1 then i+2^h else i

def announced (p : Strip) (i h : ℕ) :=
  if i+2^h < p.length ∧ (p.score i).1 = (p.score (i+2^h)).1
  then p.only i (p.band i h) else []

variable (p : Strip) (i h : ℕ)

theorem step_trace (q : h < p.columns) :
    p.Trail i (p.announced i h) (p.next i h) := by
  unfold announced next
  split
  · rename_i a
    exact .span q a.1 a.2
  exact .nil _

theorem step_size : (p.announced i h).length ≤ 1 := by
  unfold announced only
  split_ifs <;> simp

end Strip

end GMP.Search.Cliff

