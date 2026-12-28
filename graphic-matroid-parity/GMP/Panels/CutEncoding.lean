import GMP.Panels.CutMap

/-!
# Exact correspondence between raw units and the inverse table
-/

namespace GMP.Panels.Cuts.Inverse

open GMP.Cost GMP.Shell Ancestry

variable {w : Data} {n L k x i : ℕ} {a : Array ℕ} {f : Map n}

def unpack (n : ℕ) (a : Array ℕ) (i : ℕ) : Cell n :=
  let x := Cuts.read a i
  if h : 0 < x ∧ x+1 < n then some (⟨x,Nat.lt_of_succ_lt h.2⟩,⟨x+1,h.2⟩) else none

structure Covers (w : Data) (f : Map n) : Prop where
  exact : ∀ x < w.2.size, active w x → ∃ i j, f (rank w x) = some (i,j) ∧
    i.val = 2*x ∧ j.val = 2*x+1
  only : ∀ k i j, f k = some (i,j) → ∃ x < w.2.size, active w x ∧ rank w x = k ∧
    i.val = 2*x ∧ j.val = 2*x+1

theorem Prefix.named (h : Prefix w L w.2.size a) (v : Input w n L) :
    Named a (unpack n a) := by
  intro i
  by_cases zero : Cuts.read a i = 0
  · simp [unpack,zero,encode,Pairwise]
  obtain ⟨x,lt,unit,rfl⟩ := h.source i zero
  have value := h.set x lt unit
  have bound := v.address x lt unit
  have both : 0 < Cuts.read a (rank w x) ∧ Cuts.read a (rank w x)+1 < n := by omega
  simp [unpack,both,encode,Pairwise]

theorem Prefix.covers (h : Prefix w L w.2.size a) (v : Input w n L) :
    Covers w (unpack n a) := by
  constructor
  · intro x lt on
    have value := h.set x lt on
    have bound := v.address _ lt on
    simp [unpack,value,bound.2,show 0 < 2*x by omega]
  intro k i j e
  unfold unpack at e
  dsimp only at e
  split at e
  · rename_i cond
    obtain ⟨x,lt,on,rfl⟩ := h.source k cond.1.ne'
    cases e
    exact ⟨x,lt,on,rfl,h.set x lt on,congrArg (· + 1) (h.set x lt on)⟩
  contradiction

theorem create_spec (v : Input w n L) :
    let r := create (w,L)
    r.1.1 = w ∧ (∃ f : Map n, Named r.1.2 f ∧ Covers w f) ∧
    r.2 ≤ 5+3*L+11*w.2.size := by
  obtain ⟨a,c,e,ok,pay⟩ := v.run (k := w.2.size) le_rfl
  unfold run at e
  simp only [create,Cost.bind,Cost.size,extend,alloc,Commit.bounded,e]
  exact ⟨trivial,⟨_,ok.named v,ok.covers v⟩,by omega⟩

end GMP.Panels.Cuts.Inverse
