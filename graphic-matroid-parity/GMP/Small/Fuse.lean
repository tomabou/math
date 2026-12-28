import GMP.Small.Shift

/-!
# Emitting the three additions for a link

The two path sums are accumulated directly into the yet unused edge cell.
The result is the offset at the smaller root. Its previous offset is zero.
-/

namespace GMP.Small

open GMP.Cost GMP.Reduction.ArrayCode GMP.Greedy

abbrev Order := (ℕ × ℕ × ℕ) × (ℕ × ℕ) × ℕ
abbrev Memory := Array ℕ × Tape

def first (q : Order × Memory) : Run (Order × Memory) :=
  let z := frame emit (q.1,(q.1.1,q.2.1),q.1.2.1.1,q.2.2)
  ((z.1.1,z.1.2.1.2,z.1.2.2.2),z.2)

def second (q : Order × Memory) : Run (Order × Memory) :=
  let z := frame emit (q.1,(q.1.1,q.2.1),q.1.2.1.2,q.2.2)
  ((z.1.1,z.1.2.1.2,z.1.2.2.2),z.2)

def finish (q : Order × Memory) : Run Memory :=
  Cost.bind (add q.1.1.2.1 q.1.2.2) fun k =>
  frame appendCell (q.2.1,q.2.2,q.1.1.2.2,k)

def fuse (q : Order × Memory) :=
  Cost.bind (first q) fun r => Cost.bind (second r) finish

theorem first_checked : Checked Bit first := by
  have mv : Move Bit (fun q : Order × Memory =>
    (q.1,(q.1.1,q.2.1),q.1.2.1.1,q.2.2)) := by certify_cost
  have out : Move Bit (fun z : Order × Path => (z.1,z.2.1.2,z.2.2.2)) := by certify_cost
  have p := Checked.input mv (Checked.output (.frame emit_checked) out)
  exact p

theorem second_checked : Checked Bit second := by
  have mv : Move Bit (fun q : Order × Memory =>
    (q.1,(q.1.1,q.2.1),q.1.2.1.2,q.2.2)) := by certify_cost
  have out : Move Bit (fun z : Order × Path => (z.1,z.2.1.2,z.2.2.2)) := by certify_cost
  have p := Checked.input mv (Checked.output (.frame emit_checked) out)
  exact p

theorem fuse_checked : Checked Bit fuse := by
  have last : Checked Bit finish := by
    certify_cost [Checked.appendCell (F := Bit) (.scalar (.pair .index .index))]
  exact .pipe first_checked (.pipe second_checked last)

variable {n e : ℕ} {g : Graph n e} {d : Cells} {c : Color n}
  {i : Fin e} {a : Fin n} {s t u : Tape}

def instruction (g : Graph n e) (i : Fin e) (a : Fin n) : Order :=
  ((n,e,i.val),((g i).1.val,(g i).2.val),a.val)

def Process (g : Graph n e) (c : Color n) (d : Cells) (i : Fin e) (a : Fin n)
    (s t : Tape) := ∀ (p : Fin n → Bit) (x : Values),
  Pinned c p → Links d e p (forward s x) →
    (∀ j : Fin n, forward t x (e+j.val) = forward s x (e+j.val) +
      if j = a then delta p (forward s x i.val) (g i) else 0) ∧
    (∀ k, i.val < k → k < e ∨ e+n ≤ k → forward t x k = forward s x k)

theorem Adds.links {v : Fin n} {k : ℕ}
    (h : Adds d c e k v s t) (b : Away n e k) {p : Fin n → Bit} {x : Values}
    (z : Pinned c p) (l : Links d e p (forward s x)) : Links d e p (forward t x) := by
  intro j r eq
  rw [h p x z l,ite_eq_right (b.2 _),add_zero,l _ _ eq]

theorem process_of_adds
    (left : Adds d c e i.val (g i).1 s t) (right : Adds d c e i.val (g i).2 t u) :
    Process g c d i a s (u.push (i.val,e+a.val)) := by
  intro p x z l
  have b : Away n e i.val := ⟨by unfold capacity; omega,fun _ => by omega⟩
  have l' := left.links b z l
  constructor
  · intro j
    simp only [forward_push,update,right p x z l',left p x z l,ite_eq_right (b.2 j),
      add_zero,ite_true,delta,Nat.add_right_inj,Fin.val_inj]
    simp only [eq_comm (a := a)]
  intro k h k'
  have off : e+a.val ≠ k := by omega
  simp [forward_push,update,off,right p x z l',left p x z l,h.ne]

theorem fuse_spec (h : Valid c d) (f : Fits (capacity n e) t) (g : Graph n e)
    (i : Fin e) (a : Fin n) :
    let z := fuse (instruction g i a,d.1,t)
    z.1.1 = d.1 ∧ z.2 ≤ 40*Time.width n + 8 ∧
      z.1.2.size ≤ t.size + 2*Time.width n + 1 ∧
      Fits (capacity n e) z.1.2 ∧ Process g c d i a t z.1.2 := by
  have b : Away n e i.val := ⟨by unfold capacity; omega,fun _ => by omega⟩
  obtain ⟨m,_,r,one,u,left⟩ := emit_spec h b f (g i).1
  obtain ⟨m',_,r',two,v,right⟩ := emit_spec h b u (g i).2
  have z1 := congrArg Prod.snd m
  have z2 := congrArg Prod.snd m'
  simp only [route] at z1 z2 r r' one two left right v
  simp only [fuse,instruction,first,second,finish,Cost.bind,frame,add,appendCell,z1,z2,
    Array.size_push]
  exact ⟨trivial,by omega,by omega,v.push _ b.1 (by dsimp; unfold capacity; omega),
    process_of_adds left right⟩

end GMP.Small
