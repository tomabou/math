import GMP.Structures.Trie.Transition

/-!
# Scanning one scalar coordinate

Each iteration computes one remainder and one quotient, follows
or creates one edge and increments the loop index. A coordinate
of h digits costs at most 19h+1 including control.
-/

namespace GMP.Structures.Trie

open GMP.Cost

abbrev Scan := ((Bool × ℕ) × ℕ) × Position

def tick (_ : ℕ) (z : Scan) : Run Scan :=
  Cost.bind (Cost.mod z.1.2 2) fun b =>
  Cost.bind (Cost.div z.1.2 2) fun q =>
  frame jump ((z.1.1,q),(z.1.1.1,z.2.1,b),z.2.2)

def scalar (s : Scan) : Run Position :=
  let r := loop s.1.1.2 tick s
  (r.1.2,r.2)

section
variable {F : Type} [Field F] [DecidableEq F]

theorem scalar_checked : Checked F scalar := by
  certify_cost [jump_checked (F := F)]
end

variable {s : Storage} {i h w x cap : ℕ} {add : Bool}

theorem follow_spec (v : Valid s cap) (root : i ≤ s.1)
    (hi : add = true → 0 < i) (space : add = true → s.1+h ≤ cap)
    (u w : ℕ) :
    let z := loopFrom tick h u (((add,w),x),i,s)
    Traversed cap add s i (code h x) z.1.2 ∧ z.2 ≤ 19*h+1 := by
  induction h generalizing u x i s with
  | zero => exact ⟨.start v hi,le_rfl⟩
  | succ h ih =>
    let j := jump ((add,i,x%2),s)
    have jb : x%2 < 2 := Nat.mod_lt _ (by decide)
    have a := jump_spec v root jb hi (fun e => by have := space e; omega)
    have aj : Traversed cap add s i [x%2] j.1 := a.1
    have sp (on : add = true) : j.1.2.1+h ≤ cap := by
      have g := aj.growth
      simp only [List.length_singleton] at g
      have := space on
      omega
    have sub := ih (x := x/2) aj.valid (aj.limit root) aj.present sp (u+1)
    let t := loopFrom tick h (u+1) (((add,w),x/2),j.1)
    have k : Traversed cap add j.1.2 j.1.1 (code h (x/2)) t.1.2 := sub.1
    refine ⟨aj.then_path k (by simpa [Binary] using jb),?_⟩
    change 1+(1+j.2+1)+1+2+t.2 ≤ 19*(h+1)+1
    have u1 : j.2 ≤ 13 := a.2
    have u2 : t.2 ≤ 19*h+1 := sub.2
    omega

theorem scalar_spec (v : Valid s cap) (root : i ≤ s.1)
    (hi : add = true → 0 < i) (space : add = true → s.1+h ≤ cap) (x : ℕ) :
    let z := scalar (((add,h),x),i,s)
    Traversed cap add s i (code h x) z.1 ∧ z.2 ≤ 19*h+1 :=
  follow_spec v root hi space 0 h

end GMP.Structures.Trie
