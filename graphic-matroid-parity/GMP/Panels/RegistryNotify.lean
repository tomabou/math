import GMP.Panels.RegistryRead

/-!
# Notification on changing an active physical color

There are at most two elementary row updates per visited cell. A
historical member absent from the active set is skipped.
-/

namespace GMP.Panels.Registry

open GMP.Cost GMP.Structures.Mutations Colors

variable {S : Type} (p : Listener S)

abbrev Notice := Bool × ℕ × ℕ × ℕ
abbrev Chain (S : Type) := ((ℕ × ℕ) × Array Entry) × S

def announce (z : S × Notice) : Run S :=
  branch (ret z.2.1) (fun _ =>
    Cost.bind (frame p ((z.2.2.1,z.2.2.2.2),z.1,false,z.2.2.1,z.2.2.2.1)) fun t =>
    p (t.2,true,t.1)) (fun _ => ret z.1)

def step (z : ℕ × Chain S) : Run (Chain S) :=
  let a := z.2.1.2
  let x := z.2.1.1.1
  let d := z.2.1.1.2
  Cost.bind (Cost.read a x (false,0,0)) fun m =>
  frame (announce p) (((m.2.2,d),a),z.2.2,m.1,x,m.2.1,d)

def walk (z : ℕ × Chain S) : Run (Chain S) :=
  Commit.bounded (step p) z

theorem announce_checked (h : Checked Bit p) : Checked Bit (announce p) := by
  certify_cost [Checked.frame (W := ℕ × ℕ) h]

theorem step_checked (h : Checked Bit p) : Checked Bit (step p) := by
  certify_cost [Checked.frame (W := (ℕ × ℕ) × Array Entry) (announce_checked p h)]

theorem walk_checked (h : Checked Bit p) : Checked Bit (walk p) :=
  Commit.bounded_checked (step_checked p h)

variable {p} {R : Model S} {s : S} {n k c i : ℕ} {u v : Front (Fin n)}
  {x y d : Fin n}

theorem announce_spec (h : Funded p (Legal n) R c)
    (live : R s (rows u) k) (x d : Fin n) :
    let z := announce p (s,u.keep x,x.val,(u.tint x).val,d.val)
    ∃ j, R z.1 (rows (paint u d [x])) j ∧ z.2+j ≤ k+(2*c+2) := by
  cases on : u.keep x with
  | false =>
    rw [paint_dead d on]
    exact ⟨k,live,by change 1+k ≤ _; omega⟩
  | true =>
    let drop : Command Row := (false,row u x)
    let add : Command Row := (true,x.val,d.val)
    let t := p (s,drop)
    obtain ⟨j,half,pay⟩ :=
      h.change (c := drop) live (legal _) (legal (u.erase x)) (rows_erase on)
    obtain ⟨l,last,fee⟩ :=
      h.change (c := add) half (legal _) (legal (paint u d [x])) (paint_active d on)
    refine ⟨l,last,?_⟩
    change 0+(t.2+(p (t.1,add)).2+1)+1+l ≤ _
    change t.2+j ≤ _ at pay
    change (p (t.1,add)).2+l ≤ _ at fee
    omega

def descend (p : Listener S) (n i : ℕ) (t : Chain S) :=
  Cost.loopFrom (fun j z => step p (j,z)) n i t

theorem step_eq {a : Array Entry} {prev next : ℕ} {m : Bool}
    (p : Listener S) (s : S) (n i d : ℕ) (x : ℕ)
    (get : a[x]? = some (m,prev,next)) :
    let t := announce p (s,m,x,prev,d)
    let v := descend p n (i+1) (((next,d),a),t.1)
    descend p (n+1) i (((x,d),a),s) = (v.1,t.2+4+v.2) := by
  simp only [descend,loopFrom,step,Cost.bind,Cost.read,get,Option.getD_some,frame,
    Prod.mk.injEq,true_and]
  omega

theorem descend_spec {a : Array Entry} {xs : List (Fin n)} {head : ℕ}
    (h : Funded p (Legal n) R c) (live : R s (rows u) k)
    (chain : Linked a u.keep y head xs) (distinct : xs.Nodup)
    (color : ∀ i ∈ xs, u.tint i = y) (i : ℕ) (d : Fin n) :
    let z := descend p xs.length i (((head,d.val),a),s)
    z.1.1.2 = a ∧ ∃ j, R z.1.2 (rows (paint u d xs)) j ∧
      z.2+j ≤ k+(2*c+6)*xs.length+1 := by
  induction xs generalizing i s u k head with
  | nil =>
    simp only [paint_nil,List.length_nil,descend,loopFrom]
    exact ⟨trivial,k,live,by omega⟩
  | cons x xs ih =>
    cases chain with
    | @cons _ next _ first tail =>
      have current := color x List.mem_cons_self
      have act := announce_spec h live x d
      rw [current] at act
      obtain ⟨j,middle,pay⟩ := act
      have rest : ∀ z ∈ xs, (paint u d [x]).tint z = y := by
        intro z hz
        have ne : z ≠ x := fun e => (List.nodup_cons.mp distinct).1 (e ▸ hz)
        simpa [paint,ne] using color z (List.mem_cons_of_mem _ hz)
      obtain ⟨same,k',fin,bill⟩ := ih middle tail (List.nodup_cons.mp distinct).2 rest (i+1)
      rw [List.length_cons,step_eq p s xs.length i d.val x.val first,Nat.mul_succ]
      rw [paint_cons] at fin
      exact ⟨same,k',fin,by dsimp only; omega⟩

end GMP.Panels.Registry
