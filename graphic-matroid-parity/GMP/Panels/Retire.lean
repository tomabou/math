import GMP.Panels.Edit

/-!
# Deleting a class in synchrony with its numerical directory

We traverse the historical list including members already erased.
The directory is called only on positions whose old bit is true.
The work, including traversing erased members, is covered by the drop
in membership of represented classes. No support references are kept.
-/

namespace GMP.Panels.Colors

open GMP.Cost Dispatch

variable {S : Type} {n : ℕ} (q : Directory S)

/-- Level, original length, next member, and the two registry structures. -/
abbrev Traversal (S : Type) := (ℕ × ℕ × ℕ) × Desk S

def remove (p : Traversal S) : Run (Traversal S) :=
  Cost.bind (read p.2.2.1 p.1.2.2 (false,0,0)) fun a =>
  branch (ret a.1)
    (fun _ => frame (discard q) ((p.1.1,p.1.2.1,a.2.2),p.2,p.1.1,p.1.2.2))
    (fun _ => ret ((p.1.1,p.1.2.1,a.2.2),p.2))

def traverse (p : Traversal S) : Run (Desk S) :=
  let z := loop p.1.2.1 (fun _ => remove q) p
  (z.1.2,z.2)

def retire (p : Desk S × Delete) : Run (Desk S) :=
  Cost.bind (read p.1.2.1 p.2.2 (false,0,0)) fun a =>
  Cost.bind (read p.1.2.2 a.2.1 (0,0)) fun t =>
  traverse q ((p.2.1,t.2,t.1),p.1)

theorem remove_checked : Checked Bit (remove q) := by
  certify_cost [Checked.frame (W := ℕ × ℕ × ℕ) (discard_checked q)]

theorem traverse_checked : Checked Bit (traverse q) := by
  certify_cost [remove_checked q]

theorem retire_checked : Checked Bit (retire q) := by
  certify_cost [traverse_checked q]

variable {q} {C : Catalog q n} {s : Desk S} {u : Front (Fin n)} {i c : Fin n}
  {x y : ℕ} {xs : List (Fin n)}

/-- A specification of a prefix deletion, independent of order. -/
def cut (u : Front (Fin n)) (xs : List (Fin n)) : Front (Fin n) :=
  ⟨fun i => if i ∈ xs then false else u.keep i,u.tint⟩

@[simp] theorem cut_nil (u : Front (Fin n)) : cut u [] = u := by simp [cut]

theorem cut_cons (u : Front (Fin n)) (i : Fin n) (xs : List (Fin n)) :
    cut u (i::xs) = cut (u.erase i) xs := by
  simp only [cut,Front.erase,List.mem_cons]
  congr 1
  ext j
  grind

theorem class_cut (l : Class u s.2 (u.tint i) x xs) :
    cut u xs = u.retire i := by
  simp [cut,Front.retire,l.members]

theorem Fits.remove (h : Fits C u s)
    (first : s.2.1[i.val]? = some (u.keep i,c.val,x))
    (tail : Linked s.2.1 u.keep c x xs) (fresh : i ∉ xs) (k : ℕ) :
    let a := remove q ((C.level i,k,i.val),s)
    a.1.1 = (C.level i,k,x) ∧ Fits C (u.erase i) a.1.2 ∧
    Linked a.1.2.2.1 (u.erase i).keep c x xs ∧
    a.2 + C.credit (u.erase i) a.1.2.1 ≤ C.credit u s.1 + (C.price+7) := by
  cases hi : u.keep i with
  | false =>
    have same : u.erase i = u := by
      have e : (u.erase i).keep = u.keep := by
        ext j
        simp only [Front.erase]
        grind
      exact congrArg (fun p => Front.mk p u.tint) e
    simp only [Colors.remove,Cost.bind,Cost.read,first,Option.getD_some,branch,ret,
      hi,Bool.false_eq_true,ite_false,same,true_and]
    exact ⟨h,tail,by omega⟩
  | true =>
    obtain ⟨valid,cost⟩ := h.discard_base hi
    simp only [Colors.remove,Cost.bind,Cost.read,first,Option.getD_some,branch,ret,
      hi,ite_true,frame,true_and]
    refine ⟨valid,tail.transfer ?_,by omega⟩
    intro j hj y hy
    have ne : j ≠ i := fun e => fresh (e ▸ hj)
    have diff : i.val ≠ j.val := fun e => ne (Fin.ext e.symm)
    simp [Colors.discard,frame,Colors.erase,edit,write,diff,Front.erase,ne,hy]

theorem Fits.traverse_aux (h : Fits C u s) (t : Linked s.2.1 u.keep c x xs)
    (nd : xs.Nodup) {d : ℕ} (levels : ∀ j ∈ xs, C.level j = d) (k start : ℕ) :
    let z := loopFrom (fun _ => Colors.remove q) xs.length start ((d,k,x),s)
    Fits C (cut u xs) z.1.2 ∧
    z.2 + C.credit (cut u xs) z.1.2.1 ≤ C.credit u s.1 + 1 + (C.price+9)*xs.length := by
  induction xs generalizing s u x start with
  | nil =>
    rw [cut_nil]
    exact ⟨h,by simp [loopFrom,add_comm]⟩
  | cons i xs ih =>
    cases t
    rename_i x first tail
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    have g := h.remove first tail fresh k
    rw [levels i List.mem_cons_self] at g
    obtain ⟨ptr,step,rest,cost⟩ := g
    obtain ⟨last,bound⟩ := ih step rest nd (fun j hj => levels j (List.mem_cons_of_mem _ hj))
      (start+1)
    rw [cut_cons,List.length_cons,loopFrom]
    dsimp only
    rw [show (Colors.remove q ((d,k,i.val),s)).1 =
      ((d,k,x),(Colors.remove q ((d,k,i.val),s)).1.2) from Prod.ext ptr rfl]
    refine ⟨last,?_⟩
    rw [Nat.mul_succ]
    omega

theorem Fits.retire_base (h : Fits C u s) (i : Fin n) :
    let z := Colors.retire q (s,C.level i,i.val)
    Fits C (u.retire i) z.1 ∧
    z.2 + C.credit (u.retire i) z.1.1 ≤ C.credit u s.1 + 5 + (C.price+9)*u.width i := by
  obtain ⟨x,xs,l⟩ := h.roster (u.tint i)
  have g := h.traverse_aux l.linked l.distinct
    (fun j hj => h.same j i ((l.members j).mp hj)) xs.length 0
  rw [class_cut l] at g
  obtain ⟨ok,bound⟩ := g
  obtain ⟨_,row⟩ := h.roster.find i
  simp only [Colors.retire,Cost.bind,Cost.read,row,l.header,Option.getD_some,
    traverse,loop,← l.length]
  exact ⟨ok,by omega⟩

theorem Fits.retire (h : Fits C u s) (hi : u.keep i = true) :
    let z := Colors.retire q (s,C.level i,i.val)
    Fits C (u.retire i) z.1 ∧ z.2 + potential C (u.retire i) z.1 ≤ potential C u s + 5 := by
  obtain ⟨ok,cost⟩ := h.retire_base i
  have funds := Nat.mul_le_mul_left (C.price+9) (u.represented_retire hi)
  rw [Nat.mul_add] at funds
  have labs := u.relabel_mono _ (u.refines_retire i)
  refine ⟨ok,?_⟩
  dsimp only [potential,reserve]
  omega

end GMP.Panels.Colors
