import GMP.Panels.Roster

/-!
# Merging by historical size

The traversal keeps links in the same array. A merge reads both
sizes, migrates the shorter list, changes exactly two headers, and
reports the retired and surviving label for the numerical directory.
-/

namespace GMP.Panels.Colors

open GMP.Cost UMP.Root

/-- Length to transfer, retiring label, new total, header storage. -/
abbrev Saved := (ℕ × ℕ × ℕ) × Array Header
abbrev Relocate := Saved × Cursor

def walk (s : Relocate) : Run Relocate :=
  loop s.1.1.1 (fun _ => frame move) s

def finish (s : Relocate) : Run Store :=
  Cost.bind (edit ((s.2.2,s.1.1.2.1),s.1.2) s.2.1.2.2
      (s.2.1.2.1,s.1.1.2.2)) fun y =>
  edit (y.1.1,y.2) y.1.2 (0,0)

/-- The first label survives, the second one is retired. -/
def splice (p : Store × ℕ × ℕ) : Run Store :=
  Cost.bind (read p.1.2 p.2.1 (0,0)) fun a =>
  Cost.bind (read p.1.2 p.2.2 (0,0)) fun b =>
  Cost.bind (add a.2 b.2) fun total =>
  Cost.bind (walk (((b.2,p.2.2,total),p.1.2),((b.1,a.1,p.2.1),p.1.1))) finish

theorem walk_checked : Checked Bit walk := by
  certify_cost [Checked.frame (W := Saved) move_checked]

theorem finish_checked : Checked Bit finish := by certify_cost

theorem splice_checked : Checked Bit splice := by
  certify_cost [walk_checked,finish_checked]

theorem walk_eq (s : Relocate) :
    walk s = frame (migrate s.1.1.1) s := by
  unfold walk
  generalize s.1.1.1 = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [loop_succ,ih]
    unfold frame migrate
    rw [loop_succ]

variable {n : ℕ} {u : Front (Fin n)} {s : Store}
  {i j : Fin n} {x y : ℕ} {xs ys : List (Fin n)}

theorem migrate_label (k : ℕ) (z : Cursor) : (migrate k z).1.1.2.2 = z.1.2.2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold migrate
    rw [loop_succ]
    exact ih

theorem splice_eq (l : Class u s (u.tint i) x xs) (r : Class u s (u.tint j) y ys) :
    let d := (u.tint i).val
    let c := (u.tint j).val
    let z := (migrate ys.length ((y,x,d),s.1)).1
    splice (s,d,c) = ((z.2,
      (s.2.setIfInBounds d (z.1.2.1,xs.length + ys.length)).setIfInBounds c (0,0)),
      (1+(1+(1+((1+5*ys.length)+3+1)+1)+1)+1)) := by
  simp only [splice,Cost.bind,Cost.read,l.header,r.header,Option.getD_some,
    add,walk_eq,frame,migrate_cost,finish,edit,write,migrate_label]

theorem Rep.splice (h : Rep u s) (hne : u.tint i ≠ u.tint j) :
    let z := Colors.splice (s,(u.tint i).val,(u.tint j).val)
    Rep (u.join i j) z.1 ∧ z.2 = 11 + 5 * u.width j := by
  obtain ⟨x,xs,l⟩ := h (u.tint i)
  obtain ⟨y,ys,r⟩ := h (u.tint j)
  dsimp only
  rw [splice_eq l r]
  constructor
  · have sep := r.disjoint l (Ne.symm hne)
    have tr := migrate_correct r.linked l.linked r.distinct sep 0
    have a := l.inBounds
    have b := r.inBounds
    have ne : (u.tint j).val ≠ (u.tint i).val := fun e => hne (Fin.ext e.symm)
    intro c
    by_cases dest : c = u.tint i
    · subst c
      refine ⟨_,ys.reverse ++ xs,?_,tr.1,?_,?_⟩
      · simp [ne,a,add_comm,migrate,loop]
      · rw [List.nodup_append]
        refine ⟨by simpa using r.distinct,l.distinct,?_⟩
        rintro _ hy _ hx rfl
        exact List.disjoint_left.mp sep (List.mem_reverse.mp hy) hx
      · intro z
        simp only [List.mem_append,List.mem_reverse,r.members,l.members,Front.join,merge]
        split <;> grind
    by_cases src : c = u.tint j
    · subst c
      refine ⟨0,[],?_,.nil _,.nil,?_⟩
      · simp [b]
      · intro z
        simp [Front.join,merge]
        split <;> grind
    obtain ⟨p,zs,other⟩ := h c
    have sep' := other.disjoint r src
    have ne₁ : (u.tint i).val ≠ c.val := fun e => dest (Fin.ext e.symm)
    have ne₂ : (u.tint j).val ≠ c.val := fun e => src (Fin.ext e.symm)
    refine ⟨p,zs,?_,other.linked.untouched ?_,other.distinct,?_⟩
    · simp [ne₁,ne₂,other.header]
    · exact fun _ e => tr.2 _ (List.disjoint_left.mp sep' e)
    · intro z
      simp only [other.members,Front.join,merge]
      split <;> grind
  · rw [← r.length]
    dsimp only
    omega

end GMP.Panels.Colors
