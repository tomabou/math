import GMP.Panels.Families

/-!
# One permanent deletion from the permission table

The numerical index is updated only on a formerly pending row.
The stack's pending-row credit pays for that call. Clearing the
permission bit itself is charged even for an already absent row.
-/

namespace GMP.Panels.Commit

open GMP.Cost GMP.Shell Colors Dispatch Stack

variable {S : Type} {n : ℕ} (q : Directory S)

def forbid (p : Book × ℕ) : Run Book :=
  let z := edit ((p.1.1,p.1.2.1),p.1.2.2) p.2 false
  ((z.1.1.1,z.1.1.2,z.1.2),z.2)

def ban (z : Ticket S × ℕ) : Run (Ticket S) :=
  Cost.bind (Cost.read z.1.1.1.1 z.2 Meta.blank) fun m =>
  Cost.bind (Cost.read z.1.2.2.1 z.2 (false,0,0)) fun a =>
  Cost.bind (frame forbid ((z.1.2,m.level,z.2,a.1),z.1.1,z.2)) fun t =>
  branch (ret t.1.2.2.2)
    (fun _ => frame (discard q) (t.2,t.1.1,t.1.2.1,t.1.2.2.1))
    (fun _ => ret (t.2,t.1.1))

theorem forbid_checked : Checked Bit forbid := by certify_cost
theorem ban_checked : Checked Bit (ban q) := by
  certify_cost [Checked.frame (W := Desk S × ℕ × ℕ × Bool) forbid_checked,
    Checked.frame (W := Book) (discard_checked q)]

variable {q} {u v : Front (Fin n)} {C : Catalog q n} {s : Desk S}
  {b c : Book} {x : Fin n} {X Y : Finset (Fin n)}

def Located (C : Catalog q n) (b : Book) :=
  ∀ i, (b.info i.val).level = C.level i

def denied (b : Book) (x : ℕ) : Book :=
  (b.1,b.2.1,b.2.2.setIfInBounds x false)

structure Restricted (u v : Front (Fin n)) (b c : Book) (X : Finset (Fin n)) : Prop where
  colors : v.tint = u.tint
  pending : ∀ a, v.keep a = true ↔ u.keep a = true ∧ a ∉ X
  layout : c.1 = b.1
  siblings : c.2.1 = b.2.1
  access : ∀ a : Fin n, allowed c.2 a.val = true ↔ allowed b.2 a.val = true ∧ a ∉ X

namespace Restricted

variable {w : Front (Fin n)} {b' : Book}

theorem refl (u : Front (Fin n)) (b : Book) : Restricted u u b b ∅ :=
  ⟨rfl,by simp,rfl,rfl,by simp⟩

theorem chain (l : Restricted u v b c X) (r : Restricted v w c b' Y) :
    Restricted u w b b' (X ∪ Y) := by
  refine ⟨r.colors.trans l.colors,?_,r.layout.trans l.layout,r.siblings.trans l.siblings,?_⟩
  · intro a; simp only [r.pending,l.pending,Finset.mem_union,not_or,and_assoc]
  · intro a; simp only [r.access,l.access,Finset.mem_union,not_or,and_assoc]

theorem located (h : Restricted u v b c X) (loc : Located C b) : Located C c := by
  intro i
  simp only [Book.info,h.layout]
  exact loc i

theorem one (u : Front (Fin n)) (b : Book) (x : Fin n) :
    Restricted u (u.erase x) b (denied b x.val) {x} := by
  refine ⟨rfl,?_,rfl,rfl,?_⟩
  · intro a; simp [Front.erase,and_comm]
  · intro a
    by_cases e : x.val < b.2.2.size
    · by_cases eq : x = a
      · subst a
        simp [denied,allowed,Array.setIfInBounds,e]
      · have diff : x.val ≠ a.val := Fin.val_injective.ne eq
        simp [denied,allowed,Array.setIfInBounds,e,diff,Ne.symm eq]
    · by_cases eq : x = a
      · subst a
        simp [denied,allowed,Array.setIfInBounds,e]
      · simp [denied,allowed,Array.setIfInBounds,e,Ne.symm eq]

end Restricted

theorem ban_on (fit : Fits C u s) (loc : Located C b) (k : u.keep x = true) :
    let t := discard q (s,C.level x,x.val)
    ban q ((b,s),x.val) = ((denied b x.val,t.1),t.2+7) := by
  obtain ⟨_,row⟩ := fit.roster.find x
  have e := loc x
  unfold Book.info Meta.readAt at e
  simp only [ban,Cost.bind,Cost.read,row,Option.getD_some,frame,forbid,edit,Cost.write,e,
    branch,ret,k,ite_true,denied,Prod.mk.injEq,true_and]
  omega

theorem ban_off (fit : Fits C u s) (loc : Located C b) (k : u.keep x = false) :
    ban q ((b,s),x.val) = ((denied b x.val,s),7) := by
  obtain ⟨_,row⟩ := fit.roster.find x
  have e := loc x
  unfold Book.info Meta.readAt at e
  simp [ban,Cost.bind,Cost.read,row,frame,forbid,edit,Cost.write,e,branch,ret,k,denied]

theorem ban_spec (fit : Fits C u s) (loc : Located C b) (x : Fin n) :
    let z := ban q ((b,s),x.val)
    ∃ v, Fits C v z.1.2 ∧ Restricted u v b z.1.1 {x} ∧
      z.2 + fund C v z.1.2 ≤ fund C u s + 7 := by
  have r := Restricted.one u b x
  dsimp only
  cases k : u.keep x with
  | false =>
    rw [ban_off fit loc k]
    have e : u.erase x = u := by
      have same : (u.erase x).keep = u.keep := by
        ext a; simp only [Front.erase]; grind
      exact congrArg (fun f => Front.mk f u.tint) same
    rw [e] at r
    exact ⟨u,fit,r,by dsimp only; omega⟩
  | true =>
    rw [ban_on fit loc k]
    obtain ⟨ok,pay⟩ := fit.discard k
    refine ⟨u.erase x,ok,r,?_⟩
    have drop := Stack.paid_step (C := C) (u := u) (s := s) (d := 0) (d' := 0)
      (cost := pay.trans (by omega)) (rank := by have := u.mass_erase x k; omega)
    simp only [meter,mul_zero,add_zero] at drop
    dsimp only
    omega

end GMP.Panels.Commit
