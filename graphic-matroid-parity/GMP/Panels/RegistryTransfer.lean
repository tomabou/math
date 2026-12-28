import GMP.Panels.RegistryNotify

/-!
# Moving one historical class with a paid row callback
-/

namespace GMP.Panels.Registry

open GMP.Cost GMP.Structures.Mutations Colors UMP.Root

variable {S : Type} (p : Listener S)

abbrev Direction := ℕ × ℕ

/-- The first physical label survives. Send notifications while reads
still see the old membership lists, then splice the lists. -/
def transfer (z : (Store × S) × Direction) : Run (Store × S) :=
  Cost.bind (Cost.read z.1.1.2 z.2.2 (0,0)) fun h =>
  Cost.bind (frame (walk p)
    ((z.1.1.2,z.2),h.2,((h.1,z.2.1),z.1.1.1),z.1.2)) fun t =>
  let r := frame splice (t.2.2,(t.2.1.2,t.1.1),t.1.2)
  ((r.1.2,r.1.1),r.2)

theorem transfer_checked (h : Checked Bit p) : Checked Bit (transfer p) := by
  certify_cost [Checked.frame (W := Array Header × Direction) (walk_checked p h),
    Checked.frame (W := S) splice_checked]

variable {p} {R : Model S} {s : S} {n k c head : ℕ} {u : Front (Fin n)}
  {i j : Fin n} {a : Store} {xs : List (Fin n)}

theorem paint_class (g : Class u a (u.tint j) head xs) (i : Fin n) :
    paint u (u.tint i) xs = u.join i j := by
  unfold paint Front.join
  congr 1
  funext x
  simp only [merge,g.members]

theorem transfer_eq (p : Listener S) (s : S) (classData : Class u a (u.tint j) head xs)
    (i : Fin n)
    (same : (descend p xs.length 0 (((head,(u.tint i).val),a.1),s)).1.1.2 = a.1) :
    let t := descend p xs.length 0 (((head,(u.tint i).val),a.1),s)
    let w := splice (a,(u.tint i).val,(u.tint j).val)
    transfer p ((a,s),(u.tint i).val,(u.tint j).val) = ((w.1,t.1.2),t.2+w.2+3) := by
  simp only [transfer,Cost.bind,Cost.read,classData.header,Option.getD_some,
    frame,walk,Commit.bounded,Cost.loop,descend] at same ⊢
  simp only [same,Prod.mk.eta,Prod.mk.injEq,true_and]
  omega

theorem transfer_spec (h : Funded p (Legal n) R c) (rep : Rep u a) (live : R s (rows u) k)
    (ne : u.tint i ≠ u.tint j) :
    let z := transfer p ((a,s),(u.tint i).val,(u.tint j).val)
    Rep (u.join i j) z.1.1 ∧ ∃ k', R z.1.2 (rows (u.join i j)) k' ∧
      z.2 + k' ≤ k + (2*c+11)*u.width j + 15 := by
  obtain ⟨head,xs,cls⟩ := rep (u.tint j)
  obtain ⟨same,j',next,pay⟩ := descend_spec h live cls.linked cls.distinct
    (fun _ m => (cls.members _).mp m) 0 (u.tint i)
  rw [paint_class cls i] at next
  rw [transfer_eq p s cls i same]
  obtain ⟨joined,cost⟩ := rep.splice ne
  refine ⟨joined,j',next,?_⟩
  dsimp only
  rw [cost,show 2*c+11 = 2*c+6+5 by omega,Nat.add_mul,← cls.length]
  omega

theorem transfer_paid (h : Funded p (Legal n) R c) (rep : Rep u a) (live : R s (rows u) k)
    (ne : u.tint i ≠ u.tint j) (small : u.width j ≤ u.width i) :
    let z := transfer p ((a,s),(u.tint i).val,(u.tint j).val)
    Rep (u.join i j) z.1.1 ∧ ∃ k', R z.1.2 (rows (u.join i j)) k' ∧
      z.2 + allowance c (u.join i j) k' ≤ allowance c u k + 15 := by
  obtain ⟨rep',k',next,pay⟩ := transfer_spec h rep live ne
  refine ⟨rep',k',next,?_⟩
  have budget := Nat.mul_le_mul_left (2*c+40) (u.relabel_drop ne small)
  rw [Nat.mul_add] at budget
  have cost := Nat.mul_le_mul_right (u.width j) (show 2*c+11 ≤ 2*c+40 by omega)
  unfold allowance
  omega

end GMP.Panels.Registry
