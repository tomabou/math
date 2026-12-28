import GMP.Panels.Splice

/-!
# Scalar choice of merge orientation

Both arrays are retained throughout. The transfer can be charged
exactly to the number of names whose stored labels change.
-/

namespace GMP.Panels

open GMP.Cost UMP.Root

namespace Front

variable {R : Type} [DecidableEq R] [Fintype R] (u : Front R) {i j : R}

/-- The second color moves when there is a tie. -/
def orient (i j : R) : R × R :=
  if u.width j ≤ u.width i then (i,j) else (j,i)

def balance (i j : R) : Front R :=
  u.join (u.orient i j).1 (u.orient i j).2

theorem oriented (i j : R) :
    u.orient i j = (i,j) ∨ u.orient i j = (j,i) := by
  unfold orient
  split <;> simp

theorem smaller (i j : R) :
    u.width (u.orient i j).2 ≤ u.width (u.orient i j).1 := by
  unfold orient
  split <;> dsimp only <;> omega

theorem refines_balance (i j : R) : u.Refines (u.balance i j) := u.refines_join _ _

theorem balance_mass (h : u.tint i ≠ u.tint j) : (u.balance i j).mass < u.mass := by
  apply u.mass_join
  rcases u.oriented i j with e|e <;> rw [e]
  · exact h
  · exact h.symm

theorem balance_labels (h : u.tint i ≠ u.tint j) :
    (u.balance i j).relabel + u.width (u.orient i j).2 ≤ u.relabel := by
  apply u.relabel_drop _ (u.smaller i j)
  rcases u.oriented i j with e|e <;> rw [e]
  · exact h
  · exact h.symm

theorem balance_pending (h : u.Request i j) :
    (u.balance i j).represented ⊆ u.represented := by
  unfold balance
  rcases u.oriented i j with e|e <;> rw [e]
  · exact u.represented_merge h.1 h.2.1
  · exact u.represented_merge h.2.1 h.1

theorem balance_same {a b : R} (eq : (u.balance i j).tint a = (u.balance i j).tint b) :
    (u.join i j).tint a = (u.join i j).tint b := by
  unfold balance at eq
  rcases u.oriented i j with e|e <;> rw [e] at eq
  · exact eq
  simp only [join,merge] at eq ⊢
  grind

end Front

namespace Colors

/-- Retired and surviving colors, followed by the revised registry. -/
abbrev Result := (ℕ × ℕ) × Store

def directed (p : Store × ℕ × ℕ) : Run Result :=
  frame splice ((p.2.2,p.2.1),p)

def balance (p : Store × ℕ × ℕ) : Run Result :=
  Cost.bind (read p.1.1 p.2.1 (false,0,0)) fun a =>
  Cost.bind (read p.1.1 p.2.2 (false,0,0)) fun b =>
  Cost.bind (read p.1.2 a.2.1 (0,0)) fun l =>
  Cost.bind (read p.1.2 b.2.1 (0,0)) fun r =>
  branch (le r.2 l.2)
    (fun _ => directed (p.1,a.2.1,b.2.1))
    (fun _ => directed (p.1,b.2.1,a.2.1))

theorem directed_checked : Checked Bit directed := by
  certify_cost [Checked.frame (W := ℕ × ℕ) splice_checked]

theorem balance_checked : Checked Bit balance := by certify_cost [directed_checked]

variable {n : ℕ} {u : Front (Fin n)} {s : Store} {i j : Fin n}

theorem Rep.balance_eq (h : Rep u s) (i j : Fin n) :
    let e := u.orient i j
    let z := directed (s,(u.tint e.1).val,(u.tint e.2).val)
    balance (s,i.val,j.val) = (z.1,1+(1+(1+(1+(1+z.2+1)+1)+1)+1)+1) := by
  simp only [balance,Cost.bind,branch,h.read i |>.2,h.read j |>.2,h.size i,h.size j,
    le,Front.orient,decide_eq_true_eq]
  split <;> rfl

theorem Rep.balance (h : Rep u s) (hne : u.tint i ≠ u.tint j) :
    let p := u.orient i j
    let z := Colors.balance (s,i.val,j.val)
    z.1.1 = ((u.tint p.2).val,(u.tint p.1).val) ∧
    Rep (u.balance i j) z.1.2 ∧ z.2 = 21 + 5 * u.width p.2 := by
  let p := u.orient i j
  have ne : u.tint p.1 ≠ u.tint p.2 := by
    unfold p
    rcases u.oriented i j with e|e <;> rw [e]
    · exact hne
    · exact hne.symm
  dsimp only
  rw [h.balance_eq]
  refine ⟨rfl,(h.splice ne).1,?_⟩
  unfold p at ne
  simp only [directed,frame,(h.splice ne).2]
  omega

end Colors
end GMP.Panels
