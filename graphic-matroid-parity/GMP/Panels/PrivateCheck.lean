import GMP.Panels.Location

/-!
# Private probes in odd short rectangles

If one column is a private entrance, its support is confined to a
single color. Two confirmed witnesses in distinct colors give an
invertible minor with no query to the ambiguous entry.
-/

namespace GMP.Panels.Short

open GMP.Cost Dispatch UMP.Root

variable {n : ℕ} {B : Board (Fin n)} {L : Guide B} {u : Front (Fin n)}
  {i j a b : Fin n} {p p' : Issue → Prop} {r t z : Reply}

theorem Witness.descend (w : Witness u (B.A j) t a)
    (bound : ∃ D, u.On (B.A j) D)
    (h : Witness u (B.A i) r b) (diff : u.tint a ≠ u.tint b) :
    Safe L u p i j (lower r t) := by
  have zero : B.A j b = 0 :=
    Classical.byContradiction (fun nz => diff ((w.on bound _ h.keep nz).symm))
  have step : Cross (B.A i) (B.A j) b a := by
    unfold Cross
    rw [zero,mul_zero]
    exact mul_ne_zero h.value w.value
  exact .normal (.descend (by simp only [lower,h.row,w.row]) ⟨h.keep,w.keep,diff.symm⟩ step)
    (by change 4 ≤ 4; exact le_rfl)

theorem dual_safe (acc : B.Accurate u) (top : u.Request i j)
    (li : ∃ D, u.On (B.A i) D) (lj : ∃ D, u.On (B.A j) D)
    (x : Located u (B.A i) r) (y : Located u (B.A j) t) :
    Safe L u p i j (dual r t).1 := by
  rcases x with ⟨miss,e⟩|⟨a,w⟩
  · simp only [dual,branch,ret,miss,Bool.false_eq_true,ite_false]
    exact .left e
  rcases y with ⟨miss,e⟩|⟨b,v⟩
  · simp only [dual,branch,ret,w.found,miss,Bool.false_eq_true,ite_false,ite_true]
    exact .right e
  simp only [dual,branch,ret,w.found,v.found,ite_true,Cost.eq,w.color,v.color,Fin.val_inj,
    decide_eq_true_eq]
  split
  next eq =>
    apply Safe.merge top
    apply acc.cert.join_support top.1 top.2.1 ⟨a,w.keep,w.value⟩ ⟨b,v.keep,v.value⟩ (w.on li)
    rw [eq]
    exact v.on lj
  next diff => exact v.descend lj w (Ne.symm diff)

/-- A high exit paired with a private entrance may give a false
crossing at a suspect row outside the entrance color. The bad cut
then needs an independence check against the entrance witness. -/
structure Hidden (L : Guide B) (u : Front (Fin n)) (p : Issue → Prop)
    (i j b a : Fin n) : Prop where
  keep : u.keep b = true
  low : B.level i = B.level b + 1
  origin : L.ordinary b
  partner : L.ordinary a
  separate : u.tint a ≠ u.tint b
  pending : p (issue (keys B i j) b.val 4)
  repair : B.Possible b a → L.justified (issue (keys B i j) b.val 4)

def Covered (L : Guide B) (u : Front (Fin n)) (p : Issue → Prop)
    (i j a : Fin n) (r : Reply) : Prop :=
  (Restricted u (B.A i) r a ∧ (faultL r).1 = false) ∨
  ∃ b, r = (lookup B u i j).report b ∧ B.A i b = 0 ∧ Hidden L u p i j b a

def high (k : Keys) (t r : Reply) : Run Alert :=
  branch (faultL r) (fun _ => ret (apart k 4 r t)) (fun _ =>
    branch (ret r.1) (fun _ => ret (lower r t)) (fun _ => ret support))

def regular (k : Keys) (t r z : Reply) : Run Alert :=
  examineL k r fun _ => examineL k z fun _ =>
    branch (ret r.1) (fun _ => ret (lower r t)) (fun _ =>
      branch (ret z.1) (fun _ => ret support) (fun _ => ret eraseL))

theorem high_expr : Expr Bit (fun x : Keys × Reply × Reply =>
    high x.1 x.2.1 x.2.2) := by
  unfold high apart issue lower support
  certify_cost

theorem regular_expr : Expr Bit (fun x : Keys × Reply × Reply × Reply =>
    regular x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold regular examineL live issue lower support eraseL
  certify_cost

theorem high_cost (k : Keys) (t r : Reply) : (high k t r).2 ≤ 4 := by
  cases e : r.1 <;>
    simp [high,branch,ret,faultL,e,isZero]
  split <;> simp

theorem regular_cost (k : Keys) (t r z : Reply) : (regular k t r z).2 ≤ 8 := by
  unfold regular
  refine (examineL_cost ..).trans ?_
  refine (Nat.add_le_add_right (examineL_cost ..) 3).trans ?_
  cases r.1 <;> cases z.1 <;>
    simp only [branch,ret,Bool.false_eq_true,ite_false,ite_true] <;> decide
theorem Covered.safe (h : Covered L u p i j a r) (acc : B.Accurate u)
    (top : u.Request i j) (same : B.level i = B.level j)
    (force : B.forced i j) (lj : ∃ D, u.On (B.A j) D)
    (w : Witness u (B.A j) t a) :
    Safe L u p i j (high (keys B i j) t r).1 := by
  rcases h with ⟨restricted,f⟩|⟨b,rfl,zero,g⟩
  · simp only [high,branch,ret,f,Bool.false_eq_true,ite_false]
    rcases restricted with ⟨miss,conf⟩|⟨b,v,ne⟩
    · simp only [miss,Bool.false_eq_true,ite_false]
      exact .merge top (acc.cert.isolated top ((acc.guards.one _ _ force).single rfl top)
        ⟨a,w.keep,w.value⟩ conf (w.on lj))
    · simp only [v.found,ite_true]
      exact w.descend lj v ne
  · have f : (faultL ((lookup B u i j).report b)).1 = true := by
      simp [faultL,lookup,Lookup.report,branch,isZero,ret,zero]
    have e : B.level b = B.level a :=
      Nat.succ.inj (g.low.symm.trans (same.trans (B.adjacent _ _ w.value)))
    simp only [high,branch,ret,f,ite_true]
    exact ⟨.independent (by simp only [apart,Lookup.report,lookup,w.row]) g.low e
      g.origin g.partner ⟨g.keep,w.keep,g.separate.symm⟩ g.repair,fun _ => g.pending⟩

theorem regular_safe (acc : B.Accurate u) (top : u.Request i j)
    (lj : ∃ D, u.On (B.A j) D) (w : Witness u (B.A j) t a)
    (outside : Single L u p i j 0 (exclude t) r)
    (inside : Single L u p i j 0 free z) :
    Safe L u p i j (regular (keys B i j) t r z).1 := by
  unfold regular
  apply outside.examineL
  intro out
  apply inside.examineL
  intro entire
  rcases restrict_exact out w with ⟨miss,conf⟩|⟨b,v,ne⟩
  · simp only [branch,ret,miss,Bool.false_eq_true,ite_false]
    rcases locate_exact entire with ⟨e,empty⟩|⟨b,v⟩
    · simp only [e,Bool.false_eq_true,ite_false]
      exact .left empty
    · simp only [v.found,ite_true]
      exact .merge top (acc.cert.join_support top.1 top.2.1 ⟨b,v.keep,v.value⟩
        ⟨a,w.keep,w.value⟩ conf (w.on lj))
  · simp only [branch,ret,v.found,ite_true]
    exact w.descend lj v ne

end GMP.Panels.Short
