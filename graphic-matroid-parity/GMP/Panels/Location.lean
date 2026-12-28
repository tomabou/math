import GMP.Panels.Examine

/-!
# Access to one column through a restricted reply

At a private entrance only the witness's position and old color
are needed. In particular an adjacent ambiguous bit is never read.
-/

namespace GMP.Panels.Short

open GMP.Cost Dispatch UMP.Root

variable {n : ℕ} {B : Board (Fin n)}

structure Witness (u : Front (Fin n)) (c : Fin n → Bit) (r : Reply) (a : Fin n) : Prop where
  keep : u.keep a = true
  value : c a ≠ 0
  found : r.1 = true
  row : r.2.1 = a.val
  color : r.2.2.1 = (u.tint a).val

def Located (u : Front (Fin n)) (c : Fin n → Bit) (r : Reply) : Prop :=
  (r.1 = false ∧ u.Empty c) ∨ ∃ a, Witness u c r a

def Restricted (u : Front (Fin n)) (c : Fin n → Bit) (r : Reply) (a : Fin n) : Prop :=
  (r.1 = false ∧ u.On c (u.tint a)) ∨ ∃ b, Witness u c r b ∧ u.tint a ≠ u.tint b

def unary (r : Reply) : Run Alert :=
  branch (ret r.1) (fun _ => ret (lower r r)) (fun _ => ret eraseL)

def dual (r t : Reply) : Run Alert :=
  branch (ret r.1) (fun _ =>
    branch (ret t.1) (fun _ =>
      branch (Cost.eq r.2.2.1 t.2.2.1)
        (fun _ => ret support) (fun _ => ret (lower r t)))
      (fun _ => ret eraseR))
    (fun _ => ret eraseL)

theorem unary_expr : Expr Bit unary := by certify_cost
theorem dual_expr : Expr Bit (fun a : Reply × Reply => dual a.1 a.2) := by certify_cost

theorem unary_cost (r : Reply) : (unary r).2 = 1 := by
  cases e : r.1 <;> simp [unary,branch,ret,e]

theorem dual_cost (r t : Reply) : (dual r t).2 ≤ 4 := by
  cases h : r.1 <;> cases g : t.1 <;> by_cases e : r.2.2.1 = t.2.2.1 <;>
    simp [dual,branch,ret,h,g,Cost.eq,e]

variable {L : Guide B} {u : Front (Fin n)} {i j a b : Fin n}
  {p : Issue → Prop} {r t : Reply} {sel : ℕ}

theorem locate (h : (lookup B u i j).Partial sel free r) :
    Located u ((lookup B u i j).column sel) r := by
  obtain ⟨w,hw,f,g,k⟩ := h
  rcases hw.free_cases with ⟨miss,empty⟩|⟨a,keep,nz,rfl⟩
  · exact .inl ⟨f.trans miss,empty⟩
  · exact .inr ⟨a,keep,nz,f,g,k⟩

theorem locate_exact (h : (lookup B u i j).Answers sel free r) :
    Located u ((lookup B u i j).column sel) r :=
  locate ⟨r,h,rfl,rfl,rfl⟩

theorem restrict_exact (h : (lookup B u i j).Answers 0 (exclude t) r)
    (w : Witness u (B.A j) t a) : Restricted u (B.A i) r a := by
  have eq : exclude t = exclude ((lookup B u i j).report a) :=
    congrArg (Prod.mk true) w.color
  rw [eq] at h
  rcases h.except_cases with ⟨miss,onC⟩|⟨b,keep,nz,ne,rfl⟩
  · exact .inl ⟨miss,onC⟩
  · exact .inr ⟨b,⟨keep,nz,rfl,rfl,rfl⟩,ne⟩

theorem Witness.on (h : Witness u (B.A i) r a)
    (limited : ∃ t, u.On (B.A i) t) : u.On (B.A i) (u.tint a) := by
  obtain ⟨_,one⟩ := limited
  rw [one _ h.keep h.value]
  exact one

theorem Located.unary (h : Located u (B.A i) r) : Safe L u p i i (Short.unary r).1 := by
  rcases h with ⟨miss,empty⟩|⟨a,w⟩
  · simp [Short.unary,branch,ret,miss]
    exact .left empty
  · simp [Short.unary,branch,ret,w.found,lower,w.row]
    exact .normal (.single rfl rfl w.keep w.value) (by change 4 ≤ 4; exact le_rfl)

end GMP.Panels.Short
