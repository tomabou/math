import GMP.Small.Pack

/-! # Two checked calls on one read-only representation of the forest -/

namespace GMP.Small

open GMP.Cost

abbrev Problem := Store × Registers
abbrev Params := ℕ × ℕ × ℕ × ℕ
abbrev Work := Params × Device

def execute (f : Access) (q : Work) : Run (Device × Registers) :=
  Cost.bind (frame pack ((q.1,q.2.1),q.1.1,q.1.2.1,q.2.2)) fun s =>
  Cost.bind (frame (replay f) ((s.1.1,s.2.1),s.1.2,s.2.2)) fun d =>
  frame extract ((d.2.1,d.1.2),d.1.1.2.2.2,d.1.1.2.2.1,d.2.2)

def solve (f : Access) (q : Params × Problem) : Run (Problem × Registers) :=
  let z := frame (execute f) ((q.2.1.1,q.2.1.2.1),q.1,q.2.1.2.2,q.2.2)
  ((((z.1.1.1,z.1.1.2,z.1.2.1.1),z.1.2.1.2),z.1.2.2),z.2)

def potential (q : Problem) :=
  Cost.bind (add q.1.2.1.2 q.1.2.1.1) fun k =>
  Cost.bind (add k q.1.2.1.1) fun w =>
  solve getForward ((w,0,k,q.1.2.1.1),q)

def flow (q : Problem) :=
  Cost.bind (add q.1.2.1.2 q.1.2.1.1) fun k =>
  Cost.bind (add k q.1.2.1.1) fun w =>
  solve getBackward ((w,k,0,q.1.2.1.2),q)

theorem solve_checked {f : Access} (h : Expr Bit f) : Checked Bit (solve f) := by
  have op : Checked Bit (execute f) := by
    certify_cost [pack_checked,replay_checked h,extract_checked]
  have mv : Move Bit (fun z : Params × Problem =>
      ((z.2.1.1,z.2.1.2.1),z.1,z.2.1.2.2,z.2.2)) := by certify_cost
  have out : Move Bit (fun z : ((Array Bool × Array ℕ) × (ℕ × ℕ)) × Device × Registers =>
      (((z.1.1,z.1.2,z.2.1.1),z.2.1.2),z.2.2)) := by certify_cost
  have ok := Checked.input mv (Checked.output (.frame op) out)
  exact ok

theorem potential_checked : Checked Bit potential := by
  certify_cost [solve_checked getForward_checked]

theorem flow_checked : Checked Bit flow := by
  certify_cost [solve_checked getBackward_checked]

def price (n e : ℕ) := 1000*(n+e+1)*(Time.width n+1)

variable {n e : ℕ} {g : Graph n e} {F : Forest g} {s : Store} {a : Registers}

private theorem Rep.cost (h : Rep F s) :
    4 + (3+capacity n e*13 + (3+18*s.2.2.size + (3+(n+e)*11) + 1) + 1) ≤ price n e := by
  have len := h.len
  unfold capacity price
  ring_nf at len ⊢
  omega

theorem potential_spec (h : Rep F s) {z : Fin e → Bit} (hz : Bits z a) :
    let q := potential (s,a)
    q.1.1 = (s,a) ∧ (∃ p, Bits p q.1.2 ∧ Potential F z p) ∧ q.2 ≤ price n e := by
  obtain ⟨back,u,tm⟩ := hz.pack (capacity n e) 0
  obtain ⟨same,v,tu⟩ := u.forward h.valid.fits
  obtain ⟨out,tv⟩ := v.extract (e+n) n le_rfl
  simp only [potential,solve,execute,frame,Cost.bind,add,h.params,show e+n+n = capacity n e by rfl,back,same]
  exact ⟨by rw [←h.params],⟨_,out,h.valid.solve z⟩,by have := h.cost; omega⟩

theorem flow_spec (h : Rep F s) {x : Fin n → Bit} (hx : Bits x a) :
    let q := flow (s,a)
    q.1.1 = (s,a) ∧ (∃ y, Bits y q.1.2 ∧ Flow F x y) ∧ q.2 ≤ price n e := by
  obtain ⟨back,u,tm⟩ := hx.pack (capacity n e) (e+n)
  obtain ⟨same,v,tu⟩ := u.reverse h.valid.fits
  obtain ⟨out,tv⟩ := v.extract 0 e (by unfold capacity; omega)
  simp only [flow,solve,execute,frame,Cost.bind,add,h.params,show e+n+n = capacity n e by rfl,back,same]
  simp only [Nat.zero_add] at out
  exact ⟨by rw [←h.params],⟨_,out,h.valid.flow x⟩,by have := h.cost; omega⟩

end GMP.Small
