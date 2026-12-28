import GMP.Queries.Posts.Credit

/-!
# Starting the color registry on the actual comparison storage

The seeding routine is shared with the auxiliary ledger of the
comparison controller. Its two stores are separately allocated.
-/

namespace GMP.Queries.Posts

open GMP.Cost GMP.Panels GMP.Panels.Dispatch Classes

variable {R Y : Type} {f : System R Y} {n : ℕ} {π : Plan f n}
  {x : Date π} {u : Front (Fin n)} {s : State f} {y : Y}
  {a : ArrayOf R} {l : Colors.Store}

/-- Transfer ownership of a seeded roster and the row descriptions. -/
abbrev Initial (R Y : Type) := (ℕ × Colors.Store) × (ℕ × ArrayOf R) × Y

def start (f : System R Y) (r : R) (q : Initial R Y) : Run (State f) :=
  Cost.bind (frame (Classes.start f r) (q.1,(q.1.1,q.2.1),0,idle,q.2.2)) fun v =>
  Registry.fromStore (watch f r) (v.1.1,v.1.2,v.2)

theorem start_checked (f : System R Y) (r : R) (e : Scalar Bit R) :
    Checked Bit (start f r) := by
  certify_cost [Classes.start_checked e f r,Registry.fromStore_checked _ (watch_checked f r e)]

def Plan.opening (π : Plan f n) :=
  initial n π.b π.B (f.price π.h)+(π.debit+19)*n+10+
    (2*π.debit+40)*(n*n.log2)+n*π.savings

theorem start_spec (e : x.config y) (z : π.p.date x.index = 0)
    (book : x.labels a) (seed : Colors.Rep u l) (sub : x.base.Refines u) :
    let q := start f π.r ((n,l),(π.b,a),y)
    Good x u q.1 ∧ q.2 + credit x u q.1 ≤ π.opening + x.reserve := by
  have o := Classes.opened (σ := π.σ) (x.active y e) z a π.r
  let t := Classes.start f π.r ((n,π.b,a),0,idle,y)
  obtain ⟨i,first,bill⟩ := o
  obtain ⟨k,reg,cost⟩ := Registry.Registration.initial (x.funding e a) seed first
  let w := Registry.fromStore (watch f π.r) (n,l,t.1)
  have h : Holds x u w.1 y a (Equiv.refl _) k := ⟨sub,e,book,reg⟩
  have f₁ := h.credit_le
  have f₂ := Nat.mul_le_mul_right π.savings h.good.bound
  change w.2 + Registry.allowance π.debit u k ≤ _ at cost
  change t.2 + i ≤ _ at bill
  change Good x u w.1 ∧ (t.2+w.2+1)+credit x u w.1 ≤ _
  refine ⟨h.good,?_⟩
  unfold Plan.opening
  omega

end GMP.Queries.Posts
