import GMP.Queries.Posts.System

/-!
# Observable state and unobservable credit

There is a single amount in the catalog. The first part pays
for the remaining dates, threshold visits and color migrations.
The next summand pays for pairing changes. The final one is reserved
for the auxiliary computation performed between two dates.
-/

namespace GMP.Queries.Posts

open GMP.Cost GMP.Panels GMP.Panels.Dispatch Classes

variable {R Y : Type} {f : System R Y} {n : ℕ} {π : Plan f n}
  {x : Date π} {u : Front (Fin n)} {s : State f} {y : Y}
  {a : ArrayOf R} {φ : Equiv.Perm (Fin n)} {k : ℕ}

noncomputable def least (x : Date π) (u : Front (Fin n)) (s : State f) : ℕ := by
  classical
  exact if h : Good x u s then Nat.find (show ∃ k y a φ, Holds x u s y a φ k from h) else 0

noncomputable def credit (x : Date π) (u : Front (Fin n)) (s : State f) :=
  Registry.allowance π.debit u (least x u s) + spare π s*π.savings + x.reserve

theorem Good.unpack (v : Good x u s) : ∃ y a φ, Holds x u s y a φ (least x u s) := by
  classical
  unfold least
  rw [dite_eq_left v]
  exact Nat.find_spec v

theorem Holds.least_le (v : Holds x u s y a φ k) : least x u s ≤ k := by
  classical
  unfold least
  rw [dite_eq_left v.good]
  exact Nat.find_min' v.good ⟨_,_,_,v⟩

theorem Holds.credit_le (v : Holds x u s y a φ k) :
    credit x u s ≤ Registry.allowance π.debit u k + Posts.spare π s*π.savings + x.reserve :=
  Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right v.least_le _) _) _

def erase (f : System R Y) (r : R) := Registry.erase (watch f r)
def join (f : System R Y) (r : R) := Registry.merge (watch f r)

theorem erase_checked (f : System R Y) (r : R) (s : Scalar Bit R) :
    Checked Bit (erase f r) := Registry.erase_checked _ (watch_checked f r s)

theorem join_checked (f : System R Y) (r : R) (s : Scalar Bit R) :
    Checked Bit (join f r) := Registry.merge_checked _ (watch_checked f r s)

theorem Good.erase (g : Good x u s) {i : Fin n} (e : u.keep i = true) (d : ℕ) :
    let z := erase f π.r (s,d,i.val)
    Good x (u.erase i) z.1 ∧ spare π z.1 = spare π s ∧
    z.2 + credit x (u.erase i) z.1 ≤ credit x u s + π.price := by
  obtain ⟨y,a,φ,h⟩ := g.unpack
  obtain ⟨k,l,pay⟩ := h.reg.erase (x.funding h.env a) e d
  let z := Posts.erase f π.r (s,d,i.val)
  have v : Holds x (u.erase i) z.1 y a φ k :=
    ⟨h.lower.trans (u.refines_erase i),h.env,h.table,l⟩
  have eq := v.spare.trans h.spare.symm
  refine ⟨v.good,eq,?_⟩
  change z.2 + _ ≤ _ at pay
  have fee : π.debit+80 ≤ π.price := π.priceGe
  have bound := v.credit_le
  rw [eq] at bound
  change z.2 + credit x _ z.1 ≤ Registry.allowance _ _ _ + _ + x.reserve + _
  omega

theorem Good.join (g : Good x u s) {i j : Fin n} (e : u.Request i j) (d : ℕ) :
    let z := join f π.r (s,d,(u.tint j).val,(u.tint i).val)
    Good x (u.join i j) z.1 ∧ spare π z.1 = spare π s ∧
    z.2 + credit x (u.join i j) z.1 ≤ credit x u s + π.price := by
  obtain ⟨y,a,φ,h⟩ := g.unpack
  obtain ⟨ψ,k,l,pay⟩ := h.reg.merge (x.funding h.env a) e.2.2 d
  let z := Posts.join f π.r (s,d,(u.tint j).val,(u.tint i).val)
  have v : Holds x (u.join i j) z.1 y a ψ k :=
    ⟨h.lower.trans (u.refines_join i j),h.env,h.table,l⟩
  have eq := v.spare.trans h.spare.symm
  refine ⟨v.good,eq,?_⟩
  change z.2 + _ ≤ _ at pay
  have fee : π.debit+80 ≤ π.price := π.priceGe
  have bound := v.credit_le
  rw [eq] at bound
  change z.2 + credit x _ z.1 ≤ Registry.allowance _ _ _ + _ + x.reserve + _
  omega

end GMP.Queries.Posts
