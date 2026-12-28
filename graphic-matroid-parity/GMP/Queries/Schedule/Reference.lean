import GMP.Queries.Schedule.Read

/-!
# Supplying the date at which a coordinate is measured

Only the upper part retains the tour at the beginning of the
batch. Otherwise the reference date is the last opening.
-/

namespace GMP.Queries.Schedule

open GMP.Cost Levels
open Keys (Bit)

def refDate (v : Kind) (W t : ℕ) :=
  match v with
  | .upper => 0
  | _ => Epoch.base W t

variable {Z X Y : Type} {v : Kind} {j L h t b : ℕ} {s : Frame} {p : Clock Z} {z : Z}

theorem reference_step {W : ℕ} (v : Kind) (u : ¬ W ∣ t+1) :
    refDate v W (t+1) = refDate v W t := by
  cases v <;> first | rfl | exact Epoch.base_step u

def atOpen (v : Kind) (t : ℕ) :=
  match v with
  | .upper => 0
  | _ => t

theorem aligned (v : Kind) {W : ℕ} (e : W ∣ t) :
    refDate v W t = atOpen v t := by
  cases v <;> first | rfl | exact Nat.div_mul_cancel e

theorem ref_le (v : Kind) (W t : ℕ) : refDate v W t ≤ t := by
  cases v <;> first | exact Nat.zero_le _ | exact Nat.div_mul_le_self _ _

def whenAt (p : Clock Z) (v : Kind) (j : ℕ) (z : Z) : Run (Z × ℕ) :=
  Cost.bind (fetch p v j z) fun w =>
  Cost.bind (Cost.div w.2.1.2 w.2.2.1.1) fun a =>
  Cost.bind (Cost.mul a w.2.2.1.1) fun t => ret (w.1,atOpen v t)

theorem whenAt_checked (e : Expr Bit p) (v : Kind) (j : ℕ) :
    Checked Bit (whenAt p v j) := by
  cases v <;> unfold whenAt <;> simp only [atOpen] <;> certify_cost [fetch_checked e _ j]

theorem Seen.whenAt (r : Seen p z s L h t b) (v : Kind) (j : ℕ) :
    (whenAt p v j z).1 = (z,refDate v (s.W v j) t) ∧
    (whenAt p v j z).2 ≤ fee h b := by
  obtain ⟨x,y⟩ := r.fetched v j
  simp only [Schedule.whenAt,Cost.bind,x,ret,Cost.div,Cost.mul,sizes]
  exact ⟨by cases v <;> rfl,by omega⟩

abbrev Dated (Z X Y : Type) := Z × ℕ × X → Run (Z × Y)

def supply (p : Clock Z) (v : Kind) (j : ℕ) (f : Dated Z X Y) (x : Z × X) : Run (Z × Y) :=
  Cost.bind (frame (whenAt p v j) (x.2,x.1)) fun u => f (u.2.1,u.2.2,u.1)

def ask (p : Clock Z) (v : Kind) (j : ℕ) (f : Z × ℕ → Run (Z × Y)) (z : Z) :=
  Cost.bind (whenAt p v j z) f

theorem supply_checked {f : Dated Z X Y} (e : Expr Bit p) (a : Checked Bit f)
    (v : Kind) (j : ℕ) : Checked Bit (supply p v j f) := by
  certify_cost [whenAt_checked e v j]

theorem ask_checked {f : Z × ℕ → Run (Z × Y)} (e : Expr Bit p) (a : Checked Bit f)
    (v : Kind) (j : ℕ) : Checked Bit (ask p v j f) := by
  certify_cost [whenAt_checked e v j]

def cap (h b : ℕ) := fee h b+b+1

theorem cap_poly {c : ℕ → ℕ} (p : GMP.Structures.Poly c) :
    GMP.Structures.Poly (fun h => cap h (c h)) :=
  (((p.add (.const 128)).add ((GMP.Structures.Poly.const 12).mul .arg)).add p).add (.const 1)

theorem le_cap (b h : ℕ) : b ≤ cap h b := by unfold cap; omega

theorem fee_cap (b h : ℕ) : fee h b ≤ cap h b := by unfold cap; omega

theorem Seen.supply {f : Dated Z X Y} {x : X} {y : Y}
    (r : Seen p z s L h t b)
    (e : (f (z,refDate v (s.W v j) t,x)).1 = (z,y))
    (c : (f (z,refDate v (s.W v j) t,x)).2 ≤ b) :
    (supply p v j f (z,x)).1 = (z,y) ∧ (supply p v j f (z,x)).2 ≤ cap h b := by
  obtain ⟨a,q⟩ := r.whenAt v j
  simp only [Schedule.supply,frame,Cost.bind,a]
  exact ⟨e,Nat.add_le_add_right (Nat.add_le_add q c) 1⟩

theorem Seen.ask {f : Z × ℕ → Run (Z × Y)} {y : Y}
    (r : Seen p z s L h t b)
    (e : (f (z,refDate v (s.W v j) t)).1 = (z,y))
    (c : (f (z,refDate v (s.W v j) t)).2 ≤ b) :
    (ask p v j f z).1 = (z,y) ∧ (ask p v j f z).2 ≤ cap h b := by
  obtain ⟨a,q⟩ := r.whenAt v j
  simp only [Schedule.ask,Cost.bind,a]
  exact ⟨e,Nat.add_le_add_right (Nat.add_le_add q c) 1⟩

end GMP.Queries.Schedule
