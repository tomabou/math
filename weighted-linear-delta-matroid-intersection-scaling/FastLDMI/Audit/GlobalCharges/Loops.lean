import FastLDMI.Pulse.Sum

/-! # Exact traversal costs for tabulation and list folds -/

namespace FastLDMI.Audit.GlobalCharges
open LDMI Pulse
noncomputable section
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 2400

variable {V W A B K : Type}


open Scan.Machine.Code (visits)

theorem tab_bill (d : Axis V) (f : V → Pulse A) :
    (tab d f).time = 4 + (d.indices.map fun i => (f i).time+4).sum := by
  change 4 + visits (fun i => (f i).time) d.indices = _
  generalize d.indices = l
  congr 1
  induction l with
  | nil => rfl
  | cons i l ih => rw [visits,ih,List.map_cons,List.sum_cons]

theorem flat_visits (k : ℕ) (l : List V) {t : V → ℕ} (e : ∀ i, t i = k) :
    visits t l = l.length*(k+4) := by
  induction l with
  | nil => simp [visits]
  | cons i l ih =>
    rw [visits,e,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem tab_flat (d : Axis V) (f : V → Pulse A) (k : ℕ) (e : ∀ i, (f i).time = k) :
    (tab d f).time = 4 + d.len*(k+4) :=
  congrArg (4+·) (flat_visits k d.indices e)

theorem roll_flat (l : List V) (f : V → Pulse A) (z : B) (step : A → B → Pulse B)
    (m n : ℕ) (p : ∀ i, (f i).time = m) (q : ∀ x a, (step x a).time = n) :
    (roll l f z step).time = 3 + l.length*(m+n+6) := by
  induction l with
  | nil => simp [roll]
  | cons i l ih =>
    simp only [roll,ih,p,q,List.length_cons,Nat.succ_mul]
    omega

end
end FastLDMI.Audit.GlobalCharges
