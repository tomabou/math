import NR15.Tier.TnFinal
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber.Desk
open NR53 Front Classical NR15.Petal
variable {F : Type} [Field F] [DecidableEq F] {i j k n t m cap goal : ℕ}
  {z : Agenda F} {s : Series F} {cards : Fin n → Agenda F}
  {pairs : Fin n → Fin n × Fin n}
  {I : Type*} {T : I → ℝ}
set_option maxHeartbeats 800000

def first (s : Series F) (cap : ℕ) :=
  largest (fun _ => true) (fun k => -(deadline (s.2 k).1 cap : ℤ)) s.1
def last (s : Series F) (cap : ℕ) :=
  largest (fun _ => true) (fun k => (latest (s.2 k).1 cap : ℤ)) s.1
def goalAt (s : Series F) (cap : ℕ) :=
  let a := deadline (s.2 (first s cap)).1 cap
  if a < cap then a else latest (s.2 (last s cap)).1 cap

theorem Coded.choice (g : Coded n cards pairs s) (y : 0 < n) (p : 0 < cap) :
    Choice cards cap (goalAt s cap) := by
  have d : 0 < s.1 := y.trans_eq g.width.symm
  let a := fun k => -(deadline (s.2 k).1 cap : ℤ)
  let b := fun k => (latest (s.2 k).1 cap : ℤ)
  have z (f : ℕ → ℤ) : largest (fun _ => true) f s.1 < n :=
    ((largest_bound _ _ _).elim id (fun e => e.trans_lt d)).trans_eq g.width
  let i : Fin n := ⟨first s cap,z a⟩
  let j : Fin n := ⟨last s cap,z b⟩
  have w (k : Fin n) : (s.2 k.val).1 = cards k := congrArg Prod.fst (g.atIndex k)
  have lo (k : Fin n) : deadline (cards i) cap ≤ deadline (cards k) cap := by
    rw [← w i,← w k]
    exact Int.ofNat_le.mp (neg_le_neg_iff.mp
      (largest_spec (fun _ => true) a s.1 k.val (k.isLt.trans_eq g.width.symm) rfl).2)
  have hi (k : Fin n) : latest (cards k) cap ≤ latest (cards j) cap := by
    rw [← w j,← w k]
    exact Int.ofNat_le.mp (largest_spec (fun _ => true) b s.1 k.val
      (k.isLt.trans_eq g.width.symm) rfl).2
  change Choice _ _ (if deadline (s.2 i.val).1 cap < cap then deadline (s.2 i.val).1 cap
    else latest (s.2 j.val).1 cap)
  rw [w,w]
  have v : ∀ t, Refusal cards t → deadline (cards i) cap ≤ t := by
    rintro t ⟨k,u⟩
    exact (lo k).trans (jam_deadline u cap)
  split
  next l =>
    have r : Refusal cards (deadline (cards i) cap) := ⟨i,deadline_jam l⟩
    exact ⟨l,.inr r.alert,fun _ t q => t.not_ge (v _ q),fun _ _ _ _ => r⟩
  next l =>
    obtain ⟨t,h⟩ := latest_ok (z:=cards j) p
    refine ⟨t,h.imp_right (fun y => ⟨j,y⟩),?_,?_⟩
    · exact fun _ u q => l ((v _ q).trans_lt (u.trans t))
    rintro t u h ⟨k,r⟩
    exact (u.not_ge ((latest_high r h).trans (hi k))).elim

end NR15.Chamber.Desk

