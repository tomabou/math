import NR15.Tier.TmSeries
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

def dropAfter (cap t : ℕ) := if t < cap then t else 0

def notices (z : Agenda F) (cap : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => max (notices z cap j) (dropAfter cap (Solo.time (diary z j).1))

def sound (z : Agenda F) := tracked z && decide (scheduled (tag z))
def warn (z : Agenda F) (cap : ℕ) :=
  if sound z then dropAfter cap (contactTime (tag z)) else 0

def latest (z : Agenda F) (cap : ℕ) :=
  max (if localPair z then notices z cap 6 else 0) (warn z cap)

def deadline (z : Agenda F) (cap : ℕ) :=
  if sound z && (tag z).2.1 then min cap (contactTime (tag z)) else cap

theorem sound_iff : sound z = true ↔ tracked z = true ∧ scheduled (tag z) := by
  simp [sound]

theorem deadline_le (z : Agenda F) (cap : ℕ) : deadline z cap ≤ cap := by
  unfold deadline;split
  · exact min_le_left _ _
  exact le_rfl

theorem deadline_jam (l : deadline z cap < cap) : jam z (deadline z cap) := by
  rw [deadline] at l ⊢
  split
  next b =>
    rw [ite_eq_left b] at l
    obtain ⟨m,h⟩ := (Bool.and_eq_true _ _).mp b
    obtain ⟨a,c⟩ := sound_iff.mp m
    exact ⟨a,h,c,by omega⟩
  next b => rw [ite_eq_right b] at l;exact (lt_irrefl _ l).elim

theorem jam_deadline (u : jam z t) (cap : ℕ) : deadline z cap ≤ t := by
  obtain ⟨r,h,p,q⟩ := u
  rw [deadline,ite_eq_left ((Bool.and_eq_true _ _).mpr ⟨sound_iff.mpr ⟨r,p⟩,h⟩),q]
  exact min_le_right _ _

theorem notice (l : 0 < cap) :
    notices z cap m < cap ∧
    (notices z cap m = 0 ∨ ∃ i < m, Solo.time (diary z i).1 = notices z cap m) := by
  induction m with
  | zero => exact ⟨l,.inl rfl⟩
  | succ i e =>
    rw [notices]
    rcases max_choice (notices z cap i) (dropAfter cap (Solo.time (diary z i).1)) with r|r
    · rw [r]
      refine ⟨e.1,e.2.imp_right ?_⟩
      rintro ⟨j,h,y⟩
      exact ⟨j,Nat.lt_succ_of_lt h,y⟩
    rw [r,dropAfter]
    split
    next h => exact ⟨h,.inr ⟨i,Nat.lt_succ_self _,rfl⟩⟩
    exact ⟨l,.inl rfl⟩

theorem before_notice (u : i < m) (c : Solo.time (diary z i).1 < cap) :
    Solo.time (diary z i).1 ≤ notices z cap m := by
  induction m with
  | zero => exact (Nat.not_lt_zero _ u).elim
  | succ m e =>
    rw [notices]
    rcases Nat.lt_succ_iff_lt_or_eq.mp u with p|rfl
    · exact (e p).trans (le_max_left _ _)
    exact le_max_of_le_right (by rw [dropAfter,ite_eq_left c])

theorem latest_ok (l : 0 < cap) :
    latest z cap < cap ∧ (latest z cap = 0 ∨ ring z (latest z cap)) := by
  rw [latest]
  rcases max_choice (if localPair z then notices z cap 6 else 0) (warn z cap) with r|r
  · rw [r]
    split
    next e =>
      have u := notice (z:=z) (m:=6) l
      exact ⟨u.1,u.2.imp_right (fun ⟨i,l,h⟩ => .inl ⟨e,i,Nat.le_of_lt_succ l,h⟩)⟩
    exact ⟨l,.inl rfl⟩
  rw [r,warn]
  split
  next e =>
    rw [dropAfter]
    split
    next f =>
      obtain ⟨q,a⟩ := sound_iff.mp e
      exact ⟨f,.inr (.inr ⟨q,a,rfl⟩)⟩
    exact ⟨l,.inl rfl⟩
  exact ⟨l,.inl rfl⟩

theorem latest_high (u : ring z t) (l : t < cap) : t ≤ latest z cap := by
  rw [latest]
  rcases u with ⟨y,j,p,rfl⟩|⟨y,w,rfl⟩
  · rw [ite_eq_left y]
    exact le_max_of_le_left (before_notice (Nat.lt_succ_of_le p) l)
  rw [warn,ite_eq_left (sound_iff.mpr ⟨y,w⟩),dropAfter,ite_eq_left l]
  exact le_max_right _ _

end NR15.Chamber.Desk

