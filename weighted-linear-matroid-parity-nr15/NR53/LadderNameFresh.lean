import NR53.LadderRankTransfer
import NR53.ReserveRename

/-! The projected coefficient of each newly issued direction equals the inexpensive two-entry formula in the controller. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}
namespace Look
variable (w : Look R x P)

section

include w
variable {i : Fin n} {y z : Fin n → F}

open Skew.Hubs.EndTime Wedge.Ladder
variable {k : w.guide.Heads} {ρ : Fin n → ℕ} {N : ℕ}
  {Z : Fin n → Finset w.peel.Free} {Q : Finset w.peel.Free}

variable {A A' : Posted F (Fin n)} {l : Fin n} {m : ℕ}

open Skew.Hubs.Delayed
variable {u v : Delayed.Desk F w.peel.Tops (Fin n)}
  {M : Table F w.peel.Tops (Fin n)} {σ : Fin n → ℕ}
variable {V : w.afterHubs.Resolution} (g : Ranked w.guide ρ) (s₀ : w.Timetable ρ Z)
variable {b : ℕ}
open Alarm Reserve
variable {π : Alarm.Plan} {d : Alarm.Record} {q q' : Reserve.Index}
  {τ β : ℕ} {z₀ z₁ : Office F}
variable {s₁ s₂ s₃ : Reserve.Station F}
open Stages Phys Phys.Bands Activity
variable {cmd : Reserve.Action} {b' r₀ : ℕ}
variable {d₁ d₂ d₃ : Ids} {β' : ℕ}
variable {zₐ z_b z_c : Reserve.Queue F} {pₐ : Reserve.Policy F}
  {B₀ : Bins} {Y₀ : Mem Bool} {t₀ : ℕ}
variable {rₐ : Mem ℕ} {lₐ : Fin n}
variable {uₐ u_b : Inbox} {r_b : Mem ℕ}
variable {sₐ s_b : Sides} {cₐ c_b : Bool} {L' : Set (Fin n)}
variable {yₐ y_b y_c : Foyer F} {r' t' a' k' l' : ℕ}
variable {Y₁ Y₂ : Mem Bool} {r_c r_d : Mem ℕ}
variable {r_e : Mem ℕ}

def ShiftsCorrect (S : Shifts F) :=
  ∀ i : Fin n, S i.val = ((Wedge.home w.parts i).val,
    supportAt w.price (Wedge.home w.parts) w.peel.coeff i)

variable {Sₐ : Shifts F} {oₐ : Log F}
omit w in
theorem axis_index (i j : Fin n) : axisAt F j.val i.val = Skew.axis F j i := by
  simp [axisAt,Skew.axis,Pi.single_apply,Fin.val_inj]

theorem shift_axis (s : w.ShiftsCorrect Sₐ) (i j : Fin n) :
    liftedAt Sₐ j.val i.val = w.peel.L₀ (Skew.axis F j) i := by
  rw [liftedAt,s j,← w.priced,Peel.L₀,offset_axis,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  dsimp only
  rw [axis_index,axis_index]

theorem shift_value (s : w.ShiftsCorrect Sₐ)
    (m : Reserve.Written w.afterHubs oₐ u.L u.order u.next)
    (a : w.guide.active i) (e : u.L.used j) :
    effect Sₐ oₐ i.val j.val = w.project (u.L.v j) i := by
  obtain ⟨l,b,d⟩ := m.book.matchV j e
  simp only [effect,b,w.shift_axis s]
  change _ = (if w.guide.active i then w.peel.L₀ (u.L.v j) i else 0)
  rw [ite_eq_left a,d,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]

theorem reaches_used (s : w.ShiftsCorrect Sₐ)
    (m : Reserve.Written w.afterHubs oₐ u.L u.order u.next)
    (a : w.guide.active i) (e : u.L.used j) :
    reaches Sₐ oₐ i.val (u.order j) = true ↔ w.project (u.L.v j) i ≠ 0 := by
  simp [reaches,m.back _ e,m.stamp_used e,w.shift_value s m a e]

theorem reaches_at (s : w.ShiftsCorrect Sₐ)
    (m : Reserve.Written w.afterHubs oₐ u.L u.order u.next)
    (a : w.guide.active i) (l : 1 < t) (f : reaches Sₐ oₐ i.val t = true) :
    ∃ j, u.L.used j ∧ u.order j = t ∧ w.project (u.L.v j) i ≠ 0 := by
  have d : Reserve.stamp oₐ.1 (oₐ.2.1 t) = t :=
    of_decide_eq_true ((Bool.and_eq_true _ _).mp f).1
  rcases m.stamp_inv (j:=oₐ.2.1 t) (by rw [d];omega) with h|⟨j,e,b⟩
  · rw [h,stamp_source] at d;omega
  rw [b,m.stamp_used e] at d
  exact ⟨j,e,d,(w.reaches_used s m a e).mp (d.symm ▸ f)⟩

end

/-! A first representative of the current rank must be new. The scan over the newly written log suffix returns its exact time. -/
section

include w
variable {i : Fin n} {y z : Fin n → F}

open Skew.Hubs.EndTime Wedge.Ladder
variable {k : w.guide.Heads} {ρ : Fin n → ℕ} {N : ℕ}
  {Z : Fin n → Finset w.peel.Free} {Q : Finset w.peel.Free}

variable {A A' : Posted F (Fin n)} {l : Fin n} {m : ℕ}

open Skew.Hubs.Delayed
variable {u v : Delayed.Desk F w.peel.Tops (Fin n)}
  {M : Table F w.peel.Tops (Fin n)} {σ : Fin n → ℕ}
variable {V : w.afterHubs.Resolution} (g : Ranked w.guide ρ) (s₀ : w.Timetable ρ Z)
variable {b : ℕ}
open Alarm Reserve
variable {π : Alarm.Plan} {d : Alarm.Record} {q q' : Reserve.Index}
  {τ β : ℕ} {z₀ z₁ : Office F}
variable {s₁ s₂ s₃ : Reserve.Station F}
open Stages Phys Phys.Bands Activity
variable {cmd : Reserve.Action} {b' r₀ : ℕ}
variable {d₁ d₂ d₃ : Ids} {β' : ℕ}
variable {zₐ z_b z_c : Reserve.Queue F} {pₐ : Reserve.Policy F}
  {B₀ : Bins} {Y₀ : Mem Bool} {t₀ : ℕ}
variable {rₐ : Mem ℕ} {lₐ : Fin n}
variable {uₐ u_b : Inbox} {r_b : Mem ℕ}
variable {sₐ s_b : Sides} {cₐ c_b : Bool} {L' : Set (Fin n)}
variable {yₐ y_b y_c : Foyer F} {r' t' a' k' l' : ℕ}
variable {Y₁ Y₂ : Mem Bool} {r_c r_d : Mem ℕ}
variable {r_e : Mem ℕ}
variable {Sₐ : Shifts F} {oₐ : Log F} {gₐ : Front.Book F}

theorem first_log (a : w.guide.active i) (s : w.ShiftsCorrect Sₐ)
    (m : Reserve.Written w.afterHubs oₐ v.L v.order v.next)
    (f : Fresh u.L u.order u.next) (g : Fresh v.L v.order v.next)
    (h : Delayed.Chain w.afterHubs L w.fixedOld u v t)
    (win : w.Window ρ (ρ i) u.L)
    (q : w.Leader v.L v.order i j) :
    firstAfter (reaches Sₐ oₐ i.val) u.next (oₐ.2.2-u.next) = v.order j := by
  have l : u.next ≤ v.order j := by
    by_contra! e
    have y := (h.chronology.2 _ q.1 e).1
    have g' := q.2.1
    rw [(h.kept y).2.1] at g'
    exact (w.earlier_only (win.room _ y) g').2.false
  refine first_after _ (Nat.zero_lt_one.trans f.1) l ?_
    ((w.reaches_used s m a q.1).mpr q.2.1) ?_
  · rw [m.next,Nat.add_sub_of_le h.chronology.1]
    exact g.2 _ q.1
  intro y p d b
  obtain ⟨k,z,rfl,y'⟩ := w.reaches_at s m a (lt_of_lt_of_le f.1 p) b
  exact y' (q.2.2 k z d)

theorem names_empty (ρ : Fin n → ℕ) (u : Delayed.Desk F w.peel.Tops (Fin n)) :
    w.Names ρ 0 u emptyNames :=
  ⟨rfl,by simp [emptyNames],fun _ _ t => (Nat.not_lt_zero _ t).elim⟩

end

end Look

end NR53.Front
