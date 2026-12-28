import GMP.Near.Cascade.Directory.Plan

/-!
# Recognizing the postorder slots
-/

namespace GMP.Near.Cascade.Directory

open GMP.Near.Sample GMP.Near.Virtual GMP.Near.Route GMP.Near.Radix
open GMP.Reduction.ArrayCode

def event (z : Context) (i : ℕ) := load z.d.1 (i/160)
def focus (z : Context) (i : ℕ) := index (event z i/2) (i%160)

def enabled (z : Context) (i : ℕ) :=
  decide (event z i%2 = 1) && decide (0 < z.x.id (event z i/2))

def At (z : Context) (i r : ℕ) := live z r ∧ time z r = i

variable {z : Context} {R K r s i j : ℕ}

theorem Ready.event_pos (a : Ready z R K) (hi : i < z.L) :
    position z.d.1 (Directory.event z i) = i/160 := by
  apply a.first.sweep.sorted.pos_get
  rw [← a.first.sweep.sorted.size]
  exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 160)).mpr hi

theorem Ready.at_slot (a : Ready z R K) (hi : i < z.L) (yes : enabled z i = true) :
    At z i (focus z i) := by
  obtain ⟨odd,pos⟩ := (show event z i%2 = 1 ∧ 0 < z.x.id (event z i/2) from by
    simpa only [enabled,Bool.and_eq_true,decide_eq_true_eq] using yes)
  have eq : leave (event z i/2) = event z i := by unfold leave; omega
  simp only [At,live,time,focus,index_slot _ (limit_mod i),index_role _ (limit_mod i),
    eq,a.event_pos hi]
  exact ⟨pos.ne',by unfold index; omega⟩

theorem At.recognized (p : At z i r) (a : Ready z R K) :
    enabled z i = true ∧ focus z i = r := by
  obtain ⟨live,rfl⟩ := p
  have seen : event z (time z r) = leave (r/160) := by
    rw [event,time,index_slot _ (limit_mod r)]
    exact a.first.sweep.sorted.get_pos (leave_lt live _)
  have odd (v : ℕ) : leave v%2 = 1 := by unfold leave; omega
  rw [enabled,focus,seen,odd,location_leave,time,index_role _ (limit_mod r)]
  exact ⟨Bool.and_eq_true _ _ |>.mpr ⟨rfl,decide_eq_true (Nat.pos_of_ne_zero live)⟩,by unfold index; omega⟩

theorem next_iff (z : Context) (i r : ℕ) :
    Before z (i+1) r ↔ Before z i r ∨ At z i r := by
  simp only [Before,At,Nat.lt_succ_iff,le_iff_lt_or_eq,and_or_left]

theorem Ready.omit (a : Ready z R K) (off : enabled z i ≠ true) :
    Before z (i+1) r ↔ Before z i r :=
  (next_iff z i r).trans (or_iff_left (fun atNow => off (atNow.recognized a).1))

theorem At.other (p : At z i r) (a : Ready z R K) (ne : s ≠ r) :
    Before z (i+1) s ↔ Before z i s :=
  (next_iff z i s).trans (or_iff_left (fun hit => ne
    (a.eq hit.1 p.1 (hit.2.trans p.2.symm))))

theorem At.children (p : At z i r) (a : Ready z R K) (d : Bool) :
    live z (child z r d) ↔ Before z i (child z r d) :=
  ⟨fun l => ⟨l,(a.earlier l).trans_eq p.2⟩,And.left⟩

end GMP.Near.Cascade.Directory
