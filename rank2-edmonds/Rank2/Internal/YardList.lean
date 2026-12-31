import Rank2.Internal.YardLoad

/-! A second scan of the heads lists each nonempty bucket exactly once.
No query recomputes a component by searching the whole set of vertices. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Round.Yard
open Internal Large Large.Flow
variable {m d k h : ℕ} {i j : Fin m} {K : Type} [Field K] [DecidableEq K]
  {C : Route m} {H : Flat m K} {g : Gauge K} {L : List (Fin m)}
variable {u : Buckets m}

def mark (i : Fin m) : Code (Tape m) Flag :=
  .le (.number 1) (.atIdx (.seq (.seq .arg .snd) .fst) i)

def readHeads : List (Fin m) → Flow (Tape m) (Tape m) (List (Fin m))
  | [] => ret []
  | i::l =>
    let v := readHeads l
    test (mark i) (v.map (List.cons i)) v

theorem readHeads_ok (hw : ∀ r, height g (H.wt r) ≤ h) (u : Buckets m) (L : List (Fin m)) :
    Holds (readHeads L) (height g) (tape H.wt u) (tape H.wt u)
      (L.filter fun i => decide (1 ≤ u.first i)) (5*L.length) h := by
  induction L with
  | nil => exact (ret_spec ..).weaken (Nat.zero_le _) (Nat.zero_le _)
  | cons i r ih =>
    have hp := (Cost.number g _ 1).le ((current hw u).right.left.get i)
    rw [readHeads,List.filter_cons,List.length_cons,Nat.mul_succ]
    by_cases he : 1 ≤ u.first i
    · rw [ite_eq_left (decide_eq_true he)]
      exact (test_yes (hp.flag true (by simp [he])).run (ih.map (List.cons i))).weaken
        (by omega) (by omega)
    rw [ite_eq_right (by simp [he])]
    exact (test_no (hp.flag false (by simp [he])).run ih).weaken (by omega) (by omega)

abbrev Plan (m : ℕ) := (Fin m → Area m) × List (Fin m)

def compile (C : Route m) : Flow (Flat.Weights m) (Flat.Weights m) (Plan m) :=
  ((load C (List.finRange m)).bind fun u =>
    (readHeads (List.finRange m)).map (Prod.mk u.start)).runOn (setup m)

theorem compile_ok (hv : H.Valid) (hw : ∀ r, height g (H.wt r) ≤ h)
    (hs : H.toRoute.Split) :
    ∃ L : List (Fin m), L.Nodup ∧ L.toFinset = H.toRoute.groups ∧
      Holds (compile H.toRoute) (height g) H.wt H.wt (H.toRoute.zone,L) (35*m) h := by
  let U := place H.toRoute (List.finRange m)
  have hr := place_ok hs (List.nodup_finRange m)
  obtain ⟨h₁,h₂⟩ := front_ok hr
  refine ⟨line U,line_nodup U,h₂,?_⟩
  have hv' := load_ok hv hw hs (List.nodup_finRange m)
  have hx := readHeads_ok hw U (List.finRange m)
  rw [List.length_finRange] at hv' hx
  rw [←h₁]
  exact ((hv'.bind (hx.map (Prod.mk U.start))).runOn (setup_ok hw).run).weaken (by omega) (by omega)

end Rank2.Local.Round.Yard
