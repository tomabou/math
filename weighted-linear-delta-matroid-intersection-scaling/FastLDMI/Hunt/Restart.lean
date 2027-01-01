import FastLDMI.Hunt.Invariant

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Hunt.Code
open Scan Star Pulse
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {D : Data V K} {M : Model D} {s t : State V K} {i j k h : V} {a : Option V}
  {q : V → ℤ} {c : ℤ} {C : Finset V}
  {o : V → V → Pulse K} {l : List V} {d : Axis V}

namespace Setup
variable {p b : List V} (u : Setup D o C h p b q c) (d : Axis V)
    (y : Sound M C q c s) (w : View s t)
include u y w

theorem when_empty (z : Queued D s []) :
    Progress M C q c h (t,[]) (run d D.hub o D.c h p b (t,[])) := by
  have a := run_nil d D o h p b t
  have f := awaken_spec t p
  cases e : (awaken t p).val with
  | none =>
    rw [e] at f
    have no (i) : ¬s.starts i := by
      intro g
      have p := u.range.start y.valid g
      rw [w.starts] at g; exact f i ((u.major.mem i).mpr p) g
    have wait (i) : ¬s.waits D i := fun g => List.not_mem_nil (z i g)
    obtain ⟨v,r⟩ := restart_done d D.hub e
    rw [Progress,a.1,v]
    refine ⟨⟨s,y,w,no,wait⟩,?_⟩
    simp only [rankOf,a.2]
    rw [u.major.length] at r
    have := coins_exit D C h t
    omega
  | some i =>
    rw [e] at f
    have x : s.starts i := by rw [w.starts]; exact f
    obtain ⟨v,r⟩ := restart_wake d D.hub e
    rw [wake_val d u.major u.range (u.range.start y.valid x)] at v
    have j := y.next u.range u.prices (.wake i x)
    refine progress_next w j (w.wake y.valid x) (j.queue u.major) (a.1.trans v)
      (cost:=C.card+1) ?_ (coins_restart (s:=s) (t:=s.wake D i) h rfl (wake_visits u.range y.valid x)
        u.major.length [])
    rw [a.2]; rw [u.major.length] at r
    omega

theorem when_skip (z : Queued D s (i::l)) (n : ¬s.waits D i) :
    Progress M C q c h (t,i::l) (run d D.hub o D.c h p b (t,i::l)) := by
  have x : ¬t.waits D i := by rw [← w.waits]; exact n
  obtain ⟨v,r⟩ := run_skip d o h p b l x
  refine progress_next w y w (drop z n) v (cost:=1) (by omega) ?_
  simp only [coins,List.length_cons]; omega

theorem when_wait (z : Queued D s (i::l)) (x : s.waits D i) :
    Progress M C q c h (t,i::l) (run d D.hub o D.c h p b (t,i::l)) := by
  let L := if D.hub i = h then b else p
  have m : t.waits D i := by rw [← w.waits]; exact x
  obtain ⟨v,r⟩ := run_do d o h p b l m
  obtain ⟨g,n,j⟩ := trial_lists i u.major u.minor
  have f := w.found y.valid g y.scope
  cases e : lookup D t i L with
  | none =>
    change lookup D t i (if D.hub i = h then b else p) = none at e
    rw [e] at f
    obtain ⟨a,tim⟩ := u.reader.handle_commit d p l n e
    have y' := y.next u.range u.prices (.commit i x f)
    refine progress_next w y' (w.save y.valid g u.range x) (drop_after z) (v.trans a)
      ?_ (coins_commit h x (y.scope.live x.active) l)
    omega
  | some a =>
    change lookup D t i (if D.hub i = h then b else p) = some a at e
    rw [e] at f
    obtain ⟨k,tim⟩ := u.reader.handle_resolve d p l e
    rw [resolve_exact d u.major y.valid y.scope w x f] at k
    have y' := y.next u.range u.prices (.resolve i a x f)
    refine progress_next w y' (w.resolve y.valid i a) (y'.queue u.major) (v.trans k)
      ?_ (coins_restart h (stamp_resolve s i a) (resolve_visits y.valid y.scope x f)
        u.major.length _)
    rw [u.major.length] at tim
    have := span_le D C h i
    omega
end Setup


end
end FastLDMI.Hunt.Code
