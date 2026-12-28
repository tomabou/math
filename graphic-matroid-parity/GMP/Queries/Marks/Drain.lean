import GMP.Queries.Marks.Load

/-!
# Forwarding all changes at a checkpoint

Drain the journals in layer order into an arbitrary checked handler.
For instance one may use a list of current occurrences, a comparison
index or another reduction. At the next checkpoint only intervening
updates are touched.
-/

namespace GMP.Queries.Marks

open GMP.Cost GMP.Structures GMP.Structures.Mutations Net
open Keys.Index (Row Legal)
open Digit.Dynamic (Stage)

variable {A S B : Type}

def wipe (p : Handler A S) (b : A) (z : Log A × S) : Run (Log A × S) :=
  Cost.bind (replay p b z) fun s =>
  Cost.bind (newArray (Y := Command A) ()) fun l =>
  ret (l,s)

abbrev Send (T S : Type) := T × S → Run (T × S)

def send (p : Handler (Row A) S) (b : A) (sub : Send B S) :
    Send (Stage A (Track A) B) S :=
  fun z =>
  Cost.bind (frame (wipe (immediate p) (0,0,0,b))
    ((z.1.1,z.1.2.1.1,z.1.2.2),z.1.2.1.2,z.2)) fun a =>
  let t := frame sub ((a.1.1,a.1.2.1,a.2.1),a.1.2.2,a.2.2)
  (((t.1.1.1,t.1.1.2,t.1.2.1),t.1.2.2),t.2)

def drain : (d : ℕ) → {A : Type} → A → Handler (Row A) S → Send (Network d A) S
  | 0, _, _, _ => ret
  | d+1, _, b, u => send u b (drain d (b,b) (delayed u))

def factor : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d+1, c => (c+2+4) + factor d (c+c+7)

variable {d c M : ℕ} {p : Handler (Row A) S} {R : Account (Row A) S} {credit : ℕ}
  {s : Network d A} {t : S} {u v : Snapshot d A}

theorem wipe_checked {p : Handler A S} (x : Scalar Keys.Bit A)
    (k : Checked Keys.Bit p) (b : A) : Checked Keys.Bit (wipe p b) := by
  have su : Scalar Keys.Bit Unit := .unit
  change Checked Keys.Bit (wipe p b)
  certify_cost [replay_checked x k b,Checked.newArray (.scalar (.pair .bit x))]

theorem send_checked {sub : Send B S} (x : Scalar Keys.Bit A)
    (k : Checked Keys.Bit p) (b : A) (u : Checked Keys.Bit sub) :
    Checked Keys.Bit (send p b sub) := by
  certify_cost [wipe_checked (Digit.Dynamic.row_scalar x) (immediate_checked x k) (0,0,0,b)]

theorem drain_checked (x : Scalar Keys.Bit A) (k : Checked Keys.Bit p) (b : A) (d : ℕ) :
    Checked Keys.Bit (drain d b p) := by
  induction d generalizing A with
  | zero => exact .value .arg
  | succ d ih =>
    exact send_checked x k b (ih (.pair x x) (delayed_checked x k) (b,b))

theorem wipe_spec {p : Handler A S} {R : Account A S} {L : Multiset A → Prop}
    {a : Log A} {x y : Multiset A} (h : Funded p L R c) (l : Replay L x a.toList y)
    (old : R t x credit) (b : A) :
    let z := wipe p b (a,t)
    z.1.1 = #[] ∧ ∃ j, R z.1.2 y j ∧ z.2+j ≤ 8+a.size*(c+4)+credit := by
  obtain ⟨j,g,time⟩ := replay_spec h l old b
  exact ⟨rfl,j,g,by simp only [wipe,Cost.bind,newArray,ret]; omega⟩

theorem drain_spec (h : Funded p (Legal (capacity M d)) R c)
    (l : Bounded M d u) (a : Carries M d s u v) (old : R t (tagged d u) credit) (b : A) :
    let z := drain d b p (s,t)
    z.1.1 = clear d s ∧ ∃ j, R z.1.2 (tagged d v) j ∧ z.2+j ≤ 9*d+load d s*factor d c+credit := by
  induction d generalizing A c R t credit with
  | zero => exact ⟨rfl,credit,old,by simp [drain,ret]⟩
  | succ d ih =>
    have r := bounded l a
    rw [Bounded] at l r
    rw [Carries] at a
    rw [capacity] at h
    let e := wipe (immediate p) (0,0,0,b) (s.2.1.2,t)
    have f := wipe_spec (immediate_spec h l.2.legal) a.1.2 old (0,0,0,b)
    have eq : e.1.1 = #[] := f.1
    obtain ⟨k,prev,ct⟩ := f.2
    let g := drain d (b,b) (delayed p) (s.2.2,e.1.2)
    have tail := ih (delayed_spec h r.1) l.2 a.2 prev (b,b)
    have tz : g.1.1 = clear d s.2.2 := tail.1
    obtain ⟨j,fin,tt⟩ := tail.2
    refine ⟨Prod.ext rfl (Prod.ext (Prod.ext rfl eq) tz),j,fin,?_⟩
    have ce : e.2+k ≤ 8+s.2.1.2.size*(c+2+4)+credit := ct
    have cg : g.2+j ≤ 9*d+load d s.2.2*factor d (c+c+7)+k := tt
    change e.2+g.2+1+j ≤ _
    rw [load,factor,Nat.add_mul,Nat.mul_add s.2.1.2.size,Nat.mul_add (load d _)]
    omega

end GMP.Queries.Marks
