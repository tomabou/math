import GMP.Near.Route.Branch

/-!
# Constant-size candidate lists at both ends

An arc must appear in both lists. Consequently the reverse list can
be generated without branching on every alignment and endpoint test.
-/

namespace GMP.Near.Route

open GMP.Cluster GMP.Near.Sample GMP.Near.Virtual GMP.Near.Jump

abbrev Quad := Code × Code × Code × Code

def one (p : Code) : Quad := (p,p,p,p)
def two (p q : Code) : Quad := (p,q,q,q)
def three (p q r : Code) : Quad := (p,q,r,r)

def listed (L : Quad) (q : Code) :=
  q = L.1 ∨ q = L.2.1 ∨ q = L.2.2.1 ∨ q = L.2.2.2

def incoming (x : Frame) (q : Code) : Quad :=
  let v := q.1
  let k := q.2.2.1
  let d := q.2.2.2
  let u := x.par v
  if q.2.1 = 0 then
    (term v false,term v true,full (x.down v false),full (x.down v true)) else
  if q.2.1 = 1 then one null else
  if q.2.1 = 2 then
    if d = 1 then
      if k = 0 then three (term u false) (term u true) (full (sibling x v))
      else one (band v (k-1) x.D)
    else two (spine v k d) (start x u k d)
  else if q.2.1 = 3 then
    one (if d = 2 then band v k 1 else spine v k (d-1))
  else one (start x u k d)

def outgoing (x : Frame) (q : Code) : Quad :=
  let v := q.1
  let k := q.2.2.1
  let d := q.2.2.2
  let left := x.down v false
  let right := x.down v true
  if q.2.1 = 0 then two (full (x.par v)) (band (sibling x v) 0 1) else
  if q.2.1 = 1 then three (full v) (band left 0 1) (band right 0 1) else
  if q.2.1 = 2 then
    (band v (k+1) 1,spine v k 2,finish x left k (d+1),finish x right k (d+1))
  else if q.2.1 = 3 then two (spine v k (d+1)) (band v k d)
  else two (finish x left k d) (finish x right k d)

structure Feeds (x : Frame) (p q : Code) : Prop where
  source : Good x p
  target : Good x q
  reaches : listed (outgoing x p) q
  receives : listed (incoming x q) p

variable {x : Frame} {R K v u k d : ℕ} {p q r : Code} {b : Bool}

theorem one_iff : listed (one q) p ↔ p = q := by simp [listed,one]
theorem two_iff : listed (two q r) p ↔ p = q ∨ p = r := by simp [listed,two]
theorem three_iff {w : Code} : listed (three q r w) p ↔ p = q ∨ p = r ∨ p = w :=
  by simp [listed,three]

theorem incoming_full (x : Frame) (v : ℕ) (p : Code) :
    listed (incoming x (full v)) p ↔
      (∃ b, p = term v b) ∨ (∃ b, p = full (x.down v b)) := by
  simp only [listed,incoming,full,ite_true,Bool.exists_bool]
  tauto

theorem incoming_term (x : Frame) (v : ℕ) (b : Bool) :
    incoming x (term v b) = one null := rfl

theorem incoming_unit (x : Frame) (v : ℕ) (p : Code) :
    listed (incoming x (band v 0 1)) p ↔
      (∃ b, p = term (x.par v) b) ∨ p = full (sibling x v) := by
  rw [show incoming x (band v 0 1) =
      three (term (x.par v) false) (term (x.par v) true) (full (sibling x v)) from rfl,three_iff]
  simp only [Bool.exists_bool]
  tauto

theorem incoming_block (x : Frame) (v k : ℕ) :
    incoming x (band v (k+1) 1) = one (band v k x.D) := rfl

theorem incoming_band (x : Frame) (v k : ℕ) (wide : 2 ≤ d) :
    incoming x (band v k d) = two (spine v k d) (start x (x.par v) k d) := by
  simp [incoming,band,show d ≠ 1 by omega]

theorem incoming_spine (x : Frame) (v k d : ℕ) :
    incoming x (spine v k d) = one (if d = 2 then band v k 1 else spine v k (d-1)) := rfl

theorem incoming_relay (x : Frame) (v k d : ℕ) :
    incoming x (relay v k d) = one (start x (x.par v) k d) := rfl

theorem Hop.out (p : Hop x u v k d) (h : Ready x R K) :
    listed (outgoing x (Route.start x u k d)) (finish x v k d) := by
  have eq := h.own p.edge
  have low := p.low
  unfold Route.start
  split
  · refine .inr (.inr ?_)
    change finish x v k d = finish x (x.down u false) k (d-1+1) ∨
      finish x v k d = finish x (x.down u true) k (d-1+1)
    rw [show d-1+1 = d by omega]
    cases hd : direction x v <;> rw [hd] at eq <;> simp [eq]
  change listed (two (finish x (x.down u false) k d) (finish x (x.down u true) k d)) _
  rw [two_iff]
  cases hd : direction x v <;> rw [hd] at eq <;> simp [eq]

theorem Relay.out (p : Relay x v k d) (h : Ready x R K) :
    listed (outgoing x (start x (x.par v) k d)) (relay v k d) := by
  have t := (p.hop h).out h
  rw [finish,ite_eq_right p.pos.ne'] at t
  exact t

theorem Band.out (p : Band x v k d) (h : Ready x R K) (wide : 2 ≤ d) :
    listed (outgoing x (start x (x.par v) k d)) (band v k d) := by
  have t := (p.hop h wide).out h
  rw [finish,ite_eq_left (show x.rest v k = 0 from p.aligned)] at t
  exact t

theorem stage_out (x : Frame) (v k : ℕ) (wide : 2 ≤ d) :
    listed (outgoing x (if d = 2 then band v k 1 else spine v k (d-1))) (spine v k d) := by
  split
  next eq => subst d; exact .inr (.inl rfl)
  left
  change spine v k d = spine v k (d-1+1)
  rw [show d-1+1 = d by omega]

theorem Ready.term_out (h : Ready x R K) (c : Child x.a x.z u v) (b : Bool) :
    listed (outgoing x (term u b)) (band v 0 1) := by
  have eq := h.own c
  change listed (three (full u) (band (x.down u false) 0 1) (band (x.down u true) 0 1)) _
  rw [three_iff]
  cases hd : direction x v <;> rw [hd] at eq <;> simp [eq]

end GMP.Near.Route
