import FastLDMI.TS2.Transfer.Twins

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2.Transfer
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
set_option synthInstance.maxSize 1800
open Pulse (ref read put tab mask bit roll bind_val bind_time ref_val ref_time tab_val tab_le
  test test_val test_time mask_val mask_le roll_val roll_le fill fill_val fill_time cell cell_val cell_time)
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype I] [DecidableEq I] {s : Slots V} {B : Matrix V V K}
    {h : V → V} {f r : V → K} {D E : Finset V} {u : Axis V} {p : Strip.Rig I (V ⊕ V)}
    {m n k l N : ℕ} {β : MM.Bank}

def family (a : Axis (V ⊕ V)) :=
  tab a fun i => Pulse.view i (fun j => ref (inl j : V ⊕ V)) (fun j => ref (inl j : V ⊕ V))

theorem family_val (a : Axis (V ⊕ V)) : (family a).val = hub := by
  ext (i|i) <;> rfl

theorem family_time (a : Axis (V ⊕ V)) : (family a).time ≤ 4+a.len*8 :=
  tab_le _ (n:=4) (fun i => by rcases i with i|i <;> exact le_rfl)

def pointer (h : V → V) (i : V ⊕ V) := Pulse.view i (read h) ref

theorem pointer_val (h : V → V) (i : V ⊕ V) :
    (pointer h i).val = Star.pointer h i := by cases i <;> rfl

theorem pointer_time (h : V → V) (i : V ⊕ V) :
    (pointer h i).time ≤ 6 := by cases i <;> exact Nat.le_of_ble_eq_true rfl

def survey [DecidableEq K] (p : Strip.Rig I (V ⊕ V)) (h : V → V)
    (B : Matrix V V K) (k : V) := do
  let f ← read B k
  let y ← family p.u
  let e ← tab p.u (pointer h)
  let A ← Projection.clip p.u e B
  let α ← Projection.pull p.u e f
  Flat.query p y A α

theorem survey_ok [DecidableEq K] (v : s.Pure B) (u : s.usable = univ) (k : V)
    (g : p.Good) (j : p.n ≤ p.k) (b : p.k ≤ N) (z : 0 < N) :
    Flat.Queries hub (s.pair B) (B k ∘ Star.pointer s.hub) (survey p s.hub B k).val ∧
      (survey p s.hub B k).time ≤ (Flat.factor p.l + 100)*N^2 := by
  let e := (tab p.u (pointer s.hub)).val
  have w : e = Star.pointer s.hub := by simp only [e,tab_val,pointer_val]
  have h : (Projection.clip p.u e B).val = s.pair B := by rw [w];rfl
  have t : (Projection.pull p.u e (read B k).val).val = B k ∘ Star.pointer s.hub := by
    rw [w];rfl
  obtain ⟨o,x⟩ := Flat.query_ok g (clean v u) j b z (B k ∘ Star.pointer s.hub)
  unfold e at h t
  simp only [survey,bind_val,bind_time,h,t,family_val]
  refine ⟨o,?_⟩
  have f := family_time p.u
  have r := tab_le p.u (pointer_time s.hub)
  have q := Projection.clip_time p.u e B
  have c := Projection.pull_time p.u e (read B k).val
  have l : p.u.len ≤ N := (Strip.axis p.u p.α).le.trans (j.trans b)
  have i : (read B k).time = 3 := rfl
  unfold e at c q
  linarith only [f,r,q,c,l,i,x,Nat.pow_le_pow_left l 2,Nat.pow_le_pow_left z 2,Nat.le_self_pow (by decide : 2 ≠ 0) N]


end
end FastLDMI.TS2.Transfer
