import FastLDMI.OrderTape.Sort

/-! # Two inverse index arrays -/
open LDMI Finset
namespace FastLDMI.OrderTape
open Arbor Unroll TimeSplit Response Pulse
variable {V K : Type} [DecidableEq V] {k : ℕ} {s : Fin k → Event V K}

def rank (d : Axis V) (l : List V) (j : V) :=
  roll l (fun i => equal d j i) 0 fun b t =>
    test b (fun _ => ref 0) (fun _ => plus t 1)

theorem rank_time (d : Axis V) (l : List V) (j : V) :
    (rank d l j).time ≤ 3+l.length*14 := by
  apply roll_le (n:=3) (m:=5) _ _ _ (fun _ => le_rfl)
  intro a b
  simp only [test_time,ref_time,plus]; split <;> decide

theorem rank_val (d : Axis V) (l : List V) (j : V) :
    (rank d l j).val = l.idxOf j := by
  rw [rank,roll_val]
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons,ih]
    by_cases t : i = j
    · subst i; simp [equal,test_val]
    simp [equal,test_val,plus,t,Ne.symm t]

def numeral (d : Axis V) (l : List V) (h : l.Perm d.indices) : V ≃ Fin d.len :=
  let r : l.length = d.len := h.length_eq
  { toFun := fun i => ⟨l.idxOf i,by
      rw [← r]; exact List.idxOf_lt_length_iff.mpr (h.mem_iff.mpr (d.contains _))⟩
    invFun := fun j => l.get (Fin.cast r.symm j)
    left_inv := fun _ => List.idxOf_get _
    right_inv := fun j => Fin.ext (List.get_idxOf (h.nodup_iff.mpr d.nodup) _) }

def paired (d : Axis V) (l : List V) (h : l.Perm d.indices)
    (u : (V → ℕ) × (Fin l.length → V)) (a : ∀ i, u.1 i = l.idxOf i) (b : u.2 = l.get) :
    V ≃ Fin d.len :=
  let r : l.length = d.len := h.length_eq
  { toFun := fun i => ⟨u.1 i,by
      rw [a,← r]; exact List.idxOf_lt_length_iff.mpr
        (h.mem_iff.mpr (d.contains _))⟩
    invFun := fun j => u.2 (Fin.cast r.symm j)
    left_inv := by
      intro i
      rw [b]
      exact (congrArg l.get (Fin.ext (a i))).trans (List.idxOf_get (List.idxOf_lt_length_iff.mpr (h.mem_iff.mpr (d.contains i))))
    right_inv := by
      intro j; apply Fin.ext
      dsimp only
      rw [a,b,List.get_idxOf (h.nodup_iff.mpr d.nodup)]
      rfl }

def arrays (d : Axis V) (l : List V) (h : l.Perm d.indices) : Pulse (V ≃ Fin d.len) :=
  (tab d (rank d l)).verified
      (P:=fun r => ∀ i, r i = l.idxOf i) (rank_val d l) fun r hr =>
  (vector l).verified (P:=fun v => v = l.get) (vector_val l) fun v t =>
  (Pulse.join r v).verified (P:=fun p => (∀ i, p.1 i = l.idxOf i) ∧ p.2 = l.get)
    ⟨hr,t⟩ fun p hp => ref (paired d l h p hp.1 hp.2)

theorem arrays_val (d : Axis V) (l : List V) (h : l.Perm d.indices) :
    (arrays d l h).val = numeral d l h := by
  apply Equiv.ext
  intro i
  apply Fin.ext
  exact rank_val d l i

theorem arrays_time (d : Axis V) (l : List V) (h : l.Perm d.indices) :
    (arrays d l h).time ≤ 24*(d.len+1)^2 := by
  have b := tab_le d (rank_time d l)
  have u : l.length = d.len := h.length_eq
  simp only [arrays,verified_time,vector_time,Pulse.join,ref_time]
  rw [u] at b ⊢; nlinarith

def index (d : Axis V) (s : Fin k → Event V K) :=
  (order d s).verified (P:=fun l => l.Perm d.indices) (bound d s le_rfl).1 (arrays d)

theorem index_time (d : Axis V) (s : Fin k → Event V K) (c : k ≤ d.len) :
    (index d s).time ≤ 96*(d.len+1)^2 := by
  rw [index,verified_time]
  have b : (order d s).time ≤ _ := (bound d s le_rfl).2
  have u := arrays_time d (order d s).val (bound d s le_rfl).1
  nlinarith [Nat.mul_le_mul_right d.len c]

theorem index_convex [Fintype V] [Field K] {P : Input V K} {D : Finset V} (w : Path P D s)
    (d : Axis V) : (limits (index d s).val s).Convex := by
  rw [index,verified_val,arrays_val]
  exact intervals _ (bound d s le_rfl).1.length_eq (fun _ => rfl) (convex w d)

end FastLDMI.OrderTape
