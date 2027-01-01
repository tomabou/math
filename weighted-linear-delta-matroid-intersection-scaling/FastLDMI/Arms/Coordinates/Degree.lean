import FastLDMI.Arms.Coordinates.Graph

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Coordinates
open Polar Dag Scalar

variable {I V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {f r : V → K} {A : I → Site V K} {D E : Finset I} {v : V}
    {n m b : ℕ}

/-! # Initial indegrees and a single deletion -/

variable {M : Fin n → Site V K} {L Z : Finset (Fin n)} {i j k : Fin n}
    {G : Fin n → Fin n → Bool} {a : Fin n → ℕ} {P : List (Site V K)}


def count (test : Fin n → Bool) : List (Fin n) → Measured ℕ
  | [] => ⟨0,steps [.read,.jump,.write]⟩
  | i :: l =>
    let t := count test l
    ⟨t.result + (if test i then 1 else 0),
      t.time+steps [.read,.jump,.read,.read,.jump,.read,.jump,.read,.add,.write]⟩

theorem count_time (test : Fin n → Bool) (l : List (Fin n)) :
    (count test l).time = 3+10*l.length := by
  induction l <;> simp [count,steps, *]
  omega

theorem count_eq (test : Fin n → Bool) {l : List (Fin n)} (d : l.Nodup) :
    (count test l).result = (l.toFinset.filter fun i => test i).card := by
  induction l with
  | nil => simp [count]
  | cons i l ih =>
    obtain ⟨m,k⟩ := List.nodup_cons.mp d
    have a : i ∉ l.toFinset.filter (fun j => test j) := by simp [m]
    cases e : test i <;> simp [count,ih k,filter_insert,e,card_insert_of_notMem a]

def incoming (G : Fin n → Fin n → Bool) (L : Finset (Fin n)) (j : Fin n) :=
  L.filter (fun i => G i j)

def Exact (G : Fin n → Fin n → Bool) (L : Finset (Fin n)) (a : Fin n → ℕ) :=
  ∀ j, a j = (incoming G L j).card

def degree (G : Fin n → Fin n → Bool) (L : Finset (Fin n)) (j : Fin n) : Measured ℕ :=
  let f := table n (fun i =>
    ⟨decide (i ∈ L) && G i j,steps [.read,.read,.read,.read,.read,.jump,.write]⟩)
  let v := count f.result (List.finRange n)
  ⟨v.result,f.time+v.time+steps [.read,.jump,.read,.jump,.write]⟩

def initial (G : Fin n → Fin n → Bool) (L : Finset (Fin n)) :=
  table n (degree G L)

def remove (G : Fin n → Fin n → Bool) (a : Fin n → ℕ) (i : Fin n) :=
  table n (fun j => Measured.mk (a j - if G i j then 1 else 0)
    (steps [.read,.read,.read,.read,.read,.jump,.read,.add,.write]))

theorem initial_eq (G : Fin n → Fin n → Bool) (L : Finset (Fin n)) :
    Exact G L (initial G L).result := by
  intro j
  simp [initial,table_result,degree,count_eq _ (List.nodup_finRange _),incoming,
    ← filter_filter]

theorem Exact.remove (e : Exact G L a) (m : i ∈ L) :
    Exact G (L.erase i) (remove G a i).result := by
  intro j
  cases q : G i j <;> simp [Coordinates.remove,table_result,e j,incoming,filter_erase,m,q]

theorem Exact.zero (e : Exact G L a) :
    a j = 0 ↔ ∀ i ∈ L, ¬G i j = true := by
  rw [e j,card_eq_zero]
  simp [incoming,filter_eq_empty_iff]

theorem degree_time (G : Fin n → Fin n → Bool) (L : Finset (Fin n)) (j : Fin n) :
    (degree G L j).time = 11+26*n := by
  simp [degree,table_time,count_time,steps]
  omega

theorem initial_time (G : Fin n → Fin n → Bool) (L : Finset (Fin n)) :
    (initial G L).time ≤ 30*(n+1)^2 := by
  simp [initial,table_time,degree_time]
  nlinarith

theorem remove_time (G : Fin n → Fin n → Bool) (a : Fin n → ℕ) (i : Fin n) :
    (remove G a i).time = 3+18*n := by
  simp [remove,table_time,steps]
  omega

end FastLDMI.Arms.Coordinates
