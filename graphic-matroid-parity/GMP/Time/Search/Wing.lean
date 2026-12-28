import GMP.Time.Search.Responsible

/-!
# Assigning occurrences to the first route that visits a site

For a path terminal the four marked ranks can coincide. They can
also reach a common site before separating. There is a single
registration there, by the first mark in the stored endpoint order.
-/

namespace GMP.Search.Geometry.Flight

open GMP.Cost GMP.Cluster GMP.Queries.Digit

def ticket (y : Four) (k : ℕ) :=
  if k = 0 then y.1 else if k = 1 then y.2.1 else if k = 2 then y.2.2.1 else y.2.2.2

def leader (y : Four) : ℕ :=
  if 2 ≤ y.1 then 0 else if 2 ≤ y.2.1 then 1 else if 2 ≤ y.2.2.1 then 2 else 3

def direction (b : Bool) (e : ℕ) (y : Four) (k : ℕ) := if b then e else ticket y k

def responsible (b : Bool) (y : Four) := if b then 0 else leader y

def enabled (N i k : ℕ) (b : Bool) (y : Four) :=
  decide (N < i) && decide (responsible b y = k)

def selectRank (z : (Bool × ℕ) × Four × ℕ) :=
  Cost.branch (ret z.1.1) (fun _ => ret z.1.2) fun _ =>
  Cost.branch (Cost.eq z.2.2 0) (fun _ => ret z.2.1.1) fun _ =>
  Cost.branch (Cost.eq z.2.2 1) (fun _ => ret z.2.1.2.1) fun _ =>
  Cost.branch (Cost.eq z.2.2 2) (fun _ => ret z.2.1.2.2.1) fun _ =>
  ret z.2.1.2.2.2

def first (z : Bool × Four) :=
  Cost.branch (ret z.1) (fun _ => ret 0) fun _ =>
  Cost.branch (Cost.le 2 z.2.1) (fun _ => ret 0) fun _ =>
  Cost.branch (Cost.le 2 z.2.2.1) (fun _ => ret 1) fun _ =>
  Cost.branch (Cost.le 2 z.2.2.2.1) (fun _ => ret 2) fun _ =>
  ret 3

def enable (z : (ℕ × ℕ × ℕ) × Bool × Four) :=
  Cost.bind (first z.2) fun a =>
  Cost.bind (Cost.eq a z.1.2.2) fun here =>
  Cost.bind (Cost.lt z.1.1 z.1.2.1) fun internal =>
  Cost.conj here internal

theorem selectRank_expr : Expr Bit selectRank := by certify_cost
theorem first_expr : Expr Bit first := by certify_cost
theorem enable_expr : Expr Bit enable := by certify_cost [first_expr]

theorem selectRank_spec (b : Bool) (e k : ℕ) (y : Four) :
    (selectRank ((b,e),y,k)).1 = direction b e y k ∧ (selectRank ((b,e),y,k)).2 ≤ 7 := by
  cases b <;> simp [selectRank,Cost.eq,branch,ret,direction,ticket]
  split_ifs <;> simp_all

theorem first_spec (b : Bool) (y : Four) :
    (first (b,y)).1 = responsible b y ∧ (first (b,y)).2 ≤ 7 := by
  cases b <;> simp [first,Cost.le,branch,ret,responsible,leader]
  split_ifs <;> simp_all

theorem enable_spec (N i k : ℕ) (b : Bool) (y : Four) :
    (enable ((N,i,k),b,y)).1 = enabled N i k b y ∧ (enable ((N,i,k),b,y)).2 ≤ 13 := by
  obtain ⟨eq,price⟩ := first_spec b y
  simp only [enable,Cost.bind,eq,Cost.lt,Cost.eq,Cost.conj,enabled]
  exact ⟨Bool.and_comm _ _,by omega⟩

theorem responsible_lt (b : Bool) (y : Four) : responsible b y < 4 := by
  unfold responsible leader
  split_ifs <;> decide

theorem ticket_listed (y : Four) (k : ℕ) : listed y (ticket y k) := by
  unfold ticket listed
  split_ifs <;> simp

theorem ticket_map (y : Four) (f : ℕ → ℕ) (k : ℕ) :
    ticket (mapFour f y) k = f (ticket y k) := by
  unfold ticket mapFour
  split_ifs <;> rfl

theorem first_active (y : Four) (h : ∃ a, listed y a ∧ 2 ≤ a) :
    2 ≤ ticket y (leader y) := by
  obtain ⟨a,u,v⟩ := h
  have seen : 2 ≤ y.1 ∨ 2 ≤ y.2.1 ∨ 2 ≤ y.2.2.1 ∨ 2 ≤ y.2.2.2 := by
    rcases u with rfl|rfl|rfl|rfl <;> omega
  unfold leader
  split_ifs <;> norm_num [ticket] <;> omega

variable {s : Store} {N K H d i j e f h k : ℕ} {p : Ink}

theorem active_token (s : Store) (d i : ℕ) (p : Ink) (e : ℕ) :
    2 ≤ token s d i p e ↔ owns s i e := by
  have link := token_place s d i p e
  by_cases mem : owns s i e
  · rw [place_eq mem] at link
    exact iff_of_true (by omega) mem
  have b := Bool.eq_false_iff.mpr (mt (span_spec _ _ _).1.mp mem)
  rw [place,b,ite_eq_right (by decide)] at link
  exact iff_of_false (by omega) mem

theorem first_owns (m : marked s p i) (d : ℕ) :
    owns s i (ticket (marks s p) (leader (tokens s d i p))) := by
  obtain ⟨e,h,here⟩ := m
  have someActive : ∃ a, listed (tokens s d i p) a ∧ 2 ≤ a :=
    ⟨_,(listed_map _ _ _).mpr ⟨e,h,rfl⟩,(active_token s d i p e).mpr here⟩
  have haveFirst := first_active _ someActive
  unfold tokens at haveFirst
  rw [ticket_map] at haveFirst
  exact (active_token _ _ _ _ _).mp haveFirst

end GMP.Search.Geometry.Flight

