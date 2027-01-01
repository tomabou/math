import FastLDMI.Arms.DNS.Outside
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Exact majority by pairwise cancellation

No field ordering or encoding is used. In an equality test on two
field elements we charge subtraction and a zero test.
-/

variable [DecidableEq K] {l : List V} {c : K}

def combineVote (x : K) (v : K × ℕ) : K × ℕ :=
  if v.2 = 0 ∨ x = v.1 then (x,v.2+1) else (v.1,v.2-1)

def covers (c : K) (m b : ℕ) (v : K × ℕ) :=
  m+(if v.1 = c then 0 else v.2) ≤ 2*b+(if v.1 = c then v.2 else 0)

omit [Field K] in
theorem covers.good {v : K × ℕ} (w : covers c n a v) :
    covers c (n+1) a (combineVote c v) := by
  unfold covers combineVote at *
  by_cases y : v.1 = c
  · simp [y] at *;omega
  by_cases z : v.2 = 0
  · simp [y,z] at *;omega
  simp [y,Ne.symm y,z] at w ⊢
  omega

omit [Field K] in
theorem covers.bad {v : K × ℕ} (w : covers c n a v) (x : K) :
    covers c (n+1) (a+1) (combineVote x v) := by
  unfold covers combineVote at *
  by_cases y : v.1 = c
  · by_cases z : v.2 = 0 <;> by_cases q : x = c <;> simp [y,z,q] at * <;> omega
  by_cases z : v.2 = 0
  · by_cases q : x = c <;> simp [y,z,q] at * <;> omega
  by_cases q : x = v.1
  · subst x;simp [y] at *;omega
  simp [y,z,q] at *;omega

def vote (B : Matrix V V K) (i j : V) : List V → Measured (K × ℕ)
  | [] => ⟨(0,0),steps [.read,.jump,.write,.write]⟩
  | x :: l =>
    let r := vote B i j l
    ⟨combineVote (B i x / B j x) r.result,
      r.time+steps [.read,.jump,.read,.read,.jump,.read,.read,.read,.read,.read,.read,.mul,
        .read,.jump,.read,.read,.add,.jump,.read,.jump,.read,.read,.add,.write,.write]⟩

omit [DecidableEq V] in
theorem vote_time (B : Matrix V V K) (i j : V) (l : List V) :
    (vote B i j l).time = 4+25*l.length := by
  induction l <;> simp [vote,steps, *]
  omega

theorem vote_cover (B : Matrix V V K) (i j : V) (u : Finset V) (d : l.Nodup)
    (w : ∀ x ∈ l, x ∉ u → B i x / B j x = c) :
    covers c l.length (l.toFinset ∩ u).card (vote B i j l).result := by
  induction l with
  | nil => simp [vote,covers]
  | cons x l ih =>
    have p := List.nodup_cons.mp d
    have g := ih p.2 (fun y h => w y (List.mem_cons_of_mem x h))
    rw [vote,List.length_cons,List.toFinset_cons]
    by_cases t : x ∈ u
    · have y : insert x l.toFinset ∩ u = insert x (l.toFinset ∩ u) := by
        ext a
        by_cases z : a = x <;> simp [z,t]
      rw [y,card_insert_of_notMem (by simp [p.1])]
      exact g.bad _
    have y : insert x l.toFinset ∩ u = l.toFinset ∩ u := by
      ext a
      by_cases z : a = x <;> simp [z,t]
    rw [y,w x List.mem_cons_self t]
    exact g.good

theorem majority (B : Matrix V V K) (i j : V) (u : Finset V) (d : l.Nodup)
    (w : ∀ x ∈ l, x ∉ u → B i x / B j x = c) (p : 2*u.card < l.length) :
    (vote B i j l).result.1 = c := by
  have h := vote_cover B i j u d w
  have f := card_le_card (inter_subset_right (s₁ := l.toFinset) (s₂ := u))
  by_contra y
  unfold covers at h
  rw [if_neg y,if_neg y] at h
  omega

end FastLDMI.Arms.DNS
