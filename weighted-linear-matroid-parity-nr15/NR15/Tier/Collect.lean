import NR15.Tier.Sparse

/-! The same linear scan forms either a subbatch union or an O2
common core. In the second mode, a trial insertion is accepted only
when it contributes at least two new pair names. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Sparse
open Finset NR53

def extend (N : ℕ) (all : Bool) (c : Bag) (L : Ids) :=
  let v := add N c L
  if all then v else if v.1.1 ≤ c.1.1+1 then c else v

def collect (N : ℕ) (all : Bool) (L : Mem Ids) :=
  NR53.scan nil (fun i c => extend N all c (L i))

def core (N : ℕ) (L : Mem Ids) (n : ℕ) := support N (collect N false L n)
def total (N : ℕ) (L : Mem Ids) (n : ℕ) := support N (collect N true L n)

variable {N n : ℕ} {L : Mem Ids} {J : Finset (Fin N)}

theorem collect_valid (N : ℕ) (all : Bool) (L : Mem Ids) (n : ℕ) :
    Valid N (collect N all L n) := by
  induction n with
  | zero => exact nil_valid N
  | succ n ih =>
    change Valid N (extend N all (collect N all L n) (L n))
    simp only [extend]
    split_ifs <;> first | exact ih | exact ih.add _

theorem total_step (N : ℕ) (L : Mem Ids) (n : ℕ) :
    total N L (n+1) = total N L n ∪ touched N (L n) :=
  add_support N (collect N true L n) _

theorem core_step (N : ℕ) (L : Mem Ids) (n : ℕ) :
    core N L (n+1) = enlarge (core N L n) (touched N (L n)) := by
  let c := collect N false L n
  let s := touched N (L n)
  have h : Valid N c := collect_valid _ _ _ _
  have u : support N c ∪ s = support N c ∪ (s \ support N c) := by
    ext; simp
  have e : (add N c (L n)).1.1 = c.1.1 + (s \ support N c).card := by
    rw [(h.add _).size,add_support,h.size,u,card_union_of_disjoint disjoint_sdiff]
  change support N (extend N false c (L n)) = enlarge (support N c) s
  simp only [extend,Bool.false_eq_true,ite_false,enlarge,e,Nat.add_le_add_iff_left]
  split
  · rfl
  · exact (add_support _ _ _).trans u

theorem total_covers {j : ℕ} (r : j < n) : touched N (L j) ⊆ total N L n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total_step]
    rcases Nat.lt_succ_iff_lt_or_eq.mp r with q|rfl
    · exact (ih q).trans subset_union_left
    · exact subset_union_right

theorem core_covers {j : ℕ} (r : j < n) : (touched N (L j) \ core N L n).card ≤ 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [core_step]
    rcases Nat.lt_succ_iff_lt_or_eq.mp r with q|rfl
    · exact (card_le_card (sdiff_subset_sdiff (Finset.Subset.refl _) (enlarge_mono _ _))).trans
        (ih q)
    · exact enlarge_covers _ _

theorem total_bound (hit : ∀ j < n, (touched N (L j) \ J).card ≤ 1) :
    (total N L n).card ≤ J.card+n := by
  let s := fun i => J ∪ total N L i
  suffices e : (s n).card ≤ J.card+n from (card_le_card subset_union_right).trans e
  induction n with
  | zero =>
    have e : total N L 0 = ∅ := nil_support _
    simp [s,e]
  | succ n ih =>
    have g := ih (fun j r => hit j (by omega))
    have d : (touched N (L n) \ s n).card ≤ 1 :=
      (card_le_card (sdiff_subset_sdiff (Finset.Subset.refl _) subset_union_left)).trans
        (hit n (by omega))
    have e : s (n+1) = s n ∪ (touched N (L n) \ s n) := by
      ext; simp [s,total_step]
    rw [e,card_union_of_disjoint disjoint_sdiff]
    omega

theorem core_bound (hit : ∀ j < n, (touched N (L j) \ J).card ≤ 1) :
    (core N L n).card ≤ 2*J.card := by
  suffices p : (core N L n).card ≤ 2*(core N L n ∩ J).card from
    p.trans (Nat.mul_le_mul_left 2 (card_le_card inter_subset_right))
  induction n with
  | zero =>
    have e : core N L 0 = ∅ := nil_support _
    simp [e]
  | succ n ih =>
    rw [core_step]
    exact enlarge_charge (ih (fun j r => hit j (by omega))) (hit _ (by omega))

end NR15.Tier.Sparse
