import FastLDMI.Arms.DNS.Cells
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Small-to-large merging and the relabeling potential -/

namespace Cells
variable {C : Cells V}

def leader (C : Cells V) (s : Finset V) (i : V) := i ∈ s ∧ C.name i = i

omit [DecidableEq V] in
theorem Ground.lead (g : C.Ground s) (q : i ∈ s) : C.leader s (C.name i) :=
  ⟨g.name_mem i q,g.fixed i q⟩

omit [DecidableEq V] in
theorem Ground.own (g : C.Ground s) (q : C.leader s i) : i ∈ C.cell i := g.mem.mpr q

omit [DecidableEq V] in
theorem Ground.apart (g : C.Ground s) (e : i ≠ j) :
    List.Disjoint (C.cell i) (C.cell j) :=
  fun _ h k => e ((g.mem.mp h).2.symm.trans (g.mem.mp k).2)

theorem Ground.join (g : C.Ground s) (u : C.leader s j) (e : i ≠ j) :
    (C.join i j).Ground s := by
  constructor
  · intro x p
    rw [g.name_join i j p]
    split
    · exact u.1
    exact g.name_mem _ p
  · intro x p
    rw [g.name_join i j p]
    split
    · rw [g.name_join i j u.1,u.2,if_neg (Ne.symm e)]
    next k => rw [g.name_join i j (g.name_mem x p),g.fixed x p,if_neg k]
  · intro x
    by_cases a : x = j
    · subst x; rw [cell_join]
      exact List.nodup_append.mpr ⟨g.nodup _,g.nodup _,fun a ha b hb eab => g.apart e ha (eab.symm ▸ hb)⟩
    by_cases b : x = i
    · subst x; rw [cell_lost _ e]; exact List.nodup_nil
    rw [cell_away _ b a]
    exact g.nodup _
  intro x y
  by_cases p : x ∈ s
  · rw [g.name_join i j p]
    by_cases a : y = j
    · subst y
      rw [cell_join,List.mem_append,g.mem,g.mem]
      by_cases b : C.name x = i <;> simp [b,p]
    by_cases b : y = i
    · subst y;rw [cell_lost _ e]
      split <;> simp_all [Ne.symm e]
    rw [cell_away _ b a,g.mem]
    by_cases w : C.name x = i
    · simp [w,Ne.symm b,Ne.symm a]
    simp [w]
  by_cases a : y = j
  · subst y; rw [cell_join];simp [g.mem,p]
  by_cases b : y = i
  · subst y;rw [cell_lost _ e];simp [p]
  rw [cell_away _ b a]
  simp [g.mem,p]

def mass (C : Cells V) (i : V) := (C.cell (C.name i)).length

theorem Ground.bound (g : C.Ground s) (i : V) : (C.cell i).length ≤ s.card := by
  rw [← List.toFinset_card_of_nodup (g.nodup _)]
  exact card_le_card (fun _ q => (g.mem.mp (List.mem_toFinset.mp q)).1)

theorem Ground.grow (g : C.Ground s) (p : x ∈ s) (i j : V) :
    C.mass x ≤ (C.join i j).mass x := by
  unfold mass
  rw [g.name_join i j p]
  by_cases a : C.name x = i
  · rw [if_pos a,a,cell_join,List.length_append];omega
  rw [if_neg a]
  by_cases b : C.name x = j
  · rw [b,cell_join,List.length_append];omega
  rw [cell_away C a b]

theorem Ground.double (g : C.Ground s) (b : (C.cell i).length ≤ (C.cell j).length)
    (p : x ∈ C.cell i) :
    C.mass x * 2 ≤ (C.join i j).mass x := by
  obtain ⟨q,r⟩ := g.mem.mp p
  unfold mass
  rw [g.name_join i j q,if_pos r,r,cell_join,List.length_append]
  omega

/-- A proof potential, never evaluated at runtime. -/
def credit (C : Cells V) (s : Finset V) (k : ℕ) :=
  ∑ x ∈ s, (k - Nat.log 2 (C.mass x))

omit [DecidableEq V] in
theorem credit_bound (C : Cells V) (s : Finset V) (k : ℕ) :
    C.credit s k ≤ s.card*k :=
  (Finset.sum_le_sum (s := s) (g := fun _ => k) (fun _ _ => Nat.sub_le _ _)).trans (by simp)

theorem Ground.credit (g : C.Ground s) (u : C.leader s j) (e : i ≠ j)
    (b : (C.cell i).length ≤ (C.cell j).length) (m : s.card ≤ 2^k) :
    (C.join i j).credit s k + (C.cell i).length ≤ C.credit s k := by
  have t : (∑ x ∈ s, if x ∈ C.cell i then 1 else 0 : ℕ) = (C.cell i).length := by
    rw [sum_boole,Nat.cast_id,← List.toFinset_card_of_nodup (g.nodup i)]
    congr 1
    ext x
    simp only [mem_filter,List.mem_toFinset]
    exact and_iff_right_of_imp (fun h => (g.mem.mp h).1)
  rw [← t,Cells.credit,Cells.credit,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x p
  split
  next a =>
    have q : C.mass x ≠ 0 := by
      have z := (g.mem.mp a).2
      unfold mass;rw [z]
      exact fun q => List.ne_nil_of_mem a (List.length_eq_zero_iff.mp q)
    have v := Nat.log_mono_right (b := 2) (g.double b a)
    rw [Nat.log_mul_base (by decide) q] at v
    have w := Nat.log_mono_right (b := 2) (((g.join u e).bound ((C.join i j).name x)).trans m)
    rw [Nat.log_pow (by decide)] at w
    change Nat.log 2 ((C.join i j).mass x) ≤ k at w
    omega
  have v := Nat.log_mono_right (b := 2) (g.grow p i j)
  omega

end Cells

end FastLDMI.Arms.DNS
