import LDMI.Blocks
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Defs

/-! The cut inequality and its equality conditions (§3.3). Each matched
edge is charged once per separated set, to its endpoint in that set. -/

open Finset
open scoped symmDiff
namespace LDMI

variable {K V W : Type*} [Field K] [DecidableEq V]
  [Field W] [LinearOrder W] [IsStrictOrderedRing W]
  {m : V → V} {s t L : Finset V} {A : Mat V K}

structure Dual (V W : Type*) where
  cuts : Finset V
  inside : V → Finset V
  q : V → W
  a : V → W

namespace Dual

variable (d : Dual V W)

def distance (x y : V) : W := ∑ h ∈ d.cuts, if (x ∈ d.inside h ↔ y ∈ d.inside h) then 0 else d.q h
def tax (s : Finset V) : W :=
  ∑ h ∈ d.cuts, if (s ∩ d.inside h).card % 2 = 1 then d.q h else 0
def value (s : Finset V) : W := ∑ i ∈ s, d.a i
def slack (x y : V) : W := d.a x + d.a y - d.distance x y
def Tight (A : Mat V K) (x y : V) := Edge A x y ∧ d.a x + d.a y = d.distance x y

structure Valid (A : Mat V K) (L : Finset V) : Prop where
  pos : ∀ h ∈ d.cuts, 0 ≤ d.q h
  edge : ∀ x ∈ L, ∀ y ∈ L, Edge A x y → d.distance x y ≤ d.a x + d.a y

def Thin (s : Finset V) (m : V → V) :=
  ∀ h ∈ d.cuts, 0 < d.q h → (ports (s ∩ d.inside h) m).card ≤ 1

def TM (A : Mat V K) (s : Finset V) (m : V → V) := Match (d.Tight A) s m ∧ d.Thin s m

def Paid [Fintype V] (A : Mat V K) (s : Finset V) := Reg A s ∧ d.value s = d.tax s

def invoice (m : V → V) (x : V) : W :=
  ∑ h ∈ d.cuts, if x ∈ d.inside h ∧ m x ∉ d.inside h then d.q h else 0

def load (m : V → V) (s : Finset V) (h : V) :=
  (ports (s ∩ d.inside h) m).card • d.q h

omit [LinearOrder W] [IsStrictOrderedRing W] in
theorem symm (x y : V) : d.distance x y = d.distance y x := by
  apply sum_congr rfl; intro h _; split <;> split <;> grind

omit [LinearOrder W] [IsStrictOrderedRing W] in
theorem flip (a : Alt A) {x y : V} (e : d.Tight A x y) : d.Tight A y x :=
  ⟨a.flip e.1, by rw [add_comm, d.symm y x]; exact e.2⟩

omit [LinearOrder W] [IsStrictOrderedRing W] in
theorem invoice_pair (p : Paired m s) {i : V} (hi : i ∈ s) :
    d.invoice m i + d.invoice m (m i) = d.distance i (m i) := by
  unfold invoice distance
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro h _
  by_cases e : i ∈ d.inside h <;> by_cases g : m i ∈ d.inside h <;> simp [e,g,p.inv hi]

omit [LinearOrder W] [IsStrictOrderedRing W] in
theorem invoice_sum (p : Paired m s) :
    ∑ i ∈ s, d.invoice m i = ∑ h ∈ d.cuts, d.load m s h := by
  unfold invoice
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  rw [← sum_filter, sum_const,load]
  have e : (s.filter fun i => i ∈ d.inside h ∧ m i ∉ d.inside h) =
      ports (s ∩ d.inside h) m := by
    ext i
    rw [p.port_iff inter_subset_left,mem_filter]
    by_cases hi : i ∈ s
    · simp [hi,p.mem hi]
    · simp [hi]
  rw [e]

omit [LinearOrder W] [IsStrictOrderedRing W] in
theorem dist_sum (p : Paired m s) :
    (∑ i ∈ s, d.distance i (m i)) =
    (∑ h ∈ d.cuts, d.load m s h) + ∑ h ∈ d.cuts, d.load m s h := by
  rw [← d.invoice_sum p]
  calc
    _ = ∑ i ∈ s, (d.invoice m i + d.invoice m (m i)) :=
      sum_congr rfl fun _ hi => (d.invoice_pair p hi).symm
    _ = _ := by rw [sum_add_distrib, p.sum_map]

variable {d}

theorem Valid.triangle (v : d.Valid A L) (x y z : V) :
    d.distance x z ≤ d.distance x y + d.distance y z := by
  unfold distance; rw [← sum_add_distrib]
  apply sum_le_sum
  intro h hh
  have hp := v.pos h hh
  by_cases a : x ∈ d.inside h <;> by_cases b : y ∈ d.inside h <;>
    by_cases c : z ∈ d.inside h <;> simp [a,b,c,add_nonneg hp hp]

theorem Valid.tax_le (v : d.Valid A L) (p : Paired m s) :
    d.tax s ≤ ∑ h ∈ d.cuts, d.load m s h := by
  refine sum_le_sum fun h hh => ?_
  have hp := v.pos h hh
  have hc := p.cut_parity (inter_subset_left (s₁ := s) (s₂ := d.inside h))
  unfold load
  split
  · simpa using nsmul_le_nsmul_left hp (show 1 ≤ (ports (s ∩ d.inside h) m).card by omega)
  · exact nsmul_nonneg hp _

theorem Valid.tax_eq (v : d.Valid A L) (p : Paired m s) :
    d.tax s = (∑ h ∈ d.cuts, d.load m s h) ↔ d.Thin s m := by
  let f := fun h => if (s ∩ d.inside h).card % 2 = 1 then d.q h else 0
  have le (h) (hh : h ∈ d.cuts) : f h ≤ d.load m s h := by
    have hc := p.cut_parity (inter_subset_left (s₁ := s) (s₂ := d.inside h))
    unfold f load
    split
    · simpa using nsmul_le_nsmul_left (v.pos h hh)
        (show 1 ≤ (ports (s ∩ d.inside h) m).card by omega)
    · exact nsmul_nonneg (v.pos h hh) _
  rw [show d.tax s = ∑ h ∈ d.cuts, f h from rfl, sum_eq_sum_iff_of_le le]
  constructor
  · intro he h hh hp
    by_contra! hn
    have hlt : d.q h < d.load m s h := by simpa [load] using nsmul_lt_nsmul_left hp hn
    have hf : f h ≤ d.q h := by unfold f; split; exact le_rfl; exact hp.le
    exact hlt.not_ge (he h hh ▸ hf)
  · intro he h hh
    rcases (v.pos h hh).eq_or_lt with h0|hp
    · simp [f,load,← h0]
    have hs := he h hh hp
    have hc := p.cut_parity (inter_subset_left (s₁ := s) (s₂ := d.inside h))
    unfold f load
    split
    · rw [show (ports (s ∩ d.inside h) m).card = 1 by omega, one_nsmul]
    · rw [show (ports (s ∩ d.inside h) m).card = 0 by omega, zero_nsmul]

theorem Valid.load_le (v : d.Valid A L) (sub : s ⊆ L) (h : Match (Edge A) s m) :
    (∑ k ∈ d.cuts, d.load m s k) ≤ d.value s := by
  have e := sum_le_sum (s := s) (fun i hi =>
    v.edge i (sub hi) (m i) (sub (h.mem hi)) (h.edge hi))
  rw [d.dist_sum h.toPaired, sum_add_distrib, h.toPaired.sum_map] at e
  exact le_of_not_gt fun lt => (add_lt_add lt lt).not_ge e

theorem Valid.load_eq (v : d.Valid A L) (sub : s ⊆ L) (h : Match (Edge A) s m) :
    (∑ k ∈ d.cuts, d.load m s k) = d.value s ↔ Match (d.Tight A) s m := by
  have e := sum_eq_sum_iff_of_le (s := s) (fun i hi =>
    v.edge i (sub hi) (m i) (sub (h.mem hi)) (h.edge hi))
  rw [d.dist_sum h.toPaired, sum_add_distrib, h.toPaired.sum_map] at e
  constructor
  · intro he
    have he' := e.mp (by rw [he]; rfl)
    exact ⟨h.toPaired, fun i hi => ⟨h.edge hi,(he' i hi).symm⟩⟩
  · intro he
    have hle := v.load_le sub h
    have he' := e.mpr (fun _ hi => (he.edge hi).2.symm)
    exact hle.eq_or_lt.resolve_right fun lt => (add_lt_add lt lt).ne he'

theorem Valid.bound (v : d.Valid A L) (sub : s ⊆ L) (h : Match (Edge A) s m) :
    d.tax s ≤ d.value s := (v.tax_le h.toPaired).trans (v.load_le sub h)

theorem Valid.eq_iff (v : d.Valid A L) (sub : s ⊆ L) (h : Match (Edge A) s m) :
    d.value s = d.tax s ↔ d.TM A s m := by
  unfold TM
  rw [← v.tax_eq h.toPaired, ← v.load_eq sub h]
  have e := v.load_le sub h
  have b := v.tax_le h.toPaired
  exact ⟨fun eq => ⟨le_antisymm e (eq ▸ b), le_antisymm b (eq ▸ e)⟩, fun h => (h.2.trans h.1).symm⟩

omit [IsStrictOrderedRing W] in
theorem TM.matching (h : d.TM A s m) : Match (Edge A) s m :=
  h.1.mono fun _ _ _ _ e => e.1

theorem TM.eq (h : d.TM A s m) (v : d.Valid A L) (sub : s ⊆ L) :
    d.value s = d.tax s := (v.eq_iff sub h.matching).mpr h

theorem TM.rigid (h : d.TM A s m) (v : d.Valid A L) (sub : s ⊆ L)
    (uniq : ∀ n, d.TM A s n → ∀ i ∈ s, n i = m i) : Rigid (Edge A) s m :=
  ⟨h.matching, fun n hn => uniq n ((v.eq_iff sub hn).mp (h.eq v sub))⟩

variable [Fintype V]

theorem Valid.reg_bound (v : d.Valid A L) (a : Alt A) (sub : s ⊆ L) (h : Reg A s) :
    d.tax s ≤ d.value s := by
  obtain ⟨m,hm⟩ := h.matching a
  exact v.bound sub hm

end Dual
end LDMI
