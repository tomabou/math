import GMP.Near.Bins.Scan
import GMP.Near.Fixed.Many

/-!
# A scan for each pair of an owner and a threshold

An input threshold consists of its axis, numbered from zero to
three, and its scalar boundary. Equal thresholds are permitted.
-/

namespace GMP.Near.Bins

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Fixed

/-- One common number of slots, with a separate cut per owner and slot.
Unused entries are set to zero. -/
abbrev Cuts := ℕ × Array (ℕ × ℕ)
def Cuts.size (c : Cuts) := c.1
abbrev Epoch := Depot × Cuts

def cut (c : Cuts) (u i : ℕ) := c.2[u*c.size+i]?.getD (0,0)

def Correct (x : Epoch) := Stock x.1 ∧ ∀ u, ∀ j < x.2.size, (cut x.2 u j).1 < 4

def requests (x : Epoch) := owners (file x.1)*x.2.size
def tag (x : Epoch) (u j : ℕ) := join x.2.size u j
def probe (x : Epoch) (u j : ℕ) : Probe := (x.1.1,u,cut x.2 u j)

def info (z : Epoch × ℕ) :=
  let n := z.1.2.size
  (z.2/n,cut z.1.2 (z.2/n) (z.2%n))

def event (x : Epoch) (i : ℕ) : Probe := (x.1.1,info (x,i))

def requestFormula : Formula Bit requests := by fixed_formula
def infoFormula : Formula Bit info := by fixed_formula

def plan (z : Epoch × ℕ) :=
  Cost.bind (infoFormula.run z) fun h => search (z.1.1.1,h)

def plans := many requestFormula plan

theorem checkedPlan : Checked Bit (fun z => keep z (plan z)) := by
  have pre : Move Bit (fun z : (Epoch × ℕ) × ℕ × ℕ × ℕ =>
      ((z.1.1.1.2,z.1.1.2,z.1.2),z.1.1.1.1,z.2)) := by certify_cost
  have post : Move Bit (fun z : (Shell.Groups × Cuts × ℕ) × Probe × ℕ =>
      ((((z.2.1.1,z.1.1),z.1.2.1),z.1.2.2),z.2.2)) := by certify_cost
  exact .bind infoFormula.check (.output (.input pre (.frame checkedSearch)) post)

theorem checkedPlans : Checked Bit (fun x => keep x (plans x)) :=
  checkedMany requestFormula checkedPlan

variable {x : Epoch} {u i j k : ℕ} {a : Array ℕ}

theorem event_at (x : Epoch) (u : ℕ) (hj : j < x.2.size) :
    event x (tag x u j) = probe x u j := by
  have pos := Nat.zero_le _ |>.trans_lt hj
  simp only [event,tag,info,join,Nat.mul_comm u,Nat.mul_add_div pos,Nat.div_eq_of_lt hj,
    Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hj,probe]

theorem Correct.probe (h : Correct x) (hu : u < owners (file x.1)) (hj : j < x.2.size) :
    Legal (Bins.probe x u j) := ⟨h.1.ready,hu,h.2 u j hj⟩

theorem Correct.event (h : Correct x) (hi : i < requests x) : Legal (Bins.event x i) := by
  have pos : 0 < x.2.size := Nat.pos_of_ne_zero fun eq => by
    rw [requests,eq,Nat.mul_zero] at hi
    omega
  exact h.probe ((Nat.div_lt_iff_lt_mul pos).mpr hi) (Nat.mod_lt _ pos)

def Planned (x : Epoch) (a : Array ℕ) :=
  ∀ u < owners (file x.1), ∀ j < x.2.size,
    Found (probe x u j) (parts (file x.1)) (load a (tag x u j))

theorem planned (h : ∀ i < requests x,
    Found (event x i) (parts (file x.1)) (load a i)) : Planned x a := by
  intro u hu j hj
  have r := h (tag x u j) (join_lt hu hj)
  rw [event_at x u hj] at r
  exact r

theorem plan_spec : ∃ C, ∀ x, Correct x → ∀ i < requests x,
    Found (event x i) (parts (file x.1)) (plan (x,i)).1 ∧
    (plan (x,i)).2 ≤ C*(parts (file x.1)+1) := by
  obtain ⟨F,info⟩ := infoFormula.bounded
  obtain ⟨S,run⟩ := search_spec
  refine ⟨F+1+S,?_⟩
  intro x h i hi
  obtain ⟨ok,cost⟩ := run _ (h.event hi)
  have := info (x,i)
  simp only [plan,Cost.bind,infoFormula.value]
  refine ⟨ok,?_⟩
  change (search (x.1.1,Bins.info (x,i))).2 ≤ S*(parts (file x.1)+1) at cost
  rw [Nat.add_mul,Nat.mul_succ (F+1)]
  omega

theorem plans_spec : ∃ C, ∀ x, Correct x →
    Planned x (plans x).1 ∧ (plans x).2 ≤ C*(1+requests x*(parts (file x.1)+1)) := by
  obtain ⟨M,ms⟩ := many_spec requestFormula plan
  obtain ⟨C,ps⟩ := plan_spec
  refine ⟨M+C+7,?_⟩
  intro x h
  obtain ⟨_,all,time⟩ := ms x (fun i => Found (event x i) (parts (file x.1))) _ (ps x h)
  refine ⟨planned all,?_⟩
  have le : C*(parts (file x.1)+1)+7 ≤ (M+C+7)*(parts (file x.1)+1) := by
    rw [Nat.add_mul (M+C),Nat.add_mul]
    omega
  have mul := Nat.mul_le_mul_left (requests x) le
  rw [Nat.mul_left_comm (requests x) (M+C+7)] at mul
  rw [Nat.mul_add (M+C+7) 1,Nat.mul_one]
  unfold plans
  omega

end GMP.Near.Bins
