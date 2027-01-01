import FastLDMI.Crossing.Find

open Finset Matrix LDMI Sum
open scoped Matrix
namespace FastLDMI.Crossing
open Numeric.Entry Numeric.Entry.Cone Arbor Unroll
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {k : ℕ}
  {P : Input V K} {U Z : Finset V} {s : Fin k → Event V K}
  {a b : Fin k} {i j x y : V} {n : Fin (k+1)}

abbrev Index (k : ℕ) (V : Type) := Fin k × V
abbrev Site (k : ℕ) (V : Type) := High (Index k V) V
abbrev Node (k : ℕ) (V : Type) := Slot (Index k V) V

def site (n : Fin (k+1)) (i : V) : Site k V :=
  Fin.cases (inr i) (fun a => inl (a,i)) n

def time : Site k V → Fin (k+1)
  | inl (a,_) => a.succ
  | inr _ => 0

def label : Site k V → V
  | inl (_,i) => i
  | inr i => i

def upper (x : Node k V) : Site k V :=
  match x with
  | inl j => j
  | inr a => inl a

abbrev high (n : Fin (k+1)) (i : V) : Node k V := inl (site n i)
abbrev lower (a : Fin k) (i : V) : Node k V := low (a,i)

@[simp] theorem site_zero (i : V) : site (0 : Fin (k+1)) i = inr i := rfl
@[simp] theorem site_succ (a : Fin k) (i : V) : site a.succ i = inl (a,i) := by simp [site]

@[simp] theorem time_site (n : Fin (k+1)) (i : V) : time (site n i) = n := by
  induction n using Fin.cases <;> simp [time]

@[simp] theorem label_site (n : Fin (k+1)) (i : V) : label (site n i) = i := by
  induction n using Fin.cases <;> simp [label]

@[simp] theorem site_at (j : Site k V) : site (time j) (label j) = j := by
  rcases j with ⟨a,i⟩|i <;> simp [time,label]

theorem site_inj (n : Fin (k+1)) : Function.Injective (site n (V := V)) :=
  fun i j d => by simpa using congrArg label d

theorem high_inj (n : Fin (k+1)) : Function.Injective (high n (V := V)) :=
  fun _ _ h => site_inj n (Sum.inl.inj h)

theorem lower_inj (a : Fin k) : Function.Injective (lower a (V := V)) :=
  fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2

theorem high_sum (f : Site k V → K) : ∑ j, f j = ∑ n : Fin (k+1), ∑ i, f (site n i) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_succ]
  simp only [site_succ,site_zero,add_comm]

def side (s : Fin k → Event V K) (a : Fin k) : Finset (Node k V) :=
  univ.filter fun x => time (upper x) ≤ a.succ ∧ label (upper x) ∈ (s a).scope

@[simp] theorem high_side : high n i ∈ side s a ↔ n ≤ a.succ ∧ i ∈ (s a).scope := by
  simp [high,side,upper]

@[simp] theorem low_side : lower b i ∈ side s a ↔ b ≤ a ∧ i ∈ (s a).scope := by
  simp [lower,low,side,upper,time,label]

@[simp] theorem leaf_side : leaf i ∈ side s a ↔ i ∈ (s a).scope := by
  simp [leaf,side,upper,time,label]

theorem upper_side {b : Index k V} : low b ∈ side s a ↔ up b ∈ side s a := by
  simp [side,upper,up,low]

end
end FastLDMI.Crossing
