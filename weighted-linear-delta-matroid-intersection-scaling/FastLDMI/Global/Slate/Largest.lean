import FastLDMI.Global.Slate.Count

/-! # Finding the largest child deterministically -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Slate
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : Finset V} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r w : W}
    {φ : V → K}  {u : Record U K} 
    {a : Axis U} {ω : Axis W} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} 
    {J F : Matrix U U K}  {n : ℕ}


     {B' : Finset V} {l₀ : ℤ} {j' : V} {k₀ : ℕ}
    {d : Depot.Grid V W} {t₀ : ℕ} {pool : List W} {r₀ : W → V}


def compare (f : V → ℕ) (i j : V) := do
  let a ← Pulse.read f i
  let b ← Pulse.read f j
  let g ← Pulse.le a b
  test g (fun _ => ref j) (fun _ => ref i)

def largest (l : List V) (f : V → ℕ) (m : V → V) (h : V) := do
  let r ← Pulse.read m h
  roll l ref r (compare f)

theorem compare_val (f : V → ℕ) (i j : V) :
    (compare f i j).val = if f i ≤ f j then j else i := by
  simp [compare,Pulse.read,Pulse.le,test_val]

theorem largest_time (l : List V) (f : V → ℕ) (m : V → V) (h : V) :
    (largest l f m h).time ≤ 7+l.length*22 := by
  have u := roll_le (n:=1) (m:=15) l (p:=ref) (m h) (compare f)
    (fun _ => le_rfl) (fun i j => by
      simp only [compare,bind_time,Pulse.read,Pulse.le,test_time,ref_time,ite_self];decide)
  simp only [largest,bind_time,bind_val,Pulse.read];omega

theorem largest_val (l : List V) (f : V → ℕ) (m : V → V) (h : V) :
    (largest l f m h).val ∈ m h :: l ∧
      ∀ i ∈ m h :: l, f i ≤ f (largest l f m h).val := by
  simp only [largest,bind_val,roll_val,Pulse.read,ref_val,compare_val]
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.foldr_cons]
    suffices ∀ t ∈ m h::l, (∀ j ∈ m h::l, f j ≤ f t) →
        (if f i ≤ f t then t else i) ∈ m h::i::l ∧
          ∀ j ∈ m h::i::l, f j ≤ f (if f i ≤ f t then t else i) from
      this _ ih.1 ih.2
    intro t c z
    simp only [List.mem_cons] at c z ⊢
    split <;> grind

theorem largest_ok (z : l.toFinset = sons C x.m)
    (a : Surface P (inside C) x L) (h₀ : h ∈ C) :
    Spoke.Top C x.m (largest l (size C x.m) x.m h).val := by
  have j := largest_val l (size C x.m) x.m h
  have p : (x.m h::l).toFinset = sons C x.m := by
    rw [List.toFinset_cons,z,insert_eq_of_mem (source a h₀)]
  rw [Spoke.Top,← p]
  exact ⟨List.mem_toFinset.mpr j.1,fun i t => j.2 i (List.mem_toFinset.mp t)⟩

end
end FastLDMI.Global.Slate
