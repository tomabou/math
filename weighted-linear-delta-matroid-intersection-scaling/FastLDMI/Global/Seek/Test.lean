import FastLDMI.Global.Manual.Catalog

/-! # Paid comparison of common scalar data -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Seek
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K} {f : V → ℕ}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}


section
variable {I : Type}

def every (s : List I) (p : I → Pulse Bool) := roll s p true Pulse.both

theorem every_val (s : List I) (p : I → Pulse Bool) :
    (every s p).val ↔ ∀ i ∈ s, (p i).val := by
  rw [every,roll_val]
  induction s with
  | nil => simp
  | cons i l ih => rw [List.foldr_cons,Pulse.both_val,ih,List.forall_mem_cons]

theorem every_time (s : List I) {p : I → Pulse Bool} (z : ∀ i, (p i).time ≤ n) :
    (every s p).time ≤ 3+s.length*(n+9) :=
  roll_le _ _ _ (n:=n) (m:=3) z fun u v => by
    simp only [Pulse.both,test_time,ref_time,ite_self];decide
end

def same (x y : K) := do
  let z ← fsub x y
  fzero z

theorem same_val (x y : K) : (same x y).val ↔ x = y := by
  simp [same,fzero,fsub,sub_eq_zero]

structure Still (D C : Finset V) (q r : V → ℤ) : Prop where
  clean : ∀ i ∈ C, i ∉ D
  rates : ∀ i ∈ C, r i = q i

def initial (D C E : Finset V) (q r : V → ℤ) (i : V) := do
  let b ← bit C i
  let c ← bit E i
  test b (fun _ => do
    let w ← bit D i
    let y ← Pulse.neg w
    let u ← Pulse.read q i
    let v ← Pulse.read r i
    let t ← intEq v u
    let f ← Pulse.both t y
    Pulse.both f c)
    (fun _ => Pulse.neg c)

theorem initial_val (D C E : Finset V) (q r : V → ℤ) (i : V) :
    (initial D C E q r i).val ↔
      (i ∈ C ↔ i ∈ E) ∧ (i ∈ C → r i = q i ∧ i ∉ D) := by
  simp only [initial,bind_val,bit,test_val,decide_eq_true_eq]
  split
  · simp only [Pulse.both_val,Pulse.neg_val,intEq,Pulse.read,decide_eq_true_eq]
    tauto
  rw [Pulse.neg_val,decide_eq_true_eq];tauto

def common (v : Axis V) (D C E : Finset V) (q r : V → ℤ) :=
  every v.indices (initial D C E q r)

theorem common_val (v : Axis V) (D C E : Finset V) (q r : V → ℤ) :
    (common v D C E q r).val ↔ E = C ∧ Still D C q r := by
  simp only [common,every_val,initial_val,v.contains,forall_const]
  constructor
  · intro e
    exact ⟨Finset.ext fun i => (e i).1.symm,⟨fun i t => ((e i).2 t).2,fun i t => ((e i).2 t).1⟩⟩
  rintro ⟨rfl,k⟩ i
  exact ⟨Iff.rfl,fun t => ⟨k.rates _ t,k.clean _ t⟩⟩

theorem common_time (v : Axis V) (D C E : Finset V) (q r : V → ℤ) :
    (common v D C E q r).time ≤ 3+v.len*47 := by
  apply every_time _ (n:=38)
  intro i
  simp only [initial,bind_time,bit,test_time,Pulse.neg,Pulse.both,intEq,Pulse.read,ref_time,ite_self]
  split <;> decide

end
end FastLDMI.Global.Seek
