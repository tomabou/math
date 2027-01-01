import FastLDMI.Global.Seek.Alias

/-! # Checking the hub map, stored fan and completed children -/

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

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}


def equalAt (v : Axis V) (C : Finset V) (m n : V → V) (φ ψ : V → K) (i : V) := do
  let b ← bit C i
  test b (fun _ => do
    let u ← Pulse.read m i
    let w ← Pulse.read n i
    let t ← equal v w u
    let x ← Pulse.read φ i
    let y ← Pulse.read ψ i
    let z ← same y x
    Pulse.both t z) (fun _ => ref true)

def names (v : Axis V) (C : Finset V) (m n : V → V) (φ ψ : V → K) :=
  every v.indices (equalAt v C m n φ ψ)

theorem names_val (v : Axis V) (C : Finset V) (m n : V → V) (φ ψ : V → K) :
    (names v C m n φ ψ).val ↔
      (∀ i, inside C i → n i = m i) ∧ (∀ i, inside C i → ψ i = φ i) := by
  simp only [names,every_val,Axis.contains,forall_const,equalAt,bind_val,bit,
    test_val,decide_eq_true_eq,Pulse.both_val,ref_val,Pulse.read,equal,same_val,inside]
  constructor
  · intro a
    have t (i : V) (z : i ∈ C) : n i = m i ∧ ψ i = φ i := by
      simpa [z,Pulse.both_val,same_val] using a i
    exact ⟨fun i z => (t i z).1,fun i z => (t i z).2⟩
  intro w i
  by_cases t : i ∈ C
  · simp [t,w.1 i t,w.2 i t,Pulse.both_val,same_val]
  simp [t]

theorem names_time (v : Axis V) (C : Finset V) (m n : V → V) (φ ψ : V → K) :
    (names v C m n φ ψ).time ≤ 3+v.len*45 := by
  apply every_time _ (n:=36)
  intro i
  simp only [equalAt,bind_time,bit,test_time,Pulse.both,equal,Pulse.read,ref_time,ite_self,same,
    fsub,fzero]
  split <;> decide

def done (p : Plan V W K) (keep : Mask V) := do
  let g ← ref p.sheet
  let l ← ref g.sons
  let f ← ref p.sizes
  every l fun i => do
    let n ← Pulse.read f i
    Slate.find keep i n

theorem done_val (b : Prepared v γ d C h y ψ l p) :
    (done p keep).val ↔ Ready C y.m keep := by
  have t := b.data.list
  rw [b.data.scope] at t
  simp only [done,bind_val,ref_val,every_val,Pulse.read,find_val,b.choices,
    ← List.mem_toFinset,t.2]
  rfl

theorem done_time (b : Prepared v γ d C h y ψ l p) :
    (done p keep).time ≤ 9+v.len*20 := by
  have j := span_length v b.data.list.1
  have t := every_time p.sheet.sons (p:=fun i => do
    let n ← Pulse.read p.sizes i
    Slate.find keep i n) (n:=11) (fun _ => le_rfl)
  simp only [done,bind_time,ref_time,ref_val];omega

end
end FastLDMI.Global.Seek
