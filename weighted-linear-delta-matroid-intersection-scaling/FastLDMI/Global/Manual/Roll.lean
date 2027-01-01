import FastLDMI.Global.Manual.Order

/-! # Charging each child loop and concatenation once -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Manual
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {B L M : Matrix V V K} {q r : V → ℤ} {x : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A : Node V K}
    {s : List V} {b : Entry V W K} {f : V → ℕ}


def append {A : Type} (x y : List A) :=
  roll x ref y Pulse.cons

theorem append_val {A : Type} (x y : List A) : (append x y).val = x ++ y := by
  simp [append,roll_val,Pulse.cons]

theorem append_time {A : Type} (x y : List A) : (append x y).time ≤ 3+x.length*12 :=
  roll_le _ _ _ (n:=1) (m:=5) (fun _ => le_rfl) (fun _ _ => le_rfl)

def slab (v : Axis V) (C : Finset V) (m : V → V) (h : V) :=
  Pulse.mask v fun i => do
    let j ← Pulse.read m i
    let x ← equal v j h
    let z ← bit C i
    Pulse.both z x

theorem slab_val (v : Axis V) (C : Finset V) (m : V → V) (h : V) :
    (slab v C m h).val = part C m h := by
  ext i; simp [slab,mask_val,Pulse.both_val,Pulse.read,equal,bit]

theorem slab_time (v : Axis V) (C : Finset V) (m : V → V) (h : V) :
    (slab v C m h).time ≤ 4+v.len*19 := by
  apply mask_le _ (n:=15)
  intro i
  simp only [bind_time,Pulse.read,equal,bit,Pulse.both,test_time,ref_time,ite_self];decide

abbrev Children (V W K : Type) := V → Finset V → Pulse (Script V W K)

def scan (v : Axis V) (C : Finset V) (m : V → V) (f : Children V W K) (s : List V) :=
  roll s (fun i => do
    let t ← slab v C m i
    f i t) [] append

variable {k₁ : Children V W K}

theorem scan_val (v : Axis V) (C : Finset V) (m : V → V) (k : Children V W K) (s : List V) :
    (scan v C m k s).val = s.flatMap (fun i => (k i (part C m i)).val) := by
  simp only [scan,roll_val,append_val,bind_val,slab_val]
  induction s with
  | nil => rfl
  | cons i l ih => simp [ih]

theorem scan_time (n : s.Nodup)
    (paid : ∀ i ∈ s, (k₁ i (part C m i)).time ≤ f i)
    (len : ∀ i ∈ s, (k₁ i (part C m i)).val.length ≤ 2*v.len) :
    (scan v C m k₁ s).time ≤ 3+ ∑ i ∈ s.toFinset, (14+43*v.len+f i) := by
  induction s with
  | nil => simp [scan,roll]
  | cons i s ih =>
    have y := List.nodup_cons.mp n
    rw [List.toFinset_cons,sum_insert (mt List.mem_toFinset.mp y.1)]
    have t := ih y.2 (fun _ p => paid _ (List.mem_cons_of_mem i p))
      (fun _ p => len _ (List.mem_cons_of_mem i p))
    have a := append_time (k₁ i (part C m i)).val (scan v C m k₁ s).val
    have b := slab_time v C m i
    have c := paid i List.mem_cons_self
    have d := len i List.mem_cons_self
    unfold scan at t a ⊢
    rw [roll]
    simp only [bind_time,bind_val,slab_val];omega

end
end FastLDMI.Global.Manual
