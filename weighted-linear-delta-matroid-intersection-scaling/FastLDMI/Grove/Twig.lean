import FastLDMI.Grove.Flags

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Grove.Code
open Arbor Polar Motion Isle Pulse
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  [DecidableEq K] {v : Axis V} {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

open Sum
def inspectTwig {A : Type} (w : Twig V K) (onPoint : Unit → Pulse A)
    (onPair : Matrix V V K → Matrix V V K → Pulse A)
    (onFork : ℤ → (V → K) → Bed V K → (V → Twig V K) → Pulse A) := do
  let c ← Pulse.eval (K:=K) (.atom .unpack) w
  Pulse.view c onPoint (fun t => Pulse.view t
    (fun r => onPair r.1 r.2) (fun r => onFork r.1 r.2.1 r.2.2.1 r.2.2.2))

variable {A : Type} {onPoint : Unit → Pulse A}
    {onPair : Matrix V V K → Matrix V V K → Pulse A}
    {onFork : ℤ → (V → K) → Bed V K → (V → Twig V K) → Pulse A} {n : ℕ}

theorem twig_val (w : Twig V K) :
    (inspectTwig w onPoint onPair onFork).val = match w with
    | .point => (onPoint ()).val
    | .pair R J => (onPair R J).val
    | .fork l f b a => (onFork l f b a).val := by cases w <;> rfl

theorem twig_le (w : Twig V K) (p : (onPoint ()).time ≤ n)
    (r : ∀ R J, (onPair R J).time ≤ n) (s : ∀ l f b a, (onFork l f b a).time ≤ n) :
    (inspectTwig w onPoint onPair onFork).time ≤ 16+n := by
  cases w with
  | point =>
    change 10+(3+(onPoint ()).time) ≤ _
    omega
  | pair R J =>
    change 10+(3+(3+(onPair R J).time)) ≤ _
    have := r R J; omega
  | fork l f b a =>
    change 10+(3+(3+(onFork l f b a).time)) ≤ _
    have := s l f b a; omega

def makeFork (l : ℤ) (f : V → K) (b : Bed V K) (a : V → Twig V K) := do
  let p ← ref l
  let q ← ref f
  let r ← ref b
  let s ← ref a
  ref (Twig.fork p q r s)

theorem makeFork_val (l : ℤ) (f : V → K) (b : Bed V K) (a : V → Twig V K) :
    (makeFork l f b a).val = Twig.fork l f b a := rfl

theorem makeFork_time (l : ℤ) (f : V → K) (b : Bed V K) (a : V → Twig V K) :
    (makeFork l f b a).time = 9 := rfl

theorem both_time (x y : Bool) : (Pulse.both x y).time = 3 := by cases x <;> rfl

def leafMask (v : Axis V) (C : Finset V) (x : Store V K) :=
  mask v fun i => do
    let b ← bit C i
    let h ← read x.m i
    let y ← read x.nodes h
    let g ← inspectTwig y (fun _ => ref false) (fun _ _ => ref true) (fun _ _ _ _ => ref false)
    both b g

theorem leafMask_val (v : Axis V) (C : Finset V) (x : Store V K) :
    (leafMask v C x).val = leaves C x := by
  ext i
  simp only [leafMask,mask_val,Axis.mem_bits,bind_val,both_val,Pulse.read,bit,decide_eq_true_eq,
    twig_val,ref_val,leaves,mem_filter]
  cases x.nodes (x.m i) <;> rfl

theorem leafMask_le (v : Axis V) (C : Finset V) (x : Store V K) :
    (leafMask v C x).time ≤ 4+v.len*40 := by
  apply mask_le (n:=36)
  intro i
  refine (block (le_refl 3) fun _ => block (le_refl 3) fun _ =>
    block (le_refl 3) fun _ => block (m:=3) (twig_le _ (n:=1) le_rfl
      (fun _ _ => le_rfl) (fun _ _ _ _ => le_rfl)) fun _ => ?_).trans ?_
  · exact (both_time ..).le
  · decide


end
end FastLDMI.Grove.Code
