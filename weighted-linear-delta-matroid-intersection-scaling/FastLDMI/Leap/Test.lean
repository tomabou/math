import FastLDMI.Leap.Lift

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Leap.Code
open Arbor Polar Motion Isle Stability Rise Pulse
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  [DecidableEq K] {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

def check (v : Axis V) (C : Finset V) (x : Store V K) (b i : V) := do
  let a ← bit C i
  test a (fun _ => do
    let h ← read x.m i
    equal v h b) (fun _ => ref true)

theorem check_le (v : Axis V) (C : Finset V) (x : Store V K) (b i : V) :
    (check v C x b i).time ≤ 13 := by
  simp only [check,bind_time,test_time,bit,ref_time,Pulse.read,equal]
  split <;> decide

def common (v : Axis V) (C : Finset V) (x : Store V K) (b : V) :=
  roll v.indices (check v C x b) true Pulse.both

theorem common_val (v : Axis V) (C : Finset V) (x : Store V K) (g : h ∈ C) :
    (common v C x (x.m h)).val ↔ Whole C x := by
  have t (l : List V) :
      (roll l (check v C x (x.m h)) true Pulse.both).val ↔
      ∀ i ∈ l, i ∈ C → x.m i = x.m h := by
    induction l with
    | nil => simp [roll,ref]
    | cons i l ih =>
      rw [roll_val] at ih ⊢
      simp only [List.foldr_cons,both_val,ih,List.forall_mem_cons]
      simp only [check,bind_val,bit,test_val,Pulse.read,equal,ref_val,decide_eq_true_eq]
      by_cases b : i ∈ C <;> simp [b]
  rw [common,t]
  exact ⟨fun r i a j b => (r i (v.contains i) a).trans (r j (v.contains j) b).symm,
    fun r i _ a => r i a h g⟩

theorem common_le (v : Axis V) (C : Finset V) (x : Store V K) (b : V) :
    (common v C x b).time ≤ 3+v.len*22 :=
  roll_le _ _ _ (check_le v C x b) (fun i j => (Grove.Code.both_time i j).le)

def can (v : Axis V) (C : Finset V) (x : Store V K) (p : ℤ) (f : V → K) (h : V) := do
  let b ← read x.m h
  let a ← common v C x b
  let q ← read x.q b
  let k ← intEq q p
  let z ← read f b
  let s ← fzero z
  let t ← Pulse.neg s
  let y ← Pulse.both k t
  Pulse.both a y

theorem can_val (v : Axis V) (x : Store V K) (p : ℤ) (f : V → K) (g : h ∈ C) :
    (can v C x p f h).val ↔ Ready C x p f h := by
  simp only [can,bind_val,both_val,Pulse.read,common_val v C x g,
    intEq,fzero,decide_eq_true_eq,neg_val,Ready]

theorem can_le (v : Axis V) (C : Finset V) (x : Store V K) (p : ℤ) (f : V → K) (h : V) :
    (can v C x p f h).time ≤ 38+v.len*22 := by
  have o (s : Bool) : (Pulse.neg s).time = 3 := by cases s <;> rfl
  simp only [can,bind_time,Pulse.read,intEq,fzero,o,Grove.Code.both_time]
  have := common_le v C x (x.m h)
  omega


end
end FastLDMI.Leap.Code
