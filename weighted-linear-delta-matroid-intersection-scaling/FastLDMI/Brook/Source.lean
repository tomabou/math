import FastLDMI.Brook.Solve

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Brook
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {g : Grove.Code.Result V K} {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {Y : Matrix W V K}
variable [DecidableEq K]
open Crest Pulse
variable {v : Axis V} {w : Axis W} {Z : Matrix V W K} {ρ : List (Event V K)}
open Rise Current
variable {T : MM.Seed} {R β c y₀ u₀ v₀ : ℕ} {J : Finset V}
    {Z₀ : Matrix V W K} {fast : Bool}

variable {e₀ : Current.Entry V K} {l₀ l₁ l₂ : List (Current.Entry V K)} {x₀ : Store V K}
    {U : Type} [DecidableEq U] [Fintype U] {e : U → V} {Y₀ Y₁ : Matrix V V K}
    {g₀ : V → K} {f' : V → K}
variable {S : V → Answer V K} {Y₂ : V → Matrix V V K} {F : V → Store V K}


def Inlet (C J : Finset V) (x : Store V K) (S : V → Answer V K) (A : Matrix V V K) :=
  (∀ i ∈ J, ∀ j ∈ J, x.m i = x.m j) ∧
  ∀ i ∈ C, i ∉ J → ∀ j ∈ C, x.m i ≠ x.m j → A i j = middle C x S i j

def readCross (J : Finset V) (A : Matrix V V K) (i j : V) := do
  let b ← bit J i
  test b (fun _ => do
    let c ← cell A j i
    fneg c) (fun _ => cell A i j)

def sample (v : Axis V) (C J : Finset V) (m : V → V) (F : V → Store V K)
    (A : Matrix V V K) (i j : V) := do
  let u ← bit C i
  let d ← bit C j
  let k ← Pulse.both u d
  test k (fun _ => do
    let x ← read m i
    let y ← read m j
    let b ← equal v x y
    test b (fun _ => do
      let s ← read F x
      let z ← ref s.B
      cell z i j) (fun _ => readCross J A i j)) (fun _ => ref 0)

theorem sample_le (v : Axis V) (C J : Finset V) (m : V → V) (F : V → Store V K)
    (A : Matrix V V K) (i j : V) : (sample v C J m F A i j).time ≤ 55 := by
  simp only [sample,readCross,bind_time,bit,Pulse.read,equal,Grove.Code.both_time,
    test_time,ref_time,cell_time,fneg]
  split_ifs <;> decide

theorem cross_val (w₀ : Children n P Q C x B S Y₂) (a₀ : Inlet C J x S A)
    (s : i ∈ C) (d : j ∈ C) (r : x.m i ≠ x.m j) :
    (readCross J A i j).val = middle C x S i j := by
  simp only [readCross,bind_val,bit,test_val,decide_eq_true_eq,cell_val,fneg]
  split
  next e =>
    have t : j ∉ J := fun p => r (a₀.1 _ e _ p)
    rw [a₀.2 _ d t _ s (Ne.symm r)]
    have b : Alt Q.mat := w₀.raise.mat.symm ▸ w₀.raise.alt
    have v := w₀.forest.toSurface.skew (Span.subtype (inside C)) b
    have g : (joined C x S).B i j = -(joined C x S).B j i := v.skew ⟨i,s⟩ ⟨j,d⟩
    simpa only [joined,of_apply,if_neg r,if_neg (Ne.symm r)] using g.symm
  exact a₀.2 _ s (by assumption) _ d r

def Outputs (S : V → Answer V K) (F : V → Store V K) := ∀ i, F i = (S i).out

theorem sample_val (w₀ : Children n P Q C x B S Y₂) (a₀ : Inlet C J x S A)
    (l : Outputs S F) (v : Axis V) (i j : V) :
    (sample v C J x.m F A i j).val = (Small.start C x S).B i j := by
  simp only [sample,bind_val,bit,Pulse.read,equal,both_val,test_val,ref_val,
    cell_val,decide_eq_true_eq,l _,Small.start,expand,Isle.cut,joined,of_apply]
  split
  next s =>
    split
    · rfl
    exact cross_val w₀ a₀ s.1 s.2 (by assumption)
  rfl


end
end FastLDMI.Brook
