import FastLDMI.Brook.Source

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

def rootMap (v : Axis V) (C : Finset V) (m : V → V) (S : V → Store V K) :=
  tab v fun i => do
    let b ← bit C i
    test b (fun _ => do
      let j ← read m i
      let x ← read S j
      let a ← ref x.m
      read a i) (fun _ => ref i)

def prices (v : Axis V) (m : V → V) (S : V → Store V K) :=
  tab v fun i => do
    let j ← read m i
    let x ← read S j
    let a ← ref x.q
    read a i

def records (v : Axis V) (C : Finset V) (m : V → V) (S : V → Store V K) :=
  tab v fun i => do
    let b ← bit C i
    test b (fun _ => do
      let j ← read m i
      let x ← read S j
      let a ← ref x.nodes
      read a i) (fun _ => ref Twig.point)


def enter (v : Axis V) (C J : Finset V) (x : Store V K) (F : V → Store V K)
    (A : Matrix V V K) (h : V) := do
  let m ← rootMap v C x.m F
  let q ← prices v x.m F
  let a ← records v C x.m F
  let B ← Rack.materialize v C m h (sample v C J x.m F A)
  Grove.Code.assemble m q B a

theorem root_val (l : Outputs S F) (v : Axis V) (C : Finset V) (x : Store V K) :
    (rootMap v C x.m F).val = (Small.start C x S).m := by
  simp only [rootMap,tab_val,bind_val,test_val,bit,ref_val,Pulse.read,decide_eq_true_eq,l _]
  rfl

open Hunt.Code in
theorem enter_ok (w₀ : Children n P Q C x B S Y₂) (a₀ : Inlet C J x S A)
    (l : Outputs S F) (v : Axis V) (h : V) (d : ∀ i ∈ C, P.mate i ≠ i) :
    (enter v C J x F A h).val = Small.start C x S ∧
    (enter v C J x F A h).time ≤ 700*(v.len+1+pairs (Small.start C x S).m C) := by
  have e := w₀.entrance (Span.subtype (inside C)) d h (fun _ => 0)
  constructor
  · simp only [enter,bind_val,root_val l,
      Rack.materialize_val v h (Rack.across e.scene) (sample_val w₀ a₀ l v),prices,
      records,tab_val,Grove.Code.assemble_val,test_val,ref_val,Pulse.read,bit,decide_eq_true_eq,l _]
    rfl
  have a : (rootMap v C x.m F).time ≤ 4+v.len*(20+4) := by
    apply tab_le (n:=20); intro i
    simp only [bind_time,test_time,Pulse.read,ref_time,bit]; split <;> decide
  have b : (prices v x.m F).time ≤ 4+v.len*(20+4) := by
    apply tab_le (n:=20); intro i; simp only [bind_time,Pulse.read,ref_time]; decide
  have d : (records v C x.m F).time ≤ 4+v.len*(20+4) := by
    apply tab_le (n:=20); intro i
    simp only [bind_time,test_time,Pulse.read,ref_time,bit]; split <;> decide
  simp only [enter,bind_time,root_val l,Grove.Code.assemble_time]
  have := Rack.materialize_le v C (Small.start C x S).m h (sample_le v C J x.m F A)
  omega


end
end FastLDMI.Brook
