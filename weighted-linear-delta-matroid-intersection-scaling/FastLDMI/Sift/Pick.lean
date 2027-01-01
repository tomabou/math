import FastLDMI.Sift.Search

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Sift
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {w : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {r : V → Twig V K} {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Crossing Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {g : Grove.Code.Result V K} {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {R : Matrix W V K}
variable [DecidableEq K]
open Crest Pulse
variable {v : Axis V} {w' : Axis W} {Z : Matrix V W K} {ρ : List (Event V K)}


def pick (v : Axis V) (M a : ℕ) (C : Finset V) (x : Store V K) (d : Decision V K) (i : V) := do
  let b ← Grove.Code.labels v x.m x d 1
  let h ← major v C b i
  let q ← testGroup v M a C b d h
  test q (fun _ => ref (some h)) fun _ => ref none

def Picked (M a : ℕ) (C : Finset V) (x : Store V K) (d : Decision V K) : Option V → Prop
  | some h => Huge M a C x d h
  | none => Choice M a C x d ∅

theorem pick_ok (v : Axis V) (M a : ℕ) (C : Finset V) (x : Store V K) (d : Decision V K)
    (i : V) (cap : C.card ≤ a) :
    Picked M a C x d (pick v M a C x d i).val ∧
      (pick v M a C x d i).time ≤ 300*(v.len+1) := by
  have l : (Grove.Code.labels v x.m x d 1).val = rename x d := rfl
  have r : (Grove.Code.labels v x.m x d 1).time ≤ 16+128*(v.len+1) :=
    (block (le_refl 4) fun _ => block (le_refl 4) fun _ =>
      block (le_refl 4) fun _ => eval_le ..).trans (by omega)
  obtain ⟨z,t⟩ := major_ok v C (rename x d) i
  simp only [pick,bind_val,bind_time,l,testGroup_val,test_val,test_time,ref_time,
    ref_val,ite_self]
  generalize (major v C (rename x d) i).val = h at *
  refine ⟨?_,by have := testGroup_le v M a C (rename x d) d h; omega⟩
  split
  next k => exact k
  next k =>
    refine ⟨⟨empty_subset _,?_⟩,.inl rfl⟩
    intro j _ _ g
    have a₀ : (base C x d (rename x d j)).card ≤ (base C x d h).card := z _
    -- A huge part is the only one larger than half the head when C ⊆ E.
    exact k (by
      have p := g.only cap (j:=h) (g.half.trans_le (Nat.mul_le_mul_left 2 a₀))
      rwa [p])


end
end FastLDMI.Sift
