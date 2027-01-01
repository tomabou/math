import FastLDMI.Shear.One

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Shear
open Arbor Polar Unroll Isle Small Shade Veil
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype W] [DecidableEq W]
  {C D J : Finset V} {P Q : Input V K} {i j h : V} {L M N : Matrix V V K}
  {x y : Store V K} {z : Answer V K} {o : Event V K} {r s : List (Event V K)}
  {X Y : Stripe V K} {t n B c k : ℕ} {f : V → K} {φ : Finset V → Bool} 
  {A : Matrix V W K} {E : Matrix W V K} {l : List V} {b : Bool}

structure Legal (C : Finset V) (o : Event V K) : Prop where
  scope : o.scope ⊆ C
  hub : o.hub ∈ o.scope
  on : o.row o.hub = 1
  support : ∀ i, o.row i ≠ 0 → i ∈ o.scope

def ListOK (C : Finset V) (r : List (Event V K)) := ∀ o ∈ r, Legal C o

theorem in_tape (u : Extracted P J X L r Y M) (k : o ∈ r) (e : o.scope ⊆ C) :
    Legal C o := by
  induction u with
  | nil => simp at k
  | snoc _ a ih =>
    rcases List.mem_append.mp k with v|v
    · exact ih v
    obtain rfl := List.mem_singleton.mp v
    exact ⟨e,a.hub,pivot a,fun _ w => a.mask w⟩

theorem valid (p : Run P C x L r) : ListOK C r := by
  intro o e
  have h := p.sub e
  obtain ⟨_,_,_,w⟩ := p
  exact in_tape w e h

theorem ListOK.rev (g : ListOK C r) : ListOK C r.reverse :=
  fun o e => g o (List.mem_reverse.mp e)

theorem Legal.zero (v : Legal C o) (b : Bool) (e : i ∉ C) : dir b o i = 0 := by
  have y : o.row i = 0 := by_contra fun n => e (v.scope (v.support i n))
  simp [dir,y]

def operation (b : Bool) (φ : Finset V → Bool) (o : Event V K) :=
  if φ o.scope then 1 else map b o

def seq (b : Bool) (φ : Finset V → Bool) (r : List (Event V K)) :=
  (r.map (operation b φ)).prod

theorem seq_false (g : ListOK C r) (φ : Finset V → Bool) :
    seq false φ r.reverse = forward φ r := by
  apply congrArg List.prod
  apply List.map_congr_left
  intro o a
  rw [operation,Veil.choose,map_false (g.rev o a).on]

theorem seq_true (g : ListOK C r) (φ : Finset V → Bool) :
    seq true φ r = (forward φ r)⁻¹ := by
  induction r with
  | nil => simp [seq]
  | cons o r ih =>
    have v : ListOK C r := fun _ a => g _ (.tail _ a)
    have k : operation true φ o = (Veil.choose φ o)⁻¹ := by
      rw [operation,Veil.choose,map_true (g _ (.head _)).on]
      split <;> simp
    change operation true φ o * seq true φ r = _
    rw [ih v,k]
    simp [forward,Matrix.mul_inv_rev]


end
end FastLDMI.Shear
