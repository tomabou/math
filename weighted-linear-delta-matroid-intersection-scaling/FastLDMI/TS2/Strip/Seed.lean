import FastLDMI.TS2.Strip.Unique

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Strip

open Pulse (ref read put tab cons roll fmul fadd fsub fneg bind_val bind_time ref_val ref_time
  roll_val roll_le tab_val tab_le test test_val test_time)
open Star (unitVec)
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t D E W : Finset V}
    {f g : V → K} {i j : V} {a b c d : K} {n k : ℕ}
variable {U : I → Finset V} {A : Bank I V K} {F : Lookup I V K}
    {L M : Work I V K} {X : Item I V K}

open Dag Coordinates
variable [Fintype I] [DecidableEq I] [DecidableEq K]
variable {p : Rig I V} {P : List (Site V K)} {R : Bank I V K} {l m o : ℕ}

def Seed (p : Rig I V) (h : V → V) (B : Matrix V V K) (U : I → Finset V)
    (l : ℕ) (s : Finset V) :=
  ∃ A m, Mesh p h B U s A m ∧ Solved B U s A ∧ p.T*m ≤ p.unit K*(l+1)*s.card

theorem small_seed (p : Rig I V) (w : ∀ q, Whole h (U q)) (c : Clean h B s)
    (a : s.card = 2) (l : ℕ) : Seed p h B U l s := by
  obtain ⟨A,t,z⟩ := tiny_run p h B U a
  refine ⟨A,t,z,?_⟩
  cases z with
  | empty => simp at a
  | branch e => omega
  | @pair _ i j _ e =>
    have r := order_set p.u s
    have b := order_nodup p.u s
    rw [e] at r b
    simp at r b
    constructor
    · rw [← r]
      exact leaf_val p.d b (by rwa [r]) w
    rw [a]
    have t := leaf_time K p.d i j U
    rw [axis p.d p.δ] at t
    refine (Nat.mul_le_mul_left p.T
      (show inspect + (leaf K p.d i j U).time ≤ 200+48*p.k+7*DNS.rate p.l*p.n by
        rw [show inspect = 20 from rfl];omega)).trans ?_
    exact le_trans (Nat.le_add_left _ (p.bill K))
      ((Nat.le_mul_of_pos_right (p.unit K) (Nat.succ_pos l)).trans (Nat.le_mul_of_pos_right _ (by decide)))

theorem stem_seed (a : March h B s P ∅)
    (u : ∀ X ∈ P, Seed p h B U l X.zone) :
    ∃ L m, Stem p h B U P L m ∧ Chain h B U s L ∅ ∧
      p.T*m ≤ p.unit K*(l+1)*s.card + p.T*(16*s.card+3) := by
  induction P generalizing s with
  | nil =>
    rw [a.last]
    exact ⟨_,_,.nil,⟨.nil _,by simp⟩,by simp [steps]⟩
  | cons X P ih =>
    obtain ⟨t,x,rfl,m,z⟩ := a.step
    obtain ⟨A,o,v,d,c⟩ := u X (.head _)
    obtain ⟨L,j,r,f,g⟩ := ih z (fun _ w => u _ (.tail _ w))
    refine ⟨_,_,.cons v r,⟨.cons x rfl m f.march,?_⟩,?_⟩
    · intro w e
      rcases List.mem_cons.mp e with rfl|t
      · exact d
      exact f.items w t
    rw [card_union_of_disjoint m.disjoint]
    have y := card_pos.mpr (show X.zone.Nonempty from ⟨_,x.mem⟩)
    rw [show step = 16 from rfl]
    nlinarith [Nat.le_mul_of_pos_right p.T y]

end Strip

end
end FastLDMI.TS2
