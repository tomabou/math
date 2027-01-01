import FastLDMI.Shear.Run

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
open Pulse
variable [DecidableEq K]
open Small.Code
variable {p : Packet V W K}

def Result (C D : Finset V) (φ : Finset V → Bool) (t : ℕ) (b : Bool)
    (r : List (Event V K)) (A : Matrix V W K) (p : Packet V W K) :=
  Fits C A (seq b φ r) p ∧ p.2.1.length ≤ r.countP (heavy D t)

theorem append_result (v : Axis V) (w : Axis W) (g : Legal C o) (h : φ o.scope = false)
    (a : Result C D φ t b r (initial v w C D b t o A).val p) :
    Result C D φ t b (o::r) A
      (deliver v C (listing v C) o.hub (dir b o) (heavy D t o) A p).val := by
  rw [deliver_val v g b _ _ a.1.inside]
  have e : seq b φ (o :: r) = map b o * seq b φ r := by
    simp only [seq,List.map_cons,List.prod_cons,operation,h,Bool.false_eq_true,if_false]
  constructor
  · rw [e]
    have f := a.1
    unfold initial at f
    rw [test_val] at f
    cases m : heavy D t o with
    | true =>
      rw [m,if_pos rfl,ref_val] at f
      exact f.heavy o.hub (dir b o)
    | false =>
      rw [m,if_neg (by decide)] at f
      exact f.light (sparse_correct v w g b A)
  have := a.2
  rw [List.countP_cons]
  split <;> simp_all only [if_true,if_false,List.length_cons] <;> omega

theorem correct (v : Axis V) (w : Axis W) (d : D ⊆ C) (g : ListOK C r)
    (s : List (Event V K)) (k t : ℕ) (b : Bool) (A : Matrix V W K) :
    Result C D (Shade.guard D s k) t b r A (pass v w C D s k t b r A).val := by
  induction r generalizing A with
  | nil =>
    rw [pass,run,first_val]
    exact ⟨Shear.start C A,le_rfl⟩
  | cons o r ih =>
    have u := g _ (.head _)
    have q := ih (fun _ a => g _ (.tail _ a))
    rw [pass_val v w d u]
    split
    · rename_i k₀
      have h := q A
      have y : seq b (Shade.guard D s k) (o::r) = seq b (Shade.guard D s k) r := by
        simp [seq,operation,k₀]
      exact ⟨y.symm ▸ h.1,by rw [List.countP_cons];exact h.2.trans (Nat.le_add_right ..)⟩
    exact append_result v w u (Bool.eq_false_iff.mpr (by assumption)) (q _)


end
end FastLDMI.Shear
