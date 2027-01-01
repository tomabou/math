import FastLDMI.Atlas.Transpose

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Atlas
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N G H Z X Y : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Stash
open Small Motion Stability Tower
open scoped Classical
open Pulse Rise Crest
variable {R β c : ℕ} {v : Axis V} {T : MM.Seed} {r : List (Event V K)}
   {F : V → V → Pulse K} {U : Type} [Fintype U] [DecidableEq U] {e : U → V}
   {x₀ y₀ : Matrix V V K × Matrix V V K}
   {l₀ : List (Current.Entry V K)} {fast : Bool} {J : Finset V}
variable [DecidableEq K]

variable {p₀ : Engine V K}


theorem widen (s : Stays C H) (d : C ⊆ E) : Stays E H := by
  refine ⟨?_,fun _ u => s.2 (fun x => u (d x))⟩
  intro i j y
  by_cases q : j ∈ C
  · exact iff_of_true (d ((s.1 y).mpr q)) (d q)
  have h : i = j := by
    by_contra z
    exact y ((s.2 q i).trans (Matrix.one_apply_ne z))
  rw [h]

theorem stays_list (s : Shear.ListOK C r) : Stays C (Ridge.action false r) := by
  induction r with
  | nil => exact stays_one
  | cons o r ih =>
    exact (stays_act (s _ (.head _))).mul (ih fun e v => s _ (.tail _ v))

def batch (v : Axis V) (C : Finset V) (p : Matrix V V K → Pulse (Matrix V V K))
    (X : Ink V K) := paint v C (channel v C p) X

theorem batch_ok {p : Matrix V V K → Pulse (Matrix V V K)}
    (s : Stays C H) (d : v.len ≤ M^2) (u : 1 ≤ M) (l : C.Nonempty)
    (t : ∀ A, (p A).Ensures (fun B => Bᵀ = Aᵀ*H) k) (X : Ink V K) :
    (batch v C p X).Ensures (fun Y => Y = move H X) (4*k+14000*M^2*C.card) := by
  have h := paint_bound (C:=C) d u (k+2+3000*M^2*C.card)
  have a := one_le_pow₀ (n:=2) u
  have b := Nat.le_mul_of_pos_right (M^2) (card_pos.mpr l)
  exact (paint_ok (channel_ok s d u l t) _ X).mono
    (by linarith only [h,a,b])

def settle (T : MM.Seed) (v : Axis V) (C : Finset V) (M a : ℕ)
    (q : V → ℤ) (l : List (Current.Entry V K)) (X : Ink V K) :=
  batch v C (Current.run T v v C M a (M^2) true q l) X

theorem settle_ok (F : Current.Layout T K v v E M a (M^2) β R)
    (q : Current.Line true M a D E C x J y l₀ z) (d : l₀.length ≤ R*M)
    (s : Stays E (Current.applyAll l₀)) (X : Ink V K) :
    (settle T v E M a y.q l₀ X).Ensures (fun Y => Y = move (Current.applyAll l₀) X)
      (10*Current.stepFee β R (M^2*a+z)) := by
  have d₀ : E.Nonempty := card_pos.mp (F.size.symm ▸ F.fixed)
  have r := batch_ok s F.base F.shape.side d₀ (Current.run_ok F q d) X
  refine r.mono ?_
  rw [F.size,Current.fund,min_eq_left F.shape.back]
  have p := Nat.mul_le_mul_right (M^2*a) F.multiplier
  have j := Nat.mul_le_mul_left (Current.price β R * M^2) F.fixed
  unfold Current.stepFee
  linarith only [p,j,Nat.zero_le (M^2*a),Nat.zero_le (Current.price β R*z)]


end
end FastLDMI.Atlas
