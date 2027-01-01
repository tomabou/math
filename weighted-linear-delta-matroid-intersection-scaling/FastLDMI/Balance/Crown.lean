import FastLDMI.Balance.Parts

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Balance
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

open Crest Pulse
variable {v : Axis V} {w : Axis W} {Z : Matrix V W K} {ρ : List (Event V K)}
open Rise
variable {T : MM.Seed} {R β c y₀ u₀ v₀ : ℕ} {J : Finset V}
    {Z₀ : Matrix V W K} {fast : Bool}

variable {e₀ : Current.Entry V K} {l₀ l₁ l₂ : List (Current.Entry V K)} {x₀ : Store V K}
    {U : Type} [DecidableEq U] [Fintype U] {e : U → V} {Y₀ Y₁ : Matrix V V K}
    {g₀ : V → K} {f' : V → K}
variable {S : V → Answer V K} {Y₂ : V → Matrix V V K} {F : V → Store V K}

open Meter
variable {p₀ : V} {w₀ : Answer V K} {X : V → Twig V K} {Y₃ : V → Matrix V V K}


theorem lift (w : Branch P (inside C) h q L l f x.toBed B) :
    Lift C x (crown h q l f x) l := fun _ _ _ _ => crown_joint w _ _

theorem reaches (w : Branch P (inside C) h q L l f x.toBed B)
    (t : M < C.card) (g : i ∈ C) :
    above M C (crown h q l f x) i = above M C x i + l :=
  rank_lift (Nat.succ_pos _) t w.positive (lift w) g

theorem below (w : Branch P (inside C) h q L l f x.toBed B)
    (t : M < C.card) (p : Cap M C (crown h q l f x) n) : Cap M C x n := by
  intro i g
  exact (le_add_of_nonneg_right w.positive.le).trans ((reaches w t g).symm.le.trans (p i g))

theorem stacked (C : Finset V) (h : V) (q : V → ℤ) (l : ℤ)
    (f : V → K) (x : Store V K) (i : V) :
    stack C (crown h q l f x) i = snap (stamp C h l f x.toBed) :: stack C x i := by
  have v : part C (fun _ => h) h = C := by ext j;simp
  change visit i (part C (fun _ => h) h) h (.fork l f x.toBed x.nodes) = _
  rw [v,visit];rfl

theorem stacks_le (M : ℕ) (D C : Finset V) (h : V) (q : V → ℤ) (l : ℤ)
    (f : V → K) (x : Store V K) (i : V) :
    coin M D C x i ≤ coin M D C (crown h q l f x) i := by
  rw [coin,coin,stacked,List.tail_cons]
  exact debt_tail _

theorem lower_shift (s : C.card ≤ M) (x y : Store V K) :
    Shift C (top M C x) (top M C y) 0 := by
  intro i g j _
  rw [top_joint M y g,rank_too_large (Nat.lt_succ_of_le s),add_zero]
  exact (min_le_right ..).trans (joint_nonneg ..)

theorem raised_shift (w : Children n P Q C x B S Y₂)
    (d : Branch P (inside C) h q L l f x.toBed B) (s : M < C.card)
    (g : ∀ z ∈ sons C x.m, Shift (part C x.m z)
      (top M (part C x.m z) (old x z)) (top M (part C x.m z) (S z).out) 0)
    (p : Shift C (Small.start C x S) y l) :
    Shift C (top M C (crown h q l f x)) (top M C y) 0 := by
  have t := (after w).shift (before w.old.toSurface) g
  intro i a j b
  rw [(lift d).top d.positive.le s i a j b,add_zero]
  exact (p.top M d.positive.le _ a _ b).trans
    (add_le_add_left (by simpa only [add_zero] using t _ a _ b) _)


end
end FastLDMI.Balance
