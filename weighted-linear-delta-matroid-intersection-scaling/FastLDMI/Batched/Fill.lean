import FastLDMI.Batched.Parts

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Batched
open Shear Pulse
noncomputable section
variable {V K W α β : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype W] [DecidableEq W]
  {C D : Finset V} {i : W} {j : V} {x y : Matrix W V K} {q : Matrix V W K}
  {l : List α} {a n d k t m b : ℕ} {v : Axis V} {w : Axis W}
  {g : Rack.Guide V} {T : MM.Seed} {L : List (Term V W K)} {r : List W}
open Redo
variable {R : Fin m → W} {Y : Fin k → Term V W K}

structure Kernel (T : MM.Seed) (K : Type) [Field K] (a d b : ℕ) : Prop where
  dim : 0 < d
  small : d ≤ a
  ok : ∀ {m k : ℕ}, m ≤ a → k ≤ d → ∀ (X : MM.Mat K m k) (Y : MM.Mat K k a),
    (T.run a X Y).value = MM.product X Y ∧ (T.run a X Y).cost ≤ b*a^2

def front (R : Fin m → W) (Y : Fin k → Term V W K) :=
  fill (slots m) (slots k) fun i j => do
    let a ← read R i
    let z ← read Y j
    let g ← fst z
    read g a

def rear (g : Rack.Guide V) (Y : Fin k → Term V W K) :=
  fill (slots k) (slots g.len) fun i j => do
    let z ← read Y i
    let f ← snd z
    let b ← read g.keys j
    read f b

theorem front_val (R : Fin m → W) (Y : Fin k → Term V W K) (i : Fin m) (j : Fin k) :
    (front R Y).val i j = (Y j).1 (R i) := rfl

theorem rear_val (g : Rack.Guide V) (Y : Fin k → Term V W K) (i : Fin k) (j : Fin g.len) :
    (rear g Y).val i j = (Y i).2 (g.keys j) := rfl

theorem front_le (R : Fin m → W) (Y : Fin k → Term V W K) :
    (front R Y).time ≤ 6+m*(8+k*18) := by
  refine (fill_time _ _ (n:=14) ?_).trans (by simp)
  exact fun _ _ => le_rfl

theorem rear_le (g : Rack.Guide V) (Y : Fin k → Term V W K) :
    (rear g Y).time ≤ 6+k*(8+g.len*18) := by
  refine (fill_time _ _ (n:=14) ?_).trans (by simp)
  exact fun _ _ => le_rfl

theorem sum_get {β : Type} [AddCommMonoid β] (l : List α) (f : α → β) :
    (l.map f).sum = ∑ i, f (l.get i) := by
  rw [← List.sum_ofFn]
  conv_lhs => rw [← List.ofFn_get l,List.map_ofFn]
  rfl

theorem effects_at (L : List (Term V W K)) (i : W) (j : V) :
    effects L i j = ∑ k, (L.get k).1 i * (L.get k).2 j := by
  rw [effects,sum_get,Matrix.sum_apply]
  rfl


end
end FastLDMI.Batched
