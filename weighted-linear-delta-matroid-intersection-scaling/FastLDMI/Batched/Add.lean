import FastLDMI.Batched.Rows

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
variable {M : MM.Mat K m g.len}

def batches (T : MM.Seed) (g : Rack.Guide V) (w : Axis W) (u : List (List (Term V W K)))
    (x : Matrix W V K) := roll u ref x (rowPass T g w)

theorem batches_val (a : Rack.Lists g C) (h : Kernel T K C.card d b)
    (w : Axis W) {u : List (List (Term V W K))} (q : ∀ L ∈ u, L.length ≤ d)
    (x : Matrix W V K) (i : W) (k : j ∈ C) :
    (batches T g w u x).val i j = x i j + effects u.flatten i j := by
  induction u with
  | nil => simp [batches,roll]
  | cons l u ih =>
    change (rowPass T g w l (batches T g w u x).val).val i j = _
    rw [rowPass_val a h w (q l (.head _)) _ i k,ih (fun _ g => q _ (.tail _ g)),
      List.flatten_cons]
    simp only [effects,List.map_append,List.sum_append,add_apply]
    abel

def accumulate (T : MM.Seed) (v : Axis V) (w : Axis W) (C : Finset V)
    (d : ℕ) (L : List (Term V W K)) (x : Matrix W V K) := do
  let g ← Rack.build v C
  let r ← chunks d L
  batches T g w r x

theorem accumulate_val (h : Kernel T K C.card d b)
    (v : Axis V) (w : Axis W) (L : List (Term V W K))
    (x : Matrix W V K) (i : W) (k : j ∈ C) :
    (accumulate T v w C d L x).val i j = x i j + effects L i j := by
  have y := groups L h.dim
  rw [accumulate,bind_val,bind_val,batches_val (Rack.lists ..) h w y.bound _ i k,y.flat]

theorem bill {a n t v l b : ℕ} (c : a ≤ n) (p : 1 ≤ a) (m : v ≤ n) (q : l ≤ a) :
    64*(v+1)+1+(25+50*l+1+(3+t*(7+(1500+4*b)*n*a))) ≤
      (2000+4*b)*(t+1)*n*a := by
  have u := Nat.le_mul_of_pos_right n p
  have x : 1 ≤ n*a := by omega
  nlinarith [Nat.mul_le_mul_left t x,Nat.zero_le (b*n*a)]

theorem accumulate_le (h : Kernel T K C.card d b)
    (c : C.card ≤ n) (p : w.len ≤ 3*n) (q : v.len ≤ n)
    (r : L.length ≤ C.card) (x : Matrix W V K) :
    (accumulate T v w C d L x).time ≤
      (2000+4*b)*((chunks d L).val.length+1)*n*C.card := by
  have y := groups L h.dim
  rw [accumulate,bind_time,bind_time,batches]
  apply le_trans _ (bill c (h.dim.trans_le h.small) q r)
  exact Nat.add_le_add (Nat.add_le_add_right (Rack.build_le ..) _)
    (Nat.add_le_add (Nat.add_le_add_right (chunks_le ..) _)
      (roll_on _ _ _ (fun i k => rowPass_le (Rack.lists ..) h c p (y.bound i k))))


end
end FastLDMI.Batched
