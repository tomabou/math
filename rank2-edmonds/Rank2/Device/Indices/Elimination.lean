import Rank2.Device.Indices.Product
import Rank2.Device.Indices.Schedule
import Rank2.UniformElim.Execute

/-!
Integer ranks in the recursive inverse engine. Splitting the rows adds
one bit, and the two splits in each square doubling therefore add two.
This controls even matrix inputs outside the correctness conditions.
-/
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace Rank2.Device.Indices.Array
open UniformMM UniformMM.Emission UniformElim
variable {A B C D : UniformMM.Shape} {n h w : ℕ}

theorem Flat.call {f : Emit (.pair A B) D} {x : Emit C A} {y : Emit C B}
    (k : Flat f) (hx : Flat x) (hy : Flat y) :
    Flat (UniformElim.call f x y) := (hx.pair hy).seq k

theorem after_grid {z : Emit A (Grid h w)} (hz : Flat z)
    (p : Emit (Grid h w) B) (b : ℕ) :
    budget (z.seq p).tape b = max b (budget p.tape 0) := by
  change max (budget z.tape b) (budget p.tape 0) = _
  rw [hz b]

theorem before_flat {z : Emit B C} (p : Emit A B) (hz : Flat z) (b : ℕ) :
    budget (p.seq z).tape b = budget p.tape b := by
  change max (budget p.tape b) (budget z.tape (retain B (budget p.tape b))) = _
  rw [hz]
  exact max_eq_left (retain_le ..)

namespace Gauss

theorem first : Flat (top (h:=h) (w:=w)) :=
  cells fun _ _ => ident.get _ _

theorem last : Flat (bottom (h:=h) (w:=w)) :=
  cells fun _ _ => (ident.get _ _).charge _

theorem difference : Flat (diff (h:=h) (w:=w)) :=
  cells fun _ _ => (left.get _ _).op (right.get _ _) .sub

theorem concatenate : Flat (cat (h:=h) (w:=w)) := by
  unfold cat
  refine cells fun i u => ?_
  unfold catAt
  split
  · exact (left.get _ _).charge _
  exact (right.get _ _).charge _

theorem transpose : Flat (tr (h:=h) (w:=w)) :=
  cells fun _ _ => ident.get _ _

variable (C₀ : Config) (n h w : ℕ)

theorem residual_ok : Flat (residual (kit C₀ n h w)) := by
  dsimp only [UniformElim.residual,kit]
  exact difference.call (left.seq last)
    ((multiplied _ _ _ _ _).call
      ((multiplied _ _ _ _ _).call (left.seq last) (right.seq right))
      (left.seq first))

theorem merged : Flat (merge (kit C₀ n h w)) := by
  let orig := (fst : Emit (Two h w) _).seq fst
  let a := orig.seq top
  let b := orig.seq bottom
  let p := (fst : Emit (Two h w) _).seq (snd.seq snd)
  let q := (snd : Emit (Two h w) _).seq snd
  let z := UniformElim.call diff q (UniformElim.call (kit C₀ n h w).ji p
    (UniformElim.call (kit C₀ n h w).ij a q))
  have hp : Flat p := left.seq (right.seq right)
  have hq : Flat q := right.seq right
  have ha : Flat a := (left.seq left).seq first
  have hb : Flat b := (left.seq left).seq last
  have hz : Flat z := difference.call hq
    ((multiplied _ _ _ _ _).call hp ((multiplied _ _ _ _ _).call ha hq))
  exact concatenate.call
    (difference.call hp ((multiplied _ _ _ _ _).call hz
      ((multiplied _ _ _ _ _).call hb hp))) hz

theorem combined (b : ℕ) :
    budget (combine (kit C₀ n h w)).tape b = b+1 := by
  let p : Emit (Two h w) .index := fst.seq (snd.seq fst)
  let q : Emit (Two h w) .index := snd.seq fst
  have hp : Flat p := left.seq (right.seq left)
  have hq : Flat q := right.seq left
  change max (max (budget p.tape b) (budget q.tape b) + 1)
    (budget (merge (kit C₀ n h w)).tape b) = _
  rw [hp b,hq b,merged,max_self,max_eq_left (Nat.le_succ _)]

theorem split_budget (p : UniformElim.Solve h w) (b : ℕ) :
    budget (UniformElim.split (kit C₀ n h w) p).tape b =
      max b (budget p.tape 0)+1 := by
  let k := kit C₀ n h w
  change budget (combine k).tape (budget ((residual k).seq p).tape
    (budget (top.seq p).tape b)) = _
  unfold k
  rw [combined,after_grid (residual_ok C₀ n h w),after_grid first]
  omega

theorem flipped (p : UniformElim.Solve h w) (b : ℕ) :
    budget (UniformElim.flip p).tape b = max b (budget p.tape 0) := by
  unfold UniformElim.flip
  exact (before_flat _ (left.pair (right.seq transpose)) b).trans
    (after_grid transpose _ _)

theorem tower (t : ℕ) :
    budget (UniformElim.tower C₀ t).prog.tape 0 = 2*t+1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [UniformElim.tower,UniformElim.next,Emission.charge]
    rw [split_budget,flipped,split_budget,ih]
    omega

theorem resized (e : UniformElim.Engine) :
    budget (UniformElim.resize h w e).tape 0 = budget e.prog.tape 0 := by
  unfold UniformElim.resize
  rw [before_flat _ (left.pair (right.seq (ident.resize _ _))),
    after_grid (ident.resize _ _),Nat.zero_max]

theorem built :
    budget (UniformElim.build C₀ n h w).tape 0 ≤ 2*n.size+1 := by
  unfold UniformElim.build
  dsimp only [Emission.charge]
  rw [resized,tower]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (clock_bound (by decide) _)) _

end Gauss

/-- The bound on vector accesses uses only input dimensions and the
returned work count, including the charge for compilation. -/
theorem eliminate {K : Type} [Field K] [DecidableEq K] (C : Config) (n : ℕ)
    (f : K → ℕ) (X : Array2 K h w) :
    Checked f (max h (max w (UniformElim.run C n f X).work)) (2*n.size+1)
      (UniformElim.build C n h w).tape X := by
  let d := max h (max w (UniformElim.run C n f X).work)
  have h₁ : h ≤ d := le_max_left ..
  have h₂ : w ≤ d := (le_max_left ..).trans (le_max_right ..)
  have hh : (UniformElim.build C n h w).work ≤ d :=
    (Nat.le_add_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  exact (emitted f _ (live_array X h₁ h₂) hh).mono (Gauss.built C n h w)

end Rank2.Device.Indices.Array
