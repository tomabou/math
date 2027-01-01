import FastLDMI.Crossing.Mask

open Finset Matrix LDMI Sum
open scoped Matrix
namespace FastLDMI.Crossing
open Numeric.Entry Numeric.Entry.Cone Arbor Unroll
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {k : ℕ}
  {P : Input V K} {U Z : Finset V} {s : Fin k → Event V K}
  {a b : Fin k} {i j x y : V} {n : Fin (k+1)}

open Polar
def change (s : Fin k → Event V K) (a : Fin k) := fan (s a).hub (s a).row

def source (s : Fin k → Event V K) (p : Index k V) (u : Site k V) :=
  if time u = p.1.castSucc then change s p.1 p.2 (label u) else 0

@[simp] theorem source_site (a : Fin k) (n : Fin (k+1)) :
    source s (a,i) (site n j) =
      if n = a.castSucc then change s a i j else 0 := by simp [source]

theorem source_ne {u : Site k V} (d : source s (a,i) u ≠ 0) :
    ∃ j, u = site a.castSucc j ∧ change s a i j ≠ 0 := by
  rw [source] at d
  split at d
  next e => exact ⟨_,(site_at u).symm.trans (by rw [e]),d⟩
  contradiction

open scoped Classical

theorem source_tri (s : Fin k → Event V K) (A : Finset (Fin k)) :
    Triangular (maskedRow s A (source s)) := by
  refine ⟨fun p => p.1.val,?_⟩
  rintro ⟨a,i⟩ ⟨b,j⟩ d
  rw [maskedRow,source] at d
  split at d
  · split at d
    next f =>
      have m : b.succ = a.castSucc := f
      change b.val < a.val
      have z : b.val+1 = a.val := congrArg Fin.val m
      omega
    contradiction
  contradiction

theorem change_ne (d : change s a i j ≠ 0) :
    i = j ∨ i = (s a).hub ∧ (s a).row j ≠ 0 := by
  by_cases y : i = (s a).hub
  · right; exact ⟨y,by simpa only [change,fan,y,updateRow_self] using d⟩
  left
  by_contra t
  apply d
  rw [change,fan,updateRow_ne y,one_apply,if_neg t]

variable (w : Path P U s)

theorem post (d : change s a i j ≠ 0) : (w.x (a.val+1)).m i = (w.x (a.val+1)).m j := by
  rcases change_ne d with rfl|⟨rfl,u⟩
  · rfl
  exact w.together (w.step a).hub ((w.step a).mask u)

def shift (n : ℕ) := w.L n * (w.L 0)⁻¹

theorem first (p : Alt P.mat) : shift w 0 = 1 :=
  mul_nonsing_inv _ ((w.valid 0).unit p)

theorem next (a : Fin k) :
    shift w (a.val+1) = change s a * shift w a.val := by
  rw [shift,shift,(w.step a).matrix,Matrix.mul_assoc]; rfl

theorem block (n : ℕ) (l : n ≤ k) : Polar.LocalTo (w.x n).m (shift w n) :=
  (w.valid n).block.mul (fun _ _ h => w.later ((w.valid 0).block.inv h) (Nat.zero_le _) l)

theorem track (d : (w.x n.val).m x = (w.x n.val).m i) (a : Fin k) :
    high n x ∈ side s a ↔ n ≤ a.succ ∧ i ∈ (s a).scope := by
  rw [high_side]
  refine and_congr_right fun h => ?_
  rw [(w.step a).scope,(w.step a).scope,w.later d (show n.val ≤ a.val+1 from h) (by omega)]

end
end FastLDMI.Crossing
