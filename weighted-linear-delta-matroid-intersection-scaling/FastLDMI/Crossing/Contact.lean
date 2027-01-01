import FastLDMI.Crossing.Path
import FastLDMI.Canopy.Read

open Finset Matrix LDMI Sum
open scoped Matrix
namespace FastLDMI.Crossing
open Numeric.Entry Numeric.Entry.Cone Arbor Unroll
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {k : ℕ}
  {P : Input V K} {U Z : Finset V} {s : Fin k → Event V K}
  {a b : Fin k} {i j x y : V} {n : Fin (k+1)}

open Harvest
variable (w : Path P U s) {A : Finset (Fin k)}

def localMat (n : Fin (k+1)) (i j : V) :=
  if atTime w i j = n then transformed w n.val i j else 0

def C (x y : Site k V) :=
  if time x = time y then localMat w (time x) (label x) (label y) else 0

theorem on_stage (n t : Fin (k+1)) (i j : V) :
    C w (site n i) (site t j) = if n = t then localMat w n i j else 0 := by
  simp [C]

theorem C_alt (p : Alt P.mat) : Alt (C w) := by
  constructor
  · intro z
    simp [C,localMat,(alt_transform w p _).diag]
  intro x y
  rw [C,C]
  by_cases g : time x = time y
  · rw [g,if_pos rfl,if_pos rfl,localMat,localMat,show atTime w (label y) (label x) =
        atTime w (label x) (label y) from symmetric ..]
    split
    · exact (alt_transform w p _).skew _ _
    exact neg_zero.symm
  rw [if_neg g,if_neg (Ne.symm g),neg_zero]

theorem mask_contact (m : atTime w x y = n)
    (r : shift w n x i ≠ 0) (t : shift w n y j ≠ 0) (e : linked s A (inr i) (inr j)) :
    linked s A (site n x) (inr i) := by
  have b := block w n.val (Nat.le_of_lt_succ n.isLt)
  apply linked_iff.mpr
  intro a p
  change high n x ∈ side s a ↔ leaf i ∈ side s a
  rw [track w (b r),leaf_side]
  refine ⟨And.right,fun u => ⟨?_,u⟩⟩
  have v : j ∈ (s a).scope := ((eq_link ..).mp e _ (mem_image_of_mem _ p)).mp u
  have g := agree_meet w m (b r) (b t)
  by_contra! z
  have c := (before_iff w n i j).mp g.ge
  have f := w.later (w.together u v) z.le (Nat.le_of_lt_succ n.isLt)
  exact (show n ≠ 0 from (lt_of_le_of_lt (Fin.zero_le _) z).ne') (c.resolve_right (not_not.mpr f))

open scoped Classical
def term (n : Fin (k+1)) (i j x y : V) :=
  shift w n x i * (transformed w n x y * shift w n y j)

def contribution (A : Finset (Fin k)) (i j : V) (x y : Site k V) :=
  coord w A i x * (maskedC s A (C w) x y * coord w A j y)

theorem local_sum (n : Fin (k+1)) (i j x y : V) :
    contribution w A i j (site n x) (site n y) =
      if linked s A (inr i) (inr j) ∧ atTime w x y = n then term w n i j x y else 0 := by
  rw [contribution,coord_site,coord_site,cutC,on_stage,if_pos rfl,localMat,term]
  by_cases g : atTime w x y = n
  · rw [if_pos g]
    by_cases e : linked s A (inr i) (inr j)
    · rw [if_pos (And.intro e g)]
      by_cases r : shift w n x i = 0
      · simp [r]
      by_cases t : shift w n y j = 0
      · simp [t]
      have a := mask_contact w g r t e
      have b := mask_contact w (show atTime w y x = n from (symmetric ..).trans g) t r
        (A := A) (symm e)
      have u : linked s A (site n x) (site n y) := trans (trans a e) (symm b)
      rw [if_pos a,if_pos b,if_pos u]
    rw [if_neg (show ¬ (linked s A (inr i) (inr j) ∧ atTime w x y = n) from fun d => e d.1)]
    split_ifs <;> try simp
    rename_i r k t
    exact (e (trans (symm r) (trans k t))).elim
  simp [g]

end
end FastLDMI.Crossing
