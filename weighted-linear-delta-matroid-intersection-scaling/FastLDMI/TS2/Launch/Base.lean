import FastLDMI.TS2.Current.Spool

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Launch

open Recursive Activation Gauge Current
variable {m : ℕ} {K : Type} [Field K]
    {L M R : Matrix (Space m) (Space m) K} {B G Q : PairTable m K}
    {S : Chart (Nodes m) (Fin m) K} {α g : Labels m → K} {d : Axis (Space m)}
    {x y z : Store (Space m) K} {l u : ℤ}

open Numeric.Entry.Code (width)

def main (m : ℕ) : Space m := inl ⟨0,by unfold width rows;omega⟩
def side (m : ℕ) : Space m := inl ⟨1,by unfold width rows;omega⟩

theorem distinct (m : ℕ) : main m ≠ side m :=
  fun e => (by decide : (0:ℕ) ≠ 1) (congrArg Fin.val (Sum.inl.inj e))

def cut (M : Matrix (Space m) (Space m) K) : Matrix (Space m) (Space m) K :=
  Matrix.of fun i j => if mate i = i ∨ mate j = j then 0 else M i j

theorem cut_alt (a : Alt M) : Alt (cut M) := by
  constructor
  · intro i; simp [cut,a.diag]
  intro i j
  simp [cut,a.skew i j,or_comm (a:=mate i = i)]
  split <;> simp_all

def quiet (S : Chart (Nodes m) (Fin m) K) := replace (plant S) (cut S.mat)

theorem erased (f : Arbor.Forest (plant S) All x L) (a : Alt S.mat)
    (w : Activation.norm x.q ≤ l) :
    Arbor.Forest (quiet S) All (expose x (clean (plant S) x.q l) (cut x.B)) L := by
  have r : ∀ i j, (plant S).mate i ≠ i → (plant S).mate j ≠ j →
      cut S.mat i j = (plant S).mat i j :=
    fun i j p q => if_neg (not_or.mpr ⟨p,q⟩)
  have h := beginAt f (cut_alt a) r w
  have v : Refresh (plant S) (cut S.mat) x.q x.q := ⟨cut_alt a,r,fun _ _ => rfl⟩
  have b : exterior x.m L (cut S.mat) = cut x.B := by
    ext i j
    change _ = if mate i = i ∨ mate j = j then 0 else x.B i j
    split
    · rename_i h₀
      rcases h₀ with e|e
      · exact idle h e (fun k => if_pos (Or.inl e)) _
      have k : Alt (exterior x.m L (cut S.mat)) :=
        h.toSurface.skew (Span.all _) (cut_alt a)
      rw [k.skew]
      exact (congrArg Neg.neg (idle h e (fun _ => if_pos (Or.inl e)) i)).trans neg_zero
    rename_i e
    exact v.rows f (not_or.mp e).1 (not_or.mp e).2
  rwa [b] at h

end Launch

end
end FastLDMI.TS2
