import NR15.Handoff.Twin
import NR15.Height.Ready
import NR15.Tier.YaChain
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Spur
open NR53 NR53.Repair Matrix Finset NR15.Handoff NR15.Height NR15.Filtered
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d u v : ℕ}
  {i j : Fin n} {A B K W G : Matrix (Fin n) (Fin n) F}
  {Y X : Grid F} {V : ℕ → Grid F} {L : ℕ → Matrix (Fin n) (Fin n) F} {e : Bool}



def drive (e : Bool) (W : Matrix (Fin n) (Fin n) F) := if e then W else W⁻¹
def series {T : Type} [Monoid T] (L : ℕ → T) := chain L (fun _ => True)

theorem series_step {T : Type} [Monoid T] (L : ℕ → T) (k : ℕ) :
    series L (k+1) = series L k * L k := taken trivial

theorem driven (h : Table a b K (V 0))
    (f : ∀ t < l, ∀ K : Matrix (Fin n) (Fin n) F, Table a b K (V t) →
      Table a b (drive e (L (Height.pos e l t)) * K) (V (t+1))) :
    Table a b (drive e (series L l) * K) (V l) := by
  cases e
  · suffices g : ∀ k ≤ l, Table a b ((series L k)⁻¹ * K) (V k) from g l le_rfl
    intro k b₀
    induction k with
    | zero =>
      simpa [series] using h
    | succ k ih =>
      rw [series_step,Matrix.mul_inv_rev,Matrix.mul_assoc]
      exact f k b₀ _ (ih (Nat.le_of_succ_le b₀))
  suffices g : ∀ k ≤ l, ∀ J : Matrix (Fin n) (Fin n) F, Table a b J (V (l-k)) →
      Table a b (series L k * J) (V l) from
    g l le_rfl K (by rwa [Nat.sub_self])
  intro k b₀
  induction k with
  | zero =>
    intro J q
    rw [show series L 0 = 1 from rfl,Matrix.one_mul]
    exact q
  | succ k ih =>
    intro J q
    have p := f (l-(k+1)) (by omega) J q
    rw [show Height.pos true l (l-(k+1)) = k from
      (by change l-(l-(k+1)+1) = k;omega),show l-(k+1)+1 = l-k by omega] at p
    rw [series_step,Matrix.mul_assoc]
    exact ih (Nat.le_of_succ_le b₀) _ p

def repeatMotion (e : Bool) (l : ℕ) (f : ℕ → Grid F → Grid F) (X : Grid F) :=
  scan X (fun t => f (Height.pos e l t)) l

theorem repeat_correct {f : ℕ → Grid F → Grid F}
    (h : Table a b K X)
    (v : ∀ t < l, ∀ (K : Matrix (Fin n) (Fin n) F) Y, Table a b K Y →
      Table a b (drive e (L t) * K) (f t Y)) :
    Table a b (drive e (series L l) * K) (repeatMotion e l f X) := by
  exact driven (V:=scan X fun t => f (Height.pos e l t)) h
    fun _ b _ w => v _ (Height.pos_lt _ b) _ _ w

end NR15.Spur

