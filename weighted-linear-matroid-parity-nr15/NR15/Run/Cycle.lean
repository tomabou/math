import NR15.Run.Ledger

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Run
open NR53
variable {F X Y Z : Type} [Field F] [DecidableEq F] {I : Type*}
  {x x' : X} {y : Y} {z : Z} {c d b t : ℝ} {k n : ℕ}


namespace Flow
variable {S : Type} {B i j a m : ℕ}
  {xs ys zs ws : List X} {buf arr : Mem X}
  {s u v : S} {z : X}


open Pipe
variable {p : Motion S X} {r : Work S X} {K A ρ : ℝ}
  {l L w : List (Mem X)} {seat : Seat S X} {δ : ℝ}

/-- Each batch reads a prefix of at most B tokens and writes B.
The logical tape may finish in the middle. All later computation
in this batch must still be paid and leave a safe state. -/
structure Safe (p : Motion S X) (r : Work S X) (ok : S → Prop)
    (n B : ℕ) (K ρ : ℝ) : Prop where
  pos : 0 < B
  base : (B:ℝ) ≤ K
  fee : 0 ≤ ρ
  run : ∀ {s buf xs ys v}, ok s → Tape p s xs ys v → ys.length ≤ B →
    Shows buf xs → ∃ (u : S) (c : ℕ) (out : Mem X) (t : ℝ),
      r ((B,s),buf) (u,c,out) t ∧ ok u ∧ xs.length ≤ c ∧ c ≤ B ∧ (n = 0 → c = 0) ∧
      (B:ℝ) ≤ t ∧ t ≤ K + (B - (c:ℝ))*ρ ∧ Shows out ys ∧
      (ys.length = B → u = v ∧ c = xs.length)

variable {ok : S → Prop}

def reserve (B : ℕ) (ρ : ℝ) := 2 * (B:ℝ) * ρ

theorem Safe.available (f : Safe p r ok n B K ρ) (h : i ≤ 2*B) :
    i * ρ ≤ reserve B ρ := by
  unfold reserve
  apply mul_le_mul_of_nonneg_right _ f.fee
  exact_mod_cast h

theorem Safe.process (f : Safe p r ok n B K ρ) (o : ok s)
    (g : Tape p s xs ys v)
    (e : Match B l buf i xs) (a : xs.length ≤ i + l.length*B)
    (room : B ≤ i ∨ n = 0 ∧ i = 0 ∧ l = []) :
    ∃ (u : S) (c : ℕ) (out : Mem X) (t : ℝ) (v' : S),
      r ((B,s),buf) (u,c,out) t ∧ ok u ∧ c ≤ B ∧ c ≤ i ∧
      (B:ℝ) ≤ t ∧ t ≤ K + (B - (c:ℝ))*ρ ∧ Shows out (ys.take B) ∧
      Tape p u (xs.drop c) (ys.drop B) v' ∧
      Match B l (tail buf i c) (i-c) (xs.drop c) ∧
      (xs.drop c).length ≤ i-c+l.length*B := by
  obtain ⟨j,k,h,b,q⟩ := g.take B
  have w : (ys.take B).length ≤ B := by simp
  have ji : j ≤ i := by
    rcases room with r|⟨_,i₀,rfl⟩
    · have t := b.length
      rw [List.length_take,min_eq_left h] at t
      omega
    simp only [List.length_nil,zero_mul] at a
    omega
  obtain ⟨u,c,y,t,y₀,u₀,c₂,c₀,c₁,t₀,t₁,l₀,j₀⟩ := f.run o b w (e.head ji)
  have ci : c ≤ i := room.elim (fun w => c₀.trans w) (fun r => (c₁ r.1).trans_le (Nat.zero_le _))
  have g' : ∃ v', Tape p u (xs.drop c) (ys.drop B) v' := by
    by_cases hB : B ≤ ys.length
    · obtain ⟨rfl,hc⟩ := j₀ (by simp [hB])
      rw [List.length_take,min_eq_left h] at hc
      exact ⟨_,hc.symm ▸ q⟩
    rw [List.drop_eq_nil_of_le (by omega : ys.length ≤ B)] at q ⊢
    have z := q.length
    rw [List.length_drop,List.length_nil] at z
    rw [List.length_take,min_eq_left h] at c₂
    rw [List.drop_eq_nil_of_le (by omega : xs.length ≤ c)]
    exact ⟨_,.done _⟩
  obtain ⟨v',k⟩ := g'
  refine ⟨_,_,_,_,_,y₀,u₀,c₀,ci,t₀,t₁,l₀,k,e.skip ci a,?_⟩
  rw [List.length_drop]
  omega

end Flow

end NR15.Run
