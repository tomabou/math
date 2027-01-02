import NR15.Tier.BlockCount
import NR15.Tier.StampCost

/-! Running the threshold test. Costs include compaction of the
unequal blocks and reading every bit of every inspected block. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Compare
open NR53 NR15.Tier.Stream

variable {I : Type*} {F : Type} [Field F] [DecidableEq F]

abbrev PartArg := (Grid Bool × ℕ) × (ℕ × ℕ) × ℕ
abbrev Pair := (Grid Bool × Grid ℕ) × (ℕ × ℕ) × ℕ × ℕ

theorem paid_part (a : I → Grid Bool) (b i j l : I → ℕ) (pos : ∀ u, 0 < b u) :
    Paid F (fun u => ((a u,b u),(i u,j u),l u))
      (fun u => part (a u) (b u) (i u) (j u) (l u)) (fun u => b u) := by
  exact paid_scan Fixed.left.snd (Fixed.num 0)
    (show Fixed F (fun z : (PartArg × ℕ) × ℕ =>
      z.2 + item z.1.1.1.1 z.1.1.2.1.1 z.1.1.2.1.2
        (z.1.1.2.2*z.1.1.1.2+z.1.2)) by circuit)
    _ (Budget.of_nat pos) (fun _ => le_rfl)

theorem paid_blocks (A : I → Grid ℕ) (b i j : I → ℕ) (pos : ∀ u, 0 < b u) :
    Paid F (fun u => ((A u,b u),i u,j u))
      (fun u => blocks (A u) (b u) (i u) (j u)) (fun u => b u) := by
  let h := Budget.of_nat pos
  have a := Fixed.payTab Fixed.left.snd (.bit false)
    (show Fixed F (fun z : ((Grid ℕ × ℕ) × ℕ × ℕ) × ℕ =>
      decide (z.1.1.1 z.2 z.1.2.1 ≠ z.1.1.1 z.2 z.1.2.2)) by circuit)
    (fun u => ((A u,b u),i u,j u)) h (fun _ => le_rfl)
  exact (a.pair Paid.input.fst.snd).seq (paid_index _ _ h (fun _ => le_rfl))

def capTime (b t : ℕ) : ℝ := ((t:ℝ)+1)*b

theorem line (b t : ℕ) : (b:ℝ) ≤ capTime b t :=
  le_mul_of_one_le_left (by positivity) (by simp)

theorem paid_cap (a : I → Grid Bool) (A : I → Grid ℕ) (b i j t : I → ℕ)
    (pos : ∀ u, 0 < b u) :
    Paid F (fun u => ((a u,A u),(b u,i u),j u,t u))
      (fun u => capped (a u) (A u) (b u) (i u) (j u) (t u))
      (fun u => capTime (b u) (t u)) := by
  let x := fun u => ((a u,A u),(b u,i u),j u,t u)
  let T := fun u => capTime (b u) (t u)
  have h : Budget T := fun u => (Budget.of_nat pos u).trans (line _ _)
  let p := Paid.input (F := F) (a := x) (T := T)
  let w := fun u => blocks (A u) (b u) (i u) (j u)
  have m : Paid F x w T := by
    apply ((p.fst.snd.pair p.snd.fst.fst).pair (p.snd.fst.snd.pair p.snd.snd.fst)).seq
    exact (paid_blocks A b i j pos).mono (fun _ => line _ _)
  let n := fun u => min (w u).1 (t u)
  let s := fun u => value (a u) (b u) (i u) (j u) (w u)
  have count : Paid F (fun u => (x u,w u)) n T :=
    (show Fixed F (fun z : Pair × Index => min z.2.1 z.1.2.2.2) by circuit).paid _ h
  have work : Paid F (fun u => (x u,w u)) (fun u => s u (n u)) T := by
    apply Paid.loop (s := s) h (Budget.of_nat pos) 1 _ count ((Fixed.num 0).paid _ h)
    · let y := fun v : Tick n => (((x v.1,w v.1),v.2.val),s v.1 v.2.val)
      let U := fun v : Tick n => (b v.1:ℝ)
      let r := Paid.input (F := F) (a := y) (T := U)
      have u : Budget U := fun v => Budget.of_nat pos v.1
      have g : Fixed F (fun z : ((Pair × Index) × ℕ) × ℕ =>
          ((z.1.1.1.1.1,z.1.1.1.2.1.1),(z.1.1.1.2.1.2,z.1.1.1.2.2.1),z.1.1.2.2.1 z.1.2)) :=
        by circuit
      have e := (g.paid y u).seq (paid_part _ _ _ _ _ (fun v => pos v.1))
      exact (r.snd.pair e).thenFixed (Fixed.left.inc Fixed.right) u
    · intro u
      simp only [Nat.cast_one,one_mul,T,capTime]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (min_le_right _ _)).trans
        (le_add_of_nonneg_right zero_le_one)) (by positivity)
  have v := (p.pair m).seq work
  exact ((m.fst.pair p.snd.snd.snd).pair v).thenFixed
    (show Fixed F (fun z : (ℕ × ℕ) × ℕ => if z.1.1 ≤ z.1.2 then z.2 else z.1.2+1)
      by circuit) h

end NR15.Tier.Compare
