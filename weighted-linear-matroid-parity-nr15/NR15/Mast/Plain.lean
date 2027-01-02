import NR15.Contact.Space
import NR53.InitLabPeriodBroadCap
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Mast

open NR53 NR53.Skew NR53.Skew.Hubs NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold Matrix Finset NR15.Flag
open NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart NR53.Phase
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m r p h : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {w : Fin p → ℤ} {L : Prices r h}
  {a : Layout p S n} {τ : Reprice.Task (Ordinary.Name p S) m}
  {C B : Matrix (Fin n) (Fin n) F} {s : Fin n → Bool} {i j : Fin n}
  {Z : ℕ → Fin n → F} {π : Aux.Table F} {I : Type*} {δ : ℝ}
  {e : Fin m ↪ Fin n} {c : Mem F} {v : Addr} {l u : Ordinary.Answer}
  {z : Depot F} {x : Tableau F} {d : ℕ} {d₀ : Packing.IndexStack F}
open NR53.Branched.Reduce NR53.Branched.Reduce.Peel NR53.Branched.Rescan.Period
variable {κ : Replace.Packet F} {xs ys : List (Slip F (Fin n))}

def Plain (xs : List (Slip F (Fin n))) := ∀ t ∈ xs, ¬ Tiny t.domain

namespace Plain

theorem compact (u : Plain xs) : Plain (Spin.Fold.fold xs) := by
  induction xs with
  | nil => exact u
  | cons a xs ih =>
    have k := u a (List.mem_cons_self ..)
    have l := ih (fun b h => u b (List.mem_cons_of_mem _ h))
    rw [Spin.Fold.fold]
    generalize Spin.Fold.fold xs = ys at l ⊢
    cases ys with
    | nil => simp [Plain,Spin.Fold.insert,k] at *
    | cons b ys =>
      rw [Spin.Fold.insert]
      split
      · intro m hm
        rcases List.mem_cons.mp hm with rfl|h
        · exact l b (List.mem_cons_self ..)
        exact l m (List.mem_cons_of_mem _ h)
      intro m hm
      rcases List.mem_cons.mp hm with rfl|h
      · exact k
      exact l _ h

theorem empty (u : Plain xs) : twos xs = [] := by
  simpa [twos,tiny,List.filter_eq_nil_iff,Plain] using u

theorem clear (u : Plain xs) : broad xs = xs := by
  exact List.filter_eq_self.mpr fun a b => by simp [tiny,u a b]

theorem stable (u : Plain xs) (b : Reduce.Stack n κ xs)
    (z : Flip.Encodes x.1 C s) :
    readable n (Reduce.Peel.clean n x κ).1 = readable n x := by
  have t : Partners id (twos (Spin.Fold.fold xs)) := by rw [u.compact.empty];simp [Partners]
  have l := Reduce.stack b.2 b.1
  have m := Reduce.Peel.gather (π:=fun i => x.2 i.val) l t (p₀:=x.2) (fun _ => rfl)
  have q : pairsAt id C (totalMix id (twos (Spin.Fold.fold xs))) = C := by
    rw [u.compact.empty]
    ext i j
    simp [pairsAt,totalMix,termTwo]
  have o := m.2.1.result z q z.alt (fun _ => rfl)
  exact (same_board (x:=(Reduce.Peel.clean n x κ).1) o).trans (same_board z).symm

end Plain


end NR15.Mast
