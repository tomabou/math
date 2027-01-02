import NR15.Firth.Seal
import NR15.Root.HiPress
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Pier

open NR53 NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart
open NR53.Substitute.Pool NR15.Flag NR15.Tier NR15.Tier.Market NR15.Cedar Finset
open NR15.Root.High NR15.Flag.Aux.Epoch
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Digit.Stage F} {s y : Digit.Frame F} {u : Ordinary.Answer}
  {b m n h k N M D G H Q g j c : ℕ} {o : Root.Output} {grid : Grid F}
  {a₀ : Body F} {r p : ℕ} {J K : Selection p} {S T : Selection r}


theorem shifted_count (a : Mat F r p) (h : Completed a J S) (e : Completed a K T)
    (d : T ⊆ S) :
    2*#(J ∆ K) + #(S \ T) ≤ 4*#(J ∆ K) := by
  have l : K ⊆ J ∪ (J ∆ K) := by
    intro i v
    by_cases c : i ∈ J
    · exact mem_union_left _ c
    exact mem_union_right _ (mem_symmDiff.mpr (.inr ⟨v,c⟩))
  have s := (card_le_card l).trans (card_union_le _ _)
  rw [card_sdiff_of_subset d]
  have := h.2
  have := e.2
  omega

theorem completed (e : Digit.Stored t.array.matrix t.charge (t.read s) s) :
    Completed t.array.matrix (t.read s).chosen (t.read s).live := by
  obtain ⟨_,_,_,_,_,g,_⟩ := e.full.shared
  exact (Contact.holds g).1.basis

theorem count (a : Crest.Marked t s) (q : Root.Correct t s g o) :
    Press.changed t s (Crest.answer t s o) ≤ 4*#(Crest.changed t o) := by
  have w := a.permitted q
  have v := shifted_count t.array.matrix (completed a.stored) (completed (t:=t) w.stored)
    w.changes.sub
  exact v.trans_eq (congrArg (fun k => 4 * Finset.card k) q.spent)

theorem positive (e : Digit.Stored t.array.matrix t.charge (t.read s) s) :
    0 < Digit.height s := by
  obtain ⟨n,τ,C,q,v,g,_,w⟩ := e.full.shared
  obtain ⟨n',_,_,_,_,_,_,_,_,_,_,k⟩ := e.full.ready
  have a := e.sides
  have y : 0 < (t.read s).chosen.card ∨ 0 < (t.read s).live.card := by
    have l : 2*(t.read s).chosen.card + (t.read s).live.card = t.rows := (completed e).2
    have := t.bounds
    omega
  have b (i : Fin n) (u : leafBits n s.1.2.2.1.2.1 i = true) : 0 < Digit.height s :=
    Nat.zero_lt_of_lt ((Cedar.bits i v.filed w).mp u)
  rcases y with j|j
  · obtain ⟨i,h⟩ := Finset.card_pos.mp j
    have z := (a i).mpr h
    rw [g.names.tip i] at z
    exact b _ z
  obtain ⟨i,h⟩ := Finset.card_pos.mp j
  have z := k.length.symm.trans v.filed.length
  subst n'
  exact b _ ((Restart.colors k v.filed e.full.sparse w).1 ⟨i,h⟩)


end NR15.Pier
