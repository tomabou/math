import TinyGrid

/-!
Correctness of a round of the small-support search.

First try the short scalar list, then look for a missing directed edge
on at most three other blocks. For just one successful exposure, use
a line through its witness to preserve the activity and existing edges.
Each preservation test involves at most five blocks.
-/
open RankTwo.Interaction
set_option autoImplicit false
noncomputable section
namespace SymbolicRank
variable {I F : Type} [Field F] {q n : ℕ}

/-- Use only the first n grid points, even when more have been supplied. -/
def subgrid (g : Fin q → F) (h : n ≤ q) : Fin n → F := g ∘ Fin.castLE h

omit [Field F] in
theorem subgrid_inj {g : Fin q → F} (ig : Function.Injective g) (h : n ≤ q) :
    Function.Injective (subgrid g h) :=
  ig.comp (fun _ _ e => Fin.ext (congrArg (fun x : Fin q => x.val) e))

namespace Net
variable [DecidableEq I]

/-- One preservation test. The old network is known to be active. -/
def keepPair (p : Net I F) (x : I → F) (i j : I) :=
  p.OK x ∧ (p.move x).In i ∧ (p.move x).Out i ∧ (p.H i j ≠ 0 → (p.move x).H i j ≠ 0)

def lineWin (p : Net I F) (i j : I) (x : I → F) :=
  p.EdgeTest i j x ∧ ∀ a : I × I, p.keepPair x a.1 a.2

structure Advance (p : Net I F) (A : List I) (x : I → F) : Prop where
  on : On (support A) x
  ok : p.OK x
  zero : p.h x = 0
  active : (p.move x).Active
  drop : missing A (p.move x).E < missing A p.E

/-- The algorithm stores the cumulative shift and recomputes the translated
network from the original input. This bounds the height at every round. -/
structure Centre (p : Net I F) (A : List I) (z : I → F) (r : ℕ) : Prop where
  on : On (support A) z
  ok : p.OK z
  zero : p.h z = 0
  active : (p.move z).Active
  remaining : missing A (p.move z).E ≤ r

variable {p : Net I F} {A : List I} {x z : I → F} {r : ℕ}

theorem Centre.add (cz : p.Centre A z (r+1)) (step : (p.move z).Advance A x) :
    p.Centre A (z+x) r := by
  refine ⟨cz.on.add step.on,(OK_move cz.ok _).mp step.ok,?_,?_,?_⟩
  · rw [h_move cz.ok step.ok,cz.zero,step.zero,zero_add]
  · rw [move_move cz.ok step.ok]
    exact step.active
  · rw [move_move cz.ok step.ok]
    exact Nat.le_of_lt_succ (step.drop.trans_le cz.remaining)

theorem Centre.next {p : Net I F} {A : List I} {z x : I → F} {r : ℕ}
    (cz : p.Centre A z r) (a : (p.move z).Advance A x) :
    0 < r ∧ p.Centre A (z+x) (r-1) := by
  cases r with
  | zero => exact (Nat.not_lt_zero _ (a.drop.trans_le cz.remaining)).elim
  | succ n => exact ⟨Nat.succ_pos _,cz.add a⟩

theorem Centre.negative (cz : p.Centre A z r) (h : ¬ (p.move z).N (support A)) :
    ¬ p.N (support A) := by
  rintro ⟨x,hx,ox,nx⟩
  have e : z + (x-z) = x := by abel
  have ok := (OK_move cz.ok (x-z)).mpr (e.symm ▸ ox)
  refine h ⟨_,hx.sub cz.on,ok,?_⟩
  have s := h_move cz.ok ok
  rw [e,cz.zero,zero_add] at s
  rwa [← s]

theorem Centre.positive (cz : p.Centre A z r)
    (h : On (support A) x ∧ (p.move z).ScalarTest x) :
    On (support A) (z+x) ∧ p.ScalarTest (z+x) := by
  refine ⟨cz.on.add h.1,(OK_move cz.ok _).mp h.2.1,?_⟩
  rw [h_move cz.ok h.2.1,cz.zero,zero_add]
  exact h.2.2

variable [Fintype I]

theorem Centre.initial (nd : A.Nodup) (act : p.Active) {N : ℕ} (hn : Fintype.card I ≤ N) :
    p.Centre A 0 (N^2) := by
  refine ⟨On.zero _,p.OK_zero,p.h_zero,by simpa using act,?_⟩
  have le := nd.length_le_card.trans hn
  rw [sq]
  exact (missingBound A _).trans (Nat.mul_le_mul le ((Nat.sub_le _ _).trans le))

theorem cut_keepPair {T : I → Prop} [Fintype (Subtype T)] (p : Net I F)
    (on : On T x) (i j : Subtype T) :
    p.keepPair x i.val j.val ↔ (p.cut T).keepPair (fun k => x k.val) i j := by
  unfold keepPair In Out
  rw [← p.cut_OK on]
  exact and_congr_right fun ok => by rw [← cut_move on ok,cut_H,cut_H,cut_b,cut_row]

end Net
end SymbolicRank
