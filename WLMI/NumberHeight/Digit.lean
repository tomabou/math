import WLMI.NumberHeight.Layers
import WLMI.NumberHeight.Stride

/-! # Each digit pass uses only the current stride and the fixed shape -/
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace WLMI.ThreadBits.Indexing
open History Height Design Design.Power Model
open Twin (Value Instruction tree Link)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
  {N P R a b d h i j k l m n r u t : ℕ}
  {x y : V} {p q z : Twin.Tree}
set_option linter.unusedSectionVars false
variable {H M S : ℕ}

def block (H M : ℕ) (a x : V) : V := .prod (.nat H) (.prod (.nat M) (.prod a x))

theorem one_step (L : Laws C) (hn : 0 < N) (hp : 0 < P) (d R : ℕ)
    (hh : H ≤ 2^k) (hm : M ≤ 2^k) (hs : S ≤ 2^k)
    (A : Book K N) (x z y : V) (ha : ∀ i j l, C.small k (C.code (A i j l))) :
    C.safe k (tree (stepCode (K:=K) hn hp R d).program)
      (.prod (block H M (album C A) x) (.prod z (.prod (.nat S) y))) := by
  apply C.pair
  · apply timesRight L (C.free rfl) rfl
    threadOut C
    exact hh
  apply C.seq
  · apply C.pair (C.free rfl)
    apply C.pair (C.free rfl)
    apply C.pair _ (C.free rfl)
    refine timesRight L ?_ rfl ?_
    · apply C.seq (C.free rfl)
      threadOut C
      exact power L d hh
    · threadOut C
      exact hm
  simp only [Build.limit,mulC,powC,block]
  threadOut C
  rw [value_power,C.out_atom (o:=.nmul) rfl]
  exact chain_safe L hn hp H (H^d*M) R hs A y ha

theorem step_out (C : Machine K) (hn : 0 < N) (hp : 0 < P) (d R H M S : ℕ)
    (A : Book K N) (x z y : V) :
    ∃ w, C.out (tree (stepCode (K:=K) hn hp R d).program)
      (.prod (block H M (album C A) x) (.prod z (.prod (.nat S) y))) =
        .prod (.nat (S*H)) w := by
  simp only [stepCode,Build.limit,mulC,block]
  threadOut C
  rw [C.out_atom (o:=.nmul) rfl]
  exact ⟨_,rfl⟩

end WLMI.ThreadBits.Indexing
