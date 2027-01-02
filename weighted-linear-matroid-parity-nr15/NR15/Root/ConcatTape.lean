import NR15.Root.WritePaid

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Partition
open NR53 NR15.Run Finset NR15.Root.Flag NR15.Root.Flag.M1
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module

variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {K : Matrix I I F} {h : I → I} {e : I → ℕ} {χ : I → Bool} {p : I → ℤ}
    {S T U V B : Finset I} {v : Seed F} {f : I → F} {l t u : Stack} {L M : List (Section I F)}
    {i j k : I} {m n : ℕ} {A C : Inventory F} {q : Mem Bool} {D : Mem F}

def concat (A C : Inventory F) : Inventory F :=
  (A.1+C.1,scan A.2 (fun j r => store r (A.1+j) (C.2 j)) C.1)

theorem concat_old (A C : Inventory F) (r : n < A.1) :
    (concat A C).2 n = A.2 n := by
  dsimp only [concat]
  generalize C.1 = m
  induction m with
  | zero => rfl
  | succ m ih => rw [scan,store_other _ _ (show n ≠ A.1 + m by omega)]; exact ih

theorem concat_new (A C : Inventory F) (r : n < C.1) :
    (concat A C).2 (A.1+n) = C.2 n := by
  dsimp only [concat]
  generalize C.1 = m at *
  induction m with
  | zero => omega
  | succ m ih =>
    rw [scan]
    by_cases h : n = m
    · rw [h,store_same]
    rw [store_other _ _ (by omega : A.1+n ≠ A.1+m)]
    exact ih (by omega)

theorem concatenate (x : Print e L A) (y : Print e M C) : Print e (L++M) (concat A C) := by
  refine ⟨by dsimp [concat]; rw [x.1,y.1,List.length_append],?_⟩
  intro n m
  by_cases b : n < L.length
  · rw [List.getElem_append_left b,concat_old _ _ (b.trans_eq x.1.symm)]
    exact x.2 _ b
  rw [List.getElem_append_right (by omega : L.length ≤ n)]
  have r := x.1
  have z : n - L.length < M.length := by rw [List.length_append] at m; omega
  rw [show (concat A C).2 n = C.2 (n-L.length) from
    (congrArg (concat A C).2 (by omega : n = A.1+(n-L.length))).trans
      (concat_new _ _ (z.trans_eq y.1.symm))]
  exact y.2 _ z

theorem quick_concat : Quick F (fun x : Inventory F × Inventory F => x.2.1)
    (fun x => concat x.1 x.2) :=
  (Quick.fixed _ (by circuit)).pair <| payScan (by circuit) (by circuit)
    (show Fixed F (fun z : ((Inventory F × Inventory F) × ℕ) × Mem (Label F) =>
      store z.2 (z.1.1.1.1+z.1.2) (z.1.1.2.2 z.1.2)) by circuit)
    (Quick.unit _) (fun _ => by simp)

theorem Listed.concat
    (x : Listed K h e χ p n T L U A) (y : Listed K h e χ p n U M V C) :
    Listed K h e χ p n T (L++M) V (Partition.concat A C) :=
  ⟨x.order.append y.order,concatenate x.coded y.coded,x.tint.append y.tint,x.strict.append y.strict⟩

end NR15.Root.Partition
