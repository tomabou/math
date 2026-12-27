import WLMI.ThreadBits.EpochStep

/-! # Plain search indices and the real and Boolean caches -/
noncomputable section
namespace WLMI.ThreadBits.EpochChecks
open WLMI.History WLMI.Height WLMI.Panel WLMI.Epoch WLMI.Model
open WLMI.PivotBits (Joint)
open WLMI.PivotBits.Wide
open WLMI.PivotBits.TraceCheck (plain cat fork)
open WLMI.Twin (tree Value Link world)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n d k b τ l j m r a h b₀ j₀ M χ : ℕ} {J : Bands.Rack K n h}
    {E : Engine J d k l b₀ j₀ M χ τ} {α : Weave.Good K l} {w : Base K n d}

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

structure Balanced (J : Bands.Rack K n h) : Prop where
  row : Buffers.Plain J.row
  col : Buffers.Plain J.col
  forest : TotalTrees.Plain J.tree

theorem balanced (hn : 0 < n) (hh : n+n ≤ 2^h) :
    Balanced (@Bands.rack K _ n h _ hn hn hh) :=
  ⟨Buffers.balanced _ _ _,Buffers.balanced _ _ _,TotalTrees.balanced _ _ _⟩

theorem Balanced.check (hJ : Balanced J) (d k l : ℕ) :
    plain (tree (Bands.checkCode J (d:=d) (k:=k) (l:=l)).program) :=
  cat rfl (Trees.plain_sum rfl (cat rfl hJ.row.peek) (cat rfl hJ.col.peek))

theorem Balanced.edit (hJ : Balanced J) (d k l : ℕ) :
    plain (tree (Bands.zapCode J (d:=d) (k:=k) (l:=l)).program) := by
  have hm : plain (tree (Bands.markCode J).program) :=
    Trees.plain_sum rfl (fork (cat rfl hJ.row.change) rfl) (fork rfl (cat rfl hJ.col.change))
  have he : plain (tree (Bands.eraseCode J (d:=d) (k:=k) (l:=l)).program) :=
    fork rfl (fork (Trees.plain_sum rfl rfl (cat rfl (hJ.forest.erase l _))) (cat rfl hm))
  exact fork rfl (fork rfl (cat rfl he))

theorem bisect {X : Type} {P : X → Fin n → Bool}
    {p : Build K (fun z : X × Fin n => P z.1 z.2) a} (hp : plain (tree p.program)) (h : ℕ) :
    plain (tree (Bisect.code (F:=P) p h).program) := by
  have jump (i : ℕ) : plain (tree (Bisect.jumpCode (F:=P) p i).program) :=
    fork rfl (Trees.plain_branch (cat rfl (SparseChecks.plain_opt rfl rfl (cat rfl hp))) rfl rfl)
  have search (i : ℕ) : plain (tree (Bisect.searchCode (F:=P) p i).program) := by
    induction i with
    | zero => rfl
    | succ i ih => exact cat (jump i) ih
  exact cat rfl (search _)

theorem limits (n h lo w : ℕ) :
    plain (tree (Bands.limitsCode (K:=K) (n:=n) h lo w).program) :=
  fork (bisect rfl _) (bisect rfl _)

theorem layout (n : ℕ) (hk : 0 < k) (hh : k ≤ 2^h) :
    plain (tree (Bands.layoutCode (K:=K) (n:=n) hk hh).program) := by
  apply cat (fork rfl (cat rfl (SparseChecks.arrange rfl _))) (fork rfl _)
  change plain (Twin.Tree.table _ _) = true
  rw [plain]
  exact bisect rfl _

end WLMI.ThreadBits.EpochChecks
end
