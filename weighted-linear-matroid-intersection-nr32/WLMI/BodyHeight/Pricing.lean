import WLMI.BodyHeight.Engine
import WLMI.Weights.TiersStep

/-! # The actual plan and price-bookkeeping routines at the recursion boundary -/
noncomputable section
namespace WLMI.BodyHeight
open History Twin WeightBits WLMI.Flag
variable {w : Fin n → ℚ} {u d m q t l k J : ℕ} {K : Type} [Field K] [DecidableEq K]

theorem opening_plan {F : Tiers.Sharp} {M : MM.Shapes} {S : MM.Square} {r V W : ℕ}
    (h : Tiers.Pool F M S q J r V W) (D k : ℕ) :
    Tame w u 6 (tree (planInput (l:=l) (h.ff (K:=K)) D k).program) := by
  apply Tame.pair
  · exact plain_tame rfl
  · apply Tame.seq
    · exact plain_tame rfl
    · exact concrete_search (K:=K) h.positive h.logarithm h.base.2.2 D J (k+1)

theorem prepare_fit (hn : 0 < q) (hb : k ≤ 2*q) (hj : q+q+q ≤ 2^J) (hp : 0 < J) :
    Tame w u 6 (tree (prepCode (l:=l) (fitter (K:=K) hn hb hj hp)).program) := by
  apply Tame.seq
  · apply Tame.pair
    · exact plain_tame rfl
    · apply Tame.seq _ (fit (K:=K) hn hb hj hp)
      exact plain_tame rfl
  · exact plain_tame rfl

theorem test_support (j : ℕ) :
    Tame w u 1 (tree (testCode (K:=K) (n:=q) (l:=l) j).program) := by
  apply Tame.seq
  · apply Tame.pair
    · exact plain_tame rfl
    · exact (power_factor (K:=K) (X:=Message K q l) j).tame
  · exact plain_tame rfl

theorem life_price (e b : ℕ) :
    Tame w u 1 (tree (lifeCode (K:=K) (n:=q) e b).program) := by
  apply Tame.pair
  · exact plain_tame rfl
  · apply Tame.pair
    · exact plain_tame rfl
    · apply Tame.pair
      · apply Tame.seq _ (lift_price (K:=K) e)
        exact plain_tame rfl
      · apply Tame.seq _ (lift_price (K:=K) b)
        exact plain_tame rfl

theorem record_price (P : Flag.Policy) :
    Tame w u 1 (tree (recordForCode (K:=K) (n:=q) (l:=l) P).program) := by
  apply Tame.seq _ (life_price (K:=K) (q:=q) P.error P.margin)
  exact plain_tame rfl

theorem continue_prices (P : Flag.Policy) (t : ℕ) :
    Tame w u 1 (tree (againCode (K:=K) (n:=q) (l:=l) P t).program) := by
  apply Tame.seq
  · exact plain_tame rfl
  · apply Tame.seq
    · apply Tame.pair
      · exact plain_tame rfl
      · apply Tame.pair
        · apply Tame.seq _ (record_price (K:=K) (q:=q) (l:=l) P)
          exact plain_tame rfl
        · apply Tame.seq _ (record_price (K:=K) (q:=q) (l:=l) P)
          exact plain_tame rfl
    · exact plain_tame rfl

theorem digit_entry (k : ℕ) :
    Tame w u 1 (tree (digitInput (K:=K) (n:=q) k).program) := by
  apply Tame.seq
  · exact plain_tame rfl
  · apply Tame.pair
    · apply (power_factor (K:=K) (X:=Flag.Send K q) k).knownL
      · exact plain_tame rfl
      · exact .inl rfl
    · exact plain_tame rfl

variable {T : Flag.Glass K q t}

theorem support (h : Tame w u d (tree T.program)) :
    Tame w u d (tree (Flag.supportCode T).program) := by
  apply Tame.seq
  · apply Tame.pair
    · apply Tame.seq _ h
      exact plain_tame rfl
    · exact plain_tame rfl
  · exact plain_tame rfl

theorem graft_price (h : Tame w u d (tree T.program)) :
    Tame w u d (tree (Flag.graftCode T).program) := by
  iterate 3
    apply Tame.pair
    · exact plain_tame rfl
  apply Tame.seq
  · iterate 6
      apply Tame.pair
      · exact plain_tame rfl
    apply Tame.seq _ (support h)
    exact plain_tame rfl
  · exact plain_tame rfl

theorem undo_prices (h : Tame w u d (tree T.program)) :
    Tame w u d (tree (Flag.undoCode T).program) := by
  apply Tame.seq _ (graft_price h)
  apply Tame.pair
  · exact plain_tame rfl
  · apply Tame.seq _ (graft_price h)
    exact plain_tame rfl

theorem final_prices (P : Flag.Policy) (h : Tame w u d (tree T.program)) (hd : 1 ≤ d) :
    Tame w u d (tree (Flag.lastCodeD (l:=l) P T).program) := by
  apply Tame.seq
  · apply Tame.seq _ (graft_price h)
    apply Tame.pair
    · apply Tame.seq _ ((record_price (K:=K) (q:=q) (l:=l) P).mono hd)
      exact plain_tame rfl
    · exact plain_tame rfl
  · exact plain_tame rfl

end WLMI.BodyHeight
