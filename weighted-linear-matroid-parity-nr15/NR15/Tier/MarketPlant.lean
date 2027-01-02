import NR15.Tier.MarketCount
/-! Single-write scatter with a default for unused addresses. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Market
open NR53
variable {F X Y : Type} [Field F] [DecidableEq F]
variable (z : Y) (n : ℕ) (flag : ℕ → Bool) (addr : ℕ → ℕ) (v : ℕ → Y)

def plant : Mem Y :=
  scan (fun _ => z) (fun i m => if flag i then store m (addr i) (v i) else m) n

theorem plant_at (j : ℕ) (w : Y)
    (hit : ∃ i < n, flag i = true ∧ addr i = j)
    (ok : ∀ i < n, flag i = true → addr i = j → v i = w) :
    plant z n flag addr v j = w := by
  induction n with
  | zero => simp at hit
  | succ n ih =>
    let m := plant z n flag addr v
    change (if flag n then store m (addr n) (v n) else m) j = _
    by_cases h : flag n = true ∧ addr n = j
    · rw [ite_eq_left h.1,h.2,store_same]
      exact ok _ (Nat.lt_succ_self _) h.1 h.2
    have b : m j = w := by
      refine ih ?_ (fun i e => ok _ (Nat.lt_succ_of_lt e))
      obtain ⟨i,e,l,k⟩ := hit
      exact ⟨i,lt_of_le_of_ne (Nat.le_of_lt_succ e) (fun t => h (t ▸ And.intro l k)),l,k⟩
    split
    next y => exact (store_other _ _ (Ne.symm fun e => h ⟨y,e⟩)).trans b
    exact b

theorem plant_miss (j : ℕ) (avoid : ∀ i < n, flag i = true → addr i ≠ j) :
    plant z n flag addr v j = z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let m := plant z n flag addr v
    change (if flag n then store m (addr n) (v n) else m) j = _
    have b : m j = z := ih fun i e => avoid _ (Nat.lt_succ_of_lt e)
    split
    next y => exact (store_other _ _ (avoid _ (Nat.lt_succ_self _) y).symm).trans b
    exact b

theorem pay_plant {I : Type*} {z : X → Y} {n : X → ℕ} {a : X × ℕ → ℕ}
    {f : X × ℕ → Bool} {v : X × ℕ → Y}
    (hz : Fixed F z) (hn : Fixed F n) (hf : Fixed F f) (ha : Fixed F a) (hv : Fixed F v)
    (x : I → X) {T : I → ℝ} (b : Budget T) (l : ∀ i, (n (x i):ℝ) ≤ T i) :
    Paid F x (fun i => plant (z (x i)) (n (x i)) (fun j => f (x i,j))
      (fun j => a (x i,j)) (fun j => v (x i,j))) T := by
  let y := Fixed.var (F:=F) (X:=(X × ℕ) × Mem Y)
  exact hn.payScan hz.empty ((y.fst.seq hf).branch
    (y.snd.put (y.fst.seq ha) (y.fst.seq hv)) y.snd) x b l

end NR15.Tier.Market
