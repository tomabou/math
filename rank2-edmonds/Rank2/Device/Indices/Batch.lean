import Rank2.Device.Indices.Clamped
import Rank2.Device.Indices.Schedule
import Rank2.Large.CoordRank
import Rank2.Large.KeyDirectory
import Rank2.OnlineBatch.Keyed
import Rank2.OnlineBatch.Hardware

/-! Label widths in the two-key directory, the local rank computation
and the fixed-exponent batch layout. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
set_option maxRecDepth 8192
namespace Rank2.Device.Indices
open Online Online.Address Large

variable {K I : Type} {r m n e l Q : ℕ}

/-- This includes the 3201st power in `rowsAt` and every power
used for `inlineScheme`. Its exponent guard is 4096. -/
theorem batch_power (hr : r = (Online.Batch.scale Q m).val) (he : e ≤ 4096) :
    (r^e).size ≤ 4096*(max Q.size (m.size+1)+1)+1 :=
  (pow_size _ _).trans (Nat.add_le_add_right
    (Nat.mul_le_mul he ((congrArg Nat.size hr).le.trans (batch_scale _ _))) _)

theorem short_span (r : ℕ) : span (Keys.Short r) = r^2880 :=
  ((Dense.fin _).mul (Dense.fin _)).trans (Keys.size r)

theorem short_pair (r : ℕ) :
    (span (Keys.Short r × Keys.Short r)).size ≤ 5760*r.size+1 := by
  change (span (Keys.Short r) * span (Keys.Short r)).size ≤ _
  rw [short_span,← pow_add]
  exact pow_size _ _

theorem directory {t : Keys.Short r × Keys.Short r → ℕ}
    {k : Keys (Fin m) (Keys.Short r) l} (ht : k.Ready t)
    (p : Keys.Short r × Keys.Short r) :
    let n := Fintype.card (Keys.Short r)*2
    let y := readClamped n 0 (t p)
    (key p).size ≤ 5760*r.size+1 ∧
    (t p).size ≤ m.size ∧ y.val.1.size ≤ m.size ∧ y.work.size ≤ 2880*r.size+10 := by
  intro n y
  have h : (t p).size ≤ m.size :=
    Nat.size_le_size ((ht.1 p).trans_eq (Fintype.card_fin m))
  refine ⟨(key_size _).trans (short_pair r),h,(clamped n 0 _).1.trans
    (max_le (Nat.zero_le _) h), (clamped n 0 _).2.2.1.trans ?_⟩
  unfold n
  rw [Keys.size]
  have hh := mul_size (r^2880) 2
  rw [show (2:ℕ).size = 2 from rfl] at hh
  have := pow_size r 2880
  omega

theorem rows [Fintype I] [Numbered I] (h : Fintype.card I ≤ r^3201) (i : I) :
    let x := Online.Batch.rowsAt h i
    (key x).size ≤ 3201*r.size+1 ∧
    x.1.val.size ≤ 321*r.size+1 ∧ (key x.2).size ≤ 2880*r.size+1 := by
  intro x
  refine ⟨(key_size _).trans ?_,(Nat.size_le_size x.1.isLt.le).trans (pow_size _ _),
    (key_size _).trans ?_⟩
  · change (span (Keys.Short r) * r^321).size ≤ _
    rw [short_span,← pow_add]
    exact pow_size _ _
  rw [short_span]
  exact pow_size _ _

theorem keyed_span (G : Finset (Fin m)) (n : ℕ) (hn : n = G.card) :
    (@span _ (keyed n hn)).size ≤ m.size := by
  rw [keyed_eq]
  exact Nat.size_le_size (G.card_le_univ.trans_eq (Fintype.card_fin m))

/-- The large numerical threshold in `CompactIndex.rankOne` is only
in the reference Flow. The physical read uses at most one more bit
than the input predecessor count. -/
theorem local_rank [Field K] [DecidableEq K] {A : Wire}
    (G : Finset (Fin m)) (i : G) (h : K → ℕ) (u : A K) :
    let x := ((CompactIndex.predecessors G i).run h u).val
    x.size ≤ m.size ∧ (readClamped G.card 0 x).val.1.size ≤ m.size ∧
    (readClamped G.card 0 x).work.size ≤ m.size+7 ∧
    ∀ t, let v := (capOnes (x-0) t).val
         (v+v+1).size ≤ m.size+1 := by
  intro x
  have hg := G.card_le_univ.trans_eq (Fintype.card_fin m)
  have hx : x.size ≤ m.size := Nat.size_le_size
    ((CompactIndex.predecessors_ok i h u).1.le.trans
      ((CompactIndex.slot G i).isLt.le.trans hg))
  exact ⟨hx,(clamped G.card 0 x).1.trans (max_le (Nat.zero_le _) hx),
    (clamped G.card 0 x).2.2.1.trans (Nat.add_le_add_right (Nat.size_le_size hg) _),
    fun t => (cap_size x 0 t).2.trans (Nat.add_le_add_right hx _)⟩

end Rank2.Device.Indices
