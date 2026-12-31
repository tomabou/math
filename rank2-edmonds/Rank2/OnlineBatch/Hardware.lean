import Rank2.OnlineBatch.Single
import Rank2.Large.TrialBound

/-! One set of fixed finite multiplication recipes, a dimensioned
bordered test and a three-chart alignment implement every trial.
Indexing of the row chunks and consecutive batches uses only the
supplied dimensions and arithmetic on their ordinals. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
set_option maxRecDepth 8192
namespace Rank2.Online.Batch
open Large Listing Polynomial
variable {d m r G k c : ℕ} {R Z : ℕ[X]} {u : Trial.Hardware d m r G R Z}
    {I J C : Type} [Fintype I] [Address I] [Listing I] [Numbered I]
    [Fintype J] [Address J] [Listing J] [Fintype C] [Address C] [Listing C]

def rowsAt (h : Fintype.card I ≤ r^3201) : I ↪ Fin (r^321) × Keys.Short r :=
  let e : Fin (r^321) × Keys.Short r ≃ Fin (r^321*(r^2560*r^320)) :=
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv
  let f : Fin (Fintype.card I) ↪ Fin (r^321*(r^2560*r^320)) :=
    ⟨fun i => ⟨i.val, i.isLt.trans_le (by rw [← pow_add,← pow_add]; exact h)⟩,
      fun _ _ h => Fin.ext (congrArg (Fin.val : Fin (r^321*(r^2560*r^320)) → ℕ) h)⟩
  (Numbered.ordinal I).toEmbedding.trans (f.trans e.symm.toEmbedding)

@[macro_inline] def inlineScheme {D z : ℕ} (hm : Ordinal.Square r) (he : Ordinal.Eliminate r D)
    (hr : 13 ≤ r) (hk : k ≤ 4096) (hz : 9*k ≤ 4*z) :
    SchemeEC (Scheme.ofOrdinal hm he hr hk hz) :=
  ⟨r^k,fun {_ _ _} _ _ _ _ _ _ => rfl,fun {_ _} _ _ _ _ => rfl,
   fun {_ _ _} _ _ _ _ _ _ => product_price Ordinal.block (r^k),
   fun {_ _} _ _ _ _ => inverse_price Ordinal.block (r^k)⟩

structure HardwareEC (u : Trial.Hardware d m r G R Z) (k : ℕ) where
  check : TestEC u.tester k
  align : AlignEC u.merge

@[macro_inline] def HardwareEC.install (e : HardwareEC u k) (h : Trial.Layout m r I J C)
    (hk : fee I+fee J+30 ≤ k) : ProgramEC (u.program h) k where
  levels :=
    { test := e.check
      compact := inlineScheme u.square u.eliminate u.enough (k:=17) (z:=39)
        (by decide) (by decide)
      product := Ordinal.mul Ordinal.short (r^3201) (by
        change 8+3+(3+(fee I+3+1)+1)+1 ≤ k;omega)
      unit := fun i => .inr (.inr i)
      index := rfl }
  steps := r^2432
  steps_eq := rfl
  keys := Keys.make u.size
  keys_eq := rfl
  chunks := rowsAt (u.terminal h.rows)
  chunks_eq := rfl
  blocks := consecutive (pow_pos u.one _) (by rw [← pow_add]; exact u.size)
  full := inlineScheme u.square u.eliminate u.enough (k:=3201) (z:=7203)
    (by decide) (by decide)
  block := inlineScheme u.square u.eliminate u.enough (k:=2478) (z:=5576)
    (by decide) (by decide)
  align := e.align
  left := Ordinal.mul Ordinal.short (r^3201) (by change 8+fee I+3+1 ≤ k;omega)
  right := Ordinal.mul Ordinal.short (r^3201) (by change 8+fee J+3+1 ≤ k;omega)
  rows := h.rows
  positive := by rw [Keys.size];exact pow_pos u.one _
  nonempty := by rw [Fintype.card_fin];exact pow_pos u.one _
  repetitions := r^320
  repetitions_eq := rfl

end Rank2.Online.Batch
