import Rank2.Online.Skip
import Rank2.OnlineBatch.Augment

/-! Zero-height residual matrices. An online run can skip even a long
list if each individual transition is a zero-cost identity. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing Residual Cache
variable {E I : Type} [Fintype E] [Fintype I] [Address E] {s c : ℕ}
    {m : MM.Product E I (Fin s)}

section Empty
variable [IsEmpty E] {K : Type} [Field K] [DecidableEq K]

theorem no_add (m : MM.Product E I (Fin s)) (J : Finset E) (i : I)
    (g : K → ℕ) (x : Tape E I s K) :
    Trace (Residual.add m J Finset.univ i) g x x none 0 0 := by
  have he : ordered (Finset.univ : Finset E) = [] := by
    rw [← List.length_eq_zero_iff,length_ordered,Finset.card_univ,Fintype.card_eq_zero]
  simp only [Residual.add,offer,he,Flow.seekAll]
  intro D W y k
  simp only [Flow.bind,Flow.ret,Flow.exec,Code.run,
    Run.bind,Run.pure,Run.tab,Finset.univ_eq_empty,Finset.sum_empty,Finset.sup_empty,
    Nat.bot_eq_zero,attach,Nat.zero_add,Nat.zero_max]

variable [DecidableEq E]

theorem no_raw (m : MM.Product E I (Fin s)) (J : Finset E) (l : List I)
    (g : K → ℕ) (x : Tape E I s K) :
    Trace (appendRaw m l J) g x x J 0 0 := by
  induction l with
  | nil => exact Trace.ret _ _ _
  | cons i l ih =>
    rw [appendRaw]
    exact Trace.bind (f:=fun r => appendRaw m l (gain J r)) (no_add m J i g x) ih

end Empty

variable [DecidableEq E] [DecidableEq I] [Address I] [Listing E] [Listing I]

@[macro_inline] def offerList (e : EC m c 0) (l : List I) (J : Finset E)
    (hc : 2*fee E+fee I+64 ≤ c := by decide) :
    EF (appendRaw m l J) (c+updateFee E I) 2 :=
  EF'.guard E (fun _ => EF'.skip (v:=id) J (no_raw m J l))
    (fun he => cacheRaw e he l J hc)

@[macro_inline] def augmentAll (e : EC m c 0) (S T : Finset I) (J : Finset E)
    (hc : 2*fee E+fee I+64 ≤ c := by decide) :
    EF (augment m S T J) (c+updateFee E I) (3*fee I+16+2+1) :=
  EF'.bind (view:=id) (c:=c+updateFee E I) (a:=3*fee I+16) (b:=2)
    (f:=fun l => appendRaw m l J) (EF.difference T S (by omega))
    (fun l => offerList e l J hc)

end Rank2.Online.Batch
