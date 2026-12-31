import Rank2.OnlineBatch.Program

/-! Assemble the trial input once using the original row and column labels. -/
set_option autoImplicit false
namespace Rank2.Online.Batch.ProgramEC
open Large Listing
variable {d m s q n k c : ℕ} {I J C U B : Type}
    [Fintype I] [Address I] [Listing I] [DecidableEq I]
    [Fintype J] [Address J] [Listing J] [DecidableEq J]
    [Fintype C] [Address C] [Listing C] [DecidableEq C]
    [Fintype U] [Address U] [Listing U] [DecidableEq U] [Numbered U]
    [Fintype B] [Address B] [Listing B] [DecidableEq B]
    {P : Trial.Program d m s q n I J C U B}

@[noinline, nospecialize] def rawCode
    (hc : fee I+24 ≤ c := by decide) :
    EC (Trial.rawCode (d:=d) (m:=m) (I:=I) (J:=J)) c 4 := by
  have h : fee (AddrSet (Line m) I)=3+(fee I+3+1)+1 := rfl
  have ht : fee (Line m)=3 := rfl
  refine EC.tab (a:=fee (AddrSet (Line m) I)+1) (fun i =>
    EC.tab (a:=0) (fun j => ?_) (by omega)) (by omega)
  rcases j with k|k|k <;> dsimp only <;> emit_ec

@[noinline, nospecialize] def prepare
    (hc : fee I+fee J+40 ≤ c := by decide) :
    EC (Trial.prepare (d:=d) (m:=m) (I:=I) (J:=J)) c (2*fee J+48) := by
  have h : fee I+24 ≤ c := by omega
  emit_ec [@rawCode]

end Rank2.Online.Batch.ProgramEC
