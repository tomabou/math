import Rank2.OnlineBatch.Retry
import Rank2.Large.Report

/-! The backward traversal is conditional. Selection of a row to
initialize it costs only its addressed projection, plus the new line. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing
variable {m n w H D d a s k c r : ℕ} {I J O T B : Type}
    [Fintype I] [Address I] [Listing I]
    [Fintype J] [Address J] [Listing J] [DecidableEq J]
    [Fintype O] [Address O] [Listing O] [Fintype T] [Address T]
    [Fintype B] {b : Batches m B r}
    {u : Scheme n w H D} {v : LevelKernels d m a s T}

def reverseFee (m : ℕ) (B O : Type) [Fintype B] [Address O] [Listing O] :=
  2*limit m+2*limit (Fintype.card B)+fee O+980

namespace LevelEC

@[macro_inline] def seed (e : LevelEC v k) (f : SchemeEC u)
    (α : Site m I J) (h : BlocksEC b) (p : Districts (Fin m))
    (F : Reader B (Finset (Line m))) (Y : Reader B (Finset J)) (i : Fin m) (j : O)
    (hc : k+3*limit m+fee O+203 ≤ c := by decide) :
    EF (Site.seed u v α b p.logical F.view Y.view i j) c (reverseFee m B O) := by
  let y : EC (Code.getRows (fun _ : Unit => j) (id : Line m → Line m)) c 2 := by emit_ec
  rw [Site.seed]
  exact ((e.retry f α h p i [] F Y O hc).pre (EC.arg.pair (EC.fst.seq y))).mono
    le_rfl (by unfold reverseFee;omega)

@[macro_inline] def resume (e : LevelEC v k) (f : SchemeEC u)
    (α : Site m I J) (h : BlocksEC b) (p : Districts (Fin m))
    (F : Reader B (Finset (Line m))) (Y : Reader B (Finset J))
    (O : Type) [Fintype O] [Address O] [Listing O] (o : Answer m)
    (hc : k+3*limit m+fee O+203 ≤ c := by decide) :
    EF (Site.resume u v α b p.logical F.view Y.view O o) c (reverseFee m B O) := by
  cases o with
  | seeking i t =>
    simp only [Site.resume]
    exact (e.retry f α h p i t F Y O hc).mono le_rfl (by unfold reverseFee;omega)
  | _ =>
    simp only [Site.resume]
    exact (EF.exec EC.snd _).mono le_rfl (by unfold reverseFee;omega)

end LevelEC
end Rank2.Online.Batch
