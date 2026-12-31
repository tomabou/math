import Rank2.OnlineBatch.Extract

/-! All online search phases for one level stack. The output carries
updated mask tables and an optional request for a new center. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing
variable {m n w H D d a s k c r l : ℕ} {I J B : Type}
    [Fintype I] [Address I] [Listing I]
    [Fintype J] [Address J] [Listing J] [DecidableEq J]
    [Fintype B] [Address B] [Listing B] [DecidableEq B] [Numbered B]
    {b : Batches m B r} {u : Scheme n w H D}
    {v : LevelKernels d m a s (AddrSet (Line m) I)}

abbrev Log (B : Type) [Fintype B] (m l : ℕ) :=
  Book B m l × Option (Finset (Fin m))

def logView (x : Log B m l) : Site.Log B m l := (pages x.1,x.2)

@[macro_inline] def LevelEC.search (e : LevelEC v k) (f : SchemeEC u)
    (α : Site m I J) (h : BlocksEC b) (p : Districts (Fin m))
    (Y : Reader B (Finset J)) (O : Type) [Fintype O] [Address O] [Listing O]
    (x : Book B m l) (hb : 0<Fintype.card B)
    (hc : k+6*limit m+6*limit (Fintype.card B)+4*fee O+2*fee I+4*fee B+2340 ≤ c :=
      by decide) :
    EF' (Site.search u v α b p.logical Y.view O (pages x))
      logView c 32 := by
  have he : fee (AddrSet (Line m) I) = 3+(fee I+3+1)+1 := rfl
  let r := e.enter (c:=c) f α h p Y O x hb (by omega)
  rw [Site.search]
  refine EF'.bind (view:=notes (B:=B) (m:=m) (l:=l)) (a:=25) (b:=6)
    (r.after (b:=1) (f:=fun _ => .fst) (fun _ => EC.fst)) ?_
  rintro ⟨g,o⟩
  exact (extract (c:=c) p o (by omega)).map (fun y => (g,y)) (fun _ => rfl)

end Rank2.Online.Batch
