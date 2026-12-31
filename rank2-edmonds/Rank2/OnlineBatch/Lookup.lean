import Rank2.OnlineBatch.Rows

/-! Use the cached addresses to read the group matrix and the test
panel. Missing addresses and empty groups are handled directly. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing
variable {m c d : ℕ} {G : Finset (Fin m)} {B E : Finset (Line m)}
    {O J : Type} [Fintype O] [Address O] [Fintype J] [Address J] {U : Finset J}

@[macro_inline] def squareEntry (r : Handles G B) (i j : Line G.card)
    (hc : 4 ≤ c := by decide) :
    EC (match Slots.view id r i,Slots.view id r j with
      | some a,some b => Code.get .arg a b
      | _,_ => (.lit false : Code (Mat B B) Scalar)) c (2*limit m+4) := by
  let p : Option ↥B → Option ↥B → Code (Mat B B) Scalar :=
    fun x y => match x,y with
      | some a,some b => Code.get .arg a b
      | _,_ => .lit false
  let t (x : Option ↥B) := EC.pull (p:=p x) (v:=id) (c:=c) (a:=0) r j
    (fun y => by cases x <;> cases y <;> unfold p <;> dsimp only [id_eq] <;> emit_ec)
  have h := limit_rows G
  exact (EC.pull (p:=fun x => p x (Slots.view id r j)) (v:=id) r i t).mono
    le_rfl (by omega)

@[macro_inline] def squareLookup (r : Handles G B) (z : ℕ) (hz : z=G.card)
    (hc : 2*limit m+8 ≤ c := by decide) :
    EC (Site.squareLookup (Slots.view id r)) c 4 := by
  letI := keyed z hz
  letI := keyedList z hz
  have hfee : fee (Line G.card) = 3 := by
    change @Listing.fee _ _ (keyedList z hz) + 1 + 1 = 3
    simp only [keyed_fee]
  refine EC.mono (a:=fee (Line G.card)+1) ?_ le_rfl (by omega)
  exact EC.tab (fun i => EC.tab (fun j => squareEntry (c:=c) r i j (by omega)) (by omega))
    (by omega)

@[macro_inline] def rowLookup (r : Handles G B) (i : Line G.card) (j : U ⊕ E)
    (hc : 12 ≤ c := by decide) :
    EC (Site.rowLookup (O:=O) (d:=d) (Slots.view id r) i j) c (limit m+2) := by
  refine EC.mono (a:=limit (Fintype.card (Line G.card))+0+1) ?_
    le_rfl (by have := limit_rows G;omega)
  refine EC.fetch (a:=0) (b:=limit (Fintype.card (Line G.card))) (i:=Slots.view id r i) (fun _ => r.val.read i) rfl
    (r.val.prepaid i r.property) (r.val.read_cost i).2 ?_
  intro x hx
  rw [Site.rowLookup,← hx]
  cases x with
  | none => exact EC.lit _ (by omega)
  | some k => cases j <;> dsimp only <;> emit_ec [@contains]

end Rank2.Online.Batch
