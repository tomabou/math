import Rank2.OnlineBatch.Lookup

/-! Assemble the group query from the cached address table. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing
variable {m c d : ℕ} {G : Finset (Fin m)} {B E : Finset (Line m)}
    {O J : Type} [Fintype O] [Address O] [Listing O] [Fintype J] [Address J] {U : Finset J}

@[macro_inline] def Atlas.byAddress (t : Atlas G) (r : Handles G B)
    (hc : 2*limit m+fee O+16 ≤ c := by decide) :
    EC (Site.byAddress (d:=d) (E:=E) (U:=U) (O:=O) t.logical (Slots.view id r))
      c (fee O+29) := by
  letI := keyed t.count t.exact_size
  letI := keyedList t.count t.exact_size
  have hfee : fee (Line G.card) = 3 := by
    change @Listing.fee _ _ (keyedList t.count t.exact_size) + 1 + 1 = 3
    simp only [keyed_fee]
  let v := squareLookup (c:=c) r t.count t.exact_size (by omega)
  let z := t.slice (I:=O) (c:=c) id (by omega)
  refine EC.mono (a:=(1+(fee O+1)+1)+(3+((5+4+1)+(fee (Line G.card)+1)+1)+1)+1) ?_
    le_rfl (by omega)
  refine EC.pair (EC.fst.seq z) (EC.pair (EC.snd.seq EC.fst)
    (EC.pair ((EC.snd.seq (EC.snd.seq EC.fst)).seq v) ?_))
  exact EC.tab (fun i => EC.tab (fun j => rowLookup (c:=c) r i j (by omega))
    (by change _+3+1 ≤ _;omega)) (by change (3+1)+fee (Line G.card)+1 ≤ _;omega)

@[noinline, nospecialize] def localCode (G : Finset (Fin m)) (B : Finset (Line m))
    (hc : 2*limit m+fee O+24 ≤ c := by decide) :
    EC (Site.localCode (d:=d) (E:=E) (U:=U) (O:=O) G B) c (fee O+62) := by
  let e := (atlas (A:=Site.BatchInput d O B E U) (c:=c-6) G (by omega)).mono
    (show c-6+6 ≤ c by omega) le_rfl
  rw [Site.localCode]
  refine EC.mono (a:=20+(11+(fee O+29)+1)+1) ?_ le_rfl (by omega)
  refine EF'.route (b:=11+(fee O+29)+1) e ?_
  intro t
  refine EF'.route (b:=fee O+29) (t.addresses (c:=c) B (by omega)) ?_
  intro r
  exact t.byAddress r (by omega)

omit [Listing O] [Address O] [Fintype J] [Address J] in
theorem local_price (G : Finset (Fin m)) (B : Finset (Line m)) :
    AtLeast (Site.localCode (d:=d) (E:=E) (U:=U) (O:=O) G B) G.card :=
  Toll.route (index_price G) (fun _ => AtLeast.none _)

end Rank2.Online.Batch
