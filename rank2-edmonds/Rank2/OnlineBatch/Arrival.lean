import Rank2.OnlineBatch.Panel

/-! Deliver a sparse column. The slot list is loaded once. Reading all
the scalars pays for constructing the list, and scanning the pivot space
pays for inserting the new pivot into the label set. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing Residual Cache
variable {E I U : Type} [Fintype E] [Fintype I] [Address E]
    {A : Wire} {a b k c s : ℕ} {m : MM.Product E I (Fin s)} {D : Deck A E U}

noncomputable def column (m : MM.Product E I (Fin s)) (δ : E → I) (D : Deck A E U)
    (u : U) (J : Finset E) (S : Finset E) :
    Flow (Both (Tape E I s) A) (Both (Tape E I s) A) (Option E) :=
  (addSparse m J Finset.univ (fun i : S => δ i.val)).withData
    (.pair .fst (.seq .snd (.tab fun i : S => D.probe i.val u)))
    (fun _ => .pair .snd (.seq .fst .snd))

theorem column_price (m : MM.Product E I (Fin s)) (δ : E → I) (D : Deck A E U)
    (u : U) (J : Finset E) (S : Finset E) :
    Toll (column m δ D u J S) (S.card+Fintype.card E) := by
  unfold column addSparse
  refine Toll.weaken (Toll.withData (Toll.bind (Toll.exec _ (AtLeast.none _))
    (fun _ => offer_price m J)) (m:=S.card) ?_ (fun _ => AtLeast.none _)) (by omega)
  rw [← Fintype.card_coe]
  exact AtLeast.weaken (AtLeast.pair (AtLeast.none _)
    (AtLeast.seq (AtLeast.none _) (AtLeast.tab _))) (by omega)

variable [Address I] [Listing E] [Listing I]

@[macro_inline] def Panel.columnCode (t : Panel D c a k b) (e : EC m c 0)
    (δ : E → I) (u : U) (J : Finset E) (S : Finset E) (hS : S = D.slots u)
    (hc : 2*fee E+fee I+a+68 ≤ c := by decide) :
    EF (column m δ D u J S) (c+1) (3*fee E+fee I+42) := by
  let left : EC (Code.tab (fun i : S => D.probe i.val u)) (c+1) 2 :=
    EC.tab (fun i => (t.entry u i.val (hS ▸ i.property)).mono (by omega) le_rfl)
      (by change a+1+1 ≤ c+1;omega)
  have q := cacheSparse e J (fun i : S => δ i.val) (by change 2*fee E+fee I+1+64 ≤ c;omega)
  exact (q.fixed (EC.pair EC.fst (EC.seq EC.snd left))
    (EC.pair EC.snd (EC.seq EC.fst EC.snd))).mono le_rfl (by omega)

@[macro_inline] def Panel.column (t : Panel D c a k b) (e : EC m c 0)
    (δ : E → I) (u : U) (J : Finset E)
    (hc : 2*fee E+fee I+a+68 ≤ c := by decide) :
    EF (Batch.column m δ D u J (D.slots u)) (c+1+k) (3*fee E+fee I+42+k+b+1) :=
  EF'.prepareMore (fun _ => t.load u) (t.value u) (t.work u) (t.peak u)
    (fun S hS => by rw [← hS];exact t.columnCode e δ u J S hS hc)
    (AtLeast.weaken (Toll.finish (column_price _ _ _ _ _ _)) (Nat.le_add_right ..))

variable [DecidableEq E]

omit [Address I] [Listing I] [Listing E] in
theorem arrival_price (m : MM.Product E I (Fin s)) (δ : E → I) (D : Deck A E U)
    (u : U) (J : Finset E) :
    Toll (arrival m δ D u J) (Fintype.card E) :=
  Toll.weaken (Toll.map (column_price m δ D u J (D.slots u)) (gain J))
    (Nat.le_add_left ..)

@[macro_inline] def Panel.arrival (t : Panel D c a k b) (e : EC m c 0)
    (δ : E → I) (u : U) (J : Finset E)
    (hc : 2*fee E+fee I+a+68 ≤ c := by decide) :
    EF (Residual.arrival m δ D u J) (c+1+k+1) (3*fee E+fee I+42+k+b+1+1+1) :=
  EF'.transform (f:=gain J) (t.column e δ u J hc) (advance J) (fun r => (advance_ok J r).1)
    (fun r => (advance_ok J r).2.1) (fun r => (advance_ok J r).2.2)
    (AtLeast.weaken (Toll.finish (column_price _ _ _ _ _ _))
      ((Finset.card_le_univ J).trans (Nat.le_add_left ..)))

end Rank2.Online.Batch
