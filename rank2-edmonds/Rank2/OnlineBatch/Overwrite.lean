import Rank2.OnlineBatch.Slice

/-! Write a compact block back to the corresponding ambient entries,
paying for both local indices on every write. -/
set_option autoImplicit false
namespace Rank2.Online.Batch.Atlas
open Large Listing
variable {m c : ℕ} {G : Finset (Fin m)}
    {E I : Type} [Fintype E] [Fintype I] [DecidableEq E]

theorem overwrite_price (f : I → E) (i : I × I) : AtLeast (Rewrite.one f i) 1 := by
  intro K _ _ h x
  simp only [Rewrite.one,Code.run,Run.bind_work,Run.step,Run.pure,Code.atIdx,Code.get]
  decide

theorem sweep_price (f : I → E) (l : List (I × I)) :
    AtLeast (Rewrite.sweep f l) l.length := by
  induction l with
  | nil => exact AtLeast.none _
  | cons i l ih =>
    rw [Rewrite.sweep,List.length_cons,Nat.add_comm]
    exact AtLeast.seq (overwrite_price f i) ih

@[macro_inline] def overwrite (t : Atlas G) (i : Line G.card × Line G.card)
    (hc : 5 ≤ c := by decide) :
    EC (Rewrite.one t.logical.outer i) c (limit m+(limit m+2+1)+1) := by
  let p : Line m → Line m →
      Code (Rewrite.Input (Line m) (Line G.card)) (Rewrite.Input (Line m) (Line G.card)) :=
    fun x y => .pair (.write .fst (.addr x)
      (.write (.atIdx .fst x) (.addr y) (Code.get .snd i.1 i.2))) .snd
  exact t.outer (c:=c) i.1 (fun x => p x (t.logical.outer i.2)) (fun x =>
    t.outer (c:=c) (a:=2) i.2 (p x) (fun y => by unfold p;emit_ec))

@[macro_inline] def sweep (t : Atlas G) (l : List (Line G.card × Line G.card))
    (hc : 2*limit m+10 ≤ c := by decide) :
    EC (Rewrite.sweep t.logical.outer l) c 1 :=
  descendList (P:=fun l => EC (Rewrite.sweep t.logical.outer l) c 1)
    (fun _ => EC.fst)
    (fun i _ next => by
      rw [Rewrite.sweep]
      exact EC.visit (t.overwrite (c:=5) i (by decide)) next
        (overwrite_price _ _) (by omega)) l

@[macro_inline] def panel (t : Atlas G)
    (hc : 2*limit m+17 ≤ c := by decide) :
    EC (Rewrite.panel t.logical.outer) c 9 := by
  letI := keyed t.count t.exact_size
  letI := keyedList t.count t.exact_size
  let I := Line G.card × Line G.card
  have hfee : Listing.fee I = 7 := by
    change @Listing.fee _ _ (keyedList t.count t.exact_size) + 1 + 1 +
      (@Listing.fee _ _ (keyedList t.count t.exact_size) + 1 + 1) + 1 = 7
    simp only [keyed_fee]
  rw [← keyed_eq t.count t.exact_size]
  refine EC.mono (a:=1+fee I+1) (c:=c-7+fee I) ?_ (by omega) (by omega)
  refine EC.enumerate (I:=I) ?_ ?_
  · intro l hl
    rw [Rewrite.panel,← hl]
    exact t.sweep l (by omega)
  rw [Rewrite.panel,← Finset.card_univ,← length_ordered (Finset.univ : Finset I)]
  exact sweep_price _ _

end Rank2.Online.Batch.Atlas
