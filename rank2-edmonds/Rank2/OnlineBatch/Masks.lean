import Rank2.OnlineBatch.Filter

/-! Conversion between sparse lists, well-formed finite sets, and full masks. -/
set_option autoImplicit false
namespace Rank2.Online
open Large
variable {A : Wire} {I : Type} {a c : ℕ}

section Keys
variable [Address I]

@[macro_inline] def EC.matchKey (i j : I) (hc : 0 < c := by decide) :
    EC (Flow.matchKey (W:=A) i j) c 0 := by
  let e (u v : I) : EC (Code.le (A:=A) (.number (Address.key u)) (.number (Address.key v))) c 0 :=
    EC.le (EC.number _ hc) (EC.number _ hc) hc
  exact EC.cond (e i j) (fun _ => e j i) (fun _ => EC.flag false hc) hc

@[macro_inline] def EF.findKey (j : I) (s : Finset I) (hc : 4 ≤ c := by decide) :
    EF (Flow.findKey (W:=A) j s) c 3 :=
  EF.scanAll (p:=fun k : s => Flow.matchKey j k.val)
    (fun k => EC.matchKey _ _ (by change 0 < c-1-1;omega))
    (by change 0+1+3 ≤ c;omega)

end Keys
section Masks
open Large.PutMask
variable [Fintype I] [DecidableEq I] [Address I] [Listing I]

omit [Address I] [Listing I] in
theorem AtLeast.writeAll (l : List I) : AtLeast (writeAll (W:=A) l) l.length := by
  induction l with
  | nil => exact AtLeast.none _
  | cons i l ih =>
    intro K _ _ h x
    have ht := ih h x
    simp only [PutMask.writeAll,Code.run,Run.bind,Run.step,List.length_cons]
    omega

@[macro_inline] def EC.writeAll (l : List I) (hc : Listing.fee I+2 ≤ c := by decide) :
    EC (PutMask.writeAll (W:=A) l) c (Listing.fee I+1) :=
  descendList (P:=fun r => EC (PutMask.writeAll (W:=A) r) c (Listing.fee I+1))
    (fun _ => by
      rw [PutMask.writeAll]
      exact EC.tab (fun _ => EC.flag false (by omega)) (by omega))
    (fun i r ih => by
      rw [PutMask.writeAll]
      exact ((ih ()).write (EC.addr i (by omega)) (EC.flag true (by omega))
        (by omega)).mono le_rfl (Nat.zero_le _)) l

@[macro_inline] def EC.buildSet (s : Finset I)
    (hc : Listing.fee I+3 ≤ c := by decide) :
    EC (PutMask.buildSet (W:=A) s) c (Listing.fee I+1+1+1) := by
  refine EC.mono (c:=c-1+1) ?_ (by omega) le_rfl
  refine EC.subset (c:=c-1) (a:=Listing.fee I+1) s ?_ ?_
  · intro l hl
    rw [PutMask.buildSet,← hl]
    exact EC.writeAll l (by omega)
  rw [PutMask.buildSet,← length_ordered]
  exact AtLeast.writeAll _

@[macro_inline] def EF.extractSet {p : Code A (PutMask.Map I)}
    (e : EC p (c-Listing.fee I) a)
    (hc : a+Listing.fee I+4 ≤ c := by decide) :
    EF (PutMask.extractSet p) c (2+Listing.fee I+1) :=
  EF.collectSet (p:=fun i => p.atIdx i) (fun i => e.atIdx i (by omega)) (by omega)

end Masks
end Rank2.Online
