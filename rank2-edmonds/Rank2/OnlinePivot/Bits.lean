import Rank2.PivotLocal.Bits
import Rank2.OnlineBatch.Routing
import Rank2.OnlineBatch.Masks
import Rank2.Online.Bounds

/-! The membership-mask pass pays for both orderings, the explicit
lists of names, and converting the resulting scan to a finite set. -/
set_option autoImplicit false
namespace Rank2.OnlinePivot
open Large Online PutMask PivotLocal.ThinOut

variable {I : Type} [Fintype I] [DecidableEq I] [Address I] [Listing I]
  {W : Wire} {S : Finset I} {k : ℕ}

omit [Address I] [Listing I] in
theorem writeAll_cost (l : List I) :
    AtLeast (writeAll (W:=W) l) (Fintype.card I) := by
  induction l with
  | nil => exact AtLeast.tab _
  | cons i l ih =>
    intro K _ _ h x
    have ht := ih h x
    simp only [PutMask.writeAll,Code.run,Run.bind,Run.step] at *
    omega

@[macro_inline] def extractEC (hc : Listing.fee I ≤ 8) :
    EF (extractSet (I:=I) .arg) 64 (2+Listing.fee I+1) :=
  EF.extractSet EC.arg (by omega)

theorem gather_price (l : List I) (hc : Listing.fee I ≤ 8) (hp : AtLeast (writeAll (W:=W) l) k) :
    Toll (gather (W:=W) l) k :=
  Toll.runOn (extractEC hc).passes hp

@[noinline, nospecialize] def gatherEC (l : List I) (hc : Listing.fee I ≤ 8) :
    EF (gather (W:=W) l) 64 32 :=
  ((extractEC hc).runOn (EC.writeAll l (by omega))).mono le_rfl (by omega)

theorem list_charge (n : ℕ) : 32*(n+1) ≤ listCost 1 n := by
  unfold listCost limit
  rw [Nat.one_mul]
  exact Nat.mul_le_mul_right _ (by omega)

def forget : List S → Run (List I)
  | [] => .step [] 32
  | i::l =>
    let t := forget l
    ⟨i.val::t.val,t.work+32,0⟩

omit [DecidableEq I] [Fintype I] [Listing I] [Address I] in
theorem forget_eq (l : List S) : forget l = .step (l.map Subtype.val) (32*(l.length+1)) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [forget,ih,Run.step,Nat.mul_succ]

def concatenate : List I → List I → Run (List I)
  | [],r => .step r 32
  | i::l,r =>
    let t := concatenate l r
    ⟨i::t.val,t.work+32,0⟩

omit [DecidableEq I] [Fintype I] [Listing I] [Address I] in
theorem concatenate_eq (l r : List I) : concatenate l r = .step (l++r) (32*(l.length+1)) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [concatenate,ih,Run.step,Nat.mul_succ]

@[noinline, nospecialize] def originalEC (T : Finset S) (hc : Listing.fee I ≤ 8) :
    EF (original (W:=W) T) 66 36 := by
  have ht : Toll (original (W:=W) T) T.card := by
    refine gather_price (W:=W) ((ordered T).map Subtype.val) hc ?_
    generalize he : T.card = k
    have hl : ((ordered T).map Subtype.val).length = k := by simp [he]
    rw [← hl]
    intro L _ _ h x
    exact AtLeast.writeAll (A:=W) (I:=I) ((ordered T).map Subtype.val) h x
  refine EF'.subset T ?_ ht
  intro l hl
  rw [original,← hl] at ht ⊢
  refine EF'.prepareEq (i:=l.map Subtype.val) (n:=l.length) (d:=1) (fun _ => forget l)
    (by rw [forget_eq];rfl) (by rw [forget_eq];exact list_charge _) (by rw [forget_eq];rfl) ?_ ?_
  · intro r hr
    rw [← hr]
    exact gatherEC r hc
  rw [hl,length_ordered]
  rwa [hl] at ht

@[noinline, nospecialize] def combineEC (S T : Finset I) (hc : Listing.fee I ≤ 8) :
    EF (combine (W:=W) S T) 67 38 := by
  have ht : Toll (combine (W:=W) S T) (S.card+T.card) := by
    refine gather_price (W:=W) (ordered S ++ ordered T) hc ?_
    have hl : (ordered S ++ ordered T).length = S.card+T.card := by simp
    rw [← hl]
    intro L _ _ h x
    exact AtLeast.writeAll (A:=W) (I:=I) (ordered S ++ ordered T) h x
  refine EF'.subset S ?_ (ht.weaken (Nat.le_add_right ..))
  intro l hl
  refine EF'.subset T ?_ (ht.weaken (Nat.le_add_left ..))
  intro r hr
  rw [combine,← hl,← hr] at ht ⊢
  refine EF'.prepareEq (i:=l++r) (n:=l.length) (d:=1) (fun _ => concatenate l r)
    (by rw [concatenate_eq];rfl) (by rw [concatenate_eq];exact list_charge _)
    (by rw [concatenate_eq];rfl) ?_ ?_
  · intro u hu
    rw [← hu]
    exact gatherEC u hc
  apply ht.weaken
  rw [hl,length_ordered]
  omega

end Rank2.OnlinePivot
