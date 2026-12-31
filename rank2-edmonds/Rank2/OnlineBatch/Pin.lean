import Rank2.OnlineBatch.Scheme
import Rank2.Large.PanelOps

/-! Prepare and scan pivot masks using the actual ordered row and
column ranges. Identity matrices compare word address keys. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing
variable {E I : Type} [Fintype E] [Fintype I] [Address E] [Address I]
    [Listing E] [Listing I] [DecidableEq E] [DecidableEq I]
    {A : Wire} {c : ℕ}

@[macro_inline] def ident (E : Type) [Fintype E] [Address E] [Listing E] [DecidableEq E]
    (hc : 2*fee E+4 ≤ c := by decide) : EC (Scheme.ident (W₀:=A) E) c (fee E+1) := by
  refine EC.tab (a:=fee E+1) (fun i => EC.tab (a:=0) (fun j => ?_) (by omega)) (by omega)
  have he : decide (i=j) = decide (Address.key i=Address.key j) := by simp
  dsimp only
  rw [he]
  exact EC.lit _ (by omega)

@[macro_inline] def nonzeroRows (hc : fee I+fee E+8 ≤ c := by decide) :
    EF (Scheme.nonzeroRows (I:=I) (E:=E)) c (2+fee I+1) := by
  refine EF.collectSet (a:=0+1+fee E+1) (fun i => ?_) (by omega)
  refine EC.anyAll (a:=0) (fun j => ?_) (by omega)
  emit_ec

@[macro_inline] def nonzeroCols (hc : fee I+fee E+8 ≤ c := by decide) :
    EF (Scheme.nonzeroCols (I:=I) (E:=E)) c (2+fee E+1) := by
  refine EF.collectSet (a:=0+1+fee I+1) (fun i => ?_) (by omega)
  refine EC.anyAll (a:=0) (fun j => ?_) (by omega)
  emit_ec

omit [DecidableEq I] [Address I] [Address E] [Listing I] [Listing E] in
theorem restore_price (l : List E) : AtLeast (Scheme.restoreRows (I:=I) l) l.length := by
  induction l with
  | nil => exact AtLeast.none _
  | cons i l ih =>
    intro K _ _ h x
    have ht := ih h x
    simp only [Scheme.restoreRows,Code.run,Run.bind_work,Run.step,List.length_cons]
    omega

@[macro_inline] def restoreRows (l : List E)
    (hc : fee E+fee I+4 ≤ c := by decide) :
    EC (Scheme.restoreRows (I:=I) l) c (fee E+1) :=
  descendList (P:=fun l => EC (Scheme.restoreRows (I:=I) l) c (fee E+1))
    (fun _ => by rw [Scheme.restoreRows];emit_ec)
    (fun i _ next => by
      rw [Scheme.restoreRows]
      exact (EC.write (next ()) (EC.addr i (by omega)) (EC.atIdx EC.arg i (by omega))
        (by omega)).mono le_rfl (Nat.zero_le _)) l

@[macro_inline] def masking (D : Finset E) (hc : fee E+fee I+6 ≤ c := by decide) :
    EC (Scheme.masking (I:=I) D) c (fee E+3) := by
  refine EC.mono (c:=c-1+1) ?_ (by omega) le_rfl
  refine EC.subset D ?_ ?_
  · intro l hl
    rw [Scheme.masking,← hl]
    exact restoreRows l (by omega)
  rw [Scheme.masking,← length_ordered]
  exact restore_price _

end Rank2.Online.Batch
