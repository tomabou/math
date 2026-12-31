import Rank2.Online.Connector
import Rank2.OnlineBatch.DyeTable
import Rank2.OnlineBatch.DyeColour
import Rank2.Large.Colour

/-! Three neighboring color profiles are compared later. Materialize all
profiles once, as a dictionary with certified lookup and update costs. -/
set_option autoImplicit false
namespace Rank2.Online.Batch.Dye
open Large Paint Listing
variable {I E : Type}
    [Fintype I] [Address I] [Listing I] [DecidableEq I]
    [Fintype E] [Address E] [Listing E] [DecidableEq E] [Numbered E]
    {n s c k : ℕ} {W : Wire}

open Assemble
variable {b : ℕ}

omit [DecidableEq I] [DecidableEq E] [Numbered E] in
theorem charge_mono (I E : Type) [Fintype I] [Address I] [Listing I]
    [Fintype E] [Address E] [Listing E] (h : n ≤ b) :
    charge n I E ≤ charge b I E := by
  have hv : Fintype.card (Slot n I) ≤ Fintype.card (Slot b I) := by
    simp only [Slot,Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ h
  have := limit_mono hv
  unfold charge
  omega

theorem suffix_paid (S : Finset E) (P : Profile E) (q n : ℕ) (he : 0<Fintype.card E) :
    Toll (((catalogAt (I:=I) q).sample n S).bind fun m =>
      Flow.note (.number n) (Function.update P n m)) 1 := by
  refine Toll.bind (m:=0) (n:=1) ?_ ?_
  · intro K _ _ h x
    exact (sample (I:=I) q n S he le_rfl).passes h x
  intro m
  exact Toll.note _ (fun _ _ => le_rfl)

theorem profiles_paid (S : Finset E) (q n : ℕ) (he : 0<Fintype.card E) :
    Toll (Assemble.profiles (catalogAt (I:=I) q) S n) n := by
  induction n with
  | zero => exact Toll.ret _
  | succ n ih =>
    rw [Assemble.profiles]
    exact Toll.bind ih (fun P => suffix_paid S P q n he)

@[noinline, nospecialize] def fill (q : ℕ) (S : Finset E) (n : ℕ)
    (u : Ledger b E) (hu : u=(blank b E).val)
    (he : 0<Fintype.card E) (hn : n≤b)
    (hc : 12*charge b I E+2*limit b+256 ≤ c := by decide) :
    EF' (Assemble.profiles (catalogAt (I:=I) q) S n) (profile (b:=b)) c 1 := by
  refine descend (P:=fun i => i≤b → EF' (Assemble.profiles (catalogAt (I:=I) q) S i)
    (profile (b:=b)) c 1) (fun _ _ => ?_) (fun i go hi => ?_) n hn
  · rw [Assemble.profiles,←profile_blank b E,←hu]
    exact EF'.ret (view:=profile) u
  have h := hc
  unfold charge at h
  rw [Assemble.profiles]
  refine EF'.bindRight (n:=1) (d:=c/2) (b:=fee I+2*fee E+51+(limit b+1+1)+1)
    (go () (by omega)) ?_ (fun x => suffix_paid S _ q i he)
    (by omega) (by rw [Nat.mul_one];omega)
  intro x
  refine EF'.bind (a:=fee I+2*fee E+51) (b:=limit b+1+1)
    (sample (I:=I) q i S he (by have := charge_mono I E (show i≤b by omega);omega)) ?_
  exact fun t => insert x t hi (by omega)

@[noinline, nospecialize] def profiles (q : ℕ) (S : Finset E) (b : ℕ)
    (he : 0<Fintype.card E) (hc : 12*charge b I E+2*limit b+259 ≤ c := by decide) :
    EF' (Assemble.profiles (catalogAt (I:=I) q) S b) (profile (b:=b)) c 5 := by
  have hw : (blank b E).work ≤ listCost 3 b := by
    have h := Slots.blank_work (I:=Fin b) (⟨0,nilMasks 0 E⟩ : Entry E)
    rw [Fintype.card_fin] at h
    exact h
  refine EF'.mono (c:=c-3+3) ?_ (by omega) le_rfl
  exact EF'.preparePaid (fun _ => blank b E) rfl hw (Slots.blank_peak _)
    (fun u hu => fill q S b u hu he le_rfl (by omega))
    (Toll.finish (profiles_paid S q b he))

end Rank2.Online.Batch.Dye
