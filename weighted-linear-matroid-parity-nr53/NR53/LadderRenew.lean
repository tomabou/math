import NR53.LadderPaint
import NR53.LadderEnds
import NR53.ProjectRevised
import NR53.DelayedRanked

/-! The exact delayed output for the next inspection, including the physical order after normalization and the reservation cost of all newly issued and inserted axes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}
namespace Look
variable (w : Look R x P)

section

include w
variable {i : Fin n} {y z : Fin n → F}

open Skew.Hubs.EndTime Wedge.Ladder
variable {k : w.guide.Heads} {ρ : Fin n → ℕ} {N : ℕ}
  {Z : Fin n → Finset w.peel.Free} {Q : Finset w.peel.Free}

variable {A A' : Posted F (Fin n)} {l : Fin n} {m : ℕ}

open Skew.Hubs.Delayed
variable {u v : Delayed.Desk F w.peel.Tops (Fin n)}
  {M : Table F w.peel.Tops (Fin n)} {σ : Fin n → ℕ}
variable {V : w.afterHubs.Resolution} (g : Ranked w.guide ρ) (s₀ : w.Timetable ρ Z)
variable {b : ℕ}
open Skew.Hubs.Guide
variable (nextLook : Look w.peel.hubs (hopBack x) w.peel.parts)
  (d : w.Entire ρ Z N u v b t)
include g s₀ d

theorem scan_stamps :
    v.next = counted v.L + 2 ∧ v.next ≤ n+2 := by
  have e := (w.final_chain d).issued
  have f : counted (Delayed.Desk.init w.afterHubs).L = 0 := by
    unfold counted
    exact card_eq_zero.mpr (filter_false_of_mem fun _ _ h => h)
  rw [f,show (Delayed.Desk.init w.afterHubs).next = 2 from rfl] at e
  have q : counted v.L ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin _)
  omega

include nextLook
theorem scan_sealed : Sealed nextLook.res (shade w.afterHubs v.M) v.L :=
  (w.scan_closed g s₀ nextLook.res d).1.sealed

theorem scan_payment :
    fanWork x.1.1.1.1.1.2 (w.trials v.L) +
      fanWork x.1.1.1.1.1.2 (w.insertions nextLook v.L) ≤ 3*ratePairs n x := by
  obtain ⟨f,h,_⟩ := w.scan_closed g s₀ nextLook.res d
  exact w.pay_lists nextLook f.sealed.toLedger f.sparse
    (color_shade (w.track_side (w.final_chain d))) h

end

/-! Any ordering with the same strict comparisons on active coordinates can be used for the next prefix construction. Inactive coordinates may receive arbitrary distinct spare indices. -/
section

include w
variable {i : Fin n} {y z : Fin n → F}

open Skew.Hubs.EndTime Wedge.Ladder
variable {k : w.guide.Heads} {ρ : Fin n → ℕ} {N : ℕ}
  {Z : Fin n → Finset w.peel.Free} {Q : Finset w.peel.Free}

variable {A A' : Posted F (Fin n)} {l : Fin n} {m : ℕ}

open Skew.Hubs.Delayed
variable {u v : Delayed.Desk F w.peel.Tops (Fin n)}
  {M : Table F w.peel.Tops (Fin n)} {σ : Fin n → ℕ}

def rekey (ρ : Fin n → ℕ) (i : Fin n) :=
  if w.guide.active i then 2*ρ i else 2*i.val+1

theorem rekey_inj (l : Set.InjOn ρ {i | w.guide.active i}) :
    Function.Injective (w.rekey ρ) := by
  intro i j h
  unfold rekey at h
  split_ifs at h with a b c
  · exact l a b (by omega)
  · omega
  · omega
  · exact Fin.ext (by omega)

theorem rekey_lt (d : w.guide.active i) (t : w.guide.active j) :
    w.rekey ρ i < w.rekey ρ j ↔ ρ i < ρ j := by
  rw [rekey,rekey,ite_eq_left d,ite_eq_left t]
  omega

theorem rekey_ranked {σ : Fin n → ℕ} (p : Ranked w.guide ρ)
    (l : ∀ i j, w.guide.active i → w.guide.active j → ρ i < ρ j → σ i < σ j) :
    Ranked w.guide σ := by
  intro i a
  obtain ⟨j,m,z,u,q,b,h,t⟩ := p i a
  rcases h with rfl|⟨k,d,e,rfl⟩
  · exact ⟨j,0,_,u,q,fun _ _ _ => Nat.zero_le _,.inl rfl,t⟩
  exact ⟨j,σ k+1,_,u,q,fun i y s =>
    l k i d y (e.trans_le (b i y s)),.inr ⟨k,d,Nat.lt_succ_self _,rfl⟩,t⟩

theorem indexed (p : Ranked w.guide ρ) (l : Set.InjOn ρ {i | w.guide.active i}) :
    let a := compact (w.rekey ρ)
    Function.Injective a ∧ (∀ i, a i < n) ∧ Ranked w.guide a ∧ ∃ Z, w.Timetable a Z := by
  have r := w.compress (w.rekey_ranked (σ:=w.rekey ρ) p
    (fun _ _ u v => (w.rekey_lt u v).mpr))
  exact ⟨compact_inj (w.rekey_inj l),compact_lt _,r,w.timetables r⟩

end

/-! Normalization does not break the induction. The next inspection uses the order of the physical directions from this very trace. -/
section

include w
variable {i : Fin n} {y z : Fin n → F}

open Skew.Hubs.EndTime Wedge.Ladder
variable {k : w.guide.Heads} {ρ : Fin n → ℕ} {N : ℕ}
  {Z : Fin n → Finset w.peel.Free} {Q : Finset w.peel.Free}

variable {A A' : Posted F (Fin n)} {l : Fin n} {m : ℕ}

open Skew.Hubs.Delayed
variable {u v : Delayed.Desk F w.peel.Tops (Fin n)}
  {M : Table F w.peel.Tops (Fin n)} {σ : Fin n → ℕ}
variable {V : w.afterHubs.Resolution} (g : Ranked w.guide ρ) (s₀ : w.Timetable ρ Z)
variable {b : ℕ}
open Skew.Hubs.Guide
variable (nextLook : Look w.peel.hubs (hopBack x) w.peel.parts)
  (d : w.Entire ρ Z N u v b t)
include g s₀ d

include nextLook

theorem has_rank :
    let p := nextLook.guide.layout v.L v.order n Fin.val
    Ranked nextLook.guide p ∧ Set.InjOn p {i | nextLook.guide.active i} :=
  let h := (w.scan_closed g s₀ nextLook.res d).1
  ⟨h.ranked nextLook.guide Fin.isLt,h.layout_active nextLook.guide Fin.isLt Fin.val_injective⟩

theorem renew :
    let p := nextLook.guide.layout v.L v.order n Fin.val
    let a := compact (nextLook.rekey p)
    Function.Injective a ∧ (∀ i, a i < n) ∧ Ranked nextLook.guide a ∧
      (∀ i j, nextLook.guide.active i → nextLook.guide.active j → p i < p j → a i < a j) ∧
      ∃ Z', nextLook.Timetable a Z' ∧ ∃ u' v' b' t', nextLook.Entire a Z' n u' v' b' t' := by
  have h := w.has_rank g s₀ nextLook d
  obtain ⟨e,l,j,Z',q⟩ := nextLook.indexed h.1 h.2
  exact ⟨e,l,j,fun _ _ r t v => compact_strict ((nextLook.rekey_lt r t).mpr v),
    Z',q,nextLook.scan j q (fun i _ => l i)⟩

end

end Look

end NR53.Front
