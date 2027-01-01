import FastLDMI.Audit.DigitSteps.Observed
import FastLDMI.ScalingFinal

/-! # Log-level termination, optimality and cost of the complete scaling pass -/

namespace FastLDMI.Scaling.DigitSteps
set_option maxHeartbeats 155000

variable {A B C : Type} {m : Nat}


open Driver
variable {X S : Type} {n W T : Nat}

/-- The mask extraction is also an operation of the interpreter. -/
theorem optimizer_iff (P : Routines X (Answer m S) m) (a : Arg X m)
    (y : Fin m → Bool) (t : Nat) :
    optimize P a y t ↔ ∃ l, execute (optimizer P) a y l ∧ ticks l = t :=
  script_iff (optimizer P) a y t

theorem optimizer_observed {P : Routines X (Answer m S) m}
    {x : X} {c : Fin m → Int} {y : Fin m → Bool} {l : Log P}
    (hn : 0 < n) (hc : ∀ i, (c i).natAbs ≤ sourceBound n W)
    (run : execute (optimizer P) (x,n,c) y l) :
    Observed n W l := by
  unfold optimizer at run
  obtain ⟨_,_,_,e,r,u⟩ := seq_events run
  have g := observed hn hc e
  constructor
  · obtain ⟨k,hk,q⟩ := g.order
    refine ⟨k,hk,?_⟩
    rw [u,local_events r,free_eval _ rfl,List.append_nil,q]
  intro a uses
  have h : Event.half a ∈ events l := List.mem_filterMap.mpr ⟨_,uses,rfl⟩
  obtain ⟨k,hk,q⟩ := g.order
  rw [u,local_events r,free_eval _ rfl,List.append_nil,q] at h
  obtain ⟨j,b,rfl⟩ := halves_rounds (k:=k) (a:=a) (by simpa using h)
  exact ⟨power_pos _,Shield.power_width hn (Nat.le_trans b hk),
    by rw [power_half,power_next]⟩

theorem optimizer_spec {P : Routines X (Answer m S) m}
    {x : X} {F : Finset (Fin m) → Prop}
    {I : (Fin m → Int) → Answer m S → Prop} (det : P.Deterministic)
    (law : DigitLaw P x (reset n) I T)
    (final : ∀ b s, I b s → ∃ z, (∀ i, BoundedMark (quota n) (z i)) ∧
        Minimum F (marked b z) (support s.1))
    (hn : 0 < n) (hm : m ≤ n) (c : Fin m → Int)
    (hc : ∀ i, (c i).natAbs ≤ sourceBound n W) :
    ∃ y l, (∀ v r, execute (optimizer P) (x,n,c) v r ↔ v = y ∧ r = l) ∧
      Observed n W l ∧ Minimum F c (support y) ∧
      ticks l ≤ (horizon n W+1) * (T+1024*n) + 2 := by
  obtain ⟨y,t,result,h,b⟩ := optimize_spec det law final hn hm c hc
  obtain ⟨l,r,q⟩ := (optimizer_iff P _ _ _).mp ((result y t).mpr ⟨rfl,rfl⟩)
  refine ⟨y,l,?_,optimizer_observed hn hc r,h,Nat.le_trans (Nat.le_of_eq q) b⟩
  intro v i
  exact ⟨fun a => single (optimizer P) det a r,by rintro ⟨rfl,rfl⟩; exact r⟩

end FastLDMI.Scaling.DigitSteps
