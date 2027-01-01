import FastLDMI.Blocking.Pipe.JoinResult

/-! Stacking an arbitrary productive driver preserves exact detection. The induction measure is the length of the accepted row, even when a speculative suffix would loop forever. -/

namespace FastLDMI.Blocking.Route.Pipe.Spool
open Finset

variable {I A O S Y : Type} [DecidableEq I]
    {L cap u v w n m : ℕ} {C D E : Finset I}

variable {s t r : S} {a b d : Bill I} {x : A} {y : O}
    {xs us vs : List A} {ys zs : List O} {win : Bool}

variable {f : A → S} {p : Driver I A O S} {e : Pulse I O}
    {hard : Bool}

variable {root : Tower I A S} {child : Tower I O Y}
    {u v : Y} {w : Bool} {kind : Bill I}

variable {tr : Pure I O Y} {eng : Engine I O Y} {k : ℕ}
    {rem old news : List A} {tail : List O} {δ γ ρ : Bill I}

theorem Covers.stack (lo : Covers tr eng L cap k) (c : 0 < cap)
    (h : Row p s xs ys win a) (z : tr u ys win b) (g : Fits win xs us) (C : Finset I) :
    Result (Link p tr) (Push L cap p eng) L cap (k+1) (s,u) xs us win (a.join b) C := by
  generalize e : a.ticks = m
  induction m using Nat.strong_induction_on generalizing C s xs ys u us a b with
  | h m ih =>
    obtain ⟨t,vs,zs,hard,δ,q⟩ := burst_exists p L cap C s us
    rcases q.align h g with w|⟨old,rem,tail,d,x,y,r,f,o,j⟩
    · exact .inl (lo.last q z w.1 w.2)
    have req : win = true → tail ≠ [] := by
      intro k;subst win;exact o.out
    obtain ⟨v,γ,n,b₀,z₀,y₀,o₀,sl⟩ := lo.resume z r req (δ.stock C)
    rw [f,y₀,Bill.shuffle]
    cases hard with
    | false => exact Result.idle q z₀ y x o o₀ sl
    | true =>
      have v₀ : d.ticks < m := by
        have r := q.advance c
        simp only [f,Bill.join] at e
        omega
      exact Result.again q z₀ y x (ih _ v₀ o o₀ j _ rfl)

theorem Covers.push (lo : Covers tr eng L cap k) (c : 0 < cap)
    (p : Driver I A O S) :
    Covers (Link p tr) (Push L cap p eng) L cap (k+1) := by
  intro s xs win a us h g C
  cases h with
  | through h z => exact lo.stack c h z g C

theorem Drive.covers (root : Tower I A S) (L : ℕ) (c : 0 < cap) :
    Covers (Exact root) (Drive L cap root) L cap root.depth := by
  induction root with
  | endpt => exact Covers.endpoint _ _
  | layer p _ ih => exact ih.push c p

end FastLDMI.Blocking.Route.Pipe.Spool
