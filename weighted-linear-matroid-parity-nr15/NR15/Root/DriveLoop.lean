import NR15.Root.DriveRound

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Drive
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Cargo Marks
open Display Pile
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K : Matrix I I F} {S U W Q : Finset I} {h : I → I} {χ : I → Bool} {ι ρ : I → ℕ}
    {x y : I} {f : I → F} {L : Flag.Sequence I F}
    {A : Flag.Inventory F} {j₀ : Flag.Label F} {q : Section I F}
    {m n i j X r b t : ℕ} {ε : ℝ} {s s₀ : Stack}
    {wire : Wires.Flagged F} {own values : Mem ℕ} {paint : Mem Bool} {control : Mem F}
    {D : Port.Factors F} {J : Job F (TF.Request F) (Loom.Package F)} {l : List I}

variable {v : Desk F} {s₁ : Stack} {δ : 0 < ε} 

variable {B C : Gate.Board} {Y Y' : Display.Cards F} {z z' : Carrier.Notes F}
    {places : ℕ → Gate.Place} {G H : Finset ℕ}
open Hall Carrier

variable {N r₀ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ} {D₁ : Gate.Board}
    {permit : ℕ → Finset I → Prop}
    {R V H₀ R' V' H' G' : Finset ℕ}
    {e e' : ℕ → Role I F} {g g' : ℕ → ℕ}

variable {c c' c'' : Canvas F}


variable {a₀ a₁ a₂ : Gate.Tape} {δ₁ : Gate.Verdict} {mask : Mem Bool}

variable {d₀ d₁ d₂ : Diary F} {ends : Bool → I} {k : ℕ}

open Marks
variable {P P' : Finset ℕ}


variable {a b₀ a₁' a₂' : Stroll.Place I F}

open Stroll WP.Wire
variable {kit : Gate.Track.Kit} {level : Gate.Track.Level} {u₀ : Gate.Spec}
    {cache cache' : Gate.Track.Cache F} {rep : Gate.Horizon.Report F}
    {D' : Port.Factors F} {β : Bool}

open Gate.Track
variable {k₁ : ℕ} {ω₁ : ℝ} {x₁ : Stroll.Place I F}

open Haul
variable {a₀' : Place I F} {p' q' : ℕ} {p₃ q₃ p₄ q₄ k₂ lim : ℕ} {x₂ x₃ : Stroll.Place I F}

variable (f₀ : Setup K h ρ ι χ U W N permit v a₀' a p' q' kit level ε X r k₁)

    (f₂ : Paused K h ρ ι χ U W N permit v kit a b₀ p₀ q₀ lim)
    (f₁ : Route K h ρ ι χ U W N permit v (rate (plan kit)) lim p₀ q₀ b₀ x₁ p₁ q₁)

variable (run₀ : Running kit level (panel a₀'.c) (ink v a₀'.c) cache)
include f₀ f₂ run₀
theorem Setup.advance (δ : 0 < ε) (sound : TF.Sound F J)
    (rep : Gate.Horizon.Report F) (fuel : ℕ) (long : 2^rounds kit ≤ 2^fuel * lim) :
    ∃ x p q P i out m n k t cache',
      March K h ρ ι χ U W N permit v b₀ x p q ∧
      ChainEnd K h ρ ι χ U W N permit v kit a x (p₀+p) (q₀+q) i ∧
      Reply kit a₀' x v (p'+(p₀+p)) (q'+(q₀+q)) P i out m ∧
      Running kit level (panel a₀'.c) (ink v a₀'.c) cache' ∧
      Job.Path (attempt δ J k₁) Drive.live (pulse (pace kit v a₀' b₀ p₀ q₀ cache) lim true rep,p',q')
        (pulse (pace kit v a₀' x (p₀+p) (q₀+q) cache') t false out,p',q') n k ∧
      k ≤ fuel+1 ∧
      (n:ℝ) + escrow kit level cache' m ≤ balance kit level v a₀'.c cache +
        (fuel+1:ℝ) * amount kit level v X (p'+(p₀+p)) (q'+(q₀+q)) P := by

  induction fuel using Nat.strong_induction_on generalizing b₀ p₀ q₀ lim cache rep with
  | h fuel ih =>
    obtain ⟨x,p,q,P,i,out,m,n,g,z,e,l⟩ := f₀.beat f₂ run₀ δ sound rep
    have a₁ := Drive.again_at (cache:=cache) (B:=panel a₀'.c) (f₂.history.trans g.path) f₀.clear z
    by_cases w : again (pace kit v a₀' x (p₀+p) (q₀+q) cache) out = true
    · obtain ⟨rfl,u⟩ := a₁.mp w
      have h₀ : 0 < fuel := by
        by_contra! h
        apply u
        have f : fuel = 0 := by omega
        exact f₀.finish f₂ g δ sound (by simpa [f] using long)
      have h₁ : 2^rounds kit ≤ 2^(fuel-1)*(2*lim) := by
        rw [←mul_assoc,←pow_succ,Nat.sub_add_cancel h₀];exact long
      have k : P = ∅ ∧ Rejected x v := by
        rcases classify z with d|⟨j,_,y,_⟩
        · exact d.2
        omega
      obtain ⟨rfl,s⟩ := k
      rw [show respond (pace kit v a₀' x (p₀+p) (q₀+q) cache) lim
          (out,retry kit (panel a₀'.c) cache out) = _ from repeat_at w lim] at e
      have u₁ := f₀.delay f₂ g u s z.settled
      have y := run₀.retry z

      obtain ⟨x',pX,qX,P',i',out',m',n',k',t',cache',h',w',z',c',path,k₀,x₀⟩ :=
        ih (fuel-1) (by omega) u₁ y.1 out h₁
      refine ⟨x',p+pX,q+qX,P',i',out',m',n+n',k'+1,t',cache',g.path.trans h',?_⟩
      rw [←add_assoc p₀,←add_assoc q₀]
      refine ⟨w',z',c',.more rfl e path,by omega,?_⟩
      unfold balance at x₀
      rw [y.2,Nat.cast_sub h₀,Nat.cast_one,sub_add_cancel] at x₀
      have le := amount_step (v:=v) (X:=X) f₀.context
        (Nat.add_le_add_left (Nat.le_add_right (p₀+p) pX) p') (Nat.add_le_add_left (Nat.le_add_right (q₀+q) qX) q')
        (by simp : (∅:Finset ℕ).card ≤ P'.card)
      rw [Nat.cast_add,add_mul,one_mul]
      linarith only [l,x₀,le]
    rw [stop_at w] at e
    have y : i ≠ 0 ∨ x.S = ∅ := by
      have t := mt a₁.mpr w
      exact or_iff_not_imp_left.mpr fun a => by_contra (fun z => t ⟨not_not.mp a,z⟩)
    refine ⟨x,p,q,P,i,out,m,n,1,2*lim,cache,g.path,f₀.chosen f₂ g z y,z,
      run₀,.single rfl e,by omega,l.trans (add_le_add le_rfl ?_)⟩
    exact le_mul_of_one_le_left (amount_nonneg f₀.context) (by simp)


end NR15.Root.Drive
