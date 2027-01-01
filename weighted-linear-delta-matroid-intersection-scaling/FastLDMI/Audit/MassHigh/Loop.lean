import FastLDMI.Audit.MassHigh.Single

/-! # Bound the number of changes by the number of live terminals

Every successful attempt removes at least one terminal. The search itself
never writes the store. We use determinism to transfer the bound to the
given run with exactly its own output. -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Audit.Mass
open Global Global.Marked Numeric Numeric.Dynamic Polar Arbor Scaling
noncomputable section
set_option maxHeartbeats 110000
set_option synthInstance.maxSize 2400
set_option maxRecDepth 3000
variable {T I K W : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] {A : Mat (Axes T I) K} {α : I → ℤ}
    {B : Numeric.Tree T W} {y : Numeric.Face T I K}
    {X : Store (Axes T I) K} {L G : Square T I K}
    {D : Distance.MatrixD (Axes T I) W}
    {N R τ τ₁ fee n : ℕ} {data : Data T I} {q : Cap}
    {t : Finset T} {d : Finset I} {c : Controller T I K} {C : Cargo T I K}

open Doubling
variable {c₀ : Controller (Fin n) I K} {x₀ x₁ x₂ : Packet (Fin n) I K}
    {data₀ : Data (Fin n) I} {C₀ : Cargo (Fin n) I K}
    {A₀ : Mat (Axes (Fin n) I) K} {B₀ : Numeric.Tree (Fin n) W}
    {D₀ : Distance.MatrixD (Axes (Fin n) I) W}
    {y₀ : Numeric.Face (Fin n) I K}
    {X₀ : Store (Axes (Fin n) I) K} {L₀ : Square (Fin n) I K}


theorem bound_loop (h : Budget c₀ data₀ N R τ τ₁ fee)
    (r : Ready data₀.M R A₀ α B₀ D₀ y₀ X₀ L₀)
    (cache : c₀.side.resident y₀.chart X₀ C₀)
    (seen : Chart.Seen y₀.marks y₀.origin)
    (strict : ∀ e, y₀.chart.tight ∅ e → e = ∅) (size : q.goal ≤ data₀.M^2) :
    ∃ p j, Loop c₀ α data₀ (ship y₀ X₀ L₀ C₀) q p j ∧
      mass p.1.snap.tree.q ≤ mass X₀.q + (y₀.chart.live.card:ℤ)*(16*(N:ℤ)^2) := by
  suffices aux : ∀ m : ℕ, ∀ {q : Cap} {y : Numeric.Face (Fin n) I K} {X L C},
      y.chart.live.card ≤ m → Ready data₀.M R A₀ α B₀ D₀ y X L →
      c₀.side.resident y.chart X C → Chart.Seen y.marks y.origin →
      (∀ e, y.chart.tight ∅ e → e = ∅) → q.goal ≤ data₀.M^2 →
      ∃ p j, Loop c₀ α data₀ (ship y X L C) q p j ∧
        mass p.1.snap.tree.q ≤ mass X.q + (m:ℤ)*(16*(N:ℤ)^2) from
    aux _ le_rfl r cache seen strict size
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro q y X L C cur ready resident flags lock cap
    obtain ⟨j,_,f⟩ := h.search
    rcases f.one ready.prepared resident lock q cap with ⟨⟨k,v,_⟩,_⟩ |
        ⟨t,d,g,⟨k,v,_⟩,t₀,s,gain,pos,_⟩
    · have a := miss (x:=ship y X L C) (α:=α) (c:=c₀)
        (b:=(q.goal,Chart.capBound data₀ q)) v
      rw [← header_value] at a
      exact ⟨_,_,.stop a,le_add_of_nonneg_right (by positivity)⟩
    have pos' : 0 < t.card := by omega
    obtain ⟨A',Y,J,C',step,e,res,new,_⟩ := h.exchange ready resident flags lock t₀ s pos'
    have a := hit (x:=ship y X L C) (α:=α) (c:=c₀)
      (b:=(q.goal,Chart.capBound data₀ q)) (t:=t) (d:=d) (g:=g) v
    have z := exchange_small (C:=C) h ready flags lock t₀ s pos'
    dsimp only at a z
    rw [e,← header_value] at a
    rw [e] at z
    change mass Y.q ≤ mass X.q + 16*(N:ℤ)^2 at z
    have sub := step.chosen.1.1
    have card := card_le_card sub
    have width : 2*g ≤ data₀.M^2 := by
      rw [← gain]; exact card.trans ((card_le_univ _).trans h.len)
    have drop : (y.markedPivot A' t d).chart.live.card < m := by
      change (y.chart.live \ t).card < m
      rw [card_sdiff_of_subset sub]
      omega
    have lock' : ∀ e, (y.markedPivot A' t d).chart.tight ∅ e → e = ∅ :=
      fun _ => step.no_neutral ready.prepared.nonneg s (show 0 < 4 by decide)
    obtain ⟨p,j,tail,b⟩ :=
      ih _ drop le_rfl new res (Chart.seen_record _ _) lock' (cap_next h width q)
    refine ⟨_,_,.more a pos tail,b.trans ?_⟩
    have l : ((y.markedPivot A' t d).chart.live.card : ℤ) + 1 ≤ (m:ℤ) := by omega
    have u := mul_le_mul_of_nonneg_right l (show (0:ℤ) ≤ 16*(N:ℤ)^2 by positivity)
    rw [add_mul,one_mul] at u
    omega

end
end FastLDMI.Audit.Mass
