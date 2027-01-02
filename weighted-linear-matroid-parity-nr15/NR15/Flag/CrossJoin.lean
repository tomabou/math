import NR15.Flag.Crossing
/-! Segment composition and framing. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Crossing
open NR53 NR15.Run NR15.Flag.Numerical Finset
open NR15.Flag.Aux.Pulse NR15.Flag.Dyad
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t : ℕ} {back c : Bool} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

variable {d : Mem (Event F)} {S U : Set ℕ} {P Q R : Claim F}
    {G H M : Mem F}


namespace Pass

theorem join (a : Pass d o n c l back S P Q) (b : Pass d (o+n) m c l back U Q R) :
    Pass d o (n+m) c l back (S ∪ U) P R := by
  cases back
  · intro G h
    obtain ⟨H,k,f,r⟩ := a G h
    obtain ⟨M,w,g,s⟩ := b H k
    exact ⟨M,w,fun i p => (f i (mt Or.inl p)).trans (g i (mt Or.inr p)),r.join s⟩
  intro M h
  obtain ⟨H,k,f,s⟩ := b M h
  obtain ⟨G,w,g,r⟩ := a H k
  exact ⟨G,w,fun i p => (f i (mt Or.inr p)).trans (g i (mt Or.inl p)),r.join s⟩

theorem enlarge (a : Pass d o n c l back S P Q) (p : S ⊆ U) :
    Pass d o n c l back U P Q := by
  intro G h
  obtain ⟨H,k,f,r⟩ := a G h
  exact ⟨H,k,fun i b => f i (mt (@p i) b),r⟩

theorem revise (a : Pass d o n c l back S P Q)
    {A B : Claim F}
    (left : ∀ G, beginAt back A B G → beginAt back P Q G)
    (right : ∀ G H, beginAt back A B G → beginAt back Q P H → hold S G H →
      beginAt back B A H) :
    Pass d o n c l back S A B := by
  intro G h
  obtain ⟨H,k,f,r⟩ := a G (left G h)
  exact ⟨H,right G H h k f,f,r⟩

theorem frame (a : Pass d o n c l back S P Q)
    (f : ∀ G H, hold S G H → R G → R H) :
    Pass d o n c l back S (fun G => P G ∧ R G) (fun G => Q G ∧ R G) := by
  apply a.revise
  · intro G h
    cases back <;> exact h.1
  intro G H h k z
  cases back <;> exact ⟨k,f G H z h.2⟩

theorem remap (a : Pass d o n c l back S P Q)
    {d' : Mem (Event F)} (p₀ : ∀ i < n, reel (d (o+i)) c = reel (d' (p+i)) c) :
    Pass d' p n c l back S P Q := by
  intro G h
  obtain ⟨H,k,f,W,b,e,r⟩ := a G h
  exact ⟨H,k,f,W,b,e,fun i h => (p₀ i h) ▸ (r i h)⟩

end Pass
end NR15.Flag.Aux.Crossing

