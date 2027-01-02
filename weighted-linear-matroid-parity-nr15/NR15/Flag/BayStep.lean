import NR15.Flag.BayStream
/-! An edge certificate is needed only when the lower slot of
that same path contains a mark. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands Finset NR15.Run
open NR53.Front (Cabinet)
open NR15.Flag.Aux.Pulse
open NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b N R H h : ℕ}
  {x : Cabinet F} {i j : Fin n}
  {q r s : Slot x} {p : Level.Sound n x}

variable {y : Cabinet F} {p' : Level.Sound m y} {z : Slot y}
    {σ : Fin n → Fin m} {u : Log} {Z : Set (Fin n)}
    {e g : ℕ}
    (p₀ : Level.Sound n x) (p₁ : Level.Sound m y)
    (g₀ : Ordered.Growing n x 0)
    (a : Retained x y u σ Z)

variable {V : Logbook x} {L : Type} {B : Finset L} {ν : L → Fin n}
    {α β : Beacon}

def Bridge (v : Mem (Pulse.Event F)) (q : Slot x) (α β : Beacon) (d : ℕ) :=
  if top q < bot q then ∃ γ a b, Advances (v 0) α γ a ∧ Advances (v 1) γ β b ∧ d = a+b
  else Advances (v 0) α β d

theorem bridge (h : under p q r)
    (e : Bridge (V r) r α β d) :
    Journey (stream p V q) (start p r) α (finish p r) β d := by
  have u : stream p V q (start p r) = V r 0 := by
    simpa only [Nat.add_zero] using stamp_at (d:=0) V h (by unfold width;split <;> omega)
  rw [local_span,width]
  unfold Bridge at e
  split
  next a =>
    rw [ite_eq_left a] at e
    obtain ⟨γ,l,m,t₀,t₁,rfl⟩ := e
    have w := stamp_at (d:=1) V h (by rw [width,ite_eq_left a];decide)
    exact two (y:=γ) (u.symm ▸ t₀) (w.symm ▸ t₁)
  next a =>
    rw [ite_eq_right a] at e
    exact one (u.symm ▸ e)

def Flows (p : Level.Sound n x) (ν : L → Fin n) (B : Finset L) (V : Logbook x) :=
  ∃ f : Slot x → Beacon, ∀ q r, line p q r → (share p ν B r).Nonempty →
    Bridge (V q) q (f r) (f q) (#(share p ν B q)-#(share p ν B r))

theorem connected (h : under p q r) : share p ν B r ⊆ share p ν B q :=
  fun _ w => mem_filter.mpr ((mem_filter.mp w).imp_right (fun t => h.2.2 t))

theorem reach {G : Slot x → Beacon}
    (v : ∀ q r, line p q r → (share p ν B r).Nonempty →
      Bridge (V q) q (G r) (G q) (#(share p ν B q)-#(share p ν B r)))
    (l : under p q r) (w : (share p ν B r).Nonempty) :
    Journey (stream p V q) (finish p r) (G r) (finish p q) (G q)
      (#(share p ν B q)-#(share p ν B r)) := by
  suffices ∀ s, under p q s → under p s r →
      Journey (stream p V q) (finish p r) (G r) (finish p s) (G s)
        (#(share p ν B s)-#(share p ν B r)) from this q (.self _ _) l
  intro s
  induction s using WellFounded.induction (measure (pos p)).wf with
  | h s ih =>
    intro u f
    by_cases e : s = r
    · rw [e,Nat.sub_self]
      exact .nil
    obtain ⟨s',a,b⟩ := step f e
    have t := ih s' (show pos p s' < pos p s by rw [a.next]; omega) (u.trans a.under) b
    have k := bridge u (v _ _ a (w.mono (connected b)))
    rw [order a] at k
    have y := t.app k
    have c := card_le_card (connected (ν:=ν) (B:=B) b)
    have d := card_le_card (connected (ν:=ν) (B:=B) a.under)
    convert y using 1
    omega

end NR15.Flag.Aux.Ridge

