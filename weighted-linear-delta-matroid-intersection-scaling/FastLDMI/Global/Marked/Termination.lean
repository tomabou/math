import FastLDMI.Global.Marked.Accounting

/-! # Termination by live cardinality with the reserve tied to the same execution -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Marked
open Numeric Numeric.Dynamic Polar Arbor Scaling
noncomputable section

variable {T I K W : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K]
    {A A' : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W}
    {y y' : Numeric.Face T I K} {F Q : Chart T I K}
    {X Y Z : Store (Axes T I) K} {L J G : Square T I K}
    {D : Distance.MatrixD (Axes T I) W}
    {N M u R τ fee g n : ℕ} {data : Data T I} {q : Cap}
    {t : Finset T} {d : Finset I}

open Doubling

variable [DecidableEq K] {c₀ : Controller (Fin n) I K} {x₀ x₁ x₂ : Packet (Fin n) I K}
  {data₀ : Data (Fin n) I} {τ₁ : ℕ} {C : Cargo (Fin n) I K} {k j l p z : ℕ}
  {A₀ : Mat (Axes (Fin n) I) K} {B₀ : Numeric.Tree (Fin n) W}
  {D₀ : Distance.MatrixD (Axes (Fin n) I) W}
  {y₀ : Numeric.Face (Fin n) I K}
  {X₀ : Store (Axes (Fin n) I) K} {L₀ : Square (Fin n) I K}

def Finished (c : Controller (Fin n) I K) (data : Data (Fin n) I) (R τ fee : ℕ)
    (A : Mat (Axes (Fin n) I) K) (α : I → ℤ) (B : Numeric.Tree (Fin n) W)
    (D : Distance.MatrixD (Axes (Fin n) I) W) (q : Cap)
    (y : Numeric.Face (Fin n) I K) (X : Store (Axes (Fin n) I) K)
    (L : Square (Fin n) I K) (C : Cargo (Fin n) I K) : Prop :=
  ∃ y' Y J C' p r,
    Loop c α data (ship y X L C) q (ship y' Y J C') p ∧ Numeric.Face.Marked data y q y' r ∧
    Ready data.M R A α B D y' Y J ∧ (∀ e, y'.chart.tight ∅ e → e = ∅) ∧
    c.side.resident y'.chart Y C' ∧ Global.Shift data.M X Y 0 ∧
    p + funds c.side data.M R τ Y C' ≤ funds c.side data.M R τ X C + price fee*subtotal data.M r

set_option maxHeartbeats 180000 in
theorem Budget.loop (h : Budget c₀ data₀ N R τ τ₁ fee)
    (r : Ready data₀.M R A₀ α B₀ D₀ y₀ X₀ L₀)
    (cache : c₀.side.resident y₀.chart X₀ C)
    (seen : Chart.Seen y₀.marks y₀.origin)
    (strict : ∀ e, y₀.chart.tight ∅ e → e = ∅) (size : q.goal ≤ data₀.M^2) :
    Finished c₀ data₀ R (τ+τ₁) fee A₀ α B₀ D₀ q y₀ X₀ L₀ C := by
  suffices aux : ∀ m : ℕ, ∀ {q : Cap} {y : Numeric.Face (Fin n) I K} {X L C},
      y.chart.live.card ≤ m → Ready data₀.M R A₀ α B₀ D₀ y X L →
      c₀.side.resident y.chart X C → Chart.Seen y.marks y.origin → (∀ e, y.chart.tight ∅ e → e = ∅) → q.goal ≤ data₀.M^2 →
      Finished c₀ data₀ R (τ+τ₁) fee A₀ α B₀ D₀ q y X L C from
    aux _ le_rfl r cache seen strict size
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro q y X L C cur ready resident flags lock cap
    obtain ⟨y',Y,J,C',g,k,p,go,what,z,w,move,cost⟩ := h.one ready resident flags lock cap
    rw [← header_value] at go
    rcases what with ⟨rfl,rfl,b,rfl⟩|⟨t,d,A,step,sat,gain,pos,small,short,rfl,rfl⟩
    · exact ⟨_,_,_,_,_,_,.stop go,.failed b,z,lock,w,move,pay_stop h cost⟩
    have sub := step.chosen.1.1
    have card := card_le_card sub
    have width : 2*g ≤ data₀.M^2 := by
      rw [←gain]; exact card.trans ((card_le_univ _).trans h.len)
    have drop : (y.markedPivot A t d).chart.live.card < m := by
      change (y.chart.live \ t).card < m
      rw [card_sdiff_of_subset sub]
      omega
    have lock' : ∀ e, (y.markedPivot A t d).chart.tight ∅ e → e = ∅ :=
      fun _ => step.no_neutral ready.prepared.nonneg sat (show 0 < 4 by decide)
    obtain ⟨y'',Z,H,C'',l,r',tail,tr,v,a,w',u,b⟩ :=
      ih _ drop le_rfl z w (Chart.seen_record _ _) lock' (cap_next h width q)
    exact ⟨_,_,_,_,_,_,.more go pos tail,.more step sat gain pos small short tr,
      v,a,w',Marked.trans move u,pay_progress h cost b small width⟩

end
end FastLDMI.Global.Marked
