import FastLDMI.Global.Join.Unit

/-! # Assembly from the remaining observation and width programs -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
noncomputable section

set_option synthInstance.maxSize 1800
variable {K : Type} [Field K] [DecidableEq K] {m i N D n x y r κ δ : ℕ}
    {p : Bank m i K} {v : Vouchers} {k : Prices}
    {T I W : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [DecidableEq W]
    {ε a b c d : ℝ} {G : MM.Kernels}

def UpperFamily.Valid (H : UpperFamily) : Prop :=
  ∀ {ε : ℝ} (q : Arithmetic ε), ∃ f g : ℕ → ℕ, Series f ε ∧ Series g ε ∧
    ∀ (K : Type) [Field K] [DecidableEq K] (m i N u : ℕ) (data : Label m i)
      (h : Geometry m i N u data), ∃ e, e ≤ f N*N*data.M ∧
      Rack.Serves (H q.kernels K m i N u data h) (Fin m) data N (largeLimit N) (g N) e

def LowerFamily.Valid (L : LowerFamily) : Prop :=
  ∀ {ε : ℝ} (q : Arithmetic ε), ∃ f : ℕ → ℕ, Series f ε ∧
    ∀ (K : Type) [Field K] [DecidableEq K] (m i N u : ℕ) (data : Label m i)
      (h : Geometry m i N u data),
      let p := L q.kernels K m i N u data h
      Motion.Widths p data (List.finRange m) N u (f N) ∧
      Motion.Travel p data (List.finRange m) N u (f N)

theorem combine {H : UpperFamily} {L : LowerFamily} (a₀ : H.Valid) (b₀ : L.Valid)
    (q : Arithmetic ε) : ∃ f, (equip H L q.kernels).Valid f ∧ f.Grows ε := by
  obtain ⟨f,g,t,p,x⟩ := a₀ q
  obtain ⟨u,v,y⟩ := b₀ q
  refine ⟨⟨f,g,u,q.liftPrice⟩,?_,t,p,v,q.lift_ok⟩
  intro K _ _ m i N u data h
  obtain ⟨l,b⟩ := y K m i N u data h
  exact ⟨x K m i N u data h,l,b,q.preserves h,q.unit h⟩

theorem solve {H : UpperFamily} {L : LowerFamily} (h : H.Valid) (l : L.Valid)
    (pos : 0 < ε) :
    ∃ (D : ℕ) (d : 0 < D) (g : MM.Kernels),
      (Program.mk D d g (equip H L g)).Optimizes ε :=
  synthesis (equip H L) (fun q => combine h l q) pos

end
end FastLDMI.Global
