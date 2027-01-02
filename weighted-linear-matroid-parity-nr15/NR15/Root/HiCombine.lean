import NR15.Root.HiReset

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

open NR15.Flag.Aux
variable {F : Type} [Field F] [DecidableEq F] {H : Kit F}
    {v w : Body F} {t : Stage F} {I X D Y : Type} {δ : ℝ} {b c k l : ℕ}

namespace Glide
variable (U : I → Trigger H c) (d : 0 < δ) (P : Program H δ c)
  (a : 4194304 ≤ c) (z : 5000 ≤ l) (k₀ : k+1 ≤ l) (b₀ : H.k ≤ l)
local notation "V" => (fun i => Trigger.cell (U i))
local notation "B" => (fun i => Signal.v (Trigger.toSignal (U i)))
local notation "S" => (fun i => Trigger.s (U i))
local notation "R" => (fun i => Epoch.factor (lift l) (total (size (Body.t (B i)))))
local notation "Q" => (fun i => Cell.code (V i))

include d P a z k₀ b₀
theorem deliver :
    ∃ W : I → Cell H, ∃ T : I → ℝ, (∀ i, Ended (U i) (W i) δ k (lift l) (T i)) ∧
      Paced F Q (fun i => ((U i).cap,(W i).code)) T R := by
  let G := fun i => (U i).first
  obtain ⟨w,s,v,p⟩ := dispatch (fun i : {i // G i = true} => U i.val)
    d P a z k₀ b₀ (fun i => i.property)
  obtain ⟨u,t,x,q⟩ := reset (fun i : {i // G i ≠ true} => U i.val)
    d P a z k₀ b₀ (fun i => i.property)
  let W i := if h : G i = true then w ⟨i,h⟩ else u ⟨i,h⟩
  let T i := if h : G i = true then s ⟨i,h⟩ else t ⟨i,h⟩
  have k (i) : Ended (U i) (W i) δ k (lift l) (T i) := by
    unfold W T
    split
    next e => exact v ⟨i,e⟩
    next e => exact x ⟨i,e⟩
  have b : Budget T := fun i => ((U i).covers d.le).trans (k i).room
  have y := ((test U d ((by omega : 6 ≤ l).trans (lift_big l))).mono (U:=T)
    (fun i => (k i).room)).paced R
  refine ⟨W,T,k,y.snd.pair (Paced.split (t:=G) b y.fst ?_ ?_)⟩
  · refine (p.mono ?_).congr ?_
    · intro i;rw [show T i.val = s i by dsimp only [T];rw [dif_pos i.property]]
    intro i;rw [show W i.val = w i by dsimp only [W];rw [dif_pos i.property]]
  refine (q.mono ?_).congr ?_
  · intro i;rw [show T i.val = t i by dsimp only [T];rw [dif_neg i.property]]
  intro i;rw [show W i.val = u i by dsimp only [W];rw [dif_neg i.property]]

end Glide
end NR15.Root.High
