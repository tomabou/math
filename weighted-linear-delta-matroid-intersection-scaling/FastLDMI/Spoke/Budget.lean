import FastLDMI.Spoke.Batch

open Matrix Finset LDMI
open scoped Matrix Classical
namespace FastLDMI.Spoke
open Scan Scan.State Star
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {D : Data V K} {M : Model D} {s t : State V K} {i j k : V}
    {H : Finset V} {a : Option V} {d : Axis V} {l r : List V} {n m : ℕ}

open Tick
variable [DecidableEq K] {b : Bool}

theorem still (g : s.Finished D) (d : Axis V) : (cycle d D r l s b).val = s := by
  induction l with
  | nil =>
    change s.advance D d = s
    rcases s.advances D d with a|⟨_,h⟩
    · generalize s.advance D d = t at a
      cases a with
      | wake i m => exact (g.1 i m).elim
      | resolve i _ m _ | commit i m _ => exact (g.2 i m).elim
    exact h
  | cons i l ih => exact (skip d (g.2 i)).1.trans ih

def repeatScan (d : Axis V) (D : Data V K) (l r : List V) : ℕ → State V K → Tick (State V K)
  | 0,s => plain s
  | n+1,s => do
    let _ ← pulse (Pulse.minus (n+1) 1)
    let t ← cycle d D r l s false
    repeatScan d D l r n t

structure Row (H : Finset V) (l r : List V) : Prop where
  major : ∀ i, i ∈ l ↔ i ∈ H
  minor : ∀ i, i ∈ r ↔ i ∉ H
  long : l.Nodup
  short : r.Nodup

theorem main_loop (d : Axis V) (w : s.Valid M) (e : Fan D H) (u : Row H l r)
    (j : quota D H s ≤ n ∨ s.Finished D) :
    (repeatScan d D l r n s).val.Closed M ∧
    (repeatScan d D l r n s).time ≤ bank r s + n*(room d r l false+8)+2 := by
  induction n generalizing s with
  | zero =>
    rw [repeatScan]
    have f : s.Finished D := by
      rcases j with j|j
      · have y : s.groups.card = 0 := by unfold quota at j;omega
        have z : ∀ i : V, False := fun i =>
          (card_pos.mpr (show s.groups.Nonempty from
            ⟨s.tag i,mem_image_of_mem _ (mem_univ i)⟩)).ne' y
        exact ⟨fun i => (z i).elim,fun i => (z i).elim⟩
      exact j
    exact ⟨⟨w,f⟩,by simp [plain,pulse]⟩
  | succ n ih =>
    have g := cycle_ok d w e (b := false) (by simp [Paid])
      (fun k => (u.minor k).mpr) (fun k => (u.major k).mp) (fun i h _ => (u.major i).mpr h)
    have q : quota D H (cycle d D r l s false).val ≤ n ∨
        (cycle d D r l s false).val.Finished D := by
      rcases j with j|j
      · rcases g.better with p|p
        · left;omega
        exact Or.inr p
      rw [still j];exact Or.inr j
    obtain ⟨k,z⟩ := ih g.valid q
    rw [repeatScan,bind_val,bind_val]
    refine ⟨k,?_⟩
    simp only [bind_time,pulse,Pulse.minus,Nat.succ_mul]
    have := g.time;omega


end
end FastLDMI.Spoke
