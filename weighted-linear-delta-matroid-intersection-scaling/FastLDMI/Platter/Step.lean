import FastLDMI.Platter.Collect

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Platter
open Global Global.Finder Polar Bundle Arms Arbor Scaling Small Pulse Redo
noncomputable section
set_option synthInstance.maxSize 1800
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L A : Matrix V V K} {x : Bed V K} {X : Store V K}
    {m : V → V} {h i j : V} {H D : Finset V}
    {Y Y₀ W : Badge.Info V K} {z : V → Spoke.Cell V K}
    {N M R γ b c t n f g w a₀ : ℕ} {ε : ℝ} {useTies : Bool}
    {e : Fin b → V} {idx : V → Fin b} {v : Axis V} {l : List V}
variable {y y' : State V K} {a : Record (Fin b) K}
variable {d : Plan ε V K}
    [DecidableEq K]

def step (d : Plan ε V K) (π : V ≃ Fin d.axis.len) (mate : V → V)
    (X : Store V K) (z : V → Spoke.Cell V K) (H : Finset V) (h : V) (y : State V K) := do
  let b ← bit H h
  let i ← Pulse.read mate h
  let u ← equal d.axis i h
  let skip ← either b u
  test skip (fun _ => ref y) fun _ => do
    let m ← ref X.m
    let l ← collect d.axis m h
    attempt d π mate X z h l y

def due (d : Plan ε V K) (γ f t c w : ℕ) (m : V → V) (h : V) :=
  d.fee γ f t c w (part univ m h).card

variable (s : Scene d M γ f t c g w P X L Y₀ z) (π : V ≃ Fin d.axis.len)
    (u : h ∈ sons univ X.m) (l₀ : h ∉ D)
    (r₀ : Kept P X L Y₀ γ (d.high g X.m) D y)
include s

theorem enough (u : h ∈ sons univ X.m) : 100 ≤ due d γ f t c w X.m h := by
  have a : 100 ≤ d.bill γ f t c := by have := d.minimum γ f t c;omega
  exact (((a.trans (Nat.le_mul_of_pos_right _ s.pos)).trans
    (Nat.le_mul_of_pos_right _ (card_pos.mpr ⟨_,childAt u⟩))).trans
    (Nat.le_mul_of_pos_right _ s.width))

include u l₀ r₀

theorem step_ok :
    (step d π P.mate X z (d.high g X.m) h y).Ensures
      (Kept P X L Y₀ γ (d.high g X.m) (insert h D))
      (due d γ f t c w X.m h - 7) := by
  have v (b u) : (either b u).time = 3 := by
    simp [either,test_time]
  simp only [step,Ensures,bind_time,bind_val,bit,Pulse.read,equal,v,test_val,test_time,
    either_val,decide_eq_true_eq]
  split
  · rename_i a
    obtain ⟨Y,r⟩ := r₀
    refine ⟨⟨Y,r.skip s.forest.toSurface (mem_sons.mp u).2 a⟩,?_⟩
    have := enough s u
    rw [ref_time]
    omega
  rename_i a
  obtain ⟨k,p⟩ := not_or.mp a
  have j := collect_ok d.axis X.m h
  obtain ⟨b₀,r⟩ := j.1
  have y := attempt_ok s π p u k l₀ r₀ b₀ r
  refine ⟨y.1,?_⟩
  have q := y.2
  have t := j.2
  have z := charge s (card_pos.mpr ⟨_,childAt u⟩) (card_le_univ _)
    (not_not.mp fun h' => k (mem_filter.mpr ⟨u,h'⟩))
  rw [← List.toFinset_card_of_nodup b₀,r] at q
  unfold due
  simp only [ref_time,ref_val]
  omega

end
end FastLDMI.Platter
