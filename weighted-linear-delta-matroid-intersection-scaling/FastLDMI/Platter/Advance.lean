import FastLDMI.Platter.State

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
    {p : MM.Bank} {q : Arithmetic ε} {r : V ≃ Fin n}
    {e : Fin b → V} {idx : V → Fin b} {v : Axis V} {l : List V}
variable {y y' : State V K} {a : Record (Fin b) K}

/-- Update the three runtime handles only after a finite execution
of the tied component procedure. -/
def commit (y : State V K) (e : Fin b → V) (idx : V → Fin b) (h : V)
    (a : Record (Fin b) K) (A : Matrix V V K) := do
  let f ← ref y.height
  let c ← ref a.height
  let u ← Spoke.scatter (slots b) e f c
  let p ← ref a.pick
  let l ← ref (touch (slots b) e idx p)
  let w ← ref y.writers
  let z ← Pulse.put w h l
  let _ ← ref A
  let _ ← ref u
  ref (State.mk A u z)

theorem scattered {v₀ : V → ℕ} (s : Span (region All m h) e)
    (p : Spoke.Patch e Y.height v₀ (W.read e).height) :
    v₀ = (patch m h Y W).height := by
  funext i
  by_cases t : m i = h
  · obtain ⟨i,rfl⟩ := s.fill i ⟨trivial,t⟩
    exact (p.1 i).trans (if_pos t).symm
  have z (j) : e j ≠ i := fun r => t (r ▸ (s.mem j).2)
  exact (p.2 _ z).trans (if_neg t).symm

theorem advance (z : Sound P x L Y₀ γ H D y Y)
    (u : Site P x L h W) (l : h ∉ H)
    (q : ∀ i, x.m i = h → W.height i ≤ (W.output i).card)
    (a : y'.height = (patch x.m h Y W).height) (v : y'.table = board x (patch x.m h Y W))
    (c : Registers γ x.m (patch x.m h Y W) y'.writers) :
    Sound P x L Y₀ γ H (insert h D) y' (patch x.m h Y W) := by
  refine ⟨z.visible.patch u,?_,?_,?_,v,a,c⟩
  · intro i j r s
    have n : x.m i ≠ h := fun a => l (a ▸ r)
    have n' := s.symm.trans_ne n
    simpa only [patch,if_neg n,if_neg n'] using z.ordered i j r s
  · intro i r t
    by_cases d : x.m i = h
    · simpa only [patch,if_pos d] using q i d
    simpa only [patch,if_neg d] using z.reduced i ((mem_insert.mp r).resolve_left d) t
  intro i n
  exact z.agree (fun p => n (mem_insert.mpr (.inl p))) (fun p => n (mem_insert_of_mem p))

theorem commit_ok (z : Sound P x L Y₀ γ H D y Y)
    (s : Span (region All x.m h) e) (p : Function.LeftInverse idx e) (l : h ∉ H)
    (u : TS2.Glue.Done P (region All x.m h) h x.q L W) :
    (commit y e idx h (W.read e) (board x (patch x.m h Y W))).Ensures
      (fun y' => Sound P x L Y₀ γ H (insert h D) y' (patch x.m h Y W)) (25+b*22) := by
  have f := Spoke.scatter_ok (slots b) s.inj y.height (W.read e).height
  constructor
  · apply advance z ⟨u.supported,u.correct⟩ l
    · intro i t
      obtain ⟨i,rfl⟩ := s.fill i ⟨trivial,t⟩
      rw [← size s u.supported]
      exact u.cheap s i (mem_univ _)
    · apply scattered s
      exact (show y.height = Y.height from z.height) ▸ f.1
    · rfl
    exact marked z.marks (touch_ok (slots b) p s u.supported γ)
  have d := f.2
  rw [slots_len] at d
  simp only [commit,bind_time,ref_time,ref_val,Pulse.put]
  omega

end
end FastLDMI.Platter
