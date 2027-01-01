import FastLDMI.Tier.Clip.Shallow

/-! # Pull a shallower visibility proof through all levels of an actual replay -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Flux
open Polar Arbor Pulse Rewrite Install Traverse Sectional MM MM.Schur
noncomputable section
variable {V I K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k : ℕ} {r : Axis V} {e : V ≃ Fin m} {i j h : V}
  {M B J L : Matrix V V K} {P : Book V K} {U : Store V K}
  {x : Traverse.State V K} {D : Finset V} {T : Finset (Fin m)} {θ : V → V}
  {F : Stream.Jobs V K k} {v : Reform.Archive K k m} {α : Fin k}
  {Y : Bin V K} {b : Bed V K} {c : V → Twig V K}

variable {P₀ : Book V K} {O : Polar.Change V K} {l t : ℤ}
  {policy : Policy} {z : Route.Locus policy F} {X : Stream.Square K m k}
  {a b₀ : ℕ} {R : Rect K k m} {u u₀ : Store V K}
  {j₀ : ℕ} {d : j₀ ≤ k} {y : Traverse.State V K} {w : Traverse.Entry V K}
  {s : V → K}


variable {old : Policy}


theorem all_old (a : Readable old (z.stage k) i) (d : j₀ ≤ k) :
    Readable old (z.stage j₀) i := by
  induction d using Nat.decreasingInduction with
  | self => exact a
  | of_succ j e ih => exact step_old (z.step ⟨j,e⟩) ih

theorem trace_play (h : Replay.Run z r e B X T v R) (g : Marked z e T v 0 u)
    (a : Readable old (z.stage k) i)
    (q : Path old i (Rewrite.cell (z.stage 0) i)
      ((z.stage 0).depth i) (u.nodes (u.m i))) (j : ℕ) (d : j ≤ k) :
    Marked z e T v j (replay e F v u j d) ∧
    Path old i (Rewrite.cell (z.stage j) i) ((z.stage j).depth i)
      ((replay e F v u j d).nodes ((replay e F v u j d).m i)) := by
  induction j with
  | zero => exact ⟨g,q⟩
  | succ j ih =>
    obtain ⟨u₀,b⟩ := ih (Nat.le_of_succ_le d)
    exact ⟨Live.marked (α:=⟨j,d⟩) h u₀,trace_old (α:=⟨j,d⟩) h u₀ (all_old (z:=z) a d) b⟩

variable [DecidableEq K]

theorem old_start (a : Choice (z.stage 0) (pull e T) θ)
    (b : ¬folded ((z.stage 0).nodes ((z.stage 0).m i))) (f : V → V)
    (r : Axis V) (v : Reform.Archive K k m) :
    let u := Rewrite.launch r f (z.stage 0) e v (pull e T) θ
    Path old i (Rewrite.cell (z.stage 0) i) ((z.stage 0).depth i) (u.nodes (u.m i)) := by
  dsimp only [Rewrite.launch,Function.comp_apply]
  rw [leaves,a.within _ (z.fixed 0 i)]
  cases y : (z.stage 0).nodes ((z.stage 0).m i) with
  | point | pair => trivial
  | fork => rw [y] at b; exact (b trivial).elim

omit [DecidableEq K] in
theorem old_final (m : Marked z e T v k u) (w : z.stage k = beginFrom u₀ Y)
    (Z : Bin V K) (h : Z.owner i = none)
    (p : Path old i (Rewrite.cell (z.stage k) i)
      ((z.stage k).depth i) (u.nodes (u.m i))) :
    Readable old (beginFrom u Z) i := by
  refine ⟨h,?_⟩
  have e : Rewrite.cell (beginFrom u Z) i = Rewrite.cell (z.stage k) i := by
    ext j; exact m.iff
  have d : (z.stage k).depth i = 0 := by rw [w]; rfl
  rw [d] at p
  rw [e]
  exact p


theorem trace_finish (h : Replay.Run z r e B X T v R)
    (a : Choice (z.stage 0) (pull e T) θ)
    (f : V → V) (w : z.stage k = beginFrom u₀ Y)
    (d : ExtendsPolicy old policy) (b : Readable old (beginFrom u₀ Y) i) :
    Readable old (beginFrom (rebuild r f (z.stage 0) e F v (pull e T) θ)
      (bin r (z.stage 0) θ (incoming e v))) i := by
  have g : Marked z e T v 0 (Rewrite.launch r f (z.stage 0) e v (pull e T) θ) :=
    ⟨fun i => a.within _ (z.fixed 0 i),fun _ _ h => congrArg θ h,
      (start_price ..).symm,rfl⟩
  have y : Readable old (z.stage k) i := by rw [w]; exact b
  have l := exposed (z:=z) (i:=i) ⟨y.1,relax d y.2⟩
  obtain ⟨m,p⟩ := trace_play h g y (old_start a l f r v) k le_rfl
  exact old_final m w (bin r (z.stage 0) θ (incoming e v))
    ((owner r (incoming e v) a i).mpr l) p

end
end FastLDMI.Tier.Flux
