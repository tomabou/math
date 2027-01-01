import FastLDMI.Global.Cache.Shift

/-! # Updating the cached table without materializing its semantic witnesses -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Cache
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault Windowed Strip Payout Passage Lineup
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ A₁ A₂ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}

open Delivery
variable {R₀ R₁ : Register V W K} {F₀ F₁ : Matrix W V K} {r₀ : W}
    {cell : Spoke.Cell V K} {gift : Gift V W K} {Z : Info V K} {buckets : Finset ℕ}
    {G : Depot.Grid V W} {pool : List W}

variable {c₀ : Settings V W}

variable {S₁ S₂ : Script V W K} {R₂ : Register V W K} {F₂ : Matrix W V K}

variable {phase : Bool} {solver : Solver K}

variable {left right mid : Option (Node V K)} {blocks : List (Script V W K)} {δ : ℕ}

variable {stream : Feed.Stream (Plan V W K) W K}
variable {q₀ : Device V W} {U₀ Z₀ : Matrix W W K}
variable {R₃ : Register V W K} {F₃ : Matrix W V K}
variable {x₀ x₁ : Memory V W K}
    {q₁ : Device V W}
variable {f : Shift V W K}

def revise (q : Device V W) (solver : Solver K) (T' : Store V K)
    (old new : V → V) (D : Finset V) (f : Shift V W K) (x : Memory V W K) := do
  let s ← Pulse.fst x
  let a ← Pulse.snd x
  let w ← Pulse.fst a
  let r ← Pulse.snd a
  let pr ← organize q T'
  let t ← Pulse.fst pr
  let w' ← Pulse.snd pr
  let keep ← Seek.run q.c.v D w t
  let y ← Lineup.run false q solver old keep s r
  let v ← f y
  let z ← Lineup.run true q solver new keep t v
  let e ← Pulse.join w' z
  Pulse.join t e

def bill (q : Device V W) (β R H u : ℕ) :=
  3600*(q.ω.len+1)^2 + 2*Lineup.overhead q β R H + u

def splitCost (q : Device V W) (β R H u : ℕ)
    (R₀ R₁ : Register V W K) (S₁ S₂ : Script V W K) (keep : Mask V) :=
  3600*(q.ω.len+1)^2 + Lineup.cost q β R H keep R₀ S₁ +
    Lineup.cost q β R H keep R₁ S₂ + u

def staying (q : Device V W) (D : Finset V) (T' : Store V K)
    (S₁ : Script V W K) :=
  (Seek.run q.c.v D (written S₁) (program q T')).val

theorem revise_run (g : Driver q₀ solver β R N H)
    (s : Scene P T L N H) (t : Scene Q T' M N H)
    (a : Whole q₀.c.v q₀.c.γ q₀.c.d univ T S₁)
    (x : Mounted q₀.c R₀ F₀ univ T) (z : CorrectShift q₀ P Q D f u)
    (e : keep = staying q₀ D T' S₁) (j : S₂ = program q₀ T') :
    let p := revise q₀ solver T' P.mate Q.mate D f (image P S₁ R₀ F₀)
    Retained D univ T T' keep ∧
      ∃ R₁ F₁, Mounted q₀.c R₁ F₁ univ T' ∧
        (∀ A, Windowed.Active keep A → board R₁ A = board R₀ A) ∧
        p.Ensures (· = image Q S₂ R₁ F₁) (splitCost q₀ β R (H+N) u R₀ R₁ S₁ S₂ keep) := by
  subst keep S₂
  let k := staying q₀ D T' S₁
  have b := program_ok (q₀:=q₀) g.ok.basis t.view
  have c : Retained D univ T T' k := Seek.run_ok b s.view t.view (a.catalog s.view)
  obtain ⟨J,y,p⟩ := sweep_down g.licensed s.good s.view (old_cascade c s.view) a x
  have h := z R₀ J (p.bare g.ok.basis s.view s.good.1 s.good.2.1 c)
  obtain ⟨R₁,F₁,v,m⟩ := sweep_up g.licensed t.good t.view (new_cascade c t.view) b
    (p.translate s.view t.view c)
  have h₀ := Lineup.run_ok a s.view x s.tall g.depth (old_cascade c s.view) g.ok y
  have h₁ := Lineup.run_ok b t.view m t.tall g.depth (new_cascade c t.view) g.ok v
  refine ⟨c,R₁,F₁,m,fun A w => (v.kept w).symm,?_⟩
  unfold revise
  apply Ensures.mono
  · iterate 4 apply after_time (n:=2) le_rfl
    apply Pulse.fixed (organize_val ..) (organize_time g.ok.basis t.view g.ok.size)
    iterate 2 apply after_time (n:=2) le_rfl
    apply after_time (Seek.run_time (D:=D) (w:=written S₁) b t.view)
    apply Pulse.fixed h₀.1 h₀.2
    apply Pulse.fixed h.1 h.2
    apply Pulse.fixed h₁.1 h₁.2
    exact ⟨rfl,le_refl 9⟩
  have i : (q₀.c.v.len+1)^2 ≤ (q₀.ω.len+1)^2 := Nat.pow_le_pow_left (Nat.succ_le_succ g.ok.size) 2
  have j : 1 ≤ (q₀.ω.len+1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  simp only [splitCost,k]
  omega

end
end FastLDMI.Global.Cache
