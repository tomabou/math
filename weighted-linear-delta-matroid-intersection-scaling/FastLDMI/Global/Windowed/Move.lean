import FastLDMI.Global.Windowed.Parts

/-! # Changing the physical forest while retaining precisely the shared subtrees -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Windowed
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault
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


theorem Ready.translate (u : Forest P (inside C) T L) (v : Forest Q (inside C) T' M)
    (z : Retained D C T T' keep) (s : Ready c₀ keep R₀ F₀ C T) :
    Ready c₀ keep R₀ F₀ C T' := by
  constructor
  · intro B m t
    obtain ⟨A,p,r⟩ := (z.new v m).mp t
    have a : Active keep A := by unfold Active;rw [r.hub,r.scope]; exact t
    obtain ⟨Y,b,h,n,f⟩ := s.cover _ p a
    obtain ⟨X,k,g⟩ := (z.old u b).mp h
    refine ⟨X,k,?_,?_,f.transfer g (k.live v)⟩
    · unfold Active;rw [← g.hub,← g.scope];exact h
    rw [← r.scope,← g.scope];exact n
  intro w t b
  apply s.free _ t
  intro A m a e
  obtain ⟨B,p,r⟩ := (z.old u m).mp a
  have f : Active keep B := by unfold Active; rw [← r.hub,← r.scope];exact a
  exact b B p f (r.scope ▸ e)

theorem base_value (s : Stock γ d) (w : W) (i : V) :
    base d K w i = if d.real i = w then 1 else 0 := by
  by_cases y : d.tier w = 0
  · rw [s.zero _ y,base,s.live,if_pos rfl,s.back _,Matrix.one_apply]
    simp [s.back.injective.eq_iff,eq_comm]
  have f : d.real i ≠ w := fun e => y (e ▸ s.live i)
  rw [base,if_neg y,if_neg f]
  rfl

theorem Ready.bare (s₀ : Stock c₀.γ c₀.d) (u : Forest P (inside univ) T L)
    (t : Alt P.mat) (o : Honest P) (z : Retained D univ T T' keep)
    (s : Ready c₀ keep R₀ F₀ univ T) : Tape.Bare D c₀.d.real F₀ := by
  refine ⟨s₀.back.injective,?_,?_⟩
  · intro i p j
    have q : F₀ (c₀.d.real i) = base c₀.d K (c₀.d.real i) := by
      refine s.free _ ((Depot.real s₀).mpr (mem_univ i)) ?_
      exact fun _ x g a => z.excludes u x g i ((Depot.real s₀).mp a) p
    rw [q,base_value s₀]
    simp [s₀.back.injective.eq_iff,eq_comm]
  intro i p w
  by_cases a : ∃ B, Member univ T B ∧ Active keep B ∧ area c₀.d B.scope w
  · obtain ⟨B,b,h,e⟩ := a
    obtain ⟨A,m,n,k,f⟩ := s.cover _ b h
    have y := subarea k e
    have r : i ∉ A.scope := fun t => z.excludes u m n _ t p
    have g : c₀.d.real i ≠ w := fun v => r ((Depot.real s₀).mp (v.symm ▸ y))
    obtain ⟨_,a'⟩ := m.live u
    rw [f.support a' t o s₀ y r,if_neg g]
  push Not at a
  rw [s.free w ⟨mem_univ _,s₀.endpt _⟩ a,base_value s₀]

def idle (V : Type) : Mask V := fun _ _ => false
def initial (d : Depot.Grid V W) (K : Type) [Field K] := Matrix.of (base d K)

theorem ready_idle (c₀ : Settings V W) (R₀ : Register V W K) (T : Store V K) :
    Ready c₀ (idle V) R₀ (initial c₀.d K) univ T :=
  ⟨fun _ _ v => (Bool.false_ne_true v).elim,fun _ _ _ => rfl⟩

end
end FastLDMI.Global.Windowed
