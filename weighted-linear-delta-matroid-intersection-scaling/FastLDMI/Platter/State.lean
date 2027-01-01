import FastLDMI.Platter.Due
import FastLDMI.Platter.Number
import FastLDMI.Global.Finder.RequestFamily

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

structure State (V K : Type) where
  table : Matrix V V K
  height : V → ℕ
  writers : V → Spoke.Writer V

/-- Changes to an already processed class leave all other records
unchanged, including the paid readers stored for the original roots. -/
structure Sound (P : Input V K) (x : Bed V K) (L : Matrix V V K)
    (Y₀ : Badge.Info V K) (γ : ℕ) (H D : Finset V)
    (y : State V K) (Y : Badge.Info V K) : Prop where
  visible : Showing P x L Y
  ordered : Tall x.m Y H
  reduced : ∀ i, x.m i ∈ D → x.m i ∉ H → Y.height i ≤ (Y.output i).card
  unvisited : ∀ i, i ∉ D → Agree x.m i Y Y₀
  table : y.table = board x Y
  height : y.height = Y.height
  marks : Registers γ x.m Y y.writers

variable {y : State V K}

theorem Sound.skip (s : Sound P x L Y₀ γ H D y Y)
    (l : Surface P All x L) (v : x.m h = h) (a : h ∈ H ∨ P.mate h = h) :
    Sound P x L Y₀ γ H (insert h D) y Y := by
  refine ⟨s.visible,s.ordered,?_,fun i d => s.unvisited _ (fun b => d (mem_insert_of_mem b)),
    s.table,s.height,s.marks⟩
  intro i t b
  rcases mem_insert.mp t with z|z
  · have r := a.resolve_left (z ▸ b)
    have k := l.isolated (i:=h) trivial r (j:=i) trivial (z.trans v.symm)
    have u := (s.visible.shelf l).valid_slots.zero i
      (by rw [s.visible.full l];exact mem_univ _)
    have p : Y.height i = 0 := by
      rw [s.visible.slots l] at u
      exact u.mpr (k.trans z.symm)
    rw [p]
    exact Nat.zero_le _
  exact s.reduced i z b

theorem Sound.agree (s : Sound P x L Y₀ γ H D y Y) (n : i ≠ h) (a : i ∉ D) :
    Agree x.m i (patch x.m h Y W) Y₀ := by
  intro j u
  obtain ⟨a₁,a₂,a₃,a₄,a₅⟩ := s.unvisited i a j u
  obtain ⟨b₁,b₂,b₃,b₄,b₅⟩ := away (Y:=Y) (W:=W) n j u
  exact ⟨b₁.trans a₁,b₂.trans a₂,b₃.trans a₃,b₄.trans a₄,b₅.trans a₅⟩

theorem marked {F : V → Spoke.Writer V} {w₀ : Spoke.Writer V}
    (r : Registers γ m Y F)
    (a : Spoke.Marks (part univ m h) h W.output (Spoke.amount γ (part univ m h)) w₀) :
    Registers γ m (patch m h Y W) (Function.update F h w₀) := by
  intro i p
  by_cases t : i = h
  · subst i
    rw [Function.update_self]
    intro j g n x
    rw [(here (Y:=Y) (W:=W) j (mem_part.mp g).2).2.1]
    exact a _ g n x
  rw [Function.update_of_ne t]
  exact (away t).marks (r _ p)

end
end FastLDMI.Platter
