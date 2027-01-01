import FastLDMI.Global.Seek.Filter
import FastLDMI.Global.Finder.Locality
import FastLDMI.Global.Finder.Preserves

/-! # Recognition of complete quiet regions -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Seek
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K} {f : V → ℕ}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}

open Path
variable {Z : Store V K} {g' : V} {i₀ : V}

theorem unchanged (D : Finset V) (t : Twig V K) (C : V → Prop) (h : V) :
    Quiet.Retains D C h h t t := by
  induction t generalizing C h with
  | point => exact .point
  | pair => exact .pair fun _ _ _ _ _ => rfl
  | fork l φ x a ih =>
    exact .fork (fun _ _ _ _ => Iff.rfl)
      (fun _ => ⟨rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩)
      (fun _ _ => ih ..)

theorem unchanged_root (D : Finset V) (T : Store V K) : Reused D T T :=
  ⟨fun _ _ => Iff.rfl,fun _ _ => unchanged ..⟩

theorem retains_match (z : Quiet.Retains D (inside C) h g t t')
    (s : Still D C q r) : Match D ⟨C,h,q,t⟩ ⟨C,g,r,t'⟩ := by
  induction t generalizing C t' h g q r with
  | point => cases z; exact .point s
  | pair =>
    cases z with | pair k => exact .pair s fun i a j b => k s.clean _ _ a b
  | fork l φ x a ih =>
    cases z with
    | @fork _ _ _ _ _ ψ _ y _ b _ e p =>
      have m := e s.clean
      obtain rfl := m.head
      refine .fork s m ?_
      intro i t
      have u := p i (mem_sons.mp t).1
      have si : i ∈ sons C x.m := (Clay.groups m) ▸ t
      rw [(mem_sons.mp t).2,(mem_sons.mp si).2,←part_def] at u
      simp only [family,Clay.parts m]
      exact ih i u ⟨fun j z => s.clean _ (smaller _ _ _ z),
        fun j z => m.quoted _ (smaller _ _ _ z)⟩

end
end FastLDMI.Global.Seek
