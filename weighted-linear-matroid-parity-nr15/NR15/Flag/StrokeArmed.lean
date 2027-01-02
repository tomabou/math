import NR15.Flag.StrokeAllotted
import NR15.Flag.StrokeTiming
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Stroke
open Finset NR53 NR53.Branched NR53.Skew NR53.Skew.Hubs NR53.Wedge NR53.Front
open scoped Classical
variable {I : Type} {M t k : ℕ} {X Y : I → I → ℤ → Prop}
   {i j : I} {q : ℤ}

variable {F : Type} [Field F] [DecidableEq F] {r p n h h' : ℕ} {A : Mat F r p}
    {w : Fin p → ℤ} {J K : Selection p} {S S₀ T : Selection r}
    {L : Prices r h} {L' : Prices r h'}
    {X₀ : ↥S → ↥S → ℤ → Prop} {z : ↥S → ℕ}
    {i₀ j₀ : ↥S} {M₀ : ℕ} {y : ↥S → Bool × ℤ}

open NR53.Branched.Restart
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
    {P : H → FamilyOut F (Fin n)} {a : Reprice.Task (Ordinary.Name p S₀) n}
    {x : Depot F} {s : S ⊆ S₀} {d₁ d₂ : ↥S₀} {m : Fin n}
    {b : Mem ℕ} {live : Mem Bool} {C : Finset (Fin n)}

open NR53.Branched.Rescan.Period.Bound

open NR53.Phys NR53.Branched.Rescan.Period Front.Look NR53.Phys.Uncut
variable {A₁ K₁ : Matrix (Fin n) (Fin n) F} {r₁ : Fin n → Fin n}
    {M₁ : (Fin n → F) →ₗ[F] (Fin n → F)} {V : Grid F} {B : RankedGrid F}

structure Armed (n : ℕ) (A : Matrix (Fin n) (Fin n) F) (root : Fin n → Fin n)
    (x : Depot F) (f : RankedGrid F) : Prop where
  data : ∃ K M, Uncut A root (piles n (Branched.start x 0)) (currentPin n (Branched.start x 0))
      (entries n (Branched.start x 0)) K M ∧
    Depicts (Window.rows x) K (fun i => x.1.1.1.2.2.2 i.val) f.1
  layered : Layered n (Branched.start x 0)
  depth : ∀ i, TrueDepth (piles n (Branched.start x 0) i)
  number : Numbering n f.2
  order : ∀ pivot t, FitsAt n (Branched.start x 0) f.2 pivot t

namespace Armed
variable (u : Armed n A₁ r₁ x B) (v : Mounted a s x R P)
include u v

theorem reprice (act : sign S live) :
    Armed n A₁ r₁ (increase x r live b) B := by
  refine ⟨u.data,u.layered,u.depth,u.number,?_⟩
  intro pivot t i
  have j := u.order pivot t i
  let f := dummyRow a
  let q := (Branched.increase x r live b).1.1.2
  change Advised B.2 pivot t (evalAt n q) (piles n (Branched.start x 0))
    {k | currentPin n (Branched.start x 0) k = currentPin n (Branched.start x 0) i}
    (currentPin n (Branched.start x 0) i)
  rw [(Phys.printed v.stack.root.data).1] at j ⊢
  by_cases e' : f (Wedge.home R i)
  · exact Advised.empty (v.flat _ ⟨_,e',Or.inl rfl⟩)
  refine j.move ?_ (fun _ _ => rfl) ?_
  · change Wedge.home R (Wedge.home R i) = Wedge.home R i
    simp only [Wedge.home,R.own]
  intro k y
  change x.1.1.2 k.val = (increase x r live b).1.1.2 k.val
  rw [v.added,v.none act k]
  · simp
  rintro j rfl
  apply e'
  have m := marked a s j
  change Wedge.home R (unit a s j) = Wedge.home R i at y
  rw [← y,← mates,Wedge.home,(v.aux.single _ m).mate.1,v.aux.head _ m]
  exact m

theorem trial (M : ℕ) : Allotted n A₁ r₁ (trials x r M) B := by
  obtain ⟨C,M₁,y,w⟩ := u.data
  rw [(Phys.printed v.stack.root.data).1,(Phys.printed v.stack.root.data).2] at y
  refine ⟨U,H,‹_›,D,R,P,C,M₁,v.checked M,u.layered,
    ⟨?_,u.depth,u.number,fun g => u.order g _⟩,y,⟨?_,w.value⟩⟩
  · change 0 < 4*M+2;omega
  intro i
  exact (w.source i).trans (v.stack.root.data.input i)

theorem actual (pos : 0 < M) : Allotted n A₁ r₁ (Branched.start x M) B := by
  obtain ⟨C,M₁,y,w⟩ := u.data
  rw [(Phys.printed v.stack.root.data).1,(Phys.printed v.stack.root.data).2] at y
  refine ⟨U,H,‹_›,D,R,P,C,M₁,v.stacked (2*M),u.layered,
    ⟨?_,u.depth,u.number,fun g => u.order g _⟩,y,⟨?_,w.value⟩⟩
  · change 0 < 2*M;omega
  intro i
  exact (w.source i).trans (v.stack.root.data.input i)

end Armed
end NR15.Flag.Stroke
