import NR15.Flag.GlassRecall
import NR15.Root.MdVisible
import NR53.InitLabPeriodInPort

/-! Completing the second axes of the gates. A visible real pair
may have either orientation. Both endpoints have one owner and
therefore the same completed label, irrespective of orientation. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Glass
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k t m n w d : ℕ}
    {q : Mem ℤ} {x : Mem ℕ} {y : Mem F}
    {ι : Type*} {T U : ι → ℝ}

variable {κ : Replace.Packet F} {u : Ids}

open NR53.Skew NR53.Branched NR53.Branched.Refill
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred
open NR53.Wedge.Spin.Deferred.Nested
open scoped Classical
variable {r ρ φ : Fin n → Fin n}
    {π τ s : Fin n → ℤ} {Q : FamilyOut F (Fin n)}
    {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A : Wedge.Form F (Fin n → F)} {L : Set (Fin n)}
    {α : Spin.Structure (Fin n)} {c : Upper (Fin n)}
    {z : Glass.Form F} {l : ℤ} {w : Fin n → Bool}
    {a₀ b₀ : Fin n} {h₀ : Bool}

open NR53.Branched.Rescan.Period NR53.Branched.Rescan.Period.Bound
open NR53.Branched.Restart NR53.Phys
variable {p d₀ : ℕ} {S S₀ : Selection d₀} {e : Reprice.Task (Ordinary.Name p S₀) n}
    {u₀ : ℕ → Set (Fin n) → Wedge.Form F (Fin n → F) → Prop}


theorem normalized (g : Upper.Routed (orderTag n κ) u₀ h₀ t c ρ π τ s Q A₀)
    (h : Labels r ρ c) :
    Upper.Routed (orderTag n κ) u₀ h₀ t c r π τ s Q A₀ ∧ Labels r r c := by
  induction g with
  | real e => exact ⟨.real e,h⟩
  | cut a b c d e =>
    exact ⟨.cut a b (fun i y => (h i y).1.trans (c i y)) d e,fun j y => ⟨rfl,(h j y).2⟩⟩
  | merge _ _ d f g => exact ⟨.merge (f h.1).1 (g h.2).1 d,(f h.1).2,(g h.2).2⟩
  | raise _ a b c d e f g i j k l p => exact ⟨.raise (p h).1 a b c d e f g i j k l,(p h).2⟩
  | adjust _ a b f =>
    obtain ⟨g,q⟩ := f (h.congr (fun i y => (b i y).2.2.2.symm))
    exact ⟨.adjust g a (fun i y => ⟨(b i y).1,(b i y).2.1,(b i y).2.2.1,rfl⟩),q⟩

theorem pairLabel (e : Reprice.Task (Ordinary.Name p S₀) n) (j : Fin p) (b : Bool) :
    Recording.label e ((Branched.layout e).leg (j,b)) = (Branched.layout e).leg (j,true) := by
  simp [Branched.layout,Recording.label,Reprice.Task.snd,Reprice.Task.name]

theorem pairOrigin (a : mates (Branched.layout e) a₀ b₀) :
    (Recording.label e a₀ = a₀ ∨ Recording.label e a₀ = b₀) ∧
    (Recording.label e b₀ = a₀ ∨ Recording.label e b₀ = b₀) := by
  obtain ⟨j,b,rfl,rfl⟩ := a
  cases b <;> simp [pairLabel]

theorem labelsInside (a : α.Pairs (mates (Branched.layout e))) (x : a₀ ∈ α.zone) :
    Recording.label e a₀ ∈ α.zone := by
  induction α with
  | void => exact x.elim
  | pair =>
    rcases x with rfl|rfl
    · exact (pairOrigin a).1
    exact (pairOrigin a).2
  | merge _ _ u v =>
    rcases x with b|b
    · exact .inl (u a.1 b)
    exact .inr (v a.2 b)
  | stretchBy _ _ g => exact g a x

theorem localOwner (a : α.Pairs (mates (Branched.layout e))) (h : α.Pairs (localName r))
    (x : a₀ ∈ α.zone) : r a₀ = r (Recording.label e a₀) := by
  induction α with
  | void => exact x.elim
  | pair j i =>
    have u : r i = r j := h.2.1.trans h.1.symm
    have y := labelsInside a x
    rcases (show a₀ = j ∨ a₀ = i from x) with q|q <;>
      rcases (show Recording.label e a₀ = j ∨ Recording.label e a₀ = i from y) with m|m <;>
      rw [m,q] <;> simp only [u]
  | merge _ _ u v =>
    rcases x with b|b
    · exact u a.1 h.1 b
    exact v a.2 h.2 b
  | stretchBy _ _ g => exact g a h x

theorem owner (a : c.full.Pairs (mates (Branched.layout e))) (h : Labels r ρ c) (x : a₀ ∈ c.zone) :
    r a₀ = r (Recording.label e a₀) := by
  induction c with
  | real => exact localOwner a h x
  | cut => exact ((h _ x).2 _ |>.mp (labelsInside a x)).symm
  | merge _ _ u v =>
    rcases x with b|b
    · exact u a.1 h.1 b
    exact v a.2 h.2 b
  | rise _ _ g => exact g a h x

theorem slept (a : Space (Branched.layout e) c) (h : Labels r ρ c)
    (scope : ∀ i ∉ c.zone, r i = i) (fixed : ∀ i, r (r i) = r i) : Dormant e r c :=
  ⟨a.cover,scope,fixed,fun _ x => owner a.pairs h x,
    fun _ x _ y => (Spin.Structure.member (sameZone h x y.symm)).2⟩

end NR15.Flag.Glass
