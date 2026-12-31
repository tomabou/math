import NR53.PinsJob

/-! Every descent is described by one physical child and a nonzero one-grade query. Its original axis determines its slot uniquely, regardless of row or column placement. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Substitute Substitute.Pool NR53.Recovery.Labels
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {δ : ℝ}
namespace Stem
variable {s : Stem F W J K}
variable {goal : J ⊕ K → Return F → Prop}
open Pins

structure Descent (s : Stem F W J K) (δ : ℝ) (goal : J ⊕ K → Return F → Prop) (i : J) where
  V : Type
  [v : Fintype V]
  [d : DecidableEq V]
  c : Channels F IDs V (s.size i)
  tip : V → Fin (s.size i)
  job : Pins.Job (s.sheet i) c tip (s.matrix i) (count (s.arg i)) (s.pin i) (goal (.inl i))
  step : ∀ a z, test c a z → ∃ t,
    s.input t = s.ask i (tip a).val z ∧
    s.rank t < (s.region i).mid ∧ s.budget δ t ≤ s.price i (tip a).val ∧
    ∀ y, goal t y → returned c a z y

attribute [instance] Descent.v Descent.d

variable (h : ∀ i, Descent s δ goal i)

def contract : s.Contract where
  claim := goal
  need i k z := ∃ a, ((h i).tip a).val = k ∧ test (h i).c a z
  accepts i k z y := ∀ a, ((h i).tip a).val = k → test (h i).c a z →
    returned (h i).c a z y

theorem replies {i : J} {g : ReplyFn F} (u : (contract h).Good i g) :
    Replies (h i).c (h i).tip g :=
  fun a z b => u _ z ⟨a,rfl,b⟩ a rfl b

theorem valid (t : ∀ k, goal (.inr k) (Labels.terminal (s.terminal k))) :
    (contract h).Valid δ := by
  refine ⟨t,?_,?_,?_,?_⟩
  · intro i b j m z w e
    exact (h i).job.live (b:=b) (k:=j) m w e
  · rintro i k z ⟨a,rfl,b⟩
    obtain ⟨j,q,e,y,w⟩ := (h i).step a z b
    refine ⟨j,q,e,y,fun v u c r _ => ?_⟩
    have p : c = a := (h i).job.tip (Fin.ext r)
    subst c
    exact w v u
  · intro i g a
    exact ((h i).job.solve g (replies h a)).1
  intro i g a
  exact ((h i).job.solve g (replies h a)).2

include h in
theorem program (e : 0 < δ) (p : s.Bounded δ) (w : Branch.Blank F W)
    (t : ∀ k, goal (.inr k) (Labels.terminal (s.terminal k))) :
    ∃ (c : Code F (Labels.Raw F W) (Return F)) (C : ℕ), ∀ i, ∃! y : Return F × ℕ,
      Returns c (s.arg i) y.1 y.2 ∧ goal (.inl i) y.1 ∧
      (y.2:ℝ) ≤ C * target δ (s.region i).m (s.region i).N :=
  (valid h t).program e p w

end Stem
end NR53.Recovery
