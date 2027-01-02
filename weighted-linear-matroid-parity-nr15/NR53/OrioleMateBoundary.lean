import NR53.OrioleScreenEntry
import NR53.InitLabPeriodBoundary

/-! The labels bound each real equivalence class to the two ends of one equal-colour pair. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
variable {F E G U : Type} [Field F] [DecidableEq F] [DecidableEq E]
  {n m t e : ℕ} {L M S T : Set (Fin n)} {j i k : Fin n}
  {s p π : Fin n → ℤ} {J K : Finset E}
  {A A' : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
  {P P' : FamilyOut F (Fin n)} {B : Plate F n}
  {a root : Fin n → Fin n} {α β : Spin.Structure (Fin n)} {γ : Fin n → Bool}
  {c : Stock F} {t₁ : Palette n m} {u g : Fin n → Pile F}
  {C D : Matrix (Fin n) (Fin n) F} {f f' : Fin n → Fin n → F}
  {z : Layer F} {b₀ b₁ b₂ : Replace.Packet F}
  {X Y : Upper (Fin n)}
local notation "V" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {x y : Ext F (Fin n → F)}
    {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {w : Casting n m}
open Refill
variable {μ : Fin n → Fin n} {Y₀ : Spin.Structure (Fin n)}
namespace Mark

def RealAt (root : Fin n → Fin n) (s : Fin n → ℤ) (i : Fin n) :=
  ∃ j k, localName root j k ∧ s j = s k ∧ (i = j ∨ i = k)

theorem real_at (a : α.Pairs (localName root)) (b : α.uniform s) (h : i ∈ α.zone) :
    RealAt root s i := by
  induction α with
  | void => exact False.elim h
  | pair j k =>
    exact ⟨j,k,a,b,h⟩
  | merge _ _ f g =>
    exact Or.elim h (f a.1 b.1) (g a.2 b.2)
  | stretchBy _ _ f => exact f a b h

theorem real_at_upper (a : Refill.Labels root root X) (b : X.uniform s)
    (h : i ∈ X.zone) (d : i ∉ X.hidden) :
    RealAt root s i := by
  induction X with
  | real α => exact real_at a b h
  | cut => exact (d h).elim
  | merge _ _ f g =>
    exact Or.elim h (fun t => f a.1 b.1 t (fun l => d (Or.inl l)))
      (fun t => g a.2 b.2 t (fun l => d (Or.inr l)))
  | rise _ _ f => exact f a b h d

theorem RealAt.color {t : Fin n} (a : RealAt root s i) (e : root t = root i) :
    s t = s i := by
  obtain ⟨j,k,h,q,l⟩ := a
  have u : root t = j := e.trans (l.elim (fun b => b ▸ h.1) (fun b => b ▸ h.2.1))
  rcases h.2.2 t u with rfl|rfl <;> rcases l with rfl|rfl <;> grind

theorem RealAt.unique {a b : Fin n} (h : RealAt root s i)
    (e : root a = root i) (g : a ≠ i) (f : root b = root i) (q : b ≠ i) :
    a = b := by
  obtain ⟨j,k,⟨u,v,t⟩,_,l⟩ := h
  have h₀ : root i = j := by rcases l with h|h <;> rw [h] <;> assumption
  have := t a (e.trans h₀)
  have := t b (f.trans h₀)
  grind

/-! Construct a proof-level involution from the recorded pin classes. External axes and the interior of every cut are fixed. -/
def partner (X : Upper (Fin n)) (root : Fin n → Fin n) (i : Fin n) :=
  if h : i ∈ X.zone ∧ i ∉ X.hidden ∧ ∃ k, root k = root i ∧ k ≠ i then
    Classical.choose h.2.2
  else i

theorem real_marker (a : Markers w c π s X) (u : i ∈ X.zone) (d : i ∉ X.hidden) :
    RealAt w.root s i :=
  real_at_upper a.labels a.uniform u d

theorem partner_color (a : Markers w c π s X) (i) :
    s (partner X w.root i) = s i := by
  unfold partner
  split
  · next b => exact (real_marker a b.1 b.2.1).color (Classical.choose_spec b.2.2).1
  rfl

theorem partner_eq (a : Markers w c π s X) (u : i ∈ X.zone) (d : i ∉ X.hidden)
    (e : w.root j = w.root i) (f : j ≠ i) :
    partner X w.root i = j := by
  have h : i ∈ X.zone ∧ i ∉ X.hidden ∧ ∃ k, w.root k = w.root i ∧ k ≠ i :=
    ⟨u,d,j,e,f⟩
  rw [partner,dite_eq_left h]
  obtain ⟨g,t⟩ := Classical.choose_spec h.2.2
  exact (real_marker a u d).unique g t e f

theorem partner_virtual (a : Markers w c π s X) (h : c.virtual i.val = true) :
    partner X w.root i = i :=
  dite_eq_right (fun t => t.2.1 ((a.cuts i).mpr ⟨t.1,h⟩))

theorem partner_out (h : i ∉ X.zone) : partner X root i = i :=
  dite_eq_right (fun t => h t.1)

/-! Only the mathematical axis change uses the partner function. Its implementation reads the compacted coefficients in the peeling result. -/
theorem partner_zone (a : Markers w c π s X) (z : X.zone = L)
    (same : ∀ i, c.virtual i.val = c.virtual (w.root i).val)
    (fixed : ∀ i, w.root (w.root i) = w.root i)
    (remote : ∀ i, w.root i ∈ L → i ∈ L)
    (hi : i ∈ L) (vis : c.virtual i.val ≠ true)
    (ne : j ≠ i) (r : w.root j = i) :
    partner X w.root i = j ∧ partner X w.root j = i := by
  have f : w.root i = i := by rw [← r,fixed]
  have y : j ∈ L := remote j (r.symm ▸ hi)
  have u : c.virtual j.val ≠ true := by rw [same,r]; exact vis
  have bi : i ∉ X.hidden := fun h => vis ((a.cuts i).mp h).2
  have bj : j ∉ X.hidden := fun h => u ((a.cuts j).mp h).2
  exact ⟨partner_eq a (z.symm ▸ hi) bi (r.trans f.symm) ne,
    partner_eq a (z.symm ▸ y) bj (f.trans r.symm) ne.symm⟩

theorem boundary (a : Markers w c π s X) (z : X.zone = L)
    (cfg : Casts w c t₁ π s)
    (fixed : ∀ i, w.root (w.root i) = w.root i)
    (remote : ∀ i, w.root i ∈ L → i ∈ L)
    (b : ∀ i, c.virtual i.val = true → ¬TwoAxes (part w.root (w.root i))) :
    Boundary w c (partner X w.root) L := by
  refine ⟨?_,fun _ h u _ g t => partner_zone a z cfg.marks fixed remote h u g t⟩
  intro i e
  rw [(cfg.cutShape _ e).1]
  exact b i e

theorem partner_side (a : Markers w c π (signs γ) X) (i) :
    γ (partner X w.root i) = γ i := by
  have h := partner_color a i
  unfold signs at h
  cases b : γ (partner X w.root i) <;> cases e : γ i <;> simp [b,e] at h ⊢

end Mark

end NR53.Branched.Rescan.Period
