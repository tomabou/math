import NR53.BundleFrameEnv

/-! One maximum saved contact per live part suffices. Dropping all other parent codes preserves the memory invariant. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
variable {a₀ b₀ v₀ v₁ : Delayed.Desk F w.peel.Tops (Fin n)}
  {axis root d h₀ : Fin n} {names : Mem ℕ} {r₀ : Fin n → F} {N : ℕ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Reserve.Recall Skew.Hubs.Guide Classical
variable {extras : Mem Recall.Label} {order : RankMap} {old : Mem ℕ}

def Filtered (w : Look R x P) (source kept : Mem ℕ) :=
  ∀ i, w.guide.velocity i = 1 → kept i.val ≠ 0 → kept i.val = source i.val

def Covers (w : Look R x P) (base source kept : Mem ℕ) :=
  ∀ i, w.savedAt source i → ∃ j, w.parts.ofAxis i = w.parts.ofAxis j ∧
    w.savedAt kept j ∧ base i.val ≤ base j.val

theorem sparsify {source kept base : Mem ℕ} {ρ : Fin n → ℕ}
    (p : w.Memorized ρ base source)
    (a : Filtered w source kept) (b : Covers w base source kept) :
    w.Memorized ρ base kept := by
  constructor
  · intro i N z y h d
    have eq := a i h d
    rw [eq] at d ⊢
    exact p.saved i N z y h d
  intro i N z y h f
  obtain ⟨j,e,r,u,v⟩ := p.largest i N z y h f
  obtain ⟨k,l,m,t⟩ := b j ⟨r,v⟩
  exact ⟨k,e.trans l,m.1,u.trans t,m.2⟩

def clipped (w : Look R x P) (source pins : Mem ℕ) (i : Fin n) :=
  if pins (w.guide.stage.pin i).val = i.val then source i.val else 0

theorem peaks_only {source kept base pins : Mem ℕ} {ρ : Fin n → ℕ}
    (p : w.Memorized ρ base source) (q : w.PeakPins base source pins)
    (h : ∀ i : Fin n, w.guide.velocity i = 1 →
      kept i.val = clipped w source pins i) :
    w.Memorized ρ base kept ∧ w.PeakPins base kept pins := by
  have a : Filtered w source kept := by
    intro i t l
    rw [h i t,clipped] at l ⊢
    split_ifs at l ⊢ <;> first | rfl | contradiction
  have b : ∀ i, w.savedAt source i →
      ∃ j, w.parts.ofAxis j = w.parts.ofAxis i ∧ w.savedAt kept j ∧
        pins (w.guide.stage.pin i).val = j.val ∧ base i.val ≤ base j.val := by
    intro i u
    obtain ⟨j,r,f,d,l⟩ := q i u
    have t : w.guide.stage.pin j = w.guide.stage.pin i := congrArg Subtype.val r
    exact ⟨j,r,⟨f.1,by rw [h j f.1,clipped,t,ite_eq_left d];exact f.2⟩,d,l⟩
  constructor
  · apply sparsify p a
    intro i t
    obtain ⟨j,r,f,_,l⟩ := b i t
    exact ⟨j,r.symm,f,l⟩
  intro i t
  exact b i ⟨t.1,by rw [← a i t.1 t.2];exact t.2⟩

end NR53.Front.Look.ScanEnv
