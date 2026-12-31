import NR53.Tray

/-! Reading the rectangular form and its auxiliary entries. -/
set_option autoImplicit false
namespace NR53.Rack
open Matrix Finset Module Ordinary Skew
variable {F : Type} [Field F] {r p k : ℕ}
variable {I A H P L : Type} [DecidableEq L] [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype H] [DecidableEq H]
  {d : Fan I A H} {B : Matrix I I F} {x : Tray F}

structure Format (I L F : Type) [Field F] (B : Matrix I I F) (g : Grid F) where
  row : I → Bool
  idx : I → ℕ
  aux : L → ℕ
  inj : Function.Injective aux
  same : ∀ i j, row i = row j → B i j = 0
  cell : ∀ i j, row i = true → row j = false → g (idx i) (idx j) = B i j

namespace Format
variable {g : Grid F} (m : Format I L F B g)

def basic : Terminal I L → Bool
  | .inl i => m.row i
  | .inr (_,b) => !b

def number : Terminal I L → Token
  | .inl i => (true,m.idx i)
  | .inr (l,_) => (false,m.aux l)

omit [Fintype I] [DecidableEq I] in
theorem zero {i j : Terminal I L} (e : m.basic i = m.basic j) : relay L B i j = 0 := by
  rcases i with i|⟨i,b⟩ <;> rcases j with j|⟨j,c⟩
  · exact m.same _ _ e
  · rfl
  · rfl
  cases b <;> cases c <;> simp [relay,basic] at e ⊢

omit [Fintype I] [DecidableEq I] in
theorem entry {i j : Terminal I L} (u : m.basic i = true) (v : m.basic j = false) :
    relay L B i j = contact g (m.number i) (m.number j) := by
  rcases i with i|⟨i,b⟩ <;> rcases j with j|⟨j,c⟩
  · exact (m.cell _ _ u v).symm
  · rfl
  · rfl
  cases b <;> cases c <;> simp [relay,basic,contact,number,m.inj.eq_iff] at u v ⊢

end Format

open Fan

abbrev ArrayFor (d : Fan I A H) (P : Type) (x : Tray F) :=
  d.Arraying P (loose x.1.1 x.1.2.2) x.1.2.1

structure Tagged (x : Tray F) (a : ArrayFor d P x)
    (m : Format I (Key A H) F B x.2.1) (z : Sized x.1.1 x.1.2.1 x.1.2.2) : Prop where
  onRow : ∀ l : LocalAxes (givenPairs x.1.2.1 x.1.2.2) (loose x.1.1 x.1.2.2),
    let v := d.tag (a.place (rowEnd x.1.2.1 l))
    m.basic v = true ∧ x.2.2.1 (z.arrangement l).val = m.number v
  onColumn : ∀ i : Fin x.1.2.1, x.1.2.2 ≤ i.val → ∀ b,
    let v := d.tag (a.place (realName i b))
    m.basic v = false ∧ x.2.2.2 (2*i.val + leg b) = m.number v

omit [DecidableEq I] [Fintype A] [Fintype H] in
theorem Tagged.wired {a : ArrayFor d P x} {m : Format I (Key A H) F B x.2.1}
    {z : Sized x.1.1 x.1.2.1 x.1.2.2} (h : Tagged x a m z) (b : Alt B) :
    a.Wired B (content x) z.arrangement := by
  refine ⟨b,z.completed (baseline x z),?_,?_,?_⟩
  · intro l j
    exact m.zero ((h.onRow l).1.trans (h.onRow j).1.symm)
  · intro i j q t c f
    simp only [given,not_lt] at q t
    exact m.zero ((h.onColumn i q c).1.trans (h.onColumn j t f).1.symm)
  · intro l i h' c
    rw [rect _ _ _ h' c]
    rw [given,not_lt] at h'
    rw [(h.onRow l).2,(h.onColumn i h' c).2]
    exact m.entry (h.onRow l).1 (h.onColumn i h' c).1

end NR53.Rack
