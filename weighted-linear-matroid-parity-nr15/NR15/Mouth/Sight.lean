import NR15.Mouth.PayLead

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Mouth

open NR53 NR53.Front NR15.Ridge NR15.Crown Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k m d t l r b u v o i₀ j₀ : ℕ}
  {a : Deck F n} {i j h : Fin n} {χ : Fin n → Bool} {π : Fin n → ℤ}
  {g c : Fin n → ℕ} {N R : ℕ} {ι : Type*} {T : ι → ℝ}
variable {p : Scale} {S U V : Set (Fin n)}
variable {x : Shear.Chart F} {δ : ℝ} {H D : ℕ}
variable {A B : Grid F} {X Y : ℕ → Fin n → F}
variable {z : Glass F} {f : Mem ℤ} {α : Mem ℕ}


abbrev Guide (F : Type) := Glass F × ℕ × ℕ

def member (s : Guide F) (i d : ℕ) :=
  decide (d < s.1.2.2 i) && decide (d < s.2.2) &&
    decide (topID s.1 i d = topID s.1 s.2.1 d)

def point (s : Guide F) (u d : ℕ) : ℕ :=
  let j := topID s.1 s.2.1 d
  if j < u then j else 0

def change (s : Guide F) (i d : ℕ) :=
  if member s i d then -topVal s.1 i d else 0

def quote (s : Guide F) (f : Mem ℤ) (d : ℕ) :=
  let j := topID s.1 s.2.1 d
  let m := cached (s.1.2.1 j) d
  f j - ((m.1:ℤ) - 2*m.2.1) + (cached (s.1.2.1 s.2.1) d).1

def band (s : Guide F) (f : Mem ℤ) (d : ℕ) : ℤ × ℤ :=
  if d < s.2.2 then (quote s f d,quote s f d) else (1,0)

structure Sight (p : Scale) (a : Deck F n) (χ : Fin n → Bool) (g : Fin n → ℕ)
    (t : ℕ) (h : Fin n) (s : Guide F) : Prop where
  scope : Scope p a χ g t
  read : Reads a g s.1
  chief : Chief p a g h
  value : s.2 = (h.val,cut p a g h)

variable {s : Guide F}

theorem guide (y : Reads a g z) (w : Scope p a χ g t) (v : 0 < n) :
    ∃ h, Sight p a χ g t h (z,lead p z t) := by
  obtain ⟨j,r,l⟩ := y.selected w v
  exact ⟨j,w,y,l,r⟩

namespace Sight
variable (w : Sight p a χ g t h s)
include w

theorem seen (i : Fin n) (d : ℕ) : member s i.val d ↔ d < cut p a g i := by
  simp only [member,w.value,w.read.level,w.read.id,Bool.and_eq_true,decide_eq_true_eq,Fin.val_inj]
  refine ⟨fun ⟨⟨u,e⟩,y⟩ => ?_,fun e =>
    ⟨⟨e.trans_le (bounded ..),e.trans_le (w.chief _)⟩,w.scope.unique e (e.trans_le (w.chief i))⟩⟩
  exact (w.scope.together u (j:=h)
    ⟨e.le.trans ((bounded ..).trans (w.scope.frame.short _)),y.symm⟩).mp e

theorem jump (l : d < cut p a g i) (e : (tip a d i).val < u) :
    point s u d = (tip a d i).val := by
  simp only [point,w.value,w.read.id,← w.scope.unique l (l.trans_le (w.chief i)),ite_eq_left e]

theorem sign (i : Fin n) (d : ℕ) :
    change s i.val d = if d < cut p a g i then -coeff a d i else 0 := by
  simp only [change,w.seen,w.read.val]

theorem interval (k : ∀ i : Fin n, f i.val = π i) (d : ℕ) (q : ℤ) :
    Shear.hit (band s f d) q ↔ d < cut p a g h ∧ key a π h d = q := by
  simp only [band,w.value,quote,w.read.id,w.read.line,k,key,face,base,depot]
  split <;> simp only [Shear.hit,Bool.and_eq_true,decide_eq_true_eq] <;> omega
end Sight


end NR15.Mouth
