import NR15.Tier.TiContinue
import NR15.Tier.TjAppend
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber.Vault
open NR53 Front Phys Classical
variable {F : Type} [Field F] {i j k n m h q l p t r a b : ℕ}
    {u v w : Pile F} {z : Agenda F} {count date : ℕ → ℕ}
    {sp : Spine F}

abbrev Sheet := Mem (Mem ℕ)
abbrev Header := ℕ × ℕ × ℕ
abbrev Piece (F : Type) := (ℕ × ℕ) × Cell F × Spine F
abbrev Store (F : Type) := Header × Mem (ℕ × Piece F)
abbrev Library (F : Type) := (ℕ × ℕ × ℕ) × Sheet × Mem (Store F)

variable {c y : Store F} {s s' : Sheet} {f : Piece F} {x : Library F}

def extent (x : Library F) := x.1.1
def rows (x : Library F) := x.1.2.1
def rounds (x : Library F) := x.1.2.2
def shelf (x : Library F) := x.2.1
def stack (x : Library F) := x.2.2

def len (c : Store F) := c.1.1
def ht (c : Store F) := c.1.2.1
def segments (c : Store F) := c.1.2.2
def key (c : Store F) := c.2

def read (s : Sheet) (j : ℕ) (f : Piece F) : Cell F :=
  if j < f.1.1 then f.2.1
  else Spine.row f.2.2 (s f.1.2) (Spine.start f.2.2 + (j - f.1.1))

def top (s : Sheet) (c : Store F) : Cell F :=
  if ht c = 0 then (0,0,0,0,0,0) else read s (ht c - 1) (key c (segments c - 1)).2

def access (s : Sheet) (c : Store F) (j : ℕ) :=
  read s j (key c (Strips.locate (segments c) (key c) j)).2

def Agrees (n q : ℕ) (s y : Sheet) :=
  ∀ i < q, ∀ j < 2*n, y i j = s i j

def Fits (n q : ℕ) (s : Sheet) (u : Pile F) (j : ℕ) (f : Piece F) :=
  ∀ y, Agrees n q s y → read y j f = item u j

structure Valid (n q : ℕ) (s : Sheet) (c : Store F) (u : Pile F) : Prop where
  cap : segments c ≤ q
  length : len c = u.1
  depth : ht c = u.2.1
  sorted : Strips.Good (segments c) (ht c) (key c) (Fits n q s u)

structure Good (n a : ℕ) (x : Library F) (p : Mem (Pile F)) : Prop where
  size : extent x = n
  cut : rows x = a
  valid : ∀ i < n, Valid n (rounds x) (shelf x) (stack x i) (p i)

theorem Agrees.refl (s : Sheet) : Agrees n q s s := fun _ _ _ _ => rfl

theorem Valid.peek (v : Valid n q s c u) (b : 0 < u.2.1) :
    top s c = item u (u.2.1 - 1) := by
  rw [← v.depth] at b ⊢
  rw [top,ite_eq_right b.ne']
  exact v.sorted.top b _ (Agrees.refl _)

theorem Valid.read (v : Valid n q s c u) (b : j < u.2.1) :
    access s c j = item u j :=
  v.sorted.lookup (b.trans_eq v.depth.symm) _ (Agrees.refl _)

theorem Valid.same (y : Valid n q s c u) (z : SameScalars u v) : Valid n q s c v := by
  refine ⟨y.cap,y.length.trans z.len,y.depth.trans z.ht,
    y.sorted.congr (fun _ _ => rfl) ?_⟩
  exact fun i b _ d s' r => (d s' r).trans (z.val _ (b.trans_eq y.depth))

end NR15.Chamber.Vault
