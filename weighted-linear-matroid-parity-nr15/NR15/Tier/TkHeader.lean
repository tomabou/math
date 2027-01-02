import NR15.Tier.TkWrite
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber.Vault
open NR53 Front Phys Classical
variable {F : Type} [Field F] {i j k n m h q l p t r a b : ℕ}
    {u v w : Pile F} {z : Agenda F} {count date : ℕ → ℕ}
    {sp : Spine F}
variable {c y : Store F} {s s' : Sheet} {f : Piece F} {x : Library F}

def bare (F : Type) [Field F] : Data F := ((0,0),fun _ => 0,fun _ _ => 0,fun _ => 0)
def frame (d : Data F) (y : Cell F) : FrameAt F :=
  (y.1,y.2.1,y.2.2.1,d,y.2.2.2)

def header (s : Sheet) (c : Store F) : Pile F :=
  (len c,ht c,fun _ => frame (bare F) (top s c))

structure ShortCopy (v u : Pile F) : Prop where
  len : v.1 = u.1
  height : v.2.1 = u.2.1
  top : 0 < u.2.1 → item v (v.2.1-1) = item u (u.2.1-1)

theorem Valid.header (r : Valid n q s c u) : ShortCopy (Vault.header s c) u :=
  ⟨r.length,r.depth,r.peek⟩

theorem ShortCopy.total (v : ShortCopy w u) : headSum w = headSum u := by
  by_cases a : u.2.1 = 0
  · rw [headSum,headSum,v.height,a,Pile.prefix_zero,Pile.prefix_zero]
  rw [headSum,headSum,Pile.prefixAt,Pile.prefixAt,ite_eq_right (fun y => a (v.height.symm.trans y)),
    ite_eq_right a]
  exact congrArg (fun y : Cell F => y.2.2.2) (v.top (Nat.pos_of_ne_zero a))

theorem ShortCopy.init (r : ShortCopy w u) {b : Petal.Moment F} :
    Spine.init i j k b count w = Spine.init i j k b count u := by
  rw [Spine.init,Spine.init,r.total,r.len]

def lone (j : ℕ) (f : Cell F) : Piece F :=
  ((j,0),f,(0,0,0),(0,0,0,0,0),0,false,0,0)

def single (w : Pile F) : Store F := put (reset F) w.1 w.2.1 (lone 1 (item w 0))

theorem single_valid (a : w.2.1 ≤ 1) : Valid n (q+1) s (single w) w := by
  have r : Valid n q s (reset F) (blankPile F) := empty rfl rfl
  rw [single,put]
  split
  next e =>
    apply append_valid r (Agrees.refl _) e
    · exact fun i b => (Nat.not_lt_zero _ b).elim
    intro i _ b t _
    have y : i = 0 := by omega
    subst i
    exact ite_eq_left (by decide : (0:ℕ) < 1)
  next e =>
    have l : w.2.1 = 0 := Nat.eq_zero_of_not_pos e
    exact change_valid r (Agrees.refl _) (.inl l) fun _ p => (by omega)

end NR15.Chamber.Vault
