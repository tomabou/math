import NR15.Tier.TkFast
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber.Vault
open NR53 Front Phys Classical
variable {F : Type} [Field F] {i j k n m h q l p t r a b : ℕ}
    {u v w : Pile F} {z : Agenda F} {count date : ℕ → ℕ}
    {sp : Spine F}
variable {c y : Store F} {s s' : Sheet} {f : Piece F} {x : Library F}
variable {α β : Bool × Pile F} {A : Data F} {B : MapData F}
  [DecidableEq F]

theorem ShortCopy.add (e : ShortCopy v u) {a : F} :
    ShortCopy (Pile.add v l k a A i) (Pile.add u l k a A i) := by
  refine ⟨rfl,congrArg Nat.succ e.height,fun _ => ?_⟩
  simp only [item,Pile.add,Nat.add_sub_cancel,store_same]
  have t := e.total
  unfold headSum at t
  simp only [Pile.accumulate,t,e.len]

structure Coin (α β : Bool × Pile F) : Prop where
  flag : α.1 = β.1
  pile : ShortCopy α.2 β.2
  top : β.1 = true → 0 < β.2.2.1

theorem ShortCopy.install (e : ShortCopy v u) (t : TrueDepth u) (f : Mem Bool)
    (A : Data F) (B : MapData F) (k i : ℕ) :
    Coin (Front.install f A B k i v) (Front.install f A B k i u) := by
  simp only [Front.install,e.len]
  split
  · split
    · exact ⟨rfl,e.add,by simp⟩
    exact ⟨rfl,⟨rfl,e.height,e.top⟩,by simp⟩
  split
  · exact ⟨rfl,e,by simp⟩
  refine ⟨rfl,⟨rfl,e.height,e.top⟩,?_⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact fun x => Nat.pos_of_ne_zero (mt t.head.mpr x.1.ne')

def afterPop (α : Bool × Pile F) := if α.1 then Pile.pop α.2 else α.2

theorem Coin.eq (e : Coin α β) (q : β.1 = true) :
    item α.2 (α.2.2.1-1) = item β.2 (β.2.2.1-1) := e.pile.top (e.top q)

theorem Coin.len (e : Coin α β) : (afterPop α).1 = (afterPop β).1 := by
  rw [afterPop,afterPop,e.flag]
  split
  next m => exact congrArg (fun p : Cell F => p.1) (e.eq m)
  exact e.pile.len

theorem Coin.height (e : Coin α β) : (afterPop α).2.1 = (afterPop β).2.1 := by
  rw [afterPop,afterPop,e.flag]
  split
  · exact congrArg (· - 1) e.pile.height
  exact e.pile.height

theorem Coin.add (e : Coin α β) (g : β.1 = false)
    (m : (afterPop β).2.1 = i + 1) :
    item (afterPop α) i = item (afterPop β) i := by
  rw [afterPop,afterPop,e.flag]
  split
  next q => simp [g] at q
  next q =>
    rw [afterPop,ite_eq_right q] at m
    have y := e.pile.top (show 0 < β.2.2.1 by omega)
    rw [e.pile.height,m,Nat.add_sub_cancel] at y
    exact y

end NR15.Chamber.Vault

