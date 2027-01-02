import NR15.Tier.TlFaces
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
open NR53.Phys.Uncut NR15.Small.Screen
variable {g g' : Cabinet F} {r₁ r₂ : Grid F} {op : Command F}
  {p p' : Packet F}
  {L L' : Mem (Pile F)} {α₀ β₀ : Marked F}

theorem coins_pin (e : ∀ i, Coin (α₀ i) (β₀ i)) (y : Data F) :
    fromPin y α₀ = fromPin y β₀ := by
  funext i
  rw [fromPin,fromPin,(e i).flag]
  split
  next m => exact congrArg (fun z : Cell F => z.2.1) ((e i).eq m)
  rfl

theorem coins_coeff (e : ∀ i, Coin (α₀ i) (β₀ i)) :
    scaleBack α₀ = scaleBack β₀ := by
  funext i
  rw [scaleBack,scaleBack,(e i).flag]
  split
  next m => exact congrArg (fun z : Cell F => z.2.2.1) ((e i).eq m)
  rfl

theorem coins_back (e : ∀ i, Coin (α₀ i) (β₀ i)) (p : Packet F) :
    (backward (p,α₀)).1 = (backward (p,β₀)).1 := by
  have b (A : Data F) : undoRow A α₀ = undoRow A β₀ := by
    funext u i
    rw [undoRow,undoRow,coins_coeff e]
  simp only [backward,restoreAll,thinPacket,thinData,rebuilt,coins_pin e,b]

def flags (p : Packet F) (L : Mem (Pile F)) (op : Command F) :=
  (forward (p,L) (unplug op.1) op.2).2

theorem flags_in (p : Packet F) (L : Mem (Pile F)) (op : Command F)
    (e : i < p.1.1.1.1.1) :
    flags p L op i =
      Front.install (Front.blocked p.1.1.1 (unplug op.1)) p.1.1.1 (unplug op.1) op.2 i (L i) :=
  tab_in (false,blankPile F)
    (fun j => Front.install (Front.blocked p.1.1.1 (unplug op.1)) p.1.1.1
      (unplug op.1) op.2 j (L j)) e

theorem Faces.flags (e : Faces L L') (v : ∀ i, TrueDepth (L' i)) (p : Packet F) (op : Command F) :
    ∀ i, Coin (Vault.flags p L op i) (Vault.flags p L' op i) := by
  intro i
  by_cases h : i < p.1.1.1.1.1
  · rw [flags_in _ _ _ h,flags_in _ _ _ h]
    exact (e.same i).install (v i) _ _ _ _ _
  simp only [Vault.flags,forward,shiftAll,tab_out _ _ (le_of_not_gt h)]
  exact ⟨rfl,⟨rfl,rfl,fun _ => rfl⟩,by simp⟩

theorem Faces.round (e : Faces L L') (v : ∀ i, TrueDepth (L' i)) (p : Packet F) (op : Command F) :
    (NR15.Small.Screen.round (p,L) op).1 = (NR15.Small.Screen.round (p,L') op).1 :=
  coins_back (e.flags v p op) (forward (p,L) (unplug op.1) op.2).1

end NR15.Chamber.Vault

