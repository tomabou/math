import NR15.Tier.TkLine
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber.Vault
open NR53 Front Phys Classical
variable {F : Type} [Field F] {i j k n m h q l p t r a b : ℕ}
    {u v w : Pile F} {z : Agenda F} {count date : ℕ → ℕ}
    {sp : Spine F}
variable {c y : Store F} {s s' : Sheet} {f : Piece F} {x : Library F}

def addRun (s : Sheet) (c : Store F) (q : ℕ) (z : Agenda F) (i k h pin : ℕ)
    (date : ℕ → ℕ) (t m offset : ℕ) :=
  let base := entryPile z i k (header s c)
  let r := Spine.init (entryPin z i pin) k h (tag z) (fun _ => offset) base
  extend (if localPair z then reset F else c) base.2.1 (item base 0) q r date t m

theorem small (i k : ℕ) (g : NR15.Solo.Coil F) :
    (unitShelf i k g).2.1 ≤ 1 := by
  unfold unitShelf seed
  by_cases t : g.1 = 0 <;> simp [t,blankPile,Pile.add]

theorem addRun_ok (a₀ : Valid n q s c u)
    (g : Spine.Run (Spine.init (entryPin z i p) k h (tag z) count (entryPile z i k u))
      (entryPile z i k u) count date t v)
    (r : ∀ j < count t, s' q j = date j)
    (e : count t ≤ 2*n) (l : Agrees n q s s') :
    Valid n (q+1) s' (addRun s c q z i k h p date t (count t) (count (tag z).1)) v := by
  by_cases d₀ : localPair z = true
  · simp only [addRun,entryPile,ite_eq_left d₀] at g ⊢
    have m : Valid n q s (reset F) (blankPile F) := empty rfl rfl
    refine extend_valid g r e l m _ (Nat.zero_le _) ?_ ?_
    · exact fun _ y => (Nat.not_lt_zero _ y).elim
    intro j _ b
    have z₀ := small i k (NR15.Solo.coil (peak z))
    rw [show j = 0 by omega]
  simp only [addRun,entryPile,ite_eq_right d₀] at g ⊢
  rw [a₀.header.init,a₀.header.height]
  exact extend_valid g r e l a₀ _ le_rfl (fun _ _ => rfl) (fun _ x y => (y.not_ge x).elim)

theorem Valid.later (m : Valid n q s c u) (l : Agrees n q s s') :
    Valid n (q+1) s' c u :=
  ⟨m.cap.trans (Nat.le_succ _),m.length,m.depth,m.sorted.congr (fun _ _ => rfl)
    (fun _ _ _ z _ b => z _ (l.later (Nat.le_succ q) b))⟩

def fly (s : Sheet) (c : Store F) (q : ℕ) (z : Agenda F) (i k h pin : ℕ)
    (date : ℕ → ℕ) (t m offset : ℕ) :=
  if k = h ∨ attached z t then addRun s c q z i k h pin date t m offset
  else if localPair z then single (unitShelf i k (NR15.Solo.coil (currentState z t)))
  else c

end NR15.Chamber.Vault
