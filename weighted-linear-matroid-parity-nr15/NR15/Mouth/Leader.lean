import NR15.Mouth.Tally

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


abbrev Rail := Mem (Bool × ℕ)
def lights (p : Scale) (z : Glass F) (t : ℕ) : Rail := tab (false,0) t (lamp p z)
def peak (t : ℕ) (v : Rail) := largest (fun d => (v d).1) (fun d => d) t

def winner (t : ℕ) (v : Rail) : ℕ × ℕ :=
  let d := peak t v
  if (v d).1 then ((v d).2,d+1) else (0,0)

def lead (p : Scale) (z : Glass F) (t : ℕ) := winner t (lights p z t)

namespace Reads
variable (y : Reads a g z) (s : Scope p a χ g t) (w : 0 < n)
include y s

theorem bright_lamp (l : d < cut p a g i) :
    (lights p z t d).1 := by
  have e := l.trans_le ((bounded ..).trans (s.size i))
  rw [lights,tab_in _ _ e]
  exact (largest_spec (lamps p z d) (fun _ => 0) z.1.1 i.val
    (y.size.symm ▸ i.isLt) ((y.lit s i d).mpr l)).1

include w
theorem at_peak (v : (lights p z t d).1) :
    ∃ i : Fin n, (lights p z t d).2 = i.val ∧ d < cut p a g i := by
  by_cases e : d < t
  · rw [lights,tab_in _ _ e] at v ⊢
    have l : (lamp p z d).2 < n := by
      rcases largest_bound (lamps p z d) (fun _ => 0) z.1.1 with k|k
      · exact k.trans_eq y.size
      exact k.trans_lt w
    exact ⟨⟨_,l⟩,rfl,(y.lit s _ _).mp v⟩
  rw [lights,tab_out _ _ (le_of_not_gt e)] at v
  contradiction

theorem selected :
    ∃ h : Fin n, lead p z t = (h.val,cut p a g h) ∧ Chief p a g h := by
  let v := lights p z t
  let k := peak t v
  have q (i : Fin n) (d : ℕ) (l : d < cut p a g i) : (v k).1 ∧ d ≤ k := by
    have u := largest_spec (fun d => (v d).1) (fun d => d) t d
      (l.trans_le ((bounded ..).trans (s.size i))) (y.bright_lamp s l)
    exact ⟨u.1,Int.ofNat_le.mp u.2⟩
  have m (i : Fin n) : cut p a g i ≤ k+1 := by
    by_contra! u
    exact (Nat.lt_succ_self _).not_ge (q i _ u).2
  change ∃ h : Fin n, (if (v k).1 then ((v k).2,k+1) else (0,0)) =
    (h.val,cut p a g h) ∧ Chief p a g h
  split
  next b =>
    obtain ⟨j,r,gg⟩ := y.at_peak s w b
    have e : cut p a g j = k+1 := le_antisymm (m j) gg
    exact ⟨j,Prod.ext r e.symm,fun i => (m i).trans_eq e.symm⟩
  next b =>
    have f (i) : cut p a g i = 0 :=
      Nat.eq_zero_of_not_pos fun h => b (q i 0 h).1
    exact ⟨⟨0,w⟩,Prod.ext rfl (f _).symm,fun i => (f i).le.trans (Nat.zero_le _)⟩
end Reads


end NR15.Mouth
