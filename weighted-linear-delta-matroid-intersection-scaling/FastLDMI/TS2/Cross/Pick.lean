import FastLDMI.TS2.Cross.Find

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Cross

open Compress Physical Sparse
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time invoke invoke_val invoke_time)
variable {K : Type} [Field K] {a n l : ℕ} {d : Fin n → Fin a}
    {z : State a K} {t : Fin l → Fin n} {π : Fin n → Fin l}
    {Z : Patch (Fin n) K l} {w : Fin n → ℕ} {i j h k : Fin n} {r u : Fin l}
    {s : Slots (Fin n)} {B : Clock.Surface n K} {f : Clock.Row n K}
    {o : Local.Desk K} {E : ℕ} {mode : Bool}

variable {v : Sound z d t π Z s h k w B f}

variable {g : Fin n → Fin n} {D : Finset (Fin l)} {L : List (Fin l)}

abbrev Tables (n l : ℕ) := Fin n → Table l

def prepare (t : Fin l → Fin n) (π : Fin n → Fin l) (g : Fin n → Fin n)
    (Z : Patch (Fin n) K l) :=
  tab (Strip.fin n) fun i => do
    let p ← read Z.part i
    setup t π g p

def catalog (t : Fin l → Fin n) (π : Fin n → Fin l) (g : Fin n → Fin n)
    (Z : Patch (Fin n) K l) (i : Fin n) :=
  (fillMap t π g (Z.part i) (List.finRange l)).val

theorem prepare_ok (t : Fin l → Fin n) (π : Fin n → Fin l) (g : Fin n → Fin n)
    (Z : Patch (Fin n) K l) :
    (prepare t π g Z).Ensures (· = catalog t π g Z) (4+n*(16+l*36)) := by
  constructor
  · exact funext fun i => (setup_ok t π g (Z.part i)).1
  refine (tab_le _ (n:=12+l*36) ?_).trans ?_
  · intro i
    rw [bind_time]
    have e := (setup_ok t π g (Z.part i)).2
    simp only [Pulse.read]
    omega
  rw [Strip.fin_len]
  linarith

theorem Sound.selected (v : Sound z d t π Z s h k w B f)
    (b : i ≠ k) : catalog t π s.hub Z i (π (s.hub j)) = some r ↔
      r ∈ Z.part i ∧ s.hub (t r) = s.hub j := by
  constructor
  · intro y
    obtain ⟨a,c⟩ := found (t:=t) (π:=π) (g:=s.hub) (D:=Z.part i)
      (L:=List.finRange l) y
    exact ⟨a,v.link.mp c⟩
  rintro ⟨a,c⟩
  rw [←v.link.mpr c]
  exact discover (v.each b a) a (List.mem_finRange _)

theorem Sound.choice (v : Sound z d t π Z s h k w B f)
    (b : i ≠ k) : (∃ u ∈ Z.part i, slot z d (t u) j = true) ↔
    ∃ u, catalog t π s.hub Z i (π (s.hub j)) = some u ∧ slot z d (t u) j = true := by
  constructor
  · rintro ⟨r,a,l⟩
    refine ⟨r,(v.selected b).mpr ⟨a,?_⟩,l⟩
    by_contra n
    rw [v.block _ _ n] at l
    contradiction
  rintro ⟨r,a,l⟩
  exact ⟨r,((v.selected b).mp a).1,l⟩

end Cross

end
end FastLDMI.TS2
