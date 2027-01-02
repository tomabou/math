import NR15.Tier.VaTime
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal.Mini
open NR53 NR53.Phys NR53.Front NR53.PartialMove NR53.Phys.Bands
open NR15.Tier.Fold NR15.Run Finset Matrix Classical
open NR15.Tier.Market (plant plant_at pay_plant)
variable {F : Type} [Field F] [DecidableEq F]
  {x : Hand F} {n : ℕ} {X : Cabinet F} {ρ : Fin n → Fin n} {j : Fin n}
  {f : Axis x ↪ Fin n} {K : Grid F} {p : Level.Sound n X} {a : Site x X ρ j f}
  {m s t : ℕ} {q : Fold.Slot X}


theorem tick_count (a : Site x X ρ j f) :
    (ticks x (Wave.queue X)).1 ≤ (slots x).1 := by
  let t := ticks x (Wave.queue X)
  have h : NR53.Lists (chosen x (Wave.queue X)) (Level.directory X).1 t := by
    rw [← endAt a]
    exact enumerate_spec _ _
  let key (i : Fin t.1) := Wave.queue X (t.2 i.val)
  have y (i : Fin t.1) : ∃ k : Fin (slots x).1, (slots x).2 k.val = key i := by
    obtain ⟨e,b⟩ := h.valid _ i.isLt
    obtain ⟨r,z⟩ := Wave.covers X _ e
    have u : key i < (Level.Print.file X).1 := by
      dsimp only [key]
      rw [← z,Wave.queue_time]
      exact Nat.lt_succ_of_lt r.isLt
    obtain ⟨k,c,g⟩ := a.listed.all _ u b
    exact ⟨⟨k,c⟩,g⟩
  choose φ l using y
  suffices Function.Injective φ by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective φ this
  intro i k e
  have m : key i = key k := (l i).symm.trans (e.symm ▸ l k)
  obtain ⟨r,u⟩ := Wave.covers X _ (h.valid _ i.isLt).1
  obtain ⟨s,v⟩ := Wave.covers X _ (h.valid _ k.isLt).1
  dsimp only [key] at m
  rw [← u,← v,Wave.queue_time,Wave.queue_time] at m
  exact Fin.ext (h.inject _ i.isLt _ k.isLt
    (u.symm.trans ((congrArg Wave.time (Fin.ext m)).trans v)))

def back (x : Hand F) := plant 0 (2*pairs x) (fun _ => true) (axisAt x) id

theorem axis_back (a : Site x X ρ j f) (i : Axis x) :
    back x (f i).val = (number x i).val := by
  apply plant_at _ _ _ _ _ _ _
  · exact ⟨_,(number x i).isLt,rfl,a.address i⟩
  intro t e _ v
  obtain ⟨k,h⟩ := (number x).surjective ⟨t,e⟩
  have b : k = i := f.injective (Fin.ext ((a.address k).symm.trans (by rw [h];exact v)))
  rw [← b,h]
  rfl

theorem back_axis (a : Site x X ρ j f) {i : Fin n} (h : currentPin n X i = j) :
    back x i.val < 2*pairs x ∧ axisAt x (back x i.val) = i.val := by
  obtain ⟨u,rfl⟩ := (a.original i).mpr h
  rw [axis_back a]
  exact ⟨(number x u).isLt,a.address u⟩

theorem side (a : Site x X ρ j f) (i : Axis x) :
    (number x i).val < Deal.rows x ↔ Wave.ink X (f i) := by
  rcases i with ⟨i,k⟩
  rw [(Deal.order x).front i k,← a.side_iff (i,k),Level.row_iff]

theorem shared {i k : Fin n} (u : i ∈ Core p q) (v : k ∈ Core p q) :
    currentPin n X i = currentPin n X k := by
  by_contra e
  have m : Level.label X i.val 0 ≠ Level.label X k.val 0 := by
    change X.1.1.1.1.2.1 i.val ≠ X.1.1.1.1.2.1 k.val
    rw [p.own,p.own]
    exact Fin.val_ne_of_ne e
  exact Wave.separated p m (shrink p q u) (shrink p q v)

theorem local_core (a : Site x X ρ j f) {i : Axis x} (u : f i ∈ Core p q) : tracked p j q :=
  (shared (bottom p q) u).trans (a.member i)

end NR15.Tier.Deal.Mini
