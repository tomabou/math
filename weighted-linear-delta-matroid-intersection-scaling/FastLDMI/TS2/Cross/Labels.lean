import FastLDMI.TS2.Cross.Rest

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

def addr (t : Fin l → Fin n) (π : Fin n → Fin l) (g : Fin n → Fin n) (j : Fin l) :=
  π (g (t j))

theorem Sound.link (v : Sound z d t π Z s h k w B f) :
    addr t π s.hub r = π (s.hub i) ↔ s.hub (t r) = s.hub i := by
  refine ⟨fun u => ?_,congrArg π⟩
  exact (v.label _).symm.trans ((congrArg t u).trans (v.label i))

theorem Sound.each (v : Sound z d t π Z s h k w B f) (b : i ≠ k)
    (a : r ∈ Z.part i) : ∀ j ∈ Z.part i, addr t π s.hub j = addr t π s.hub r → j = r := by
  intro j m y
  have p : i ∈ (Z.result t k).indices := mem_erase.mpr ⟨b,mem_univ _⟩
  have c := (Port.distinct_iff.mp (v.ready.done.valid i p)).1
  have e (u) (r : u ∈ Z.part i) : t u ∈ (Z.result t k).pick i := by
    change t u ∈ Z.support t i
    have hl := mem_image_of_mem t r
    rw [Patch.support]
    split
    · exact hl
    exact mem_insert_of_mem hl
  exact v.ready.inj (c (e j m) (e _ a) (v.link.mp y))

abbrev Table (l : ℕ) := Fin l → Option (Fin l)

def insert (t : Fin l → Fin n) (π : Fin n → Fin l) (g : Fin n → Fin n)
    (D : Finset (Fin l)) (r : Fin l) (q : Table l) := do
  let y ← Pulse.bit D r
  test y (fun _ => do
    let i ← read t r
    let h ← read g i
    let u ← read π h
    let v ← ref (some r)
    put q u v) (fun _ => ref q)

theorem insert_val (t : Fin l → Fin n) (π : Fin n → Fin l) (g : Fin n → Fin n)
    (D : Finset (Fin l)) (r : Fin l) (q : Table l) :
    (insert t π g D r q).val =
      if r ∈ D then Function.update q (addr t π g r) (some r) else q := by
  simp only [insert,bind_val,ref_val,test_val,Pulse.put,Pulse.read,Pulse.bit,
    decide_eq_true_eq,addr]

theorem insert_time (t : Fin l → Fin n) (π : Fin n → Fin l) (g : Fin n → Fin n)
    (D : Finset (Fin l)) (r : Fin l) (q : Table l) :
    (insert t π g D r q).time ≤ 24 := by
  simp only [insert,bind_time,ref_time,test_time,Pulse.put,Pulse.read,Pulse.bit]
  split <;> omega

end Cross

end
end FastLDMI.TS2
