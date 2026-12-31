import Rank2.Union.Code

/-! The slot freed by a strict change stores the original constraint.
Its source identifier is an index, not part of the scalar data. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m
open Flat
variable {σ : Type} {g : Gauge K} {h : ℕ} {t : Ends m} {d : Change m}

structure Clause (m : ℕ) (σ : Type) where
  ends : Ends m
  origin : σ

structure Page (m : ℕ) (σ : Type) where
  route : Route m
  recs : Line m → Option (Clause m σ)

abbrev File (m : ℕ) := Both (Weights m) (Weights m)
structure Book (m : ℕ) (σ K : Type) where
  flat : Flat m K
  recs : Line m → Option (Clause m σ)
  raw : Line m → K

namespace Book
def page (b : Book m σ K) : Page m σ := ⟨b.flat.toRoute,b.recs⟩
def file (b : Book m σ K) : File m K := (b.flat.wt,b.raw)

def Satisfies (b : Book m σ K) (v : T → K) :=
  ∀ i t, b.recs i = some t → (t.ends.eqn (b.raw i)).Holds v

structure Sound (g : Gauge K) (h : ℕ) (b : Book m σ K) : Prop where
  valid : b.flat.Valid
  width : b.flat.Width g h
  slots : ∀ i, b.recs i = none ↔ i ∈ b.flat.toRoute.roots
  link : ∀ i t, b.recs i = some t → (t.ends.link = true ↔ b.raw i ≠ 0)
  low : ∀ i, height g (b.raw i) ≤ h
  rep : ∀ v, b.flat.In v ↔ b.Satisfies v

def fresh (m : ℕ) (σ K : Type) [Field K] : Book m σ K :=
  ⟨Flat.unit m K,fun _ => none,fun _ => 0⟩

theorem fresh_ok (g : Gauge K) (hh : 2 ≤ h) : Sound g h (fresh m σ K) where
  valid := unit_valid
  width := unit_width _ _
  slots i := by simp [fresh,Route.roots,Flat.unit]
  link i t he := by contradiction
  low _ := (height_zero g).trans hh
  rep v := ⟨fun _ i t he => by contradiction,fun _ => unit_in _⟩

def put (b : Book m σ K) (r : Clause m σ) (c : K) (d : Change m) : Book m σ K where
  flat := b.flat.applyChange r.ends c d
  recs := Function.update b.recs d.i (some r)
  raw := Function.update b.raw d.i c

variable {b b' : Book m σ K} {r : Clause m σ}

theorem sound_slot (hb : b.Sound g h) (hp : b.flat.Picked r.ends c d) :
    b.recs d.i = none := (hb.slots _).mpr hp.step.root

theorem put_ok (hb : b.Sound g h) (hp : b.flat.Picked r.ends c d) :
    (b.put r c d).Satisfies v ↔ b.Satisfies v ∧ (r.ends.eqn c).Holds v := by
  constructor
  · intro hv
    refine ⟨?_,by simpa [put] using hv d.i r (by simp [put])⟩
    intro i u hi
    have hn : i ≠ d.i := by
      rintro rfl
      rw [sound_slot hb hp] at hi; contradiction
    simpa [put,hn] using hv i u (by simp [put,hn,hi])
  · rintro ⟨hv,ht⟩ i u hi
    by_cases he : i = d.i
    · simp only [put,he,Function.update_self,Option.some.injEq] at hi
      simpa [put,he,← hi] using ht
    · simp only [put,Function.update_of_ne he] at hi ⊢; exact hv _ _ hi

theorem Sound.put (hb : b.Sound g h) (hp : b.flat.Picked r.ends c d)
    (hc : height g c ≤ h) (hl : r.ends.link = true ↔ c ≠ 0) :
    (b.put r c d).Sound g h where
  valid := hp.valid hb.valid
  width := hb.width.next hb.valid hp hc
  slots i := by
    change Function.update b.recs d.i (some r) i = none ↔
      i ∈ (b.flat.applyChange r.ends c d).toRoute.roots
    simp only [applyChange,hp.step.roots hb.valid,Finset.mem_erase]
    by_cases he : i = d.i <;> simp [he,hb.slots]
  link i t hi := by
    by_cases he : i = d.i
    · simp only [Book.put,he,Function.update_self,Option.some.injEq] at hi
      simpa [Book.put,he,← hi] using hl
    · simp only [Book.put,Function.update_of_ne he] at hi ⊢; exact hb.link _ _ hi
  low i := by
    by_cases he : i = d.i
    · simpa [Book.put,he] using hc
    · simpa [Book.put,he] using hb.low i
  rep v := by
    rw [put_ok hb hp]
    exact (hp.rep hb.valid).trans (and_congr (hb.rep _) Iff.rfl)

end Book
end Rank2.Local
