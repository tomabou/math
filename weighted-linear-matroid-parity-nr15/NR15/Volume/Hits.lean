import NR15.Volume.Loss

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Volume

open NR53 NR53.Wedge NR53.Wedge.Spin NR15.Ridge NR15.Crown NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m d t w r e o u : ℕ}
  {i j x : Fin n} {a b c : Deck F n} {π ρ σ : Fin n → ℤ} {χ : Fin n → Bool}
  {f : ℕ → ℕ} {κ : Archive F (Fin n)} {L L₁ L₂ : List (Stroke F n)} {X : List (Fin n)}
  {α : Spin.Structure (Fin n)} {p : Mouth.Scale} {g : Fin n → ℕ}

variable {v : ℕ → ℕ} {y : Deck F n} {L₃ : List (Stroke F n)}


open NR15.Mouth NR15.Avenue
variable {P : Ridge.Layer n → Prop} {E : Finset ℕ} {r₀ : Stroke F n} {N R H D h : ℕ}


/-- One unit, independently of the area of the new large group. -/
def bare (p : Scale) (X : List (Fin n)) (r : Stroke F n) :=
  if ∃ i, r.rise i = 1 ∧ missed p X (Ridge.point r.right i 0) then 1 else (0:ℕ)

def hits (p : Scale) (X : List (Fin n)) (L : List (Stroke F n)) :=
  (L.map (bare p X)).sum

theorem hits_add (p : Scale) (X : List (Fin n)) (L₁ L₂ : List (Stroke F n)) :
    hits p X (L₁++L₂) = hits p X L₁ + hits p X L₂ := by
  simp [hits]

theorem bare_one (w : r₀.Valid) (p : Scale) (X : List (Fin n)) (i : Fin n) :
    number (missed p X) [r₀.rev] i ≤ bare p X r₀ := by
  have h : r₀.rise i = 0 ∨ r₀.rise i = 1 := by have := w.up.one i; omega
  have e : number (missed p X) [r₀.rev] i =
      if missed p X (Ridge.point r₀.right i 0) then r₀.rise i else 0 := by
    rcases h with z|z <;> simp [number,losses,vanished,Ridge.strip,Stroke.rev,z,List.range_succ]
      <;> split <;> simp_all
  rw [e]
  split
  next g =>
    rcases h with z|z
    · exact z.le.trans (Nat.zero_le _)
    rw [bare,ite_eq_left ⟨i,z,g⟩,z]
  exact Nat.zero_le _

theorem bare_total (q : Trail a b L) (p : Scale) (X : List (Fin n)) (i : Fin n) :
    number (missed p X) (Ridge.reverse L) i ≤ hits p X L := by
  induction q with
  | nil => simp [number,losses,Ridge.reverse]
  | @cons _ r L g _ ih =>
    have h : number (missed p X) (Ridge.reverse (r::L)) i =
        number (missed p X) (Ridge.reverse L) i + number (missed p X) [r.rev] i := by
      simp [number,losses,Ridge.reverse]
    rw [h,show hits p X (r::L) = bare p X r + hits p X L from rfl,Nat.add_comm]
    exact Nat.add_le_add (bare_one g p X i) ih

theorem charge_hits (q : Trail a b L) (z : Scope p b χ (future b L) t)
    (X : List (Fin n)) (i : Fin n) :
    unmarked b X i (cut p b (future b L) i) ≤ hits p X L := by
  let u := cut p b (future b L) i
  have y : u ≤ high b i := (bounded ..).trans (z.frame.short _)
  rw [unmarked,← Nat.card_Ico]
  apply le_trans _ (bare_total q p X i)
  apply number_ge q.rev
  intro d w
  obtain ⟨l,m⟩ := mem_Ico.mp w
  have y₀ := z.big_iff.mp m
  rw [← eq_future q]
  exact ⟨y₀.1,y₀.2,fun h => l.not_gt ((touched_iff z.table y m).mp h)⟩


end NR15.Volume
