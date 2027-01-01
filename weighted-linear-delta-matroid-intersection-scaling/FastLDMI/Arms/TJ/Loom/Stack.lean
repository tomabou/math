import FastLDMI.Arms.TJ.Loom.Match

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Loom

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j a : V}
    {k n q c u : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}

variable {W : Site V K} {Q R : List (Site V K)} {z y : ℕ}
    {b : ℕ} {G : TF.Book V K b} {price : V → ℤ} {o : Extended.Reply V K}
    {U U' U'' : List (TF.Entry V K)} {e e' : TF.Entry V K}
    {P L M : List (Band (Fin n) V K)} {X Y : Band (Fin n) V K}
    {v : Fin n → V → K} {tgt : Fin n → Finset V} {l : ℕ}
    {C : Board (Fin n) K} {J : List (Label (Fin n) K)} {T : List (Fin n × Fin n)}
open Shield

variable {N N' : List (Block V K)} {Z : Block V K}

namespace Same

theorem setup_eq (z : Same U U') :
    (setup n B A U).time = (setup n B A U').time := by
  simp only [setup,cells,z.slot_eq,z.fill_eq]

theorem collect {a : Finset (Fin n)} {q : List V}
    (z : Same U U') (g : Collect a l U q k) : Collect a l U' q k := by
  induction z generalizing l q k with
  | nil => exact g
  | cons _ _ _ ih =>
    cases g with
    | skip z y => exact .skip z (ih y)
    | take z x y => exact .take z x (ih y)

theorem retrieve [DecidableEq K] {o : Order (Fin n)} {q : List V}
    (z : Same U U') (g : Retrieve U o C J l q k) : Retrieve U' o C J l q k := by
  cases g with | atIndex x y => exact .atIndex x (z.collect y)

end Same

namespace Links

theorem setup_bound (z : Links h B s D m c v tgt 0 N P) :
    (setup n B A (flat N)).time ≤ (c+150)*(n+1)^2 := by
  obtain ⟨_,a,b⟩ := z.reference
  rw [b.setup_eq]
  exact a.setup_time _

theorem fill_bound (z : Links h B s D m c v tgt 0 N P) (r : V → K) :
    (fill n (flat N) r).time ≤ (c+50)*n+15 := by
  obtain ⟨_,a,b⟩ := z.reference
  rw [b.fill_eq]
  exact a.fill_time _

theorem table (z : Links h B s D m c v tgt 0 N P) (root : V) :
    Table P (cells n root (flat N)) := by
  obtain ⟨_,a,b⟩ := z.reference
  refine ⟨?_,(a.table root).first⟩
  intro X m i n
  rw [cells,b.slot_eq]
  exact a.slot root m n

theorem aligned (z : Links h B s D m c v tgt l N P) : Aligned P := by
  obtain ⟨_,a,_⟩ := z.reference
  exact a.aligned

theorem ready (z : Links h B s D m c v tgt l N P) : TF.Ready h B v tgt P := by
  obtain ⟨_,a,_⟩ := z.reference
  exact a.ready

theorem used (z : Links h B s D m c v tgt l N P) (i : Fin n) :
    l ≤ i.val ↔ ∃ X ∈ P, i ∈ X.full := by
  obtain ⟨_,a,_⟩ := z.reference
  exact a.used i

theorem all (z : Links h B s D m c v tgt 0 N P) (i : Fin n) :
    ∃ X ∈ P, i ∈ X.full := (z.used _).mp (Nat.zero_le _)

end Links

end Loom

end
end FastLDMI.Arms.TJ
