import FastLDMI.Blocking.Pipe.Tree.NewSheet

/-! Local slot properties, including caps, block labels and the two trial columns. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}

variable {X Y : Group N K} {stack list₀ : List (Group N K)}
  {g : Fin N → Fin N} {z₀ z₁ : Physical N K} {p₀ : Fin N → K} {F : TF.Book (Fin N) K n}
  {axis : Axis (Fin N)}

open Group

variable {lo hi p r₀ : ℕ} {D E : List (Zone N K)} {ll rr : List (Group N K)}
  {W : Zone N K} {z₂ : Physical N K}

variable {f f₁ f₂ : Forecast N K} {y y₁ y₂ : Stack N K} {t₀ : Trial N K}
  {quota acc : ℕ} {items : List (Record N K)}

variable {s s' : Sheet N} {e e' : Record N K} {w : ℕ} {r₁ : Authority N K}

theorem Record.times (h : e.covers u) : (e.slot u).col.time = e.beginAt + 1 := by
  cases e with
  | retire => simp only [Record.slot];split <;> rfl
  | ask => rfl

theorem Record.starts (e : Record N K) (i : Fin N) :
    (e.slot i).row.stop = 0 ∨ (e.slot i).row.start = e.beginAt + 1 := by
  cases e with
  | retire =>
    simp only [Record.slot]
    split
    · exact .inl rfl
    exact .inr rfl
  | ask => exact .inl rfl

theorem Record.enabled (a : (e.slot u).used = true) :
    ∃ X d, e = Record.retire X d ∧ u.val ≠ X.base := by
  cases e with
  | retire X d =>
    rw [Record.slot] at a
    split at a
    · contradiction
    next h => exact ⟨X,d,rfl,h⟩
  | ask => cases a

theorem retire_slot (e : X.bound ≤ N) (m : u ∈ X.band.via) (w : ℕ) :
    (Record.retire X w).slot u =
      ⟨⟨X.site.pivot,X.stamp,w⟩,⟨X.query u,X.stamp⟩,true⟩ := by
  have v := ((Group.via e u).mp m).1
  unfold Group.stamp at v
  rw [Record.slot,if_neg (by omega : u.val ≠ X.base)]

theorem cap_slot (e : X.bound ≤ N) (w : ℕ) :
    (Record.retire X w).slot X.cap =
      ⟨⟨X.cap,0,0⟩,⟨X.site.pivot,X.stamp⟩,false⟩ := by
  rw [Record.slot,if_pos (Group.cap_val e)]

theorem retire_covered (e : X.bound ≤ N) (w : ℕ) :
    (Record.retire X w).covers u ↔ u ∈ X.band.full := (Group.full e _).symm

end
end FastLDMI.Blocking.Tree
