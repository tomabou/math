import FastLDMI.Global.Seek.Bill

/-! # Aggregate unmarked opening fees for pivots and high moves -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Seek
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K} {f : V → ℕ}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}

open Path
variable {Z : Store V K} {g' : V} {i₀ : V}

def dropped (D : Finset V) (keep : Mask V) (T : Store V K) :=
  ∑ i, lost D keep i (part univ T.m (T.m i)) (T.m i) (T.nodes (T.m i))

theorem cap_root (a₀ : Retained D univ T T' keep)
    (old : Forest P (inside univ) T L) (new : Forest Q (inside univ) T' M)
    (z : Reused D T Z) : dropped D keep T ≤ openings D univ Z T' + Fintype.card V := by
  unfold dropped openings
  rw [show Fintype.card V = ∑ _i : V, 1 by simp,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have q := z.2 i trivial
  unfold Quiet.At at q
  rw [show All = inside (univ : Finset V) by ext; simp [inside,All],←part_def] at q
  have m := source old.toSurface (mem_univ i)
  have k := (missing_spec (quiet D (path univ Z i)) (path univ T' i)).2
  rw [Int.toNat_natCast] at k
  refine cap a₀ old new (mem_univ i) ⟨_,m,.self _⟩ (mem_part.mpr ⟨mem_univ i,rfl⟩) q ?_
  have e := coincide (v:=Z.m) (u:=T.m) (fun i j _ _ => z.1 i j) (mem_univ i)
  change (quiet D (line i (part univ Z.m (Z.m i)) _ _)).drop _ <:+ _ at k
  rw [e] at k
  exact k

theorem cap_move (a₀ : Retained ∅ univ T T' keep)
    (old : Forest P (inside univ) T L) (new : Forest Q (inside univ) T' M)
    (z : ∀ i, Loss 4 (path univ T i) (path univ T' i)) :
    dropped ∅ keep T ≤ 5*Fintype.card V := by
  have y : openings ∅ univ T T' ≤ 4*Fintype.card V := by
    rw [mul_comm,show Fintype.card V * 4 = ∑ _i : V, 4 by simp]
    refine sum_le_sum fun i _ => ?_
    have t := missing_le ((Path.suffix ∅ _).trans (z i))
    exact_mod_cast (show (missing _ _:ℤ) ≤ 4 from t)
  have p := cap_root a₀ old new (unchanged_root _ T)
  omega

theorem cap_pivot (a₀ : Retained D univ T T' keep)
    (old : Forest P (inside univ) T L) (new : Forest Q (inside univ) T' M)
    (z : Transfer N R D T T') :
    (N:ℤ)^2 * dropped D keep T ≤ (N:ℤ)^2 * Fintype.card V + 4*(N:ℤ)^3*D.card
      + (Meter.value N (N^2) R univ T - Meter.value N (N^2) R univ T') := by
  obtain ⟨Z,r,x,p⟩ := z
  have h := cap_root a₀ old new r
  unfold Bound at x
  have t := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (sq_nonneg (N:ℤ))
  push_cast at t
  linarith only [x,p,t]

end
end FastLDMI.Global.Seek
