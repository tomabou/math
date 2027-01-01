import FastLDMI.Global.Clay.Scatter

/-! # Readout of child contact at the exact operational cost -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Clay
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : Finset V} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K}  {u : Record U K} {w : Record W K}
    {a : Axis U} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} {o : V → Engine V K}
    {J F : Matrix U U K} {l₀ : ℤ} {n : ℕ}

    {Z : V → Spoke.Cell V K} {ind : V → U} {op : Heavy.Machine U K}
    {D₀ : Finset U}
    {ι : V → W} {d : List U} {D' : List (W → K)} {i' j' p : U} {F' : Matrix W V K}

def Rim (d : List U) (e : U → V) (m : V → V) (h : V) :=
  d.Nodup ∧ ∀ i, i ∈ d ↔ m (e i) ≠ h

theorem Rim.length (r : Rim d e x.m (e b)) (f : Badge.Frame X x e s)
    (sc : Span (inside C) e) : d.length + 1 = Heavy.side s b := by
  have y : d.toFinset = univ.filter (fun i => s.hub i ≠ b) := by
    ext i
    simp [r.2,← f.hub,sc.inj.eq_iff]
  rw [Heavy.side,← y,List.toFinset_card_of_nodup r.1]

variable (ct : Surface P (inside C) x L) (sc : Span (inside C) e)
    (fr : Badge.Frame X x e s) (rd : Badge.Ready P (inside C) x L X)
    (vs : Visible C ι F' X) (alt : Alt P.mat)
include ct sc fr rd vs

theorem corner_val (a : Axis U) (i j : U) (d : List U) :
    (corner a s (X.price ∘ e) i (ι ∘ e) 0 d (packets P F' ι e d)).val j =
      if j ∈ d then X.contact x e i j else 0 := by
  induction d with
  | nil => simp [packets,corner]
  | cons u d ih =>
    change (corner _ _ _ _ _ _ _ (_ :: packets P F' ι e d)).val _ = _
    simp only [corner,bind_val,ref_val,Pulse.put,along_ok ct sc fr rd vs]
    by_cases t : j = u
    · subst u; simp
    rw [Function.update_of_ne t,ih]
    simp [t]

include alt

theorem sides_val (a : Axis U) (i : U) (d : List U) (R : U → U → K) :
    (sides a s (X.price ∘ e) (ι ∘ e) R d (packets P F' ι e d)).val i =
      if i ∈ d then X.contact x e i else R i := by
  induction d with
  | nil => simp [packets,sides]
  | cons u d ih =>
    change (sides _ _ _ _ _ _ (_ :: packets P F' ι e d)).val _ = _
    simp only [sides,bind_val,ref_val,Pulse.put,across_ok ct sc fr rd vs _ alt]
    by_cases t : i = u
    · subst u; simp
    rw [Function.update_of_ne t,ih]
    simp [t]

theorem gather_ok (a : Axis U) (r : Rim d e x.m (e b)) :
    (gather a s (X.price ∘ e) (ι ∘ e) d (packets P F' ι e d)).Ensures
      (· = X.contact x e) (121*(a.len+1)*Heavy.side s b) := by
  rw [← r.length fr sc]
  refine ⟨?_,gather_time ..⟩
  ext i j
  simp only [gather,bind_val,ref_val,of_apply,sides_val ct sc fr rd vs alt,tab_val]
  change (if i ∈ d then X.contact x e i else
      (corner a s (X.price ∘ e) i (ι ∘ e) 0 d (packets P F' ι e d)).val) j = _
  split
  · rfl
  rename_i n
  rw [corner_val ct sc fr rd vs]
  split
  · rfl
  rename_i t
  have m : x.m (e i) = x.m (e j) :=
    (not_ne_iff.mp (mt (r.2 _).mpr n)).trans (not_ne_iff.mp (mt (r.2 _).mpr t)).symm
  simp [Info.contact,rd.contact ct sc,tight_apply,masked,m]

end
end FastLDMI.Global.Clay
