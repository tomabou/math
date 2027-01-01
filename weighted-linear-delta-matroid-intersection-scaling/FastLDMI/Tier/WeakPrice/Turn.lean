import FastLDMI.Tier.WeakPrice.Live

/-! # Two seats in a clipped component, with arbitrary test prices -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.WeakPrice
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {z : Store V K} {R : Matrix V V K} {f u : Action V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}

variable {w l : ℤ} {k : V → V}


def setPrice (σ : V → V) (q p : V → ℤ) (i : V) := if σ i = i then p i else q i

theorem price_live (v : Cache P Y All x L) (p : V → ℤ) :
    Cache P Y All (Weak.set x (setPrice P.mate x.q p) 0) L :=
  Weak.reset v (fun _ a => if_neg a)
    ⟨fun _ => rfl,fun _ _ => by simp⟩ (fun _ _ _ => rfl) (Respects.zero ..)

theorem global_iso (v : Cache P Y All x L) : Iso L := by
  have h := v.toSheet.iso (Span.all V)
  rwa [block_id] at h

theorem local_iso (v : Cache P Y All x L) (a : Closed x.m c) :
    Iso (part (lift c) L) := ((sheet_group v).split a).iso (global_iso v)

theorem turn_part (v : Cache P Y All x L) (a : Closed x.m c)
    (s : Singles P.toInput t) :
    turn K (within c t) * part (lift c) L = part (lift c) L * turn K (within c t) := by
  have y := v.toSheet.commutes s
  rw [v.map] at y
  have h := (sheet_group v).split a
  rw [← part_turn,←part_mul (split_turn c _) h,←part_mul h (split_turn c _),y]

theorem within_xor (c : V → Prop) (J t : Finset V) :
    within c (J ∆ t) = within c J ∆ within c t := by
  ext i; simp only [mem_symmDiff,mem_within]; tauto

theorem test_part (v : Cache P Y All x L) (a : Closed x.m c)
    (s : Singles P.toInput t) (J D : Finset V) :
    Shows (part (lift c) L * graph (within c (J ∆ t)) 0) D ↔
      Shows (part (lift c) L * graph (within c J) 0) (D ∆ within c t) := by
  rw [within_xor,((turn_coord K (within c t) (within c J)).map _).test,
    ←Matrix.mul_assoc,←turn_part v a s,Matrix.mul_assoc,turn_shows]

theorem test_parity (v : Cache P Y All x L) (a : Closed x.m c)
    (s : Singles P.toInput t) (j : P.paired id J)
    (u : Shows (part (lift c) L * graph (within c (J ∆ t)) 0) D) :
    D.card % 2 = (within c t).card % 2 := by
  have b := (allowed_even v a j ((test_part v a s _ _).mp u)).2
  have d := symm_count D (within c t)
  omega

theorem test_budget (v : Cache P Y All x L) (a : Closed x.m c)
    (s : Singles P.toInput t) (j : P.paired id J)
    (q : V → ℤ) (h : ∀ i, P.mate i ≠ i → q i = x.q i) :
    Budget (part (lift c) L) (within c (J ∆ t)) q (fee c P J + cost q (within c t)) := by
  have u := price_live v (flipPrice q (within c t))
  have e : setPrice P.mate x.q (flipPrice q (within c t)) = flipPrice q (within c t) := by
    ext i
    by_cases m : P.mate i = i
    · exact if_pos m
    have g : i ∉ within c t := fun y => m (s _ (within_subset _ _ y))
    rw [setPrice,if_neg m,flipPrice,if_neg g,h i m]
  intro D d
  have l := turn_preserves K (flipPrice q (within c t)) (within c t)
  rw [flip_twice] at l
  have d₀ : Budget (part (lift c) L) (within c J) (flipPrice q (within c t)) (fee c P J) := by
    rw [← e]
    exact fun _ r => (allowed_even u a j r).1
  have t₀ := (bound.mp d₀).map ((local_iso v a).map (coord_plane _)) l
  have p₀ := t₀ D ((turn_shows ..).mpr ((test_part v a s _ _).mp d))
  rw [score_eq,flip_sum] at p₀
  omega

end
end FastLDMI.Tier.WeakPrice
