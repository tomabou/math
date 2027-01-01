import FastLDMI.Global.Seek.Cost

/-! # Prefix losses suffice to pay every unmarked retirement -/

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

theorem coincide {u v : V → V}
    (t : ∀ i j, i ∈ C → j ∈ C → (u i = u j ↔ v i = v j)) (p : i ∈ C) :
    part C v (v i) = part C u (u i) := by
  ext j
  rw [mem_part,mem_part]
  exact and_congr_right fun h => (t _ _ h p).symm

theorem drop_quiet {r : List (Path.Frame V K)} (y : r.drop k <:+ path E T' i) :
    (quiet D r).drop k <:+ path E T' i := by
  have t : Loss k r (path E T' i) := ⟨Int.ofNat_nonneg _,by simpa⟩
  simpa using ((Path.suffix D _).trans t).2

theorem cap (a₀ : Retained D E T T' keep) (old : Forest P (inside E) T L)
    (new : Forest Q (inside E) T' M) (p₀ : i ∈ E)
    (m : Member E T ⟨C,h,q,t⟩) (p : i ∈ C)
    (z : Quiet.Retains D (inside C) h g t t')
    (s : (quiet D (line i C g t')).drop k <:+ path E T' i) :
    lost D keep i C h t ≤ k + 1 := by
  induction t generalizing C h q g t' k with
  | point | pair => exact Nat.zero_le _
  | fork l φ x a ih =>
    cases z with
    | @fork _ _ _ _ _ ψ _ y _ b eq e kids =>
      obtain ⟨_,f⟩ := live_surface (m.live old)
      have y₁ := kids i p
      rw [← part_def] at y₁
      have y₂ := member_child m (source f p)
      have y₃ : i ∈ part C x.m (x.m i) := mem_part.mpr ⟨p,rfl⟩
      have y₄ := coincide (u:=x.m) (v:=y.m) (C:=C) eq p
      rw [lost]
      rw [line,quiet] at s
      change (List.dropWhile _ (_ :: line _ (part C y.m (y.m i)) _ _)).drop _ <:+ _ at s
      rw [y₄] at s
      by_cases d : (C ∩ D).Nonempty
      · rw [List.dropWhile_cons_of_pos (by simp [d])] at s
        rw [retired,if_pos d,zero_add]
        exact ih _ y₂ y₃ y₁ s
      rw [List.dropWhile_cons_of_neg (by simp [d])] at s
      have t₁ : retired D keep C h ≤ 1 := by unfold retired;split_ifs <;> omega
      cases k with
      | zero =>
        rw [List.drop_zero] at s
        have q₀ := found new p₀ (s.subset List.mem_cons_self)
        have q₁ := found_child new q₀ p
        unfold family at q₁
        rw [y₄] at q₁
        have u : ∀ j ∈ C, j ∉ D := fun _ j g => d ⟨_,mem_inter.mpr ⟨j,g⟩⟩
        have h₁ := zero a₀ old y₂ q₁ y₁
          ⟨fun _ j => u _ (smaller _ _ _ j),fun _ j => (e u).quoted _ (smaller _ _ _ j)⟩ y₃
        omega
      | succ k =>
        rw [List.drop_succ_cons] at s
        have z := ih _ y₂ y₃ y₁ (drop_quiet s)
        omega

end
end FastLDMI.Global.Seek
