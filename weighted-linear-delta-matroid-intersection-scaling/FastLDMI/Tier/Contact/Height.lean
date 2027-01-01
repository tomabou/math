import FastLDMI.Tier.Contact.Merge

/-! # The masked sweep pays only the traversed large depth -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Contact
open Forced Visible Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}
  {z : Route.Locus t F} {M : Sq K m} {R : Matrix V V K}
  {X Y : Square K m k} {W : Rect K k m}
  {o : Adapt.Output K k m} {s₀ : Adapt.Stage K m}
  {f : Fin m → K} {q₀ : Fin m → ℤ}
  {Y₀ Y₁ Y₂ P Q L₀ L₁ E₀ : Sq K m}
  {v : Visible.Inputs K m k} {c : Fin m → Prop} {J : Matrix (Fin m) (Fin m) (Option K)}


open TimeSplit

omit [Fintype V] [Field K] in
theorem frequency (t : Policy) (e : V ≃ Fin m) (F : Jobs V K k) (j : Fin m) :
    (Schur.mask fun α => upperZone t e F α j).card =
      ∑ α, hits t (F α) (e.symm j) := by
  unfold hits
  rw [← sum_filter]
  have q : Schur.mask (fun α => upperZone t e F α j) =
      univ.filter (fun α => big t (F α) ∧ e.symm j ∈ (F α).item.scope) := by
    ext α
    by_cases h : big t (F α) <;> simp [Schur.mask,upperZone,Pass.high,h,Reform.zone_at,Reform.items]
  rw [q,sum_const,smul_eq_mul,mul_one]

theorem height (e : V ≃ Fin m) (w : Walk t y p q es x a b) (v : t.limit = some H) :
    (upperZone t e es.get).Bounded H := by
  intro j
  rw [frequency,sum_get es (fun s => hits t s (e.symm j))]
  exact Focus.height w v _

theorem Sound.good (g : Sound z e D o) (u : ∀ α, Packed e (F α))
    (h : (upperZone t e F).Bounded H) : (scheme t e F o).Good H := by
  refine Sweep.supported _ _ ?_ h ?_
  · intro α x y w b p
    unfold upperZone
    split
    · exact Reform.convex u _ _ _ _ b p
    simp
  intro α j v
  by_cases q : high t F α
  · rw [upperZone,if_pos q]
    apply (Reform.zone_at ..).mpr
    apply g.localRow
    simpa [upperRho,q] using v
  simp [upperRho,q] at v

end
end FastLDMI.Tier.Contact
