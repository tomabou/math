import FastLDMI.Tier.Emit.Build

/-! # Two simultaneous readouts from the emitted code -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Emit
open Polar Arbor Polar.Frontier Batch
noncomputable section
open MM MM.Schur
variable {V K : Type} [Field K] [DecidableEq V] {m n k p : ℕ}
  {x : Deck V K} {v : Frame V K} {h : V} {e : V ≃ Fin m}
  {f : Fin p → Fin m} {g : Fin k → Fin m} {a b i j : Fin m}
  {w u : Fin n} {P P₀ : Book V K} {M A N : Polar.Change V K} {l : ℤ}
variable {d : Disk V K} {Y : Bin V K}

open Pulse Material
variable {xs : Program K (m+n)}


abbrev localMap (x : Deck V K) (e : V ≃ Fin m) (h : V) :=
  e.symm ∘ (component x e h).index

omit [Field K] in
theorem local_span (x : Deck V K) (e : V ≃ Fin m) (h : V) :
    Span (x.part h) (localMap x e h) := span_global (compact_chosen _)

theorem measured (x : Deck V K) (e : V ≃ Fin m) (h : V) (v : Frame V K)
    (w u : Fin n) :
    Material.Pending.Measured (sectionCode x e h v w u)
      (component x e h).size (history x e h v).size :=
  Material.Pending.opening_shape _ _ (compact_chosen _) _ _

variable (t : File P P₀ v.under (x.part h) h x.q M l (v.collect h) A N)
include t

theorem certificate (e : V ≃ Fin m) :
    (enlarged x e h (v.collect h)).Valid ((v.collect h).low.q ∘ e.symm) :=
  enlarged_valid t (compact_chosen _)

theorem relative (e : V ≃ Fin m) :
    Tier.block (localMap x e h) M = Tier.block (component x e h).index
      (enlarged x e h (v.collect h)).change * Tier.block (localMap x e h) A :=
  enlarged_action t (compact_chosen _)

theorem computed (e : V ≃ Fin m) (w u : Fin n) (G : Sq K (m+n)) :
    Material.Pending.decode (applyList G (sectionCode x e h v w u)) =
      (enlarged x e h (v.collect h)).opened (Material.Pending.decode G) w u := by
  have z := enlarged_indexed (e:=e) t (compact_chosen _) (compact_chosen _)
  exact Material.Pending.opening_exact (certificate t e) z.first z.localSkew
    z.second z.sparse w u G

theorem pull (e : V ≃ Fin m) {G : Sq K (m+n)} {E : Finset (Fin n)}
    {Y : Polar.Change (Fin m) K} (c : Pull (Material.Pending.decode G) E Y)
    (fresh : w ∉ E) (other : u ∉ insert w E) :
    let D := (enlarged x e h (v.collect h)).change
    let S := Material.Pending.decode (applyList G (sectionCode x e h v w u))
    Pull S (insert u (insert w E)) (Y * D) ∧
    Pull S {u} (turn K {e h} * (slide (-core (Material.Pending.decode G)) * D)) := by
  simp only [computed t]
  exact ⟨(certificate t e).opened c fresh other,
    (certificate t e).test_opened c.alt w u⟩

theorem pull_run (r : Axis V) (e : V ≃ Fin m) {G : Sq K (m+n)} {E : Finset (Fin n)}
    {Y : Polar.Change (Fin m) K} (c : Pull (Material.Pending.decode G) E Y)
    (fresh : w ∉ E) (other : u ∉ insert w E) :
    let z := emit r x e h v w u []
    let D := (enlarged x e h (v.collect h)).change
    let S := Material.Pending.decode (applyList G z.val)
    Pull S (insert u (insert w E)) (Y * D) ∧
    Pull S {u} (turn K {e h} * (slide (-core (Material.Pending.decode G)) * D)) ∧
    Material.Pending.Measured z.val (component x e h).size (history x e h v).size ∧
    z.time ≤ 2048*((m+n+1)*((history x e h v).size+1)+(component x e h).size^2) := by
  have a := pull t e c fresh other
  simp only [emit_val,List.append_nil]
  exact ⟨a.1,a.2,measured _ _ _ _ _ _,emit_time _ _ _ _ _ _ _ _⟩
end
end FastLDMI.Tier.Emit
