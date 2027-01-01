import FastLDMI.Audit.Sites.Local

/-!
Topological ordering reads each row directly from the zone in its
descriptor. The queue prepends that same descriptor, without packing or
sorting any row. The row order is immaterial to the contact test.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

inductive Pushes (M : Fin n → Label V K) (G : Fin n → Fin n → Bool) :
    Finset (Fin n) → (Fin n → ℕ) → List (Label V K) → ℕ → Prop
  | stop {L a} : (next L a).result = none →
      Pushes M G L a [] ((next L a).time+steps [.read,.read,.jump,.read,.jump,.write])
  | push {L a i P t} : (next L a).result = some i →
      Pushes M G (L.erase i) (remove G a i).result P t →
      Pushes M G L a (M i :: P)
        ((next L a).time+(remove G a i).time+t+
          steps [.read,.read,.jump,.read,.jump,.read,.read,.jump,.write,.read,.read,
            .jump,.read,.read,.read,.write,.write])


variable {G : Fin n → Fin n → Bool} {a : Fin n → ℕ}
    {L : Finset (Fin n)} {M : Fin n → Label V K}

omit [Field K] in
theorem queue_pad {P : List (Site V K)}
    (v : Queue (fun i => (M i).site) G L a P j) :
    ∃ R, Pushes M G L a R j ∧ project R = P := by
  induction v with
  | stop e => exact ⟨_,.stop e,rfl⟩
  | push e _ ih =>
    obtain ⟨R,b,rfl⟩ := ih
    exact ⟨_,.push e b,rfl⟩

omit [Field K] in
theorem queue_drop {R : List (Label V K)} (z : ∀ i, Ready d (M i).rows)
    (v : Pushes M G L a R j) :
    Queue (fun i => (M i).site) G L a (project R) j ∧ Named d R := by
  induction v with
  | stop e => exact ⟨.stop e,by simp [Named]⟩
  | push e _ ih => exact ⟨.push e ih.1,Named.cons.mpr ⟨z _,ih.2⟩⟩

variable [DecidableEq K]

theorem quiet_exact {X : Label V K} (r : V → K) (v : Ready d X.rows) :
    Route.quietScan X.site r X.rows = Route.quiet X.site r := by
  change _ = Route.quietScan X.site r X.rows.dedup
  rw [List.dedup_eq_self.mpr v.nodup]

def contact (B : Matrix V V K) (C : Chart V K n) (i j : Fin n) : Measured Bool :=
  let t := steps [.read,.jump,.read,.read,.jump,.read,.read,.jump,.read,.read,.jump,.write]
  if i ∈ C.live ∧ j ∈ C.live ∧ i ≠ j then
    let r := Route.quietScan (C.labels j).site (B (C.labels i).pivot) (C.labels j).rows
    ⟨!r.result,t+r.time+steps [.read,.read,.read,.read,.read,.jump,.read,.write]⟩
  else ⟨false,t⟩

def links (B : Matrix V V K) (C : Chart V K n) :=
  table n (fun i => table n (contact B C i))

theorem links_exact (B : Matrix V V K) {C : Chart V K n} (e : C.OK d) :
    links B C = arcs B C.view := by
  have w : contact B C = edge B C.view.labels C.view.live := by
    funext i j
    unfold contact edge
    rw [quiet_exact _ (e.1 j)]
    rfl
  rw [links,w]
  rfl

end FastLDMI.Audit.Sites
