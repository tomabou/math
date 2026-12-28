import GMP.Time.Search.Service
import GMP.Time.Search.Endpoint

/-!
# A single call of the round engine

The executable call computes its dimensions, initializes a mutable
state, performs the charged synchronous prefix, converts numeric tags
and returns the live path table. The local simulation and cost clauses
for its two devices are the only search-specific hypotheses here.
-/

namespace GMP.Search.Calls

open GMP.Shell GMP.Cost GMP.Graphic UMP UMP.HI Ordered Ordered.Input Names Routes
open GMP.Outer GMP.Driver GMP.Time

structure Engine (Q X Y : Type) where
  init : Code Board Q
  visits : Rounds Q X Y ℕ
  legal : visits.Checked Bit
  release : Code Q (Board × Paths)

namespace Engine

variable {Q X Y : Type} (E : Engine Q X Y)

def run (z : ℕ × Board) : Run Reply :=
  Cost.bind (Cost.size z.2.2) fun m =>
  Cost.bind (inputSizes (z.2.1.1,m)) fun d =>
  Cost.bind (Cost.frame E.init.run ((z.1,d),z.2)) fun i =>
  Cost.bind (Cost.frame E.visits.run (i.1.2.1,i.1.1,i.1.2.2,i.2)) fun j =>
  Cost.bind (canonical (j.1,j.2.2)) fun tag =>
  Cost.bind (Cost.frame E.release.run (tag,j.2.1)) fun u =>
  ret (u.2.1,u.2.2,u.1)

theorem checked : Checked Bit E.run := by
  certify_cost [E.legal.run,E.init.checked,E.release.checked,inputSizes_checked,canonical_checked]

def service : Service := ⟨E.run,E.checked⟩

variable {n m k : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {q : Q} {z : Marked Q ℕ}

def output (z : Marked Q ℕ) (n m : ℕ) : Reply :=
  ((E.release.run z.1).1.1,(E.release.run z.1).1.2,endpoint (fun j => num (Names.decode n m j)) z.2)

theorem run_spec (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m) (k : ℕ) :
    let z := E.init.run (board G s)
    let u := E.visits.run (k,dimensions G.matrix s,z.1)
    let v := E.release.run u.1.1
    let b := E.service.run (k,board G s)
    b.1 = E.output u.1 n m ∧ b.2 ≤ z.2 + u.2 + v.2 + 55 := by
  let z := E.init.run (board G s)
  let u := E.visits.run (k,dimensions G.matrix s,z.1)
  have dim := dimensions_eq G.matrix s
  have inp : inputSizes ((board G s).1.1,(board G s).2.size) =
      ((2*m+n,dimensions G.matrix s),8) := by
    rw [dim,board,GMP.size_mask]
    exact inputSizes_eq n m
  have id := canonical_spec n m u.1.2
  simp only [service,run,Cost.bind,Cost.size,Cost.frame,ret,inp,output]
  exact ⟨by rw [id.1],by
    have charge := id.2
    unfold u z at charge
    omega⟩

variable {R : (E.visits.lift (Names.decode n m)).Realization
  (machine G.matrix s) (valid G.matrix s)}

structure Release (E : Engine Q X Y) (G : Instance (Fin n) (Fin m)) (s : UMP.Selection m)
    (R : (E.visits.lift (Names.decode n m)).Realization
      (machine G.matrix s) (valid G.matrix s)) (C : ℝ) : Prop where
  ok : ∀ q, R.InPhase q →
    let u := E.release.run q
    u.1.1 = board G s ∧ (∃ V, Image u.1.2 (R.view q) V) ∧ (u.2 : ℝ) ≤ C * m * W n

variable {E} {C : ℝ}

theorem Release.agrees (h : Release E G s R C) (state : R.InPhase z.1)
    (same : observeRun R z = (Reverse.execute G.matrix s (2*m+n) k).1) :
    Agrees G s k (E.output z n m) := by
  obtain ⟨keep,im,_⟩ := h.ok _ state
  refine ⟨keep,?_⟩
  rw [← same]
  refine ⟨?_,?_⟩
  · rw [observe_state]
    exact im
  · cases flag : z.2.1 <;> simp [output,observeRun,Device.decode,observe,marked,endpoint,flag]

end Engine
end GMP.Search.Calls

