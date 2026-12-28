import GMP.Time.Search.Snapshots

/-!
# Public methods of a sparse round program

The freeze call requires only a lower bound on the length. Its output
is the completed prefix, independently of whether a hit occurs on the
next day. The paired call records also the first accepted contact.
-/

namespace GMP.Search.Schedule

open GMP.Cost GMP.Graphic UMP UMP.HI Ordered Ordered.Input GMP.Outer

structure Methods where
  probe : Code (ℕ × Board) Packet
  next : Code Board Packet
  freeze : Code (ℕ × Board) (Board × Frozen.Archive)
  both : Code (ℕ × Board) Plant.Pair

structure Correct (p : Methods) (n m : ℕ) (G : Instance (Fin n) (Fin m)) (K : ℝ) : Prop where
  probe : ∀ k s, Short n k → Lower G.matrix s (Driver.dist k) →
    let call := p.probe.run (Driver.dist k,board G s)
    call.1.1 = board G s ∧ (call.1.2 = true ↔ Driver.Hit G.matrix k s) ∧
      (call.2 : ℝ) ≤ K * Time.search n m (Driver.dist k)
  next : ∀ s, UMP.Independent G.matrix s →
    let call := p.next.run (board G s)
    ∃ r, NextSpec G.matrix s r ∧ call.1 = response G s r ∧
      (call.2 : ℝ) ≤ K * Time.search n m (spanLength n s r)
  freeze : ∀ k s, Lower G.matrix s (Driver.dist k) →
    let call := p.freeze.run (k,board G s)
    call.1.1 = board G s ∧ (call.2 : ℝ) ≤ K * Time.search n m k ∧
      ∃ t, (Reverse.execute G.matrix s (2*m+n) k).1 = .done t ∧
        ∃ h : Frozen.Snapshot G s t k call.1.2, Change.Lineage G.matrix s t h.code ∧
          Routes.Named call.1.2.paths t
  both : ∀ k s, Lower G.matrix s (Driver.dist k) → Driver.Hit G.matrix k s →
    let call := p.both.run (k,board G s)
    (call.2 : ℝ) ≤ K * Time.search n m k ∧
      ∃ t x y, (Reverse.execute G.matrix s (2*m+n) (k+1)).1 = .hit t k x y ∧
        PairOf G s t k x y call.1

namespace Plant

variable {Z X Y : Type} (P : Plant Z X Y)

def freezeRun (z : ℕ × Board) : Run (Board × Frozen.Archive) :=
  Cost.bind (P.record (z.1,z.1,z.2)) fun a => ret (a.1,a.2.1)

theorem freezeRun_checked : Checked Bit P.freezeRun := by certify_cost [P.record_checked]

def methods : Methods where
  probe := Calls.probeCode P.engine.service
  next := Calls.nextCode P.engine.service
  freeze := ⟨P.freezeRun,P.freezeRun_checked⟩
  both := ⟨P.both,P.both_checked⟩

def Working (C : ℕ) {n m : ℕ} (G : Instance (Fin n) (Fin m)) :=
  ∀ s, UMP.Independent G.matrix s → ∃ A : Agenda P G s, A.Funded C

def coefficient (C : ℕ) : ℝ := 8 * C + 93000

end Plant

variable {n m k : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}

theorem date_of_hit (hs : Lower G.matrix s (Driver.dist k))
    (hit : Driver.Hit G.matrix k s) :
    ∃ t x y, (Reverse.execute G.matrix s (2*m+n) (k+1)).1 = .hit t k x y := by
  have has := (GMP.Search.check_spec hs).mpr hit
  unfold GMP.Search.check runUntil at has
  cases e : (Reverse.execute G.matrix s (2*m+n) (k+1)).1 with
  | done => rw [e] at has; contradiction
  | hit t j x y =>
    have lim := Nat.le_add_right (2*m) n
    have lo := hs.length _ (Reverse.project_shortest hs.feasible lim e).1
    have dist : distance s (Reverse.project s t x y) = 2*j+1 := (Reverse.hit_shape hs.feasible lim e).2
    have hi : j < k+1 := (Reverse.hit_ready hs.feasible lim e).1
    unfold Driver.dist at lo
    have : j = k := by omega
    subst j
    exact ⟨_,_,_,rfl⟩

end GMP.Search.Schedule
