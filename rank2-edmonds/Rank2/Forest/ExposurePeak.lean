import Rank2.Forest.ExposureWork

/-! The height bound never composes a rational growth
estimate along the search depth. All pending entries are
bounded using the absolute position and the input. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose.Device
open Internal Internal.Cut Play Polynomial
open Internal.Bridge (size frames)
open scoped Classical
variable {α : Type} {L m k w r N H h j : α → ℕ} {ε : ℝ}

def limitH (m C G h : ℕ) :=
  Bridge.Storage.stateH (size m) (C*size m) (G*(4*size m)) (absoluteH m h)

def boundH (P : ℕ[X]) (m k N H j : ℕ) :=
  let h := Book.factorH j
  max (stepH P m k N H h) (max (queryH k h) (max (alarmH k h) (max (exitH k h) h)))

theorem poly_coord (pm : Poly L m) (ph : Poly L h) :
    Poly L (fun x => absoluteH (m x) (h x)) :=
  ((((Poly.const L 12).mul pm).mul (ph.add (Poly.const L 3))).add (Poly.const L 2)).add ph

theorem poly_count (pm : Poly L m) : Poly L (fun x => count (m x)) := by
  simp only [count_eq]
  exact (((Poly.const L 19).mul pm).add (Poly.const L (Fintype.card (Pattern 6)))).mul
    (Poly.const L (Fintype.card (Slot 6)))

theorem poly_step (P : ℕ[X]) (pm : Poly L m) (pk : Poly L k) (pN : Poly L N)
    (pH : Poly L H) (ph : Poly L h) :
    Poly L (fun x => stepH P (m x) (k x) (N x) (H x) (h x)) := by
  have pf := Bridge.poly_read pk ph
  have ps := pf.staticMax sliceCap
  have pc := ps.envelope (Poly.eval P ((ph.add (poly_count pm)).add ps))
  have pa := ((ph.add ph).add (Poly.const L 3)).envelope (pf.staticMax (cap Book.oneRow))
  have pr := (ph.add (pN.product pH ph ph)).add (Poly.const L 3)
  exact (pc.envelope pa).envelope pr

theorem poly_bound (P : ℕ[X]) (pm : Poly L m) (pk : Poly L k) (pN : Poly L N)
    (pH : Poly L H) (pj : Poly L j) :
    Poly L (fun x => boundH P (m x) (k x) (N x) (H x) (j x)) := by
  have ph := pj.staticMax (cap Book.oneRow)
  have pf := Bridge.poly_read pk ph
  have pq := pf.staticMax probeCap
  have ps := ph.envelope (pf.staticMax (cap readFace))
  have pa := ps.staticMax (cap (Read.test 6))
  have pw := ps.staticMax (cap (Frag.choose 6))
  have pc := ((Poly.const L 6).mul ((pw.add (Poly.const L 12)).add (Poly.const L 3))).add
    (Poly.const L 2)
  have pe := (ph.add pc).add (Poly.const L 3)
  exact (poly_step P pm pk pN pH ph).envelope
    (pq.envelope (pa.envelope (pe.envelope ph)))

theorem bound (P : ℕ[X]) (B C G : ℕ) :
    ∃ Q : ℕ[X], ∀ m h d, max h
      (boundH P m (frames m) (size m) (B*size m) (limitH m C G h)) ≤ Q.eval (h+d+m) := by
  let L := fun t : ℕ × ℕ × ℕ => t.1+t.2.1+t.2.2
  have pm : Poly L (fun t => t.2.2) := Poly.basic (fun _ => by unfold L; omega)
  have ph : Poly L (fun t => t.1) := Poly.basic (fun _ => by unfold L; omega)
  have pw := (Poly.const L 1).add pm
  have pk := pw.mono (fun t => Bridge.frames_le t.2.2)
  have pN := (Poly.const L 4).mul pw
  have pj := Bridge.poly_state pN ((Poly.const L C).mul pN)
    ((Poly.const L G).mul ((Poly.const L 4).mul pN)) (poly_coord pm ph)
  obtain ⟨Q,hQ⟩ := ph.envelope (poly_bound P pm pk pN ((Poly.const L B).mul pN) pj)
  exact ⟨Q,fun m h d => hQ (h,d,m)⟩

end Rank2.Expose.Device

