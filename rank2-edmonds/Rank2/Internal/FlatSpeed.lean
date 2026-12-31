import Rank2.Internal.RectScan
import Rank2.Internal.Work

/-! Reduction to the case with a nonzero diagonal defect and with
every two-edge rectangle passing the exact transfer test. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open Forest (Tree)
open Polynomial Surface Prepared Bridge Frag Rect

variable {d m w : ℕ} {ε : ℝ} {D : Viewed d m} {P Q : ℕ[X]}

def RaggedCorrect (D : Viewed d m) (w : ℕ) (P : ℕ[X]) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ)
    (z : Fin d → K) (T : Tree (Support.all m))
    (a : Left m K) (C : Mid m K) (b : Right m K),
    Valid g h z T a C b → a = T.predicted C b → Safe T C b →
    Clean T a C b → ¬Level (normal a C b) →
    Yields g D (packet z T a C b) (goal a C b) w (P.eval (h+d+m))

def RaggedSpeed (ε : ℝ) : Prop :=
  ∃ (c : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧
    ∀ d m : ℕ, c * width m ^ 2 ≤ d → ∃ (q : Viewed d m) (w : ℕ),
      RaggedCorrect q w P ∧ (w:ℝ) ≤ D*(width m:ℝ)^(5/2+ε)

namespace Rect
open Growth

def beginScan (hd : 6 ≤ d) (D : Viewed d m) : Solver d m :=
  .keep (prep d m) (scan hd D)

def fullW (m w : ℕ) := prepW m + scanW m w
def fullH (P : ℕ[X]) (m h c d : ℕ) :=
  let r := h+c+2
  max r (scanH r (P.eval (r+d+m)))

theorem begin_ok (hd : 6 ≤ d) (hD : RaggedCorrect D w P)
    (hQ : ∀ c h, fullH P m h c d ≤ Q.eval (c+h+d+m)) :
    WitnessCorrect (beginScan hd D) (fullW m w) Q := by
  intro K _ _ g c h z T a C b hz ha hC hb he hs
  have hp := valid T hz ha hC hb
  have pr := prep_ok z T (ha.mono (by omega : h ≤ h+c+2))
    (hC.mono (by omega)) (hb.mono (by omega)) hp.wide
  have hf := scan_ok hp hd hs he (hD K g _ z T a C b hp he hs)
  obtain ⟨⟨f,v⟩,hv,he⟩ := Yields.keep pr hf
  exact ⟨f,v,hv.weaken le_rfl (hQ c h),he⟩

theorem bits (P : ℕ[X]) :
    ∃ Q : ℕ[X], ∀ m h c d, fullH P m h c d ≤ Q.eval (c+h+d+m) := by
  let L := fun a : ℕ × ℕ × ℕ × ℕ => a.1+a.2.1+a.2.2.1+a.2.2.2
  have pc : Poly L (fun a => a.1) := Poly.basic (fun _ => by unfold L; omega)
  have ph : Poly L (fun a => a.2.1) := Poly.basic (fun _ => by unfold L; omega)
  have pd : Poly L (fun a => a.2.2.1) := Poly.basic (fun _ => by unfold L; omega)
  have pm : Poly L (fun a => a.2.2.2) := Poly.basic (fun _ => by unfold L; omega)
  have p₂ := Poly.const L 2
  have pr := (ph.add pc).add p₂
  have pD := Poly.eval P ((pr.add pd).add pm)
  have pcore := (pr.staticMax (cap Tableau.inspect)).envelope (p₂.envelope pD)
  have pprod := ((Poly.const L 4).mul
    (((pr.staticMax (cap (Frag.choose 4))).add (Poly.const L 12)).add (Poly.const L 3))).add p₂
  have pp := pr.envelope ((pr.staticMax (cap (Read.test 4))).envelope (pprod.envelope pcore))
  obtain ⟨Q,hQ⟩ := pp
  exact ⟨Q,fun m h c d => hQ (c,h,d,m)⟩

theorem bounds {α : Type} {m w : α → ℕ} (hε : 0 < ε)
    (hw : Growth m (5/2+ε) w) :
    Growth m (5/2+ε) (fun a => fullW (m a) (w a)) := by
  have h : (1:ℝ) ≤ 5/2+ε := by linarith
  have hs : (0:ℝ) ≤ 5/2+ε := by linarith
  have hm := (one m).lift h
  have hp := ((area_growth m 4).lift (by linarith : (2:ℝ) ≤ 5/2+ε)).add (hm.right 8)
  have hq := ((one m).mul (one m)).lift (by linarith : (1:ℝ)+1 ≤ 5/2+ε)
  have hc := ((hq.right (checkW+2)).plus hs 1).add ((((hm.right 3).pre hs 1).add hw).pre hs 1)
  have hy := (hm.right (4*(24+Read.dataW 4 42+cap (Frag.choose 4)+32+1)+1+2)).pre hs 1
  exact hp.add ((hq.right (Read.detectW 4 42+1)).add (hy.add hc))

theorem speed (hε : 0 < ε) (hr : RaggedSpeed ε) : WitnessSpeed ε := by
  obtain ⟨c,D,P,hD,h⟩ := hr
  let α := {a : ℕ × ℕ // (a.2:ℝ) ≤ D*(width a.1:ℝ)^(5/2+ε)}
  have hw : Growth (fun a : α => a.val.1) (5/2+ε) (fun a => a.val.2) :=
    ⟨D,hD,fun a => a.property⟩
  obtain ⟨E,hE,hF⟩ := bounds hε hw
  obtain ⟨Q,hQ⟩ := bits P
  refine ⟨c+6,E,Q,hE,?_⟩
  intro d m hd
  rw [Nat.add_mul] at hd
  have hw' : 0 < width m ^ 2 := pow_pos (by unfold width; omega) _
  have hd' : 6 ≤ d := by omega
  obtain ⟨q,w,hq,he⟩ := h d m (by omega)
  exact ⟨_,_,begin_ok hd' hq (fun c h => hQ m h c d),hF ⟨(m,w),he⟩⟩

end Rect
end Rank2.Internal

