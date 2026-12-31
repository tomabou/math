import Rank2.OnlinePivot.Program
import Rank2.PivotLocal.Height

/-! Online local stage. Fixed plan constants depend only on the exponent
slack and the incoming gap coefficient. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
namespace Rank2.OnlinePivot
open Online PivotLocal Polynomial Large

def Ready (ε : ℝ) : Prop :=
  ∀ B, ∃ (f : Plan) (B' C a : ℕ),
    Rated f (Stage.slack (199/200) B) (Stage.slack (18/25) B') (599/200+ε) ∧
      Nonempty (BoundedExec f C a)

namespace Given

variable {Q l z d n p m B : ℕ} {R : UniformMM.Config}
  {Z : ℕ[X]} {ε : ℝ}

theorem runs (g : Given Q l R) (h : Stage.Size d n p m l)
    (hZ : ∀ b d m h, total B g.C g.G g.P d m (Scale.radius Q m) b h ≤ Z.eval (b+d+m+h)) :
    ∃ w, Stage.Achieves (g.program B d n p m)
      (Stage.slack (199/200) B m) (Stage.slack (18/25) (100*(Q+4)^288) m) w Z ∧
      (w:ℝ) ≤ cost B g.C g.D * Rates.base (Scale.radius Q m) 1198 g.δ := by
  rw [program,dite_eq_left h]
  obtain ⟨t,hw,ht⟩ := g.schedule_ok h (r:=Scale.radius Q m) rfl B
  refine ⟨38*Scale.radius Q m^905 + t,?_,ht⟩
  intro K _ _ a b h₀ y v₀ S x hy hv hx hS
  let r := Scale.radius Q m
  have hu : 4*width m ≤ r^401 :=
    (Scale.length Q m).trans (Nat.pow_le_pow_right (Scale.unit Q m) (by decide))
  have hi : Fintype.card (Fin n) ≤ r^401 := by rw [Fintype.card_fin]; exact h.1.trans hu
  have hj : Fintype.card (Fin p) ≤ r^401 := by rw [Fintype.card_fin]; exact h.2.1.trans hu
  have hm : Fintype.card (Line m) ≤ r^401 := by rw [line_size]; unfold width at hu; omega
  have hs : Stage.Close v₀ S x (B*r^398) :=
    hS.trans (Nat.add_le_add_left (Scale.input Q m B) _)
  obtain ⟨u,hu,hb,hc⟩ := search_ok (g.bank.start (Scale.big Q m)) hi hj hm hw hv hx hy hs
  have h₁ := hZ b d m 0
  rw [Nat.add_zero] at h₁
  exact ⟨u,hu.weaken le_rfl ((Nat.le_add_left ..).trans (hZ b d m h₀)),
    fun i => (hb i).trans (Nat.add_le_add_left ((Nat.le_add_right ..).trans h₁) _),
    hc.trans (Nat.add_le_add_left (Scale.target Q m) _)⟩

theorem rated (g : Given Q l R) (hε : 0 < ε) (he : g.δ=ε/2) (B : ℕ) :
    Rated (g.program B) (Stage.slack (199/200) B)
      (Stage.slack (18/25) (100*(Q+4)^288)) (599/200+ε) := by
  obtain ⟨Z,hZ⟩ := Heights.uniform B g.C g.G Q g.P
  refine ⟨l,constant B g.C Q g.D ε,Z,positive B g.C Q g.D_pos ε,?_⟩
  intro d n p m h
  obtain ⟨w,hw,ht⟩ := g.runs h hZ
  rw [he] at ht
  exact ⟨w,hw,ht.trans (time hε g.D_pos B g.C Q m)⟩

theorem realizes (g : Given Q l R) (e : OnlineLocal.Executes g.plan z) (B : ℕ) :
    Nonempty (BoundedExec (g.program B) (coefficient Q z) 676) :=
  ⟨Guard.call (P:=fun g : Given Q l R => OnlineLocal.Executes g.plan z →
      BoundedExec (g.program B) (coefficient Q z) 676)
    (fun s t => online s t B) g e⟩

end Given

theorem speed {ε : ℝ} (hε : 0 < ε)
    (core : ∀ δ : ℝ, 0 < δ → OnlineLocal.Quick δ) : Ready ε := by
  intro B
  have hδ := half_pos hε
  obtain ⟨Q,C,G,R,hb⟩ := bank hδ
  obtain ⟨f,l,D,P,z,hD,hc,⟨e⟩⟩ := core _ hδ ((Q+4)^400)
  let g : Given Q l R := ⟨C,G,ε/2,D,P,hδ,hD,hb,f,hc⟩
  exact ⟨_,_,_,_,g.rated hε rfl B,g.realizes e B⟩

end Rank2.OnlinePivot
