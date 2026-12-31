import Rank2.RightBasis.Scatter
import Rank2.Synth.Build
import Rank2.Static.Limit

/-! The numeric part after the reduction has one fixed input size for
the inner solver. Its shape never depends on the number of accepted rows. -/
set_option autoImplicit false
namespace Rank2.RightBasis
open Pencil Run Synth
variable {n p m d w : ℕ} {K : Type} [Field K] {g : Gauge K}
  {a : Data n p m K} {u : Book m} {full : Bool} {q : Data n p d K → Run (ℕ × Support d)}

def reply (u : Book m) (z : ℕ × Support d) : Run (ℕ × Support m) :=
  (scatter u z.2).bind fun t => .pure (z.1,t)

def finish (q : Data n p d K → Run (ℕ × Support d)) (h : K → ℕ) (a : Data n p m K) (u : Book m) :
    Run (ℕ × Support m) :=
  (pack h a u d).bind fun x => (q x).bind (reply u)

def extra (n p m d : ℕ) := packCost n p d + (2+6*m+13*d)

theorem reply_ok (u : Book m) (z : ℕ × Support d) (hu : u.count ≤ d) :
    let r := reply u z
    r.val.1 = z.1 ∧ r.work ≤ 2+6*m+13*d ∧ r.peak = 0 ∧
    Lift u.pick (z.2 ∘ Fin.castLE hu) r.val.2 := by
  obtain ⟨hw,hp,ht⟩ := scatter_ok z.2 hu
  simp only [reply,Run.bind,Run.pure,add_zero,hp,Nat.max_self]
  exact ⟨True.intro,by omega,True.intro,ht⟩

theorem finish_ok (hu : Ready a u 0) (hd : u.count ≤ d)
    (hq : Answers full (pad a u d) (q (pad a u d)) w) :
    Answers full a (finish q (height g) a u) (w+extra n p m d) := by
  let z := q (pad a u d)
  obtain ⟨he,hw,_,ht⟩ := reply_ok u z.val hd
  obtain ⟨hx,hy,_⟩ := pack_ok g a u d
  obtain ⟨hr,hc,hs⟩ := hq
  unfold Answers finish
  simp only [Run.bind_val,Run.bind_work,hx]
  have hr' : (reply u z.val).val.1 = rank a (Support.all m) :=
    he.trans (hr.trans (hu.original hd))
  refine ⟨hr',?_,fun h => ?_⟩
  · exact (Nat.add_le_add hy (Nat.add_le_add hc hw)).trans (by unfold extra;omega)
  · have hh := hu.first hd ht (hs h).2.2
    exact ⟨hh.optimal,hr'.symm ▸ hh.optimal.witness,hh⟩

theorem finish_peak (q : Data n p d K → Run (ℕ × Support d)) (g : Gauge K) (a : Data n p m K)
    (u : Book m) (hd : u.count ≤ d) :
    (finish q (height g) a u).peak ≤ 2 + (q (pad a u d)).peak := by
  obtain ⟨he,_,hb⟩ := pack_ok g a u d
  unfold finish
  simp only [Run.bind_peak,he,(reply_ok _ _ hd).2.2.1]
  exact max_le (hb.trans (Nat.le_add_right ..)) (by omega)

end Rank2.RightBasis
