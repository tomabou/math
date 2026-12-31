import Rank2.Internal.AuditLabel
import Rank2.Internal.Sizing
import Rank2.Internal.Decompose
import Rank2.Forest.ExposureRulesOk

/-! Billed selections on previously queried flags. This layer explicitly
loads the logical input labels into machine tables, runs the dynamic
array algorithms, and dispatches on their results. All three phases are
included in the same resource postcondition. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit.Dispatch
open Internal Internal.Cut Rank2.Forest Expose.Play
open Internal.Bridge (frames)
open scoped Classical

variable {m : ℕ} {D : Wire} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {E : Grow.Relation m} {A X Y V : Set (Fin m)} {p : Grow.Parent m}
    {o t r : Fin m}

def depth (m : ℕ) := frames m * 2

theorem depth_ok (m : ℕ) : m < 2 ^ depth m := by
  have hu : width m < (frames m+1)*(frames m+1) := Nat.lt_succ_sqrt _
  have hd : frames m+1 ≤ 2^(frames m) := Nat.lt_two_pow_self
  rw [depth,pow_mul,sq]
  exact lt_of_le_of_lt (by unfold width; omega : m ≤ width m)
    (hu.trans_le (Nat.mul_le_mul hd hd))

def rate (m : ℕ) := 256*(1+frames m)

theorem rate_le (m : ℕ) : rate m ≤ Expose.Device.unitFee (frames m) := by
  unfold rate Expose.Device.unitFee Expose.Device.askFee Expose.Device.queryW
    Expose.Device.subW Code.matCost Book.readW
  omega

def load (D : Wire) (p : Grow.Parent m) : Code D (Track m) :=
  .tab fun i => .addr (p i)

theorem load_ok (g : Gauge K) (x : D K) (p : Grow.Parent m) :
    Cost g (load D p) x p (m*3) 0 :=
  tab_track (w := 1) (fun i => Cost.addr g x (p i))

def matrix (D : Wire) (E : Grow.Relation m) : Code D (Edges m) :=
  .tab fun i => emit D {j | E i j}

theorem matrix_ok (g : Gauge K) (x : D K) (E : Grow.Relation m) :
    Cost g (matrix D E) x (Scc.bits E) (m*(m*3+2)) 0 := by
  have hc := Cost.table (I := Fin m) (B := Cut.Mask m) (v := Scc.bits E)
    (fun i => emit_ok g x {j | E i j})
  rw [Fintype.card_fin] at hc
  exact hc

def sweep (D : Wire) (o : Fin m) (E : Grow.Relation m) (V A : Set (Fin m)) :
    Select D (Grow.Parent m) :=
  let p := Code.pair (matrix D E) (.pair (emit D V) (emit D A))
  Flow.aux (p.seq (Grow.parents o)) (vector o (depth m) .snd)

theorem sweep_ok (g : Gauge K) (x : D K) (o : Fin m) (hr : Reaches V A E) (ha : A ⊆ V) :
    Selects g (sweep D o E V A) x (Grow.Forest E A V) (m*m*rate m) 0 := by
  have hi := (matrix_ok g x E).pair ((emit_ok g x V).pair (emit_ok g x A))
  obtain ⟨p,hp,hc⟩ := Grow.parents_ok g o hr ha
  have hs := Cost.snd (A := D) x (low_track g p)
  have ht := vector_ok o (depth_ok m).le hs
  rw [Fintype.card_fin] at ht
  refine (Selects.aux (hi.seq hc).run (ht.change (Q := Grow.Forest E A V)
    fun q h => h.symm ▸ hp)).weaken ?_ le_rfl
  unfold Grow.work rate depth
  have h₁ : m ≤ m*m := Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt o.isLt)
  have h₂ := Nat.mul_le_mul_right (frames m) h₁
  nlinarith

def cut (D : Wire) (o : Fin m) (p : Grow.Parent m) (X Y : Set (Fin m)) (b : Bool) :
    Select D (PairAt m) :=
  let q := Code.pair (load D p) (.pair (emit D X) (emit D Y))
  Flow.aux (q.seq (Grow.find o b)) (pair o (depth m) .snd)

theorem cut_ok (g : Gauge K) (x : D K) (o : Fin m) {b : Bool} {u v : Fin m}
    (hd : Disjoint X Y) (he : Grow.cutEdge p X Y b u v) :
    Selects g (cut D o p X Y b) x (fun z => Grow.cutEdge p X Y b z.1 z.2)
      (m*rate m) 0 := by
  have hi := (load_ok g x p).pair ((emit_ok g x X).pair (emit_ok g x Y))
  obtain ⟨i,j,h,hc⟩ := Grow.find_ok g o hd he
  have hs := Cost.snd (A := D) (B := Grow.Pair m) (y := (i,j)) (g := g) (h := 0)
    x ⟨trivial,trivial⟩
  have ht := pair_ok o (depth_ok m).le hs
  refine (Selects.aux (hi.seq hc).run (ht.change (Q := fun z => Grow.cutEdge p X Y b z.1 z.2)
    fun q hq => hq.symm ▸ h)).weaken ?_ le_rfl
  unfold rate depth
  have hh : 0 < m := Nat.zero_lt_of_lt o.isLt
  have hh' := Nat.le_mul_of_pos_left (frames m) hh
  nlinarith

def path (D : Wire) (o : Fin m) (p : Grow.Parent m) (Y : Set (Fin m)) (t r : Fin m) :
    Select D (Result m) :=
  let q := Code.pair (load D p) (.pair (emit D Y) (.pair (.addr t) (.addr r)))
  Flow.aux (q.seq (Grow.follow m)) (report o (depth m) .snd)

theorem path_ok (g : Gauge K) (x : D K) (o : Fin m) (hp : Grow.Forest E {r} X p)
    (ht : t ∈ X) (hy : t ∈ Y) :
    Selects g (path D o p Y t r) x (fun z => z.1 ≤ m ∧ Grow.Path p Y t z.2.1 z.1 z.2.2 ∧
      (z.2.1 = r ∨ p z.2.1 ∉ Y ∧ Grow.back p z.2.1 (p z.2.1))) (m*rate m) 0 := by
  have hi := (load_ok g x p).pair ((emit_ok g x Y).pair ((Cost.addr g x t).pair (Cost.addr g x r)))
  obtain ⟨n,v,w,hn,hv,he,hc⟩ := Grow.follow_ok g hp ht hy
  have hs := Cost.snd (A := D) (B := Grow.Reply m) (y := Grow.report n v w) (g := g)
    (h := 0) x ⟨trivial,trivial,fun _ => trivial⟩
  have hu := report_ok o (depth_ok m) hn hs
  refine (Selects.aux (hi.seq hc).run (hu.change (Q := fun z =>
      z.1 ≤ m ∧ Grow.Path p Y t z.2.1 z.1 z.2.2 ∧
      (z.2.1 = r ∨ p z.2.1 ∉ Y ∧ Grow.back p z.2.1 (p z.2.1))) ?_)).weaken ?_ le_rfl
  · rintro _ rfl
    exact ⟨hn,hv,he⟩
  unfold rate depth
  have hh : 0 < m := Nat.zero_lt_of_lt o.isLt
  have hh' := Nat.le_mul_of_pos_left (frames m) hh
  nlinarith

end Rank2.Audit.Dispatch
