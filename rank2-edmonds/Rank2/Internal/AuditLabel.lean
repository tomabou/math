import Rank2.Internal.AuditPath
import Rank2.Forest.With

/-! Passing the results of graph programs to comparison continuations.
A branch coordinate is resolved by actual index comparisons. This
version does not assume a computed array can be inspected for free. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit.Dispatch
open Internal Internal.Cut Rank2.Forest

variable {m n d w h : ℕ} {A : Wire} {K I : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {x : A K}

def lookup (p : Code A Index) (base : ℕ) : ℕ → Select A ℕ
  | 0 => Flow.label base
  | d+1 => .branch (.le (.number (base+2^d)) p)
    (lookup p (base+2^d) d) (lookup p base d)

theorem lookup_ok {p : Code A Index} {base : ℕ}
    (hp : Cost g p x n w h) (hb : base ≤ n) (hu : n < base+2^d) :
    Selects g (lookup p base d) x (fun i => i = n) (d*(w+3)) h := by
  induction d generalizing base with
  | zero =>
    rw [lookup]
    simp only [pow_zero] at hu
    exact Selects.label (by omega)
  | succ d ih =>
    rw [lookup]
    rw [pow_succ] at hu
    have hs := (Cost.number g x (base+2^d)).le hp
    have hc := (hs.flag _ decide_eq_true_iff).run
    refine (Selects.cond (v := d*(w+3)) (b := h) hc ?_ ?_).weaken ?_ (by omega)
    · exact fun e => ih e (by omega)
    · exact fun e => ih hb (by omega)
    rw [Nat.succ_mul]; omega

def clamp (o : Fin m) (n : ℕ) : Fin m := if hn : n < m then ⟨n,hn⟩ else o

def coordinate (o : Fin m) (d : ℕ) (p : Code A (AddrV m)) : Select A (Fin m) :=
  (lookup p.toNat 0 d).bind fun i => .label (clamp o i)

theorem coordinate_ok (o : Fin m) (hd : m ≤ 2^d) {p : Code A (AddrV m)}
    {i : Fin m} (hp : Cost g p x i w h) :
    Selects g (coordinate o d p) x (fun j => j = i) (d*(w+1+3)) h := by
  have hu := lt_of_lt_of_le i.isLt hd
  apply (lookup_ok hp.index (Nat.zero_le _) (by rw [zero_add]; exact hu)).map
  intro j hj
  simp [clamp,hj,i.isLt]

def vector [Fintype I] (o : Fin m) (d : ℕ) (p : Code A (Table I (AddrV m))) :
    Select A (I → Fin m) :=
  Flow.collect fun i => coordinate o d (p.atIdx i)

theorem vector_ok [Fintype I] (o : Fin m) (hd : m ≤ 2^d)
    {p : Code A (Table I (AddrV m))} {y : I → Fin m} (hp : Cost g p x y 0 0) :
    Selects g (vector o d p) x (fun z => z = y) (Fintype.card I*(d*6)) 0 := by
  have he := Selects.collect (U := fun i j => j = y i) (v := fun _ => d*6)
    (fun i => coordinate_ok o hd (hp.get i))
  simpa only [vector,Finset.sum_const,Finset.card_univ,smul_eq_mul] using
    he.change (Q := fun z => z = y) (fun _ h => funext h)

def pair (o : Fin m) (d : ℕ) (p : Code A (Grow.Pair m)) : Select A (Expose.Play.PairAt m) :=
  (coordinate o d (p.seq .fst)).bind fun i =>
    (coordinate o d (p.seq .snd)).bind fun j => .label (i,j)

theorem pair_ok (o : Fin m) (hd : m ≤ 2^d) {p : Code A (Grow.Pair m)}
    {i j : Fin m} (hp : Cost g p x (i,j) 0 0) :
    Selects g (pair o d p) x (fun y => y = (i,j)) (d*8) 0 := by
  unfold pair
  refine ((coordinate_ok o hd hp.left).bind (v := d*4) (b := 0) ?_).weaken (by omega) le_rfl
  intro u hu
  exact (coordinate_ok o hd hp.right).map (fun v hv => Prod.ext hu hv)

abbrev Result (m : ℕ) := ℕ × Fin m × Grow.Route m

def report (o : Fin m) (d : ℕ) (p : Code A (Grow.Reply m)) : Select A (Result m) :=
  (lookup (p.seq .fst) 0 d).bind fun n =>
    (coordinate o d ((p.seq .snd).seq .fst)).bind fun u =>
      (vector o d ((p.seq .snd).seq .snd)).bind fun w => .label (n,u,w)

theorem report_ok (o : Fin m) (hd : m < 2^d) {p : Code A (Grow.Reply m)}
    {v : Fin m} {r : Grow.Route m} (hn : n ≤ m)
    (hp : Cost g p x (Grow.report n v r) 0 0) :
    Selects g (report o d p) x (fun y => y = (n,v,r)) (d*7+(m+1)*(d*6)) 0 := by
  unfold report
  have ht := lookup_ok (n := n) hp.left (Nat.zero_le _) (by rw [zero_add]; exact hn.trans_lt hd)
  refine (ht.bind (v := d*4+(m+1)*(d*6)) (b := 0) ?_).weaken (by omega) le_rfl
  intro i hi
  apply (coordinate_ok o hd.le hp.right.left).bind
  intro u hu
  have hv := vector_ok o hd.le hp.right.right
  rw [Fintype.card_fin] at hv
  exact hv.map (fun s hs => Prod.ext hi (Prod.ext hu hs))

end Rank2.Audit.Dispatch
