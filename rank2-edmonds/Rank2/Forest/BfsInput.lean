import Rank2.Forest.BfsTrees
import Rank2.Forest.Scalar

/-! Loading fixed-size old records, comparing addresses, and issuing
directed edge slots. None of these branch decisions uses a field value. -/
set_option autoImplicit false
namespace Rank2.Forest.Bfs
open Graph
variable {m d : ℕ}

namespace Device
open Code Run
variable {A B : Wire} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {x : A K} {u v : Fin m} {a b c : ℕ}
    {p q : Code A (Site m)}

def same (p q : Code A (Site m)) : Code A Flag :=
  bothTrue (.le (.toNat p) (.toNat q)) (.le (.toNat q) (.toNat p))

def apart (p q : Code A (Site m)) : Code A Flag :=
  .cond (same p q) (.flag false) (.flag true)

theorem order_ok (hp : Meets (p.run (height g) x) u a 0)
    (hq : Meets (q.run (height g) x) v b 0) :
    Meets ((Code.le (.toNat p) (.toNat q)).run (height g) x)
      (decide (u ≤ v)) (a+b+3) 0 := by
  simp only [Code.run,Run.bind,Run.step,Meets,hp.1,hq.1]
  exact ⟨rfl,by have := hp.2.1; have := hq.2.1; omega,by
    have := hp.2.2; have := hq.2.2; omega⟩

theorem same_ok (hp : Meets (p.run (height g) x) u a 0)
    (hq : Meets (q.run (height g) x) v b 0) :
    Meets ((same p q).run (height g) x) (decide (u = v)) (2*(a+b)+8) 0 := by
  have ht := bothTrue_meets (order_ok hp hq) (order_ok hq hp)
  have he : (decide (u ≤ v) && decide (v ≤ u)) = decide (u = v) := by
    exact Bool.eq_iff_iff.mpr (by simp [le_antisymm_iff])
  rw [he] at ht
  exact ht.weaken (by omega) le_rfl

theorem apart_ok (hp : Meets (p.run (height g) x) u a 0)
    (hq : Meets (q.run (height g) x) v b 0) :
    Meets ((apart p q).run (height g) x) (decide (u ≠ v)) (2*(a+b)+10) 0 := by
  unfold apart
  refine cond_meets (w' := 1) (b' := 0) (same_ok hp hq) ?_
  by_cases h : u = v <;> simp [h,Code.run,Meets,Run.step]

theorem choose_ok {t : Code A Flag} {p q : Code A B} {y z : B K} {f : Bool}
    (ht : Meets (t.run (height g) x) f a 0)
    (hp : Meets (p.run (height g) x) y b 0)
    (hq : Meets (q.run (height g) x) z c 0) :
    Meets ((Code.cond t p q).run (height g) x) (if f then y else z) (a+(1+max b c)) 0 := by
  refine cond_meets (w' := max b c) (b' := 0) ht ?_
  cases f
  · exact hq.weaken (le_max_right ..) le_rfl
  · exact hp.weaken (le_max_left ..) le_rfl

abbrev Fields (m : ℕ) :=
  Both (Both (Both Flag (Site m)) (Both (Site m) Flag))
    (Both (Both Flag Flag) (Both (Site m) (Site m)))
abbrev File (m : ℕ) := Table (Fin m) (Fields m)
abbrev Item (m : ℕ) := Both Flag (Both (Site m) (Site m))

def encode (s : Cell m) :=
  (((s.live,s.home),(s.up,s.locked)),((s.offered,s.joined),(s.a,s.b)))

def pack (s : Cell m) : Code A (Fields m) :=
  .pair (.pair (.pair (.flag s.live) (.addr s.home)) (.pair (.addr s.up) (.flag s.locked)))
    (.pair (.pair (.flag s.offered) (.flag s.joined)) (.pair (.addr s.a) (.addr s.b)))

def load (z : Sheet m) : Code A (File m) := .tab fun v => pack (z v)

def single (v : Fin m) : Code (File m) (Item m) :=
  let row : Code (File m) (Fields m) := .atIdx .arg v
  let live := ((row.seq .fst).seq .fst).seq .fst
  let home := ((row.seq .fst).seq .fst).seq .snd
  let up := ((row.seq .fst).seq .snd).seq .fst
  let ask := ((row.seq .snd).seq .fst).seq .fst
  let add := ((row.seq .snd).seq .fst).seq .snd
  let ends := (row.seq .snd).seq .snd
  .cond (same home (.addr v))
    (.pair (bothTrue add ask) ends)
    (.pair live (.pair up (.addr v)))

def reverse (m : ℕ) : Code (Item m) (Item m) :=
  .pair .fst (.pair (.seq .snd .snd) (.seq .snd .fst))

def issue (m : ℕ) : Code (File m) (Input m (m+m)) :=
  .tab fun i => match finSumFinEquiv.symm i with
    | .inl v => single v
    | .inr v => (single v).seq (reverse m)

variable (g : Gauge K) (z : Sheet m)

theorem load_ok (x : A K) :
    Meets ((load z).run (height g) x) (fun v => encode (z v)) (m*10) 0 := by
  refine (Code.tab_meets (w := 8) (b := 0) ?_).weaken (by simp) le_rfl
  intro v
  exact ⟨rfl,le_rfl,le_rfl⟩

theorem single_ok (v : Fin m) :
    Meets ((single v).run (height g) (fun i => encode (z i))) (slot z v) 23 0 := by
  let row : Code (File m) (Fields m) := .atIdx .arg v
  let x := fun i => encode (z i)
  have hh : Meets ((((row.seq .fst).seq .fst).seq .snd).run (height g) x) (z v).home 2 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have ha : Meets ((((row.seq .snd).seq .fst).seq .fst).run (height g) x) (z v).offered 2 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hj : Meets ((((row.seq .snd).seq .fst).seq .snd).run (height g) x) (z v).joined 2 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have he : Meets (((row.seq .snd).seq .snd).run (height g) x) ((z v).a,(z v).b) 2 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hv : Meets ((Code.addr (A := File m) v).run (height g) x) v 1 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hl : Meets ((((row.seq .fst).seq .fst).seq .fst).run (height g) x) (z v).live 2 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hu : Meets ((((row.seq .fst).seq .snd).seq .fst).run (height g) x) (z v).up 2 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hon := pair_meets (bothTrue_meets hj ha) he
  have hoff := pair_meets hl (pair_meets hu hv)
  have hc := choose_ok (same_ok hh hv) hon hoff
  simp only [decide_eq_true_eq] at hc
  exact hc

theorem issue_ok :
    Meets ((issue m).run (height g) (fun i => encode (z i))) (cables z) (50*m) 0 := by
  refine (Code.tab_meets (w := 23) (b := 0) ?_).weaken (by simp; omega) le_rfl
  intro i
  unfold cables
  cases he : finSumFinEquiv.symm i
  · exact single_ok g z _
  · exact seq_meets (single_ok g z _) (w' := 0) (b' := 0) ⟨rfl,le_rfl,le_rfl⟩

end Device

end Rank2.Forest.Bfs
