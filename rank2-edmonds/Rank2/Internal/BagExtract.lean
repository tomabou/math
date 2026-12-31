import Rank2.Internal.BagMachine

/-! The three root addresses direct a constant number of linear
dispatches. No other input-dependent layout is presupposed. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bag
open Set Cut Frag
variable {m n : ℕ} {D : Fin m → Fin m → Prop} {rs : Fin 3 → Fin m}
    {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {x y r zero : Fin m}

abbrev Input (m : ℕ) := Both (Edges m) (Leads m)
abbrev Task (m : ℕ) := Code (Input m) (Track m)

def branch (i : Fin 3) (p : Fin m → Task m) : Task m :=
  seek (fun j => .seq (.pair (.atIdx .snd i) (.addr j)) (Bridge.Scene.same m)) p (identity m)

theorem branch_ok {p : Fin m → Task m} {R : (Track m) K → Prop} (i : Fin 3)
    (hp : Yields g (p (rs i)) (matrix D,rs) R n 12) :
    Yields g (branch i p) (matrix D,rs) R (m*16+n) 12 := by
  have h := (Cost.snd (A := Edges m) (B := Leads m) (matrix D)
    (g := g) (h := 0) (y := rs) (fun _ => trivial)).get i
  have t := Yields.seek (q := p) (r := identity m)
    (fun j => Tests.equal h (Cost.addr g _ j)) (fun j e => e ▸ hp)
    (fun e => (e _ rfl).elim)
  rw [Fintype.card_fin] at t
  exact t

def extract (zero : Fin m) : Task m :=
  branch 0 fun x => branch 1 fun y => branch 2 fun r => .seq .fst (pack zero x y r)

def extractW (m : ℕ) := m*16+(m*16+(m*16+packW m))

theorem extract_ok (g : Gauge K) (hz : zero.val = 0) (q : Roots D (rs 0) (rs 1) (rs 2)) :
    Yields g (extract zero) (matrix D,rs) (Cluster D (rs 0) (rs 1) (rs 2)) (extractW m) 12 := by
  unfold extract extractW
  refine branch_ok 0 (branch_ok 1 (branch_ok 2 ?_))
  have h := Cost.fst (D := Leads m) (low_adj g (web q.graph)) rs
  exact (Yields.seq h (pack_ok g hz q)).weaken (by simp) (by decide)

section Bound
variable {I : Type} (s : I → ℕ)

theorem solve_cost : Growth s 2 (fun i => solveW (s i)) := by
  refine ((Growth.one s).pre (by norm_num) 1 |>.mul
    ((Growth.one s).pre (by norm_num) 1) |>.right 1600 |>.lift
    (show (1:ℝ) + 1 ≤ 2 by norm_num)).mono (fun i => ?_)
  simp only [solveW,ownerW,Queue.traceW]
  nlinarith

theorem prime_cost : Growth s 2 (fun i => primeW (s i)) := by
  have t := (solve_cost s).add (((Growth.one s).right 17 |>.plus (by norm_num) 1).lift
    (show (1:ℝ) ≤ 2 by norm_num))
  exact t.add ((t.add (t.plus (by norm_num) 2)).plus (by norm_num) 2)

theorem extract_cost : Growth s 2 (fun i => extractW (s i)) := by
  have t := solve_cost s
  have l := ((Growth.one s).right 16).lift (show (1:ℝ) ≤ 2 by norm_num)
  have u := ((Growth.one s).right 55).lift (show (1:ℝ) ≤ 2 by norm_num)
  exact l.add (l.add (l.add ((t.add (t.add t)).add u)))

end Bound
end Rank2.Internal.Bag

