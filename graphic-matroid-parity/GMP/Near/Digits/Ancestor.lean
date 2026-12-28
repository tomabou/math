import GMP.Near.Route.Fixed

/-!
# Reaching an arbitrary virtual depth in a fixed number of operations

There are 37 base-D digits. A zero digit simply leaves the current
slot unchanged. Positive digits use the jump table, whose entries
exist at every starting vertex, including unaligned ones.
-/

namespace GMP.Near.Digits

open GMP.Cluster GMP.Near.Sample GMP.Near.Virtual GMP.Near.Jump GMP.Near.Fixed GMP.Near.Route

abbrev Command := Frame × ℕ × ℕ

def instruction (prev : Command → ℕ) (k : ℕ) (y : Command) :=
  let x := y.1
  let v := prev y
  let d := y.2.2 / powerKey (x.D,k) % x.D
  if d = 0 then v else x.ancestor v k d

def go : ℕ → Command → ℕ
  | 0 => fun y => y.2.1
  | k+1 => instruction (go k) k

def seek (y : Command) :=
  let distance := y.1.dep y.2.1 - y.2.2
  go 37 (y.1,y.2.1,distance)

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

def instructionFormula {prev : Command → ℕ} (p : Formula F prev) (k : ℕ) :
    Formula F (instruction prev k) := by fixed_formula [p,powerFormula (F := F)]

def goFormula : (k : ℕ) → Formula F (go k)
  | 0 => Formula.pure .index (.fst (.snd .arg))
  | k+1 => instructionFormula (goFormula k) k

def seekFormula : Formula F seek := by fixed_formula [goFormula (F := F) 37]

end Syntax

variable {x : Frame} {R K k u v w h d : ℕ}

theorem go_spec (a : Route.Ready x R K) (hv : Live x.a v) (dist : ℕ) (hk : k ≤ 37) :
    AtDepth x.s x.a x.z v (x.dep v-dist%x.D^k) (go k (x,v,dist)) := by
  induction k with
  | zero =>
    rw [pow_zero,Nat.mod_one,Nat.sub_zero]
    exact AtDepth.self _ _ hv
  | succ k ih =>
    have prev := ih (Nat.le_of_succ_le hk)
    let w := go k (x,v,dist)
    let d := dist/x.D^k%x.D
    have level : x.dep w = x.dep v-dist%x.D^k := prev.level
    have bound : k ≤ 36 := by omega
    have change : go (k+1) (x,v,dist) = if d = 0 then w else x.ancestor w k d := by
      simp only [go,instruction,powerKey,ite_eq_left bound,w,d]
    have total : dist%x.D^(k+1) = dist%x.D^k+d*x.D^k := by
      rw [pow_succ,Nat.mod_mul,Nat.mul_comm (x.D^k)]
    rw [change,total,← Nat.sub_sub,← level]
    by_cases zero : d = 0
    · rw [ite_eq_left zero,zero,Nat.zero_mul,Nat.sub_zero]
      exact ⟨prev.live,prev.above,rfl⟩
    rw [ite_eq_right zero]
    exact prev.trans (a.earlier prev.live bound (Nat.mod_lt _ a.jumps.positive).le
      (Nat.pos_of_ne_zero zero))

theorem seek_spec (a : Route.Ready x R K) (fit : x.H ≤ x.D^36) (hv : Live x.a v)
    (le : h ≤ x.dep v) : AtDepth x.s x.a x.z v h (seek (x,v,h)) := by
  have lim : x.dep v-h < x.D^37 :=
    ((Nat.sub_le _ _).trans ((a.height hv).trans fit)).trans_lt
      (Nat.pow_lt_pow_right a.base (by decide : 36 < 37))
  have out := go_spec a hv (x.dep v-h) (le_refl 37)
  rw [Nat.mod_eq_of_lt lim,Nat.sub_sub_self le] at out
  exact out

theorem line (a : Route.Ready x R K) (hv : Live x.a v) (hu : Live x.a u) (hw : Live x.a w)
    (l : Above x.s x.a u v) (r : Above x.s x.a w v) (le : x.dep u ≤ x.dep w) :
    Above x.s x.a u w := by
  have own := a.tree.reg.tree.start (a.tree.reg.valid hv).2
  have same := l.1.trans r.1.symm
  rcases a.tree.reg.tree.comparable (a.tree.reg.valid hu).2 (a.tree.reg.valid hw).2
      (l.2.owns own) (r.2.owns own) with left|right
  · exact ⟨same,left⟩
  have eq := a.tree.eq_depth hw hu ⟨same.symm,right⟩ le
  subst w
  exact Above.refl ..

end GMP.Near.Digits
