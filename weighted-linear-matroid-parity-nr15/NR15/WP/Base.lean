import NR15.WP.Panes

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


abbrev Result := ℕ × ℕ
abbrev Query (F : Type) := Rows × (Bool × Col F) × Bool × Col F
def initial (q : Query F) := clean (side q.1 q.2.1.1,q.2.1.2)
def other (q : Query F) := clean (side q.1 q.2.2.1,q.2.2.2)
def change (q : Query F) (j : ℕ) : Blend F :=
  (side q.1 q.2.1.1,q.2.2.2 j / q.2.1.2 j,q.2.2.2,q.2.1.2)
def solveAt (q : Query F) (i j : ℕ) : Result :=
  if i = j then (i,hi (blend (change q (i-1))))
  else if j < i then (i,j) else (j,i)
def answer (q : Query F) := solveAt q (hi (initial q)) (hi (other q))

def Result.ok (R V : Finset ℕ) (A : Columns F) (a b : Col F) (res : Result) :=
  if res.2 = 0 then ∃ t : F, b = t • a
  else Best R (Pair V A a b) {res.1-1,res.2-1}

def Starts (V : Finset ℕ) (a : Col F) := ∀ i ∈ V, a i = 0

theorem Only.start (h : Only R γ a β) (t : Starts V a) : Only (R \ V) γ a β :=
  ⟨fun i v => mem_sdiff.mpr ⟨h.1 _ v,fun y => v (t i y)⟩,fun i u => h.2 i (mem_sdiff.mp u).1⟩

theorem base {z o : Vector F} {p : Rows}
    (g : DP.Open R V A) (q : Starts V a)
    (v : Only R γ a β) (e : Only R γ b η) (w : Seen (R \ V) γ p)
    (u : Present R a) (l : Present R b) (f : Data z a) (d : Data o b)
    (r : Starts V b) (o₀ : hi z = hi o) :
    Result.ok R V A a b (hi z,hi (blend (change (p,(β,a),η,b) (hi z-1)))) := by
  let i := hi z - 1
  have ha := f.peak v.1 u
  have hb := d.peak e.1 l
  rw [← o₀] at hb
  let t := b i / a i
  have he := v.common e ha.2.1 hb.2.1
  subst η
  have m := mix (e.start r) (v.start q) w t
  let c := b - t • a

  change if hi (blend (side p β,t,b,a)) = 0 then ∃ t : F, b = t • a else
    Best R (Pair V A a b) {i,hi (blend (side p β,t,b,a))-1}
  have k := e.minus v t
  split
  next y =>
    refine ⟨t,sub_eq_zero.mp ?_⟩
    have z := (m.nonempty k.1).not.mpr (not_ne_iff.mpr y)
    funext j
    exact by_contra fun v => z ⟨j,k.1 j v,v⟩
  next y =>
    have top : Ends R a c i := by
      intro j hj r
      exact ⟨ha.2.2 j hj r,by simp [c,hb.2.2 _ hj r,ha.2.2 _ hj r]⟩
    have u : c i = 0 := by exact sub_eq_zero.mpr (div_mul_cancel₀ (b i) (show a i ≠ 0 from ha.2.1)).symm
    have p := m.peak k.1 ((m.nonempty k.1).mpr y)
    exact (top.base g.dag g.first ha.1 (fun x => ha.2.1 (q _ x)) ha.2.1 u p).unsub

theorem apart {z o : Vector F}
    (g : DP.Open R V A) (q : Starts V a)
    (v : On R a) (e : On R b) (u : Present R a) (l : Present R b)
    (f : Data z a) (d : Data o b) (h : hi o < hi z) :
    Best R (Pair V A a b) {hi z-1,hi o-1} := by
  have ha := f.peak v u
  have hb := d.peak e l
  have k : hi o-1 < hi z-1 := by have := (d.nonempty e).mp l;omega
  exact Ends.base (fun j hj lt => ⟨ha.2.2 j hj lt,hb.2.2 j hj (k.trans lt)⟩)
    g.dag g.first ha.1 (fun t => ha.2.1 (q _ t)) ha.2.1 (hb.2.2 _ ha.1 k) hb

end NR15.WP
