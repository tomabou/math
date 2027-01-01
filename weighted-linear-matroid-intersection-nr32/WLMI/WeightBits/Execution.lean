import WLMI.WeightBits.Syntax

/-!
# Bit bounds on actual setup and execution histories

The input includes arbitrary rational matrices and an arbitrary rational
weight for each element. For every tape and all three nonfield scalar
sorts this result is conditional only on bounded literals and specified
operands of products and inverses. It does not assume correct answers to
any support query, successful termination of a trial, or bounds on its
final prices.
-/

noncomputable section
namespace WLMI.WeightBits
open Twin History

variable {x y : V} {d b k m n r : ℕ}

/-- A possibly nested component of a value, including array and stack entries. -/
inductive Inside (z : V) : V → Prop
  | here : Inside z z
  | fst {x y : V} (h : Inside z x) : Inside z (.prod x y)
  | snd {x y : V} (h : Inside z y) : Inside z (.prod x y)
  | full {x : V} (h : Inside z x) : Inside z (.full x)
  | left {x : V} (h : Inside z x) : Inside z (.left x)
  | right {x : V} (h : Inside z x) : Inside z (.right x)
  | stack {x : V} {xs : List V} (hx : x ∈ xs) (h : Inside z x) : Inside z (.stack xs)
  | array {n : ℕ} {f : Fin n → V} (i : Fin n) (h : Inside z (f i)) : Inside z (.array f)

theorem Covered.inside (hx : Covered d b x) (h : Inside y x) : Covered d b y := by
  induction h with
  | here => exact hx
  | fst _ ih => exact ih hx.fst_pair
  | snd _ ih => exact ih hx.snd_pair
  | full _ ih => cases hx with | full hx => exact ih hx
  | left _ ih => cases hx with | left hx => exact ih hx
  | right _ ih => cases hx with | right hx => exact ih hx
  | stack he _ ih => cases hx with | stack h => exact ih (h _ he)
  | array i _ ih => cases hx with | array h => exact ih (h i)

/-- The rational certificate uses reduced coordinates. -/
structure Scalars (b : ℕ) (x : V) : Prop where
  natural : ∀ {i : ℕ}, Inside (.nat i) x → i ≤ 2^b
  integer : ∀ {i : ℤ}, Inside (.int i) x → i.natAbs ≤ 2^b
  weight : ∀ {w : ℝ}, Inside (.real w) x → RealHeight w b

theorem Covered.scalars (hx : Covered d b x) (hd : 0 < d) (hb : d ≤ 2^b) :
    Scalars b x where
  natural h := (hx.inside h).natural
  integer h := (hx.inside h).integer
  weight h := (hx.inside h).real_height hd hb

namespace Execution

/-- A common denominator simultaneously for all intermediate arguments,
results and final output. The scalar bound also holds on each reduced
rational leaf independently. -/
def Bound (c : Twin.Tree) (x : V) (b : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ d ≤ 2^b ∧
    (∀ e ∈ (observe c x).events, Covered d b e.2 ∧ Covered d b (e.1.apply e.2)) ∧
    Covered d b (c.schedule x).eval.1

theorem Bound.scalars {c : Twin.Tree} (h : Bound c x b) :
    (∀ e ∈ (observe c x).events, Scalars b e.2 ∧ Scalars b (e.1.apply e.2)) ∧
    Scalars b (c.schedule x).eval.1 := by
  obtain ⟨_,hd,hb,hg,hf⟩ := h
  exact ⟨fun e he => ⟨(hg e he).1.scalars hd hb,(hg e he).2.scalars hd hb⟩,hf.scalars hd hb⟩

theorem observe_bound {c : Twin.Tree} {s : State k} (h : Within k c)
    (hx : Covered s.den s.bound x)
    (hg : ∀ e ∈ (observe c x).events, Guard k e.1 e.2) :
    Bound c x (s.bound + (c.schedule x).eval.2*(k+2)) := by
  obtain ⟨t,he,hr,ho⟩ := History.coverage (s:=s) h.conditions.1 hx (h.checked hg)
  have hb := Ext.growth he
  exact ⟨t.den,t.pos,t.small.trans (Nat.pow_le_pow_right (by decide) hb),
    fun e h => ⟨Covered.mono (hr e h).1 hb,Covered.mono (hr e h).2 hb⟩,
    Covered.mono ho hb⟩

def start (A B : Tab ℚ r n) (w : Fin n → ℚ) (D : Draw) (a : D.Space) : V :=
  .prod (Ingest.load (input A B w)).eval.1 (D.sample a).eval.1

def setupExp (p : Setup.Compiler) (r n b m : ℕ) := b + (p.run (r,n)).2*(m+2)

/-- Use the larger of the setup exponent and the body operand exponent.
One exponent for the setup covers all intermediate values, draw and tree
parameters. A shared denominator covers every executed instruction in the
body, including every finished instruction under nested time limits. -/
theorem compiler (p : Setup.Compiler) (A B : Tab ℚ r n) (w : Fin n → ℚ)
    (a : (p.run (r,n)).1.1.Space) (hr : r ≤ 2^b) (hn : n ≤ 2^b)
    (hs : SetupBits.Allowed m (SetupBits.history p (r,n)))
    (hg : ∀ e ∈ (observe (p.run (r,n)).1.2 (start A B w _ a)).events,
      Guard (max k (setupExp p r n b m)) e.1 e.2) :
    let j := setupExp p r n b m
    let l := max k j
    let z := (p.run (r,n)).1
    let x := start A B w z.1 a
    (∀ e ∈ SetupBits.history p (r,n), e.peak ≤ 2^j) ∧
    drawPeak z.1 ≤ 2^j ∧ Within j z.2 ∧
    Bound z.2 x (l + weightBits w + (z.2.schedule x).eval.2*(l+2)) := by
  obtain ⟨_,hp,hd,ht⟩ := SetupBits.compiler p hr hn hs
  let l := max k (setupExp p r n b m)
  have hw : Within l (p.run (r,n)).1.2 := ht.mono (le_max_right ..)
  exact ⟨hp,hd,ht,observe_bound (s:=initial l w) hw (loaded_good l A B w _ a) hg⟩

end Execution
end WLMI.WeightBits
