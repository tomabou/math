import NR15.Band.Budget

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Band


open NR53 Real NR15.Root
open OAI.LinearAlgebra.MatrixExponent.Rectangle (U benchmark)
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {N R G W i j k h L m n r a b c v w : ℕ} {g l z η x y p ε δ τ ρ : ℝ}

open Short (Sizes level)
variable {h₀ : Case R G z η}
open WP
variable {D : Root.Port.Factors F}
open Root.Port (width)
open Gate

variable {s : Setup N R G h z η δ}

abbrev Data := (ℕ × ℕ) × ℕ × ℕ
def baseData (N R G h : ℕ) : Data := ((N,R),G,h)
def aux (R G : ℕ) := if G^5 < R then G^3 else R/G+1

theorem aux_size (y : 0 < G) : 0 < aux R G ∧ aux R G ≤ R+1 := by
  rw [aux]
  split
  · next v =>
      exact ⟨pow_pos y _,(Nat.pow_le_pow_right y (by decide : 3 ≤ 5)).trans
        (v.le.trans (Nat.le_succ _))⟩
  exact ⟨Nat.succ_pos _,Nat.add_le_add_right (Nat.div_le_self _ _) _⟩

def make (x : Data × ℕ × ℕ) : Track.Kit :=
  let N := x.1.1.1
  let R := x.1.1.2
  let G := x.1.2.1
  let h := x.1.2.2
  let L := if light R G then x.2.2 else if G^3 ≤ R then x.2.1 else x.2.2
  let b := Short.slice R L
  let σ := if light R G then 0 else x.2.1
  let m := if light R G then b else R
  (spec N R L h R (Short.slice R (G * L^2)),
    Rebase.style (light R G) σ b (R,m,m),
    Alight.fees N R h R (Short.slice R G) (Short.slice R (G*L)) (Short.slice N G))

theorem make_eq (N R G h : ℕ) :
    make (baseData N R G h,roof G,roof (roof (aux R G))) = kit N R G h := by
  have e : (if light R G then roof (roof (aux R G))
      else if G^3 ≤ R then roof G else roof (roof (aux R G))) = splits R G := by
    by_cases p : G^5 < R
    · simp [light,aux,splits,p,Short.splitCount]
    simp [light,aux,splits,p,major]
  dsimp only [make,baseData];rw [e];rfl

theorem fixed_aux : Fixed F (fun x : Data => aux x.1.2 x.2.1) := by
  have t := Fixed.var (F:=F) (X:=Data)
  exact Fixed.by_test ((t.snd.fst.seq (Short.power 5)).lt t.fst.snd)
    (t.snd.fst.seq (Short.power 3)) ((t.fst.snd.quot t.snd.fst).inc (.num 1))

theorem fixed_make : Fixed F make := by
  have t := Fixed.var (F:=F) (X:=Data × ℕ × ℕ)
  have u := t.fst.fst
  have g := t.fst.snd.fst
  have v := (g.seq (Short.power 5)).lt u.snd
  have d₀ := (g.seq (Short.power 3)).leN u.snd
  have l := v.branch t.snd.snd (d₀.branch t.snd.fst t.snd.snd)
  have m := Short.fixed_slice u.snd l
  have k := v.branch m u.snd
  have w := Short.fixed_slice u.snd (g.times (l.seq (Short.power 2)))
  have p := (v.pair ((v.branch (.num 0) t.snd.fst).pair m)).pair (u.snd.pair (k.pair k))
  have a := (Short.fixed_slice u.snd g).pair (Short.fixed_slice u.snd (g.times l))
  have b := u.pair ((t.fst.snd.snd.pair u.snd).pair (a.pair (Short.fixed_slice u.fst g)))
  apply Fixed.congr ((u.pair ((l.pair t.fst.snd.snd).pair (u.snd.pair w))).pair (p.pair b))
  intro x
  simp only [make,light,decide_eq_true_eq]
  rfl


end NR15.Band
