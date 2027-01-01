import FastLDMI.Global.Seek.Guard

/-! # The comparison for a stored positive packet -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Seek
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K} {f : V → ℕ}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}


def forks (v : Axis V) (D : Finset V) (keep : Mask V) (p : Plan V W K)
    (l : ℤ) (φ : V → K) (x : Bed V K) := do
  let C ← ref p.scope
  let s ← ref p.sheet
  let y ← ref s.x
  let t ← ref s.len
  let ψ ← ref s.φ
  let m ← ref x.m
  let n ← ref y.m
  let u ← ref x.q
  let w ← ref y.q
  let i ← intEq t l
  let r ← common v D C C u w
  let z ← names v C m n φ ψ
  let a ← links p x
  let b ← done p keep
  let e ← Pulse.both i r
  let f ← Pulse.both z a
  let g ← Pulse.both e f
  Pulse.both g b

theorem forks_val (b : Prepared v γ d C h y ψ l' p) (m : Still D C q r)
    (old : Surface P (inside C) x L) (new : Surface Q (inside C) y M) :
    (forks v D keep p l φ x).val ↔
      l' = l ∧ Quiet.Mirror (inside C) h h φ ψ x y ∧ Ready C y.m keep := by
  simp only [forks,bind_val,ref_val,Pulse.both_val,common_val,names_val,done_val b,
    intEq,decide_eq_true_eq,b.area,b.data.scope,b.data.fan,b.data.len]
  constructor
  · rintro ⟨⟨⟨u,_,f⟩,⟨z,w⟩,l⟩,k⟩
    exact ⟨u,⟨rfl,z,f.rates,w,(links_val b old new z).mp l⟩,k⟩
  rintro ⟨u,f,k⟩
  exact ⟨⟨⟨u,trivial,⟨m.clean,f.quoted⟩⟩,⟨f.parts,f.row⟩,
      (links_val b old new f.parts).mpr f.contacts⟩,k⟩

theorem nodes (b : Prepared v γ d C h y ψ l' p) :
    (forks v D keep p l φ x).time ≤
      80+v.len*112+(C.card-(part C y.m p.child).card)*(12+C.card*154) := by
  have t := done_time (keep:=keep) b
  have y := links_time p x
  rw [b.width,b.amount] at y
  have z := names_time v p.scope x.m p.sheet.x.m φ p.sheet.φ
  have j := common_time v D p.scope p.scope x.q p.sheet.x.q
  simp only [forks,bind_time,bind_val,ref_time,ref_val,Pulse.both,intEq,test_time,ite_self]
  omega

end
end FastLDMI.Global.Seek
