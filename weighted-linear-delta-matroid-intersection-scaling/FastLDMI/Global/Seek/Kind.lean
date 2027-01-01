import FastLDMI.Global.Seek.Fork

/-! # The tag check and its local recurrence -/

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


inductive Form (v : Axis V) (γ : ℕ) (d : Depot.Grid V W) (Q : Input V K) :
    Entry V W K → Prop
  | point {C h q} : Form v γ d Q (Manual.leaf W C h q .point)
  | pair {C : Finset V} {h q F J} (n : C.card = 2) : Form v γ d Q (Manual.leaf W C h q (.pair F J))
  | fork {u C h q l φ x a p M} (w : Prepared v γ d C h x φ l p)
      (y : Surface Q (inside C) x M) :
      Form v γ d Q (Manual.parent u C h q (.fork l φ x a) p)

def tag (v : Axis V) (D : Finset V) (keep : Mask V)
    (C : Finset V) (o : Option (Plan V W K)) (t t' : Twig V K)
    (driver : Plan V W K → ℤ → (V → K) → Bed V K → Pulse Bool := forks v D keep) :=
  match t,t',o with
  | .point,.point,_ => ref true
  | .pair F _,.pair G _,_ => do
    let A ← ref F
    let B ← ref G
    pair v C A B
  | .fork l φ x _,.fork ..,some p => do
    let a ← ref l
    let f ← ref φ
    let t ← ref x
    let p ← ref p
    driver p a f t
  | _,_,_ => ref false

def mass (b : Entry V W K) :=
  match b.run with
  | none => 0
  | some p => p.n*p.sheet.side.length

theorem tag_time (D : Finset V) (keep : Mask V) (t : Twig V K) (a₀ : Form v γ d Q b) :
    (tag v D keep b.scope b.run t b.tree).time ≤ 170+112*v.len+166*mass b := by
  cases a₀ with
  | point =>
    cases t <;> simp only [mass,Manual.leaf,tag,ref_time] <;> omega
  | @pair C h q F J n =>
    cases t with
    | point | fork => simp only [mass,Manual.leaf,tag,ref_time];omega
    | pair X Y =>
      have := pair_time v X F n
      simp only [tag,Manual.leaf,mass,bind_time,ref_time,ref_val];omega
  | @fork u C h q l φ x a p M w y =>
    cases t with
    | point | pair => simp only [mass,Manual.parent,tag,ref_time]; omega
    | fork r ψ z g =>
      have b := nodes (keep:=keep) (x:=z) (φ:=ψ) (l:=r) (D:=D) w
      have c : 0 < C.card := card_pos.mpr ⟨_,(mem_sons.mp w.best.1).1⟩
      simp only [mass,Manual.parent,tag,bind_time,ref_time,ref_val,w.width,w.amount]
      nlinarith only [b,Nat.mul_le_mul_right (C.card-(part C x.m p.child).card) c,
        Nat.zero_le (C.card-(part C x.m p.child).card)]

theorem live_surface (z : Live P ⟨C,h,q,.fork l φ x a⟩) :
    ∃ L, Surface P (inside C) x L := by
  obtain ⟨M,z⟩ := z
  change Real P _ _ _ _ (.fork l φ x a) at z
  cases z with | fork f => exact ⟨_,f.low⟩

end
end FastLDMI.Global.Seek
