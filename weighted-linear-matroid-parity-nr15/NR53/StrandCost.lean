import NR53.Strand
import NR53.TapeCost

/-! A lower label appends two identifiers. For an upper label each
surviving real endpoint is read and written just once. -/
set_option autoImplicit false
namespace NR53.Ordinary.HI
open UMP.HI UMP.HI.Config
variable {V F : Type} {c : Config V} {s : UMP.HI.State V F}
  {x y z : V} {d : Step2 V} {p q : List V}

variable [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

theorem fixed_joinEnd {X : Type} {a : X → Strand} {b g : X → ℕ}
    (u : Fixed F a) (v : Fixed F b) (w : Fixed F g) :
    Fixed F fun x => joinEnd (a x) (b x) (g x) :=
  u.fst.pair (Tape.fixed_push (Tape.fixed_push u.snd v) w)

theorem paid_bend (o a b : I → Strand) (h : Budget T)
    (le : ∀ i, ((bend (o i) (a i) (b i)).2.1 : ℝ) ≤ T i) :
    Paid F (fun i => (o i,a i,b i)) (fun i => bend (o i) (a i) (b i)) T := by
  have v := Paid.input (F := F) (a := fun i => (o i,a i,b i)) (T := T)
  exact v.fst.fst.pair ((v.fst.snd.pair (v.snd.fst.snd.pair v.snd.snd.snd.fst)).seq
    (Tape.paid_glue _ h le))

end NR53.Ordinary.HI
