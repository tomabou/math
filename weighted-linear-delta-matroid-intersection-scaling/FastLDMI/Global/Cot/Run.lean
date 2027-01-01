import FastLDMI.Global.Cot.Handle

/-! # Scalar branch used by each sweep on a leaf -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Cot
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}

open Delivery
variable {R₀ R₁ : Register V W K} {F₀ F₁ : Matrix W V K} {r₀ : W}
    {cell : Spoke.Cell V K} {gift : Gift V W K} {Z : Info V K} {buckets : Finset ℕ}
    {G : Depot.Grid V W} {pool : List W}

variable {c₀ : Settings V W}

variable {i₁ i₂ : W}

variable {phase : Bool} {s₀ : Duo K} {A₀ A₁ : Matrix W W K}


def turn (phase : Bool) (ω : Axis W) (d : Depot.Grid V W) (mate : V → V)
    (h : V) (t : Twig V K) (z : Matrix W W K × Matrix W W K) :=
  match t with
  | .pair F _ => do
    let f ← ref F
    let a ← Pulse.fst z
    let b ← Pulse.snd z
    change phase ω d mate h f a b
  | _ => ref z

def run (phase : Bool) (v : Axis V) (ω : Axis W) (d : Depot.Grid V W) (mate : V → V)
    (b : Entry V W K) (x : Physical V W K) := do
  let a ← ref b.toNode
  let h ← ref a.hub
  let t ← ref a.tree
  let n ← ref b.n
  let q ← ref a.rates
  let r ← Pulse.fst x
  let z ← Pulse.snd x
  let y ← archive phase v h q n r
  let _ ← ref t
  let u ← turn phase ω d mate h t z
  Pulse.join y u

def rate (v : Axis V) (ω : Axis W) := 300+v.len*11+ω.len*254

def Did (phase : Bool) (c₀ : Settings V W) (ω : Axis W) (P : Input V K)
    (b : Entry V W K) (R₀ : Register V W K) (F₀ : Matrix W V K)
    (R₁ : Register V W K) (F₁ : Matrix W V K) :=
  (run phase c₀.v ω c₀.d P.mate b (display P R₀ F₀)).Ensures
    (· = display P R₁ F₁) (rate c₀.v ω)

theorem point_run (phase : Bool) (e : b.tree = .point) :
    Did phase c₀ ω P b R₀ F₀
      (if phase then addCell c₀.v R₀ b.hub b.n b.rates else R₀) F₀ := by
  constructor
  · simp only [run,display,bind_val,ref_val,Pulse.fst,Pulse.snd,Pulse.join,archive_val,e,turn]
  simp only [run,display,bind_time,bind_val,ref_time,ref_val,Pulse.fst,Pulse.snd,Pulse.join,e,turn,rate]
  have := archive_time phase c₀.v b.hub b.rates b.n R₀
  omega

theorem pair_run (phase : Bool) (e : b.tree = .pair F J) :
    Did phase c₀ ω P b R₀ F₀
      (if phase then addCell c₀.v R₀ b.hub b.n b.rates else R₀)
      (if phase then rise c₀.d P b.hub F F₀ else fall c₀.d P b.hub F F₀) := by
  have u := change_ok phase ω c₀.d P b.hub F F₀
  constructor
  · simp only [run,display,bind_val,ref_val,Pulse.fst,Pulse.snd,Pulse.join,archive_val,e,turn,u.1]
  have t := u.2
  simp only [run,display,bind_time,bind_val,ref_time,ref_val,Pulse.fst,Pulse.snd,Pulse.join,e,turn,rate]
  have := archive_time phase c₀.v b.hub b.rates b.n R₀
  omega

end
end FastLDMI.Global.Cot
