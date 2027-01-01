import FastLDMI.Global.Slate.Route

/-! # An indexed command for a positive vertex -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Slate
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : Finset V} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r w : W}
    {φ : V → K}  {u : Record U K} 
    {a : Axis U} {ω : Axis W} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} 
    {J F : Matrix U U K}  {n : ℕ}


     {B' : Finset V} {l₀ : ℤ} {j' : V} {k₀ : ℕ}
    {d : Depot.Grid V W} {t₀ : ℕ} {pool : List W} {r₀ : W → V}


structure Plan (V W K : Type) where
  n : ℕ
  scope : Finset V
  root : V
  child : V
  sizes : V → ℕ
  sheet : Sheet V (Fin n) W K

def hub (v : Axis V) (C : Finset V) (m : V → V) (h : V) :=
  (largest (collect v (sons C m)).val (size C m) m h).val

structure Prepared (v : Axis V) (γ : ℕ) (d : Depot.Grid V W) (C : Finset V)
    (h : V) (x : Bed V K) (φ : V → K) (L : ℤ) (r : Plan V W K) : Prop where
  amount : r.n = C.card
  area : r.scope = C
  name : r.root = h
  heavy : r.child = hub v C x.m h
  choices : r.sizes = size C x.m
  data : Routed γ d C h x φ L r.child r.sheet

def fin (n : ℕ) : Axis (Fin n) := .fin n ⟨0,0,0,0⟩

def fromList (v : Axis V) (ω : Axis W) (d : Depot.Grid V W)
    (C : Finset V) (h : V) (x : Bed V K) (φ : V → K) (L : ℤ)
    (l : List V) (b : Fin l.length) (sons : List V) (f : V → ℕ) (j : V) := do
  let e ← vector l
  let n ← ref l.length
  let t ← Depot.log n
  let u ← route v ω (fin l.length) d C h x φ L e b sons j t
  let _ ← ref C
  let _ ← ref h
  let _ ← ref j
  let _ ← ref f
  let _ ← ref n
  ref (Plan.mk l.length C h j f u)

theorem hub_ok (v : Axis V) (a : Surface P (inside C) x L) (h₀ : h ∈ C) :
    Spoke.Top C x.m (hub v C x.m h) :=
  largest_ok (collected ..).1.2 a h₀

theorem fromList_ok (v : Axis V) (ω : Axis W) (sw : Stock γ d)
    (br : Branch P (inside C) h q M l₀ φ x L) {z : List V}
    (ok : z.Nodup) (tz : z.toFinset = C) (i : Fin z.length) :
    (fromList v ω d C h x φ l₀ z i (collect v (sons C x.m)).val (size C x.m) (hub v C x.m h)).Ensures
      (Prepared v γ d C h x φ l₀) (102+v.len*5+ω.len*92+C.card*115) := by
  have w : z.length = C.card := by rw [← tz,List.toFinset_card_of_nodup ok]
  have y : (fin z.length).len = z.length := by rw [Axis.length_eq,Fintype.card_fin]
  unfold fromList
  apply Ensures.mono
  · apply Pulse.fixed (vector_val _) (vector_time _).le
    apply local_read
    apply Pulse.fixed (show (Depot.log z.length).val = Depot.level C from
      (Depot.log_val _).trans (congrArg (fun n : ℕ => n.log2+1) w)) (Depot.log_le _)
    apply (route_ok v ω (fin z.length) sw br (Slate.span ok tz)
      (hub_ok v br.low br.center) (collected ..).1 i).then_do
    exact fun _ p => ⟨⟨w,rfl,rfl,rfl,rfl,p⟩,le_refl 11⟩
  rw [y,w]; ring_nf;omega

theorem children_val (v : Axis V) (C : Finset V) (m : V → V) :
    (children v C m).val = (collect v (sons C m)).val := by
  have w : (Pulse.mask v fun i => do
      let c ← bit C i
      let j ← Pulse.read m i
      let t ← equal v j i
      Pulse.both c t).val = sons C m := by
    ext i;simp [mask_val,bit,Pulse.read,equal,Pulse.both_val]
  rw [children,bind_val,w]

end
end FastLDMI.Global.Slate
