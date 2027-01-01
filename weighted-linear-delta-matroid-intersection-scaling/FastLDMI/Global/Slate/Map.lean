import FastLDMI.Global.Slate.Largest

/-! # Local and ambient index tables in the branch packet -/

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


def index (v : Axis V) (a : Axis U) (e : U → V) (b : U) := do
  let x ← tab v fun _ => ref b
  let y ← tab a ref
  Spoke.scatter a e x y

theorem index_ok (v : Axis V) (a : Axis U) (t : Function.Injective e) (b : U) :
    (index v a e b).Ensures (fun ind => Function.LeftInverse ind e) (13+v.len*5+a.len*27) := by
  unfold index
  apply Ensures.mono
  · apply after_time (tab_le v (n:=1) fun _ => le_rfl)
    apply after_time (tab_le a (n:=1) fun _ => le_rfl)
    exact (Spoke.scatter_ok a t _ _).post fun _ z => z.1
  ring_nf;omega

def rim (a : Axis U) (v : Axis V) (e : U → V) (m : V → V) (j : V) := do
  let z ← Pulse.mask a fun i => do
    let t ← Pulse.read e i
    let h ← Pulse.read m t
    let x ← equal v h j
    Pulse.neg x
  collect a z

theorem rim_ok (a : Axis U) (v : Axis V) (e : U → V) (m : V → V) (j : V) :
    (rim a v e m j).Ensures (fun l => Rim l e m j) (8+a.len*46) := by
  unfold rim
  apply Ensures.mono
  · apply after_time (mask_le a (n:=15) ?_)
    · refine (collected a _).post fun l z => ⟨z.1,fun i => ?_⟩
      rw [← List.mem_toFinset,z.2]
      simp [mask_val,Pulse.neg_val,Pulse.read,equal]
    intro i
    simp only [bind_time,Pulse.read,equal,Pulse.neg,test_time,ref_time,ite_self];decide
  ring_nf;omega

def route (v : Axis V) (ω : Axis W) (a : Axis U) (d : Depot.Grid V W)
    (C : Finset V) (h : V) (x : Bed V K) (φ : V → K) (L : ℤ)
    (e : U → V) (z : U) (l : List V) (j : V) (g : ℕ) := do
  let ind ← index v a e z
  let k ← Pulse.read ind h
  let b ← Pulse.read ind j
  let m ← ref x.m
  let side ← rim a v e m j
  let p ← Depot.extract v ω d C m j g
  let u ← ref d.real
  let r ← ref d.owner
  let live ← Spoke.gather a e u
  let back ← Spoke.gather ω r ind
  let _ ← ref e
  let _ ← ref x
  let _ ← ref φ
  let _ ← ref L
  let _ ← ref l
  ref (Sheet.mk e ind k b x φ L l side p live back)

structure Routed (γ : ℕ) (d : Depot.Grid V W) (C : Finset V) (h : V)
    (x : Bed V K) (φ : V → K) (L : ℤ) (j : V) (w : Sheet V U W K) : Prop
    extends Clay.Good γ C h d.real w where
  scope : w.x = x
  fan : w.φ = φ
  len : w.len = L
  top : w.e w.b = j
  reserved : Reserved d C x.m j w.pool

theorem span (g : l.Nodup) (t : l.toFinset = C) : Span (inside C) l.get := by
  constructor
  · exact fun _ _ => (List.Nodup.get_inj_iff g).mp
  · exact fun i => by rw [← t];exact List.mem_toFinset.mpr (List.get_mem ..)
  · intro i z
    rw [← t] at z
    exact List.mem_iff_get.mp (List.mem_toFinset.mp z)

end
end FastLDMI.Global.Slate
