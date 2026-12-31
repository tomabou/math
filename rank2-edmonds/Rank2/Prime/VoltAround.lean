import Rank2.Prime.VoltQuery

/-! The additional wedges touching the new vertex are a quadratic list. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

open Rank2.Internal.Cut (AddrV SelectV Track Mask PrimeReply)
open Rank2.Internal.Star (TableW)
open Frag
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {m d h w n l N L : ℕ}
    {A B D : Wire} {x : A K} {y : B K} {W Z : Cells m K}
    {z : Fin d → K} {s : Support m} {o i j k : Fin m}
variable {T : Tariff m} {U V : Prop} {p q : Code A (PrimeReply m)} {r : PrimeReply m K}
variable {E : Supply d m} {need : Bool}
open Atomic
namespace Scan
open Numeric
variable {a b t : K} {u v : Fin m}
variable {p q τ σ : Fin m → Fin m}
variable {μ : Fin m → ℕ}
namespace Voltage
open Two
variable {f r : Fin m → K} {c : K}
variable {S : Set (Fin m)}
open scoped Classical


abbrev Pair (m : ℕ) := Fin m × Fin m

def wedgeF (i j k : Fin m) : Code (Source d m) Flag :=
  Atomic.bad (row d m) (.addr i) (.addr j) (.addr k) .unit

theorem wedge_ok (hr : Ready g h z W) (p q : Fin m → Fin m) (i j k : Fin m) :
    Tests g (wedgeF i j k) ((z,W),p,q) (Rule.unit.Bad W i j k) 4096 (roof 4096 h) := by
  apply Atomic.test (refs_low hr p q)
  · simp only [wedgeF,row,ne,Atomic.bad,both,opposite,Atomic.far,Atomic.edge,firstF,getP,getH,getR,
      box,Bridge.Scene.same,Code.get,Code.atIdx,Code.add,Code.mul,Code.sub,cap]; decide
  exact bad_iff ..

def wedges (o : Fin m) (a b c : Pair m → Fin m) : TestRefs d m :=
  Frag.seek (fun t => wedgeF (a t) (b t) (c t))
    (fun t => triple (a t) (b t) (c t)) (pass o)

def valid (W : Cells m K) (a b c : Pair m → Fin m) :=
  ∀ t, ¬ Rule.unit.Bad W (a t) (b t) (c t)

theorem wedges_ok (hr : Ready g h z W) (hw : Standard W) (hf : Full W)
    (a b c : Pair m → Fin m) :
    Executes T g h 2 (wedges o a b c) ((z,W),p,q) (Check W 5 (valid W a b c)) := by
  apply Executes.find (n := 1) (P := fun t => Rule.unit.Bad W (a t) (b t) (c t))
    (fun t => wedge_ok hr p q (a t) (b t) (c t)) (by decide) (count_two m)
  · rintro t ⟨hn,_,_,hh⟩
    exact three _ _ _ (by decide) (fun _ hm hi hj hk =>
      hh ((hm.silent hw).first_zero hi hj hk (hf.lock hw hn)))
  exact fun hh => accept _ hh

def around (o u : Fin m) : TestRefs d m :=
  chain (wedges o (fun _ => u) Prod.fst Prod.snd)
    (chain (wedges o Prod.fst (fun _ => u) Prod.snd)
      (wedges o Prod.fst Prod.snd (fun _ => u)))

theorem around_ok (hr : Ready g h z W) (hw : Standard W) (hf : Full W)
    (he : WedgesOn W S) (o u : Fin m) :
    Executes T g h 8 (around o u) ((z,W),p,q)
      (Check W 5 (WedgesOn W (fun j => j = u ∨ S j))) := by
  apply then_check (L:=5) (wedges_ok hr hw hf (fun _ => u) Prod.fst Prod.snd)
  intro h₁
  apply then_check (L:=2) (wedges_ok hr hw hf Prod.fst (fun _ => u) Prod.snd)
  intro h₂
  apply (wedges_ok hr hw hf Prod.fst Prod.snd (fun _ => u)).imp
  intro _ hh
  apply hh.imp
  intro h₃ i j k hi hj hk hn e g
  by_contra h
  rcases hi with rfl|hi
  · exact h₁ (j,k) ⟨hn,e,g,h⟩
  rcases hj with rfl|hj
  · exact h₂ (i,k) ⟨hn,e,g,h⟩
  rcases hk with rfl|hk
  · exact h₃ (i,j) ⟨hn,e,g,h⟩
  exact h (he hi hj hk hn e g)

end Voltage

end Scan

end Rank2.Prime
