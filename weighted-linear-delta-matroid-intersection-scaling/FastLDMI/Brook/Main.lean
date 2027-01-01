import FastLDMI.Brook.Bind

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Brook
open Arms Polar Gale Coast Arms.TJ Shoal Crag Reef
open Global.Finder
noncomputable section

variable {U V K : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Field K]
    {h q m : V → V} {B : Matrix V V K} {s t H δ : Finset V} {Q : V → ℤ}
    {f g x y : V → K} {A : Site V K} {p u : V} {l : List V}
    {d : Axis V} {n c k j : ℕ} {i i' : Fin n} {P R L : List (Fin n)}
    {F : TF.Book V K n} {o : TJ.Extended.Reply V K}
    {ι : U → V} {π : V → U} {price : U → ℤ} {S : Slots U}
    {k₀ p₀ i₀ : U} {x₀ : U → K}
    {e₀ : Fen.Frame δ ι π} {y₀ : ∀ i, Q (ι i) = price i}
    {b₀ : Colors B univ Q} {a₀ : Mono A.zone Q A.normal}

variable {w : Built h q B A H δ m F o c}

variable [DecidableEq K]


def empty (p : V) (K : Type) : TJ.Extended.Reply V K :=
  ⟨⟨⟨0,fun _ => ⟨[],0⟩,fun _ _ _ => False⟩,p,fun _ => none⟩,fun _ => false⟩

def compute (U : Type) (d : Axis V) (w : TJ.Extended.Solver V K) (e : w.Deterministic)
    (q : V → V) (B : Matrix V V K) (A : Site V K) (δ : Finset V) (m : V → V) := do
  let p ← Pulse.ref A.pivot
  let y ← Pulse.join δ m
  let z ← Pulse.join A y
  let t ← Pulse.join B z
  let i ← Pulse.join q t
  let o ← Pulse.call w e i (empty p K)
  let x ← Pulse.ref o.api
  let n ← Pulse.ref x.width
  install U d δ m A o n

include e₀ y₀ b₀ a₀

theorem provided (d : Axis V) (S : Slots U) (k₀ p₀ : U) (l : List V)
    {w : TJ.Extended.Solver V K} (e : TJ.Extended.Serves w k c)
    (x : Input h q B A H δ m) (j : A.zone.card ≤ 2^k) :
    Provided (Lagoon.frame S price k₀ p₀ ι π δ m h B H l) A (compute U d w e.det q B A δ m) (rate c)
      (d.len+1) (A.zone.card+1) (A.zone.card+1) := by
  obtain ⟨o,t,u,n,F,f,g⟩ := e.solve x.toInput j
  have y : Built h q B A H δ m F o c := ⟨x,f,g,u⟩
  obtain ⟨a,b⟩ := Pulse.call_under (p:=w) (x:=(q,B,A,δ,m)) (y:=o) e.det (empty A.pivot K) t
  change (Pulse.call w e.det (q,B,A,δ,m) (empty A.pivot K)).val = o at a
  simp only [Provided,compute,Pulse.bind_time,Pulse.ref_time,Pulse.bind_val,Pulse.join,
    Pulse.ref_val,a,g.size]
  refine ⟨_,y.carries (e₀:=e₀) (y₀:=y₀) (a₀:=a₀) (b₀:=b₀) d S k₀ p₀ l,?_⟩
  have j := y.install_le (U:=U) d
  have r := (y.dim d).2
  have t : c*(A.zone.card+1)^2 ≤ c*(A.zone.card+1)*(d.len+1) := by
    rw [sq,←mul_assoc];gcongr
  simp only [ledger,List.length_nil,add_zero,rate]
  ring_nf at j t b ⊢;omega


end
end FastLDMI.Brook
