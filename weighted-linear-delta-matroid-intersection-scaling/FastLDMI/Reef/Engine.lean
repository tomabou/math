import FastLDMI.Reef.Recover

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Reef
open Arms Dag TJ TJ.Cull Wave
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {ρ η τ : I → K} {i j k p : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {o : Order I} {n : ℕ}

variable {b : Bool} {x : Column I K} {c : K}

variable {s z : State I} {y : Bool} {v : Reply I K}

variable [DecidableEq K]
open Dag.Scalar

variable {E : Type} {l t : List E} {d : E → Column I K} {f : E → Bool}
    {r : Note I K} {w u : List (E × Note I K)} {e : E}
    {m a a' : ℕ} {s' z' : State I}

variable {a₀ : Cell E I K} {X Y : E → K} {q₀ : Label I K} {t₀ : Finset I}

variable {D F : Footer I K}


def init (k : I) (U : Finset I) : State I := ⟨univ.erase k,id,U⟩

def beginAt (o : Order I) (k : I) (U : Finset I) : Pulse (State I) := do
  let l ← bits o k univ false
  let q ← Pulse.tab o.axis (fun i => Pulse.ref i)
  let u ← Pulse.join q U
  Pulse.ref ⟨l,u.1,u.2⟩

theorem begin_spec (o : Order I) (k : I) (U : Finset I) :
    (beginAt o k U).val = init k U ∧ (beginAt o k U).time ≤ 50*(Fintype.card I+1) := by
  have a := (bits_spec o k univ false).2
  have b := Pulse.tab_le o.axis (p := fun i => Pulse.ref i) (n:=1) (fun _ => le_rfl)
  rw [Axis.length_eq] at b
  simp only [beginAt,Pulse.bind_val,Pulse.bind_time,unplug,Pulse.ref_time,Pulse.ref_val,Pulse.join]
  exact ⟨rfl,by omega⟩

abbrev Package (E I K : Type) := List (E × Note I K) × Footer I K
abbrev Data (E I K : Type) := Board I K × Finset I × I × I × Finset I ×
  (E → Column I K) × (E → Bool) × List E × List (I × I)

def engine (o : Order I) : Scaling.Task (Data E I K) (Package E I K)
  | (C,A,p,k,U,d,f,l,T), ⟨w,D⟩, n =>
    ∃ z a b, Walk o C A p k d f (beginAt o k U).val l w z a ∧ Finish o C A z T D b ∧
      n = (beginAt o k U).time + a + b + overhead

theorem engine_det (o : Order I) :
    (engine (E := E) (K := K) o).Deterministic := by
  rintro ⟨C,A,p,k,U,d,f,l,T⟩ ⟨w,D⟩ ⟨w',D'⟩ n m
    ⟨_,_,_,a,b,rfl⟩ ⟨_,_,_,a',b',rfl⟩
  obtain ⟨rfl,rfl,rfl⟩ := a.same a'
  obtain ⟨rfl,rfl⟩ := b.same b'
  exact ⟨rfl,rfl⟩

def compile (o : Order I) (x : Data E I K) :=
  Pulse.call (engine o) (engine_det o) x ([],⟨[],[]⟩)

theorem compile_ok (o : Order I) (b : Dock C A p k) (h : U ⊆ univ.erase k)
    (j : ∀ e ∈ l, New A k (d e) (lit (d e))) (f : E → Bool) (g : l.Nodup)
    (v : T.length ≤ Fintype.card I) :
    let x := compile o (C,A,p,k,U,d,f,l,T)
    x.val.1.map Prod.fst = l ∧ Group C A p k (init k U) d f x.val.1 T x.val.2 ∧
      x.time ≤ 60000000*(Fintype.card I+1)*(Fintype.card I+1+l.length) := by
  obtain ⟨e,t⟩ := begin_spec o k U
  obtain ⟨w,z,a,n,x,u,p₁,q⟩ := execute o b (Wave.Valid.first b h) j f
  obtain ⟨D,m,y,r,j⟩ := finish o p₁.valid.2 v
  have m₁ : engine o (C,A,p,k,U,d,f,l,T) (w,D) ((beginAt o k U).time+a+m+overhead) :=
    ⟨_,_,_,by rw [e];exact x,y,rfl⟩
  obtain ⟨a',t'⟩ := Pulse.call_run (p := engine o) (x := (C,A,p,k,U,d,f,l,T))
    (engine_det o) ([],⟨[],[]⟩) m₁
  simp only [compile,a',t']
  refine ⟨u,⟨⟨_,_,p₁,r⟩,by rw [u];exact g,v⟩,?_⟩
  have v₁ := p₁.bound.1
  have r₁ : w.length = l.length := by rw [←u,List.length_map]
  rw [r₁] at v₁
  have y₁ := q.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.add_le_add_right v₁ l.length) 1))
  simp only [overhead,steps,List.length_cons,List.length_nil,cost] at y₁ ⊢
  ring_nf at y₁ j ⊢;omega


end
end FastLDMI.Reef
