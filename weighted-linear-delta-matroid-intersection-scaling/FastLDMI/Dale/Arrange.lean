import FastLDMI.Dale.Run

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Dale
open Global.Finder Arms Polar Gale Coast Shoal Crag Reef Ford Weir Arms.TJ
noncomputable section

variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {i j y : V} {g f : V → K} {v : V} {s t a b : Finset V}
    {A X Y : Site V K} {c N k : ℕ} {p : V}
    {C : Context U V K} {P R : List (Site V K)}
    {w₀ : Axis U} {d : Axis V} {r : List V} {q : V → V} {Q : V → ℤ}

variable {x : Input C f q p r Q k}
    {y₀ : Step C.hub C.form s f A t}
    {z : Trek C.hub C.form s f (A::P) b}

variable [DecidableEq K]


def graph (d : Axis V) (C : Context U V K) (r : List V) (f : V → K) :
    Scaling.Task (List V) (List (Site V K)) :=
  fun l P n => ∃ t, Gale.Run d l r C.hub C.form univ f P t n

theorem det (d : Axis V) (C : Context U V K) (r : List V) (f : V → K) :
    (graph d C r f).Deterministic := by
  rintro _ _ _ _ _ ⟨_,u⟩ ⟨_,v⟩
  obtain ⟨i,_,j⟩ := u.same v
  exact ⟨i,j⟩

def prepare (d : Axis V) (C : Context U V K) (p : V) (r : List V) (f : V → K) := do
  let m ← Pulse.bit C.star p
  let l ← Pulse.test m (fun _ => Pulse.cons p C.arms) (fun _ => Pulse.ref [])
  Pulse.call (graph d C r f) (det d C r f) l []

theorem initCase (C : Context U V K) (p : V) :
    (Pulse.test (Pulse.bit C.star p).val (fun _ => Pulse.cons p C.arms) (fun _ => Pulse.ref [])).val =
    long C.star p C.arms := by
  simp [long,Pulse.bit,Pulse.test_val,Pulse.cons]

include x
theorem prepared (d : Axis V) :
    (prepare d C p r f).Ensures (fun P => ∃ b, Trek C.hub C.form univ f P b)
      (55020*(d.len+1)*(r.length+1)) := by
  obtain ⟨P,t,n,a⟩ := Gale.run d (long C.star p C.arms) r C.hub C.form univ f
  obtain ⟨m,u⟩ := a.correct x.setup
  obtain ⟨y,j⟩ := Pulse.call_run (p:=graph d C r f) (x:=long C.star p C.arms) (y:=P)
    (n:=n) (det d C r f) [] ⟨_,a⟩
  simp only [Pulse.Ensures,prepare,Pulse.bind_val,Pulse.bind_time,initCase,y,j]
  refine ⟨⟨_,m.trek⟩,?_⟩
  simp only [Pulse.test_time,Pulse.ref_time,Pulse.cons,Pulse.bit]
  ring_nf at u ⊢
  split <;> omega


end
end FastLDMI.Dale
