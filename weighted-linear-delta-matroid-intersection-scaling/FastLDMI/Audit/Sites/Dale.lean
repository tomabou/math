import FastLDMI.Audit.Sites.Dispatch

/-!
The sites handed to the single- or many-source methods all come from the
same Gale execution as the caller's `prepare`. The loop transports their
descriptors, while `dispatch_all` supplies the exact procedure called at
each node. The output equality includes the costs of evaluation closures.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

noncomputable section
variable {U : Type} {P : List (Label V K)}

def compileRows (d : Axis V) (B : Matrix V V K) (D : Weir.Flag V K) (G : Weir.Method U V K) :
    List (Label V K) → Pulse (Crag.Folio U V K)
  | [] => do
    let _ ← Pulse.ref false
    Weir.initial U V K
  | A::P => do
    let _ ← Pulse.ref true
    let X ← Pulse.ref A
    let _ ← Pulse.ref P
    let z ← D X.site
    let u ← G X.site z
    let v ← compileRows d B D G P
    Weir.join d z B X.site u v

theorem compile_exact (d : Axis V) (B : Matrix V V K) (D : Weir.Flag V K)
    (G : Weir.Method U V K) (P : List (Label V K)) :
    compileRows d B D G P = Weir.compile d B D G (project P) := by
  induction P with
  | nil => rfl
  | cons A P ih =>
    rw [show project (A::P) = A.site :: project P by rfl,compileRows,Weir.compile,ih]
    rfl

variable [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq K]
    {C : Crag.Context U V K} {p : V} {r xs : List V}
    {q : V → V} {Q : V → ℤ} {b : Finset V}

theorem dispatch_all (e : Named d P) (x : Dale.Input C f q p r Q k)
    (a : Gale.Trek C.hub C.form s f (project P) b) :
    ∀ X ∈ P, Dispatch d C q p r k X := by
  induction P generalizing s with
  | nil => simp
  | cons A P ih =>
    obtain ⟨u,y,t⟩ := Ford.step a
    obtain ⟨w,z⟩ := Named.cons.mp e
    exact List.forall_mem_cons.mpr ⟨dispatch w x a y,ih z t⟩

def receive (C : Crag.Context U V K) (p : V) (P : List (Label V K)) (m : ℕ) := do
  let b ← Pulse.bit C.star p
  let _ ← Pulse.test b (fun _ => Pulse.cons p C.arms) (fun _ => Pulse.ref [])
  Pulse.invoke ⟨P,m⟩

theorem dale_receipt (x : Dale.Input C f q p r Q k)
    (z : GaleRows d (Dale.long C.star p C.arms) r C.hub C.form univ f P xs m) :
    Named d P ∧ (∀ X ∈ P, Dispatch d C q p r k X) ∧
    (Dale.prepare d C p r f).val = project P ∧
    (Dale.prepare d C p r f).time = (receive C p P m).time := by
  obtain ⟨a,v,_⟩ := gale_drop z
  have e := (a.correct x.setup).1.trek
  obtain ⟨y,j⟩ := Pulse.call_run (p:=Dale.graph d C r f)
    (x:=Dale.long C.star p C.arms) (y:=project P) (n:=m)
    (Dale.det d C r f) [] ⟨_,a⟩
  refine ⟨v,dispatch_all v x e,?_⟩
  simp only [Dale.prepare,receive,Pulse.bind_val,Pulse.bind_time,Dale.initCase,y,j,Pulse.invoke,
    and_self]

theorem dale (w : Axis U) (d : Axis V) (x : Dale.Input C f q p r Q k) :
    ∃ P xs m, GaleRows d (Dale.long C.star p C.arms) r C.hub C.form univ f P xs m ∧
      Named d P ∧ (∀ X ∈ P, Dispatch d C q p r k X) ∧
      Dale.compute w d C f q p r k =
        (do let L ← receive C p P m
            compileRows d C.form (Dale.flag C.star p) (Dale.method w d C q p r k) L) := by
  obtain ⟨Y,s,m,z⟩ := Gale.run d (Dale.long C.star p C.arms) r C.hub C.form univ f
  obtain ⟨P,y,rfl,_⟩ := gale_pad z
  obtain ⟨v,e,a,t⟩ := dale_receipt x y
  refine ⟨_,_,_,y,v,e,pulse_eq ?_ ?_⟩ <;>
    simp only [Dale.compute,Dale.useAll,Pulse.bind_val,Pulse.bind_time,a,t,compile_exact] <;> rfl

end

end FastLDMI.Audit.Sites
