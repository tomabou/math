import FastLDMI.Cove.Shrink

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Cove
open Arms Polar Gale Coast Arms.TJ Shoal
open Dag TF Loom Basin Quay
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q m : V → V} {B : Matrix V V K} {s t u H δ : Finset V}
    {f g x y : V → K} {A Y : Site V K} {P : List (Site V K)}
    {p : V} {l r : List V} {k n a j c : ℕ} {d : Axis V}
    {N : List (Block V K)} {o : Many.Extended.Reply V K}
    {F : TF.Book V K n} {j₀ : Fin n → V}
    {M L R : List (TF.Band (Fin a) V K)} {X : TF.Band (Fin a) V K}
    {v : Fin a → V → K} {u₀ : Fin a → Finset V}
    {C : Board (Fin a) K} {T : List (Fin a × Fin a)}
    {i i' : Fin a}

variable [DecidableEq K]

variable {w : Fit h q B A p H δ m l r k c N t o F j₀ v u₀ M}

variable {ρ : Seat a → K} {ξ : Stop V n → K}

variable {Q : V → ℤ} {e : Stop V n}

variable {W : Heap a n V K} {u : Event a n V K}
    {z : Suite d h q B A p H δ m l r k c N t o F j₀ v u₀ M W}

variable {S : Finset (Seat a)} {E : List (Slot V K)}


/-- Only machines manufactured by the preceding phase are called. The
two graph side conditions are validity proofs for a stored procedure.
They are proved for every actual call and generate no branch. -/
def collect (U : List (TF.Entry V K)) : Scaling.Task (Finset (Fin a)) (List V) :=
  fun S l t => UniqueEntries U ∧ Collect S 0 U l t

theorem collect_det (U : List (TF.Entry V K)) :
    (collect (a:=a) U).Deterministic :=
  fun ⟨d,x⟩ ⟨_,y⟩ => x.same y d

def fetch (o : Many.Extended.Reply V K) : Scaling.Task ℕ (List V × V) :=
  fun i l t => o.fetch.Deterministic ∧ o.fetch i l t

theorem fetch_det (o : Many.Extended.Reply V K) : (fetch o).Deterministic :=
  fun ⟨d,x⟩ ⟨_,y⟩ => d x y

def list (U : List (TF.Entry V K)) (S : Finset (Fin a)) :=
  Pulse.call (collect U) (collect_det U) S []

def leaf (p : V) (o : Many.Extended.Reply V K) (j : Fin n) :=
  Pulse.call (fetch o) (fetch_det o) j.val ([],p)

include w
theorem list_spec (b : Virtual B (place p v) (M.map band) S E) :
    let r := list (flat N) (cut S)
    r.val.Nodup ∧ r.val.toFinset = gather (pad u₀) S ∧
    r.time ≤ (Tree.port k+100)*a^2+4 := by
  obtain ⟨U,y,z⟩ := w.links.reference
  have j := shrink b
  obtain ⟨L,s,g⟩ := y.collect j (w:=cut S) (fun _ _ => Iff.rfl)
  obtain ⟨x,r,t⟩ := y.collected j (fun _ _ => Iff.rfl) w.march g
  rw [←z.width_eq,←w.volume] at t
  obtain ⟨i,e⟩ := Pulse.call_run (p:=collect (flat N)) (x:=cut S) (y:=L)
    (n:=s) (collect_det _) [] ⟨w.links.unique,z.symm.collect g⟩
  simp only [list,i,e,r,gather_cut]
  exact ⟨x,trivial,by omega⟩

theorem leaf_spec (i : Fin n) :
    let b := leaf p o i
    b.val.1.Nodup ∧ b.val.1.toFinset = F.pick i ∧ b.val.2 = j₀ i ∧
    b.time ≤ 1+Many.bill c n l.length := by
  obtain ⟨r,⟨e,x,z⟩,d,u⟩ := w.good.fetch i
  rw [←w.toGrown.length] at z
  obtain ⟨a,b⟩ := Pulse.call_run (p:=fetch o) (x:=i.val) (y:=(r,j₀ i)) (n:=e)
    (fetch_det _) ([],p) ⟨w.good.det,x⟩
  simp only [leaf,a,b]
  exact ⟨d,u,trivial,Nat.add_le_add_left z 1⟩


end
end FastLDMI.Cove
