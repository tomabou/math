import FastLDMI.TS2.Flat.Cons

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Flat

open TF Dag
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time roll_val roll_le tab_val tab_le
  test test_val test_time)
open Star (unitVec)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t u v w : Finset V}
    {d : Axis V} {f g r : V → K} {i j : V} {a b c : K} {n k l m o : ℕ}
    {X Y : Site V K} {P Q : List (Site V K)} {E : Engine V K} {F : Book V K n}

variable [DecidableEq K] {H : Fin n → List V} {Z y : List V} {R : List (List V)}

variable {L : List (Line V K)} {x : Line V K} {T : List V}

abbrev Api (V K : Type) := {E : TF.Engine V K // TF.Unique E}
variable {J : Api V K}

def prepare (d : Axis V) (h : V → V) (B : Matrix V V K) (k : ℕ) :
    Scaling.Task (Site V K) (Api V K) :=
  fun X J m => Fetch.make d h B k X J.val m

theorem prepare_single (d : Axis V) (h : V → V) (B : Matrix V V K) (k : ℕ) :
    (prepare d h B k).Deterministic := by
  intro _ _ _ _ _ a b
  obtain ⟨u,v⟩ := Fetch.stable a b
  exact ⟨Subtype.ext u,v⟩

def unused (X : Site V K) : Api V K :=
  ⟨TF.leaf X X.pivot,fun p q => ⟨p.1.trans q.1.symm,p.2.trans q.2.symm⟩⟩

def init (d : Axis V) (h : V → V) (B : Matrix V V K) (k : ℕ) (X : Site V K) :=
  Pulse.call (prepare d h B k) (prepare_single d h B k) X (unused X)

theorem init_ok (d : Axis V) (c : Clean h B X.zone) (x : X.Active h B)
    (b : Fintype.card V ≤ 2^k) :
    let J := init d h B k X
    (∃ n, ∃ F : Book V K n, F.Rule h B X ∧ TF.Good J.val.val F (TF.rate k)) ∧
      Fetch.Fast J.val.val ∧ J.time ≤ 1 + TF.prep (DNS.budget k) k*X.zone.card^2 := by
  obtain ⟨⟨E,m,r⟩,z⟩ := Fetch.builds d c x b
  obtain ⟨v,t,w,g⟩ := z E m r
  obtain ⟨a,j⟩ := Pulse.call_run (p:=prepare d h B k) (x:=X) (y:=⟨E,g⟩) (n:=m)
    (prepare_single d h B k) (unused X) r
  simp only [init,a,j]
  exact ⟨t,w,Nat.add_le_add_left v _⟩

def fetch (J : Api V K) (i : ℕ) :=
  Pulse.call (A:=ℕ) J.val.fetch J.property i []

theorem fetch_ok (g : TF.Good J.val F l) (a : Fetch.Fast J.val) (i : Fin n) :
    let v := fetch J i.val
    v.val.Nodup ∧ v.val.toFinset = F.pick i ∧ v.time ≤ 9 ∧ v.val.length ≤ n+1 := by
  obtain ⟨s,m,r⟩ := g.exists_fetch i
  obtain ⟨d,z,_⟩ := g.fetch_spec i s m r
  obtain ⟨t,y⟩ := a _ s m r
  rw [g.size] at y
  obtain ⟨w,b⟩ := Pulse.call_run (p:=J.val.fetch) (x:=i.val) (y:=s) (n:=m)
    J.property [] r
  simp only [fetch,w,b]
  exact ⟨d,z,by omega,y⟩

end Flat

end
end FastLDMI.TS2
