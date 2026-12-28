import GMP.Queries.Bridge.Route

/-!
# Moving one slot out of the anchored graph

The same slot may be reached by multiple cuts, or it may have
left the interval already. If the slot is live in the graph,
remove its edge and immediately install the bypass. Future use
of the slot by a new arrival always goes through the bypass.
-/

namespace GMP.Queries.Bridge

open GMP.Cost GMP.Structures GMP.Structures.Mutations Keys.Index Net
open Keys (Bit)

variable {A B S Y : Type} {d c k u : ℕ} {C : Config}
  {v V : Multiset (Edge A B)} {b x : Multiset (Row A)}
  {t : Test d A B Y} {R : Account (Row A) S}
  {p : Handler (Row A) S} {rate : ℕ → ℕ} {s : Data d A B S}

def dropSlot (V : Multiset (Edge A B)) (i : ℕ) := V.filter (fun x => x.1 ≠ i)

def evacuate (d : ℕ) (t : Test d A B Y) (z : A × B) (p : Handler (Row A) S)
    (w : Data d A B S × ℕ) : Run (Data d A B S) :=
  Cost.bind (Pool.fetch (0,0,z) (w.1.1,w.2)) fun a =>
  branch (ret a.1)
    (fun _ =>
      Cost.bind (frame (store d t z p) ((w.2,a.2.2.2.1),w.1,false,w.2,a.2)) fun e =>
      pass p (e.2,true,e.1))
    (fun _ => ret w.1)

theorem evacuate_checked (a : Scalar Bit A) (e : Scalar Bit B) (w : Works (viewTest t) rate)
    (z : A × B) (hp : Checked Bit p) : Checked Bit (evacuate d t z p) := by
  certify_cost [Pool.fetch_checked (.pair .index (.pair .index (.pair a e))) (0,0,z),
    store_checked a e w z hp,pass_checked (d := d) (B := B) a hp]

theorem avoid {i : ℕ} (l : v ≤ V) (m : i ∉ v.map Prod.fst) : v ≤ dropSlot V i := by
  have e : v.filter (fun x => x.1 ≠ i) = v := Multiset.filter_eq_self.mpr
    fun a ha g => m (Multiset.mem_map.mpr ⟨a,ha,g⟩)
  exact e ▸ Multiset.filter_le_filter (fun x => x.1 ≠ i) l

theorem evacuate_spec (w : Works (viewTest t) rate) (pos : 0 < C.F) (z : A × B)
    (h : Funded p (Legal (C.capacity d)) R c) (ok : C.Good V)
    (a : Live C d t V u R s x k) (l : Legal C.M x) (i : ℕ) (hi : i < C.M) :
    let q := evacuate d t z p (s,i)
    ∃ j, Live C d t (dropSlot V i) u R q.1 x j ∧ q.2+j ≤ debit d (rate C.h) c u+1+k := by
  obtain ⟨v,b,j,sub,rfl,held,rfl⟩ := a
  have g := ok.shrink sub
  by_cases m : i ∈ v.map Prod.fst
  · obtain ⟨r,hr,rfl⟩ := Multiset.mem_map.mp m
    obtain ⟨v',rfl⟩ := Multiset.exists_cons_of_mem hr
    have nz := (Pool.split g.legal).2.1
    have keep := (Multiset.le_cons_self v' r).trans sub
    have lu := input_source l
    have eq : input (r ::ₘ v') b = input v' (thin r ::ₘ b) := by rw [input_cons,input_add]
    have ln : Legal C.M (thin r ::ₘ b) := input_source (eq ▸ l : Legal C.M (input v' (thin r ::ₘ b)))
    have hit := (held.fetch.fetch hi (0,0,z) (x := r.2)).mpr hr
    obtain ⟨k₀,between,ta⟩ := (store_spec w pos z h lu).change held g
      (ok.shrink keep) (c := (false,r)) rfl
    obtain ⟨k₁,final,tb⟩ := (pass_spec h t v').change between lu ln (c := (true,thin r)) rfl
    simp only [evacuate,Cost.bind,Pool.fetch_cost,branch,ret,hit,ite_true,frame,Nat.zero_add]
    refine ⟨k₁+(thin r ::ₘ b).card*u,⟨_,_,k₁,avoid keep nz,eq,final,rfl⟩,?_⟩
    change 6+(((store d t z p (s,false,r)).2+
      (pass p ((store d t z p (s,false,r)).1,true,thin r)).2+1)+1)+1+
      (k₁+(thin r ::ₘ b).card*u) ≤ _
    unfold debit
    rw [Multiset.card_cons,Nat.succ_mul]
    omega
  · have hit := held.fetch.absent (0,0,z) hi m
    simp only [evacuate,Cost.bind,Pool.fetch_cost,branch,ret,hit,Bool.false_eq_true,ite_false]
    exact ⟨_,⟨_,_,_,avoid sub m,rfl,held,rfl⟩,by unfold debit; omega⟩

end GMP.Queries.Bridge
