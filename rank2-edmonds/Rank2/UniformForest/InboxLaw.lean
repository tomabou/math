import Rank2.UniformForest.InboxPost
import Rank2.Forest.Depart
set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open Queue UniformDense
open scoped Classical

namespace Inbox
variable {D : Support m} {l : Layout Y} {o : Report Y} {r₀ : Ref Y}
    {x : Pointers Y.forest.active p} {t : Ticket o}
    {v : Vote m p}
    {n₀ : Notes m p}

open Exterior

variable {J : Journal Y} {v : Exterior.Mail m p}

def gate (D : Sheet m) (v : Exterior.Mail m p) (i : Fin m) :=
  let e := v.requests.get i
  let assigned := (v.inner.get i).isSome || e.isSome
  let routed := match e with
    | none => true
    | some t => zone D i t.i && !zone D i t.j && on D t.j
  routed && (!assigned || (D.read i).selected)

theorem assigned (h : Holds J v) (i : Y.nodes) :
    ((v.inner.get (atRoot Y i)).isSome ||
      (v.requests.get (atRoot Y i)).isSome) = true ↔ i ∈ J.processed := by
  rw [Bool.or_eq_true,Journal.processed,Finset.mem_union]
  refine or_congr ?_ ?_
  · by_cases hi : i ∈ J.inner
    · obtain ⟨u,hu,_⟩ := h.inner ⟨i,hi⟩
      exact iff_of_true (hu ▸ rfl) hi
    simp [h.free i hi,hi]
  rw [h.requests.occupies]
  constructor
  · rintro ⟨j,hj⟩
    rw [←distinct_roots Y (show atRoot Y j.val = _ from hj)]
    exact j.property
  exact fun hi => ⟨⟨i,hi⟩,rfl⟩

def proper (D : Sheet m) (i : Fin m) (e : Option (StripTest m p)) :=
  match e with
  | none => true
  | some t => zone D i t.i && !zone D i t.j && on D t.j

theorem routed (l : Layout Y) (h : Holds J v) :
    (∀ i, proper l.physical (atRoot Y i) (v.requests.get (atRoot Y i)) = true) ↔
      J.Proper := by
  have hp : ∀ i, zone l.physical (atRoot Y i) = Y.forest.set i := by
    intro i
    let r := l.ofRoot _ (l.here i)
    have hu := funext (l.contains r)
    rwa [show r.idx=i from l.taken i] at hu
  have ht (i : J.outer) :
      v.requests.get (atRoot Y i.val) = some (J.test i) := h.requests.atRoot i
  constructor
  · intro h₀ i
    have hx := h₀ i.val
    simpa [proper,ht i,hp,on,l.valid.live,and_assoc] using hx
  intro h₀ i
  by_cases hi : i ∈ J.outer
  · rw [ht ⟨i,hi⟩]
    simpa [proper,hp,on,l.valid.live,and_assoc] using h₀ ⟨i,hi⟩
  rw [h.requests.absent _ ?_]
  · rfl
  rintro ⟨j,hj⟩
  exact hi ((distinct_roots Y (show atRoot Y j.val = _ from hj)) ▸ j.property)

theorem lawful (l : Layout Y) (h : Holds J v) :
    (∀ i, gate l.physical v (atRoot Y i)=true) ↔ Law J := by
  have hc (i : Y.nodes) : gate l.physical v (atRoot Y i) = true ↔
      proper l.physical (atRoot Y i) (v.requests.get (atRoot Y i)) = true ∧
      (i ∈ J.processed → Y.forest.selected i = true) := by
    let k := atRoot Y i
    let f := (v.inner.get k).isSome || (v.requests.get k).isSome
    change (proper l.physical k (v.requests.get k) && (!f || (l.physical.read k).selected)) = true ↔ _
    rw [Bool.and_eq_true,Bool.or_eq_true, l.valid.selected,←assigned h i]
    refine and_congr Iff.rfl ?_
    change ((!f)=true ∨ _) ↔ (f = true → _)
    cases f <;> simp
  simp only [hc,forall_and]
  rw [routed l h]
  exact ⟨fun q => ⟨q.1,q.2⟩,fun q => ⟨q.proper,q.selected⟩⟩
end Inbox
end Rank2.UniformForest.Interior
