import FastLDMI.Arms.DNS.Commands
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Seeding the singleton components -/

variable {G : Gauge V} {P Q : Pin V} {l r : List V}
    {p q : Option V} {T : Seg V}
variable {D : Operations V} {xs : List V} {r₀ : Pulse V}
variable {C F : Cells V} {w : List V} {E : V → Status V}
variable {A A' : Search V} {v : Status V}
namespace Search


def seed (D : Operations V) : List V → Seg V → Measured (Seg V × (V → Status V))
  | [],T => ⟨(T,fun _ => none),steps [.read,.jump,.write,.write]⟩
  | i :: l,T =>
    let a := D.seed i T
    let q := seed D l a.result.1
    ⟨(q.result.1,Function.update q.result.2 i (paint false a.result.2)),
      a.time+q.time+steps [.read,.jump,.read,.read,.jump,.read,.read,.read,.jump,
        .read,.read,.jump,.read,.write,.write,.write,.write,.write,.write,.write]⟩

structure Seeded (h : V → V) (B : Matrix V V K) (G : Gauge V) (xs : List V) (k : ℕ)
    (T : Seg V) (l : List V) (p : Measured (Seg V × (V → Status V))) : Prop where
  index : Index B xs k G.space p.result.1
  sound : ∀ i ∈ l, Sound h B G [i] (p.result.2 i) ∧ small G (p.result.2 i) ∧
    stashed G (p.result.2 i) ∧ onPath (p.result.2 i) = false
  time : p.time+reserve xs k p.result.1 ≤ reserve xs k T+4+(G.cost+20)*l.length

theorem seed_ok (w : Supplies h B G xs k D) (q : Index B xs k G.space T)
    (a : ∀ i ∈ l, i ∈ G.space) : Seeded h B G xs k T l (seed D l T) := by
  induction l generalizing T with
  | nil =>
    refine ⟨q,by simp,?_⟩
    simp only [seed,steps,List.length_cons,List.length_nil]
    omega
  | cons i l ih =>
    obtain ⟨f,g⟩ := w.seed T q i (a i List.mem_cons_self)
    have t := ih f.index (fun _ p => a _ (List.mem_cons_of_mem _ p))
    refine ⟨t.index,?_,?_⟩
    · intro j v
      by_cases y : j = i
      · subst j;simp only [seed,Function.update_self];exact g.seed
      simp only [seed,Function.update_of_ne y]
      exact t.sound j ((List.mem_cons.mp v).resolve_left y)
    have j := f.time
    have m := t.time
    simp only [seed,steps,List.length_cons,List.length_nil,Nat.mul_succ _ l.length]
    omega

def openSearch (D : Operations V) (l : List V) (T : Seg V) : Measured (Search V) :=
  let p := seed D l T
  let c := Cells.base l
  ⟨⟨p.result.1,c.result,p.result.2,l,[]⟩,
   p.time+c.time+steps [.read,.read,.jump,.read,.jump,.read,.read,.read,.read,.write,.write,
    .write,.write,.write,.write]⟩

theorem open_ok (w : Supplies h B G xs k D) (q : Index B xs k G.space T)
    (a : l.toFinset = G.space) : (openSearch D l T).result.Ok h B G xs k := by
  have h : ∀ i ∈ l, i ∈ G.space := fun _ p => a ▸ List.mem_toFinset.mpr p
  have f := seed_ok w q h
  have c := Cells.base_ground l
  rw [a] at c
  refine ⟨f.index,c,h,.nil,?_⟩
  intro i e
  have z : i ∈ l := List.mem_toFinset.mp (a.symm ▸ e.1)
  obtain ⟨b,_,_,v⟩ := f.sound i z
  constructor
  · simp only [openSearch,Cells.base_cell,if_pos z]
    exact b
  · simp [openSearch,v,touches]
  intro P _ j m
  simp only [openSearch,Cells.base_cell,if_pos z,List.mem_singleton] at m
  exact m.symm ▸ z

def allowance (G : Gauge V) (k : ℕ) := 5000*(G.cost+(k+1)*(G.cap+1))

theorem open_count (w : Supplies h B G xs k D) (q : Index B xs k G.space T)
    (a : l.toFinset = G.space) (n : l.Nodup) :
    (openSearch D l T).result.count G ≤ (2*G.cap+3)*l.length := by
  have h : ∀ i ∈ l, i ∈ G.space := fun _ p => a ▸ List.mem_toFinset.mpr p
  have f := seed_ok w q h
  have t := Finset.sum_le_sum (s := G.space) (f := fun i => weight G ((seed D l T).result.2 i))
    (g := fun _ => 2*G.cap+2)
    (fun i p => (f.sound i (List.mem_toFinset.mp (a.symm ▸ p))).2.1)
  rw [sum_const,smul_eq_mul,← a,List.toFinset_card_of_nodup n] at t
  simp only [count,openSearch]
  rw [← a]
  exact (Nat.add_le_add_left t _).trans (by apply le_of_eq;ring)

theorem open_time (w : Supplies h B G xs k D) (q : Index B xs k G.space T)
    (a : l.toFinset = G.space) (n : l.Nodup) :
    (openSearch D l T).time + (openSearch D l T).result.charge G xs k ≤
      reserve xs k T+31+allowance G k*l.length := by
  have h : ∀ i ∈ l, i ∈ G.space := fun _ p => a ▸ List.mem_toFinset.mpr p
  have f := seed_ok w q h
  have t := Finset.sum_le_sum (s := G.space) (f := fun i => price G ((seed D l T).result.2 i))
    (g := fun _ => 300*(2*G.cap+2)+(G.cost+200))
    (fun i p => (f.sound i (List.mem_toFinset.mp (a.symm ▸ p))).2.2.1)
  have z : G.space.card = l.length := a ▸ List.toFinset_card_of_nodup n
  rw [sum_const,smul_eq_mul,z] at t
  dsimp only at t
  have c := (Cells.base l).result.credit_bound G.space k
  rw [z] at c
  have b := Cells.base_time l
  have g := Nat.mul_le_mul_left (20*G.cap+12) c
  have j := f.time
  simp only [openSearch,charge,steps,List.length_cons,List.length_nil]
  have a : 26*l.length+300*l.length+l.length*(300*(2*G.cap+2)+(G.cost+200))+
      (20*G.cap+12)*(l.length*k)+(G.cost+20)*l.length ≤ allowance G k*l.length := by
    unfold allowance
    ring_nf
    omega
  omega

end Search

end FastLDMI.Arms.DNS
