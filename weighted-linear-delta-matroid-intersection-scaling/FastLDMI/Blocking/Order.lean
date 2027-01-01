import FastLDMI.Blocking.Lift

/-!
A bottom-up sequence of shell contractions. Only the representative of a
contracted shell remains in the support. The new matching terms still
cross every unprocessed shell once.
-/

namespace FastLDMI.Blocking
open LDMI Finset
noncomputable section

abbrev Shell (V : Type) := Finset V × V

variable {V K : Type} [DecidableEq V] [Field K]
  {S C D : Finset V} {r : V} {A : Mat V K}

def replaceBlock (S C : Finset V) (r : V) := insert r (S \ C)

def later (C D : Finset V) := C ⊆ D ∨ Disjoint C D

structure Single (A : Mat V K) (S C : Finset V) : Prop where
  odd : (S ∩ C).card % 2 = 1
  once : ∀ m, Match (Edge A) S m → (ports (S ∩ C) m).card = 1

theorem parts (S C : Finset V) : (S ∩ C) ∪ (S \ C) = S := by ext; grind
theorem separated (S C : Finset V) : Disjoint (S ∩ C) (S \ C) := by
  rw [disjoint_left]
  grind

theorem later.parity (hd : later C D) (hr : r ∈ C)
    (hc : (S ∩ C).card % 2 = 1) :
    (replaceBlock S C r ∩ D).card % 2 = (S ∩ D).card % 2 := by
  rcases hd with includeC|miss
  · have eq : S ∩ D = (S ∩ C) ∪ ((S \ C) ∩ D) := by ext; grind
    have after : replaceBlock S C r ∩ D = insert r ((S \ C) ∩ D) := by
      ext; unfold replaceBlock; grind
    have dis : Disjoint (S ∩ C) ((S \ C) ∩ D) := (separated S C).mono_right inter_subset_left
    rw [after,eq,card_union_of_disjoint dis,card_insert_of_notMem (by grind)]
    omega
  · have eq : replaceBlock S C r ∩ D = S ∩ D := by ext; unfold replaceBlock; grind
    rw [eq]

variable [Fintype V]

theorem Single.reg (h : Single A S C) (a : Alt A) (hr : r ∈ C) :
    Reg A S ↔ Reg (contract A (S ∩ C) r) (replaceBlock S C r) := by
  have p : ∀ m, Match (Edge A) (S ∩ C ∪ S \ C) m → (ports (S ∩ C) m).card = 1 := by
    rw [parts]; exact h.once
  have e := contract_reg a (separated S C) h.odd (show r ∉ S \ C by simp [hr]) p
  rw [parts] at e
  exact e

theorem Single.shrink (h : Single A S C) (a : Alt A) (hr : r ∈ C)
    (hd : later C D) (u : Single A S D) :
    Single (contract A (S ∩ C) r) (replaceBlock S C r) D where
  odd := (hd.parity hr h.odd).trans u.odd
  once m hm := by
    have out : r ∉ S \ C := by simp [hr]
    obtain ⟨n,x,hn,link⟩ := lift_matching a (separated S C) out hm
    have side (i : V) (hi : i ∈ S ∩ C) : i ∈ D ↔ r ∈ D := by
      rcases hd with incl|miss <;> grind
    have eq := link.count (separated S C) out hm.toPaired hn.toPaired side
    rw [parts] at hn eq
    exact eq.symm.trans (u.once n hn)

structure Ordered (L : List (Shell V)) : Prop where
  inside : ∀ e ∈ L, e.2 ∈ e.1
  post : L.Pairwise (fun e f => later e.1 f.1)

def shrinkAll : List (Shell V) → Mat V K → Finset V → Mat V K × Finset V
  | [],A,S => (A,S)
  | e::L,A,S => shrinkAll L (contract A (S ∩ e.1) e.2) (replaceBlock S e.1 e.2)

theorem shrink_correct {L : List (Shell V)} (o : Ordered L) (a : Alt A)
    (h : ∀ e ∈ L, Single A S e.1) :
    Alt (shrinkAll L A S).1 ∧ (Reg A S ↔ Reg (shrinkAll L A S).1 (shrinkAll L A S).2) := by
  induction L generalizing A S with
  | nil => exact ⟨a,Iff.rfl⟩
  | cons e L ih =>
    obtain ⟨inS,ord⟩ := o
    rw [List.forall_mem_cons] at h inS
    rw [List.pairwise_cons] at ord
    obtain ⟨b,reg⟩ := ih ⟨inS.2,ord.2⟩ (contract_alt a (S ∩ e.1) e.2)
      (fun f hf => h.1.shrink a inS.1 (ord.1 f hf) (h.2 f hf))
    exact ⟨b,(h.1.reg a inS.1).trans reg⟩

end
end FastLDMI.Blocking
