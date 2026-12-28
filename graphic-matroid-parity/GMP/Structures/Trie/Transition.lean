import GMP.Structures.Trie.Path

/-!
# Traversal contracts and a charged single-bit transition

On an insertion a previously absent path is materialized. In lookup
mode the array is unchanged, including when traversal reaches null.
-/

namespace GMP.Structures.Trie

open GMP.Cost

abbrev Position := ℕ × Storage
abbrev Hop := (Bool × ℕ × ℕ) × Storage

def jump (x : Hop) : Run Position :=
  Cost.bind (Cost.mul 2 x.1.2.1) fun w =>
  Cost.bind (Cost.add w x.1.2.2) fun i =>
  Cost.bind (Cost.read x.2.2 i 0) fun dst =>
  Cost.bind (Cost.eq dst 0) fun empty =>
  branch (Cost.conj x.1.1 empty)
    (fun _ =>
      Cost.bind (Cost.add x.2.1 1) fun n =>
      let v := edit ((n,n),x.2.2) i n
      ((v.1.1.1,v.1.1.2,v.1.2),v.2))
    (fun _ => ret (dst,x.2))

theorem jump_checked {F : Type} [Field F] [DecidableEq F] :
    Checked F jump := by certify_cost

variable {s t : Storage} {cap i b : ℕ} {add : Bool}

theorem jump_eq (s : Storage) (i b : ℕ) (add : Bool) :
    jump ((add,i,b),s) =
      if add = true ∧ child s i b = 0 then ((s.1+1,grow s (2*i+b)),13)
      else ((child s i b,s),10) := by
  cases add <;> by_cases e : child s i b = 0 <;>
    simp [jump,Cost.bind,Cost.mul,Cost.add,Cost.read,Cost.eq,branch,Cost.conj,ret,
      edit,Cost.write,grow,child,atAddr,Rings.atIndex] at e ⊢ <;> simp [e]

structure Traversed (cap : ℕ) (add : Bool) (s : Storage) (i : ℕ) (a : List ℕ)
    (endAt : Position) : Prop where
  valid : Valid endAt.2 cap
  ext : Extends s endAt.2
  growth : endAt.2.1 ≤ s.1 + a.length
  whereAt : endAt.1 = travel endAt.2 i a
  present : add = true → 0 < endAt.1
  unchanged : add = false → endAt.2 = s

namespace Traversed

variable {a c : List ℕ} {p q : Position}

theorem start (v : Valid s cap) (hi : add = true → 0 < i) :
    Traversed cap add s i [] (i,s) :=
  ⟨v,.refl _,le_rfl,rfl,hi,fun _ => rfl⟩

theorem limit (p0 : Traversed cap add s i a p) (h : i ≤ s.1) : p.1 ≤ p.2.1 := by
  rw [p0.whereAt]
  exact p0.valid.limit_path (Nat.le_trans h p0.ext.1) _

theorem then_path (p0 : Traversed cap add s i a p)
    (p1 : Traversed cap add p.2 p.1 c q) (ha : Binary a) :
    Traversed cap add s i (c++a) q := by
  refine ⟨p1.valid,p0.ext.trans p1.ext,?_,?_,p1.present,
    fun h => (p1.unchanged h).trans (p0.unchanged h)⟩
  · rw [List.length_append]
    have := p0.growth
    have := p1.growth
    omega
  · rw [travel_cat,p1.whereAt]
    have e : travel q.2 i a = p.1 := by
      cases h : add
      · rw [p1.unchanged h,p0.whereAt]
      · exact (p1.ext.path p0.valid ha (p0.whereAt ▸ p0.present h)).trans p0.whereAt.symm
    rw [e]

end Traversed

theorem jump_spec (v : Valid s cap) (root : i ≤ s.1) (hb : b < 2)
    (hi : add = true → 0 < i) (space : add = true → s.1+1 ≤ cap) :
    let z := jump ((add,i,b),s)
    Traversed cap add s i [b] z.1 ∧ z.2 ≤ 13 := by
  rw [jump_eq]
  split
  · next e =>
    have hp := hi e.1
    have len := space e.1
    have ok := v.grow len (i := 2*i+b) (by omega) (by omega) e.2
    refine ⟨⟨ok.1,ok.2,le_rfl,?_,fun _ => Nat.succ_pos _,fun h => by simp [h] at e⟩,le_rfl⟩
    change s.1+1 = atAddr (grow s (2*i+b)) (2*i+b)
    rw [v.new_cell (by omega),ite_eq_left rfl]
  · next e =>
    exact ⟨⟨v,.refl _,Nat.le_succ _,rfl,
      fun h => Nat.pos_of_ne_zero (fun y => e ⟨h,y⟩),fun _ => rfl⟩,(by decide : 10 ≤ 13)⟩

end GMP.Structures.Trie
