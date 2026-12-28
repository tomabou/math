import GMP.Time.Search.Promote

/-!
# The two forms of a block record

Ordinary Grow leaves a single companion, with no cut. Every other
registration creates the new cut consisting of the newly named block
with its seed removed. Reusing a seed requires at least two previous
non-seed members of its old block.
-/

namespace GMP.Search.Cuts

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Climb Change

variable {V : Type} [DecidableEq V] [Fintype V]

def region (t : State V Bit) (x : V) :=
  Finset.univ.filter (fun z => t.block z = x ∧ z ≠ x)

@[simp] theorem mem_region {t : State V Bit} {x z : V} :
    z ∈ region t x ↔ t.block z = x ∧ z ≠ x := by simp [region]

def Multiple (t : State V Bit) (b : V) :=
  ∃ x ∈ region t b, ∃ y ∈ region t b, x ≠ y

def Single (t : State V Bit) (b : V) := ∀ z, t.block z = b → z = b

variable {n m k : ℕ} {x y z b : Node n m} {t w : State (Node n m) Bit}
  {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m}
  {d : Change.Plan} {xs : List (Node n m)} {live : Node n m → Bool}
  {mask : Node n m → Bool}

def marks (d : Change.Plan) := !(d.lower && (d.bud == 0))

structure Plain (t w : State (Node n m) Bit) (d : Change.Plan)
    (xs : List (Node n m)) (b : Node n m) : Prop where
  no : marks d = false
  one : ∃ z, xs = [z] ∧ num z = d.peer
  virgin : ∀ z ∈ b::xs, Single t z
  cuts : w.cuts = t.cuts
  times : w.tick = t.tick
  pairs : w.dummy = t.dummy

structure Added (t w : State (Node n m) Bit) (d : Change.Plan)
    (xs : List (Node n m)) (b : Node n m) : Prop where
  yes : marks d = true
  tip : (d.tip = 0 ∧ Multiple t b) ∨
    (∃ u ∈ xs, num u = d.tip ∧ (u,b) ∈ w.dummy)
  cuts : w.cuts = insert (region w b) t.cuts
  times : ∀ H, w.tick H = if H = region w b then d.round else t.tick H
  pairs : t.dummy ⊆ w.dummy

theorem domain (a : CutMap t w d xs b mask) (ok : valid A s t) :
    cut mask b = region w b := by
  ext z
  have e := a.of_mask ok.1.2.2.1
  rw [mem_region,e.into,← a.domain]
  simp [cut]

theorem classified (a : Action A s t k x y w d xs live) (ok : valid A s t)
    (l : Lump t w d xs b) : Plain t w d xs b ∨ Added t w d xs b := by
  have e := l.target
  have names := ok.2.2.1.tracked.names
  clear l
  cases a with
  | discover h both =>
    cases both
    · have eq := Names.injective (e.symm.trans (map_ordinary h names).target)
      subst b
      left
      refine ⟨rfl,⟨_,rfl,rfl⟩,?_,rfl,rfl,rfl⟩
      intro z mem u same
      have hm : z = y ∨ z = (config A s).mate y := by simpa [Roll.Lower.labels] using mem
      obtain ⟨hk,hl⟩ := h.line.fresh z hm
      exact (virgin_name h.core names hk hl u).mp same
    have eq := Names.injective (e.symm.trans (map_instant h names).target)
    subst b
    right
    let c := config A s
    let u := c.make t x y (c.pair y)
    have nz : (lowerPlan A s t k x y true).bud ≠ 0 := ne_of_gt (positive u.bud)
    have dom := domain (map_instant h names) ok
    refine ⟨?_,.inr ⟨u.tip,by simp [Roll.Lower.labels,u,c],rfl,?_⟩,?_,?_,?_⟩
    · simp [marks,nz]
    · exact Finset.mem_insert_self _ _
    · rw [← dom]; rfl
    · intro H; rw [← dom]; rfl
    · exact Finset.subset_insert _ _
  | @reuse f scan found diff =>
    have eq := Names.injective (e.symm.trans (map_reuse scan found diff).target)
    subst b
    right
    have dom := domain (map_reuse scan found diff) ok
    have t0 := ok.2.2.1.tracked
    obtain ⟨name,off⟩ := names.two _ _ (t0.exits.last found) (t0.exits.right found)
      diff (t.fork_spec found).1
    have gone : t.labeled (t.block f.left) = false := name.symm ▸ off.2
    have leftNe : f.left ≠ t.block f.left := fun e =>
      Bool.noConfusion (gone.symm.trans (e ▸ t0.exits.last found))
    have rightNe : f.right ≠ t.block f.left := fun e =>
      Bool.noConfusion (gone.symm.trans (e ▸ t0.exits.right found))
    have multi : Multiple t (t.block f.left) :=
      ⟨f.left,mem_region.mpr ⟨rfl,leftNe⟩,f.right,
        mem_region.mpr ⟨(t.fork_spec found).1.symm,rightNe⟩,diff⟩
    refine ⟨rfl,.inl ⟨rfl,multi⟩,?_,?_,Finset.Subset.refl _⟩
    · rw [← dom,name]; rfl
    · intro H; rw [← dom,name]; rfl
  | @insert f g scan found arm =>
    have eq := Names.injective (e.symm.trans (map_arm scan found arm).target)
    subst b
    right
    have dom := domain (map_arm scan found arm) ok
    let u := (config A s).step t f g
    refine ⟨rfl,.inr ⟨u.tip,List.mem_append_right _ List.mem_cons_self,rfl,?_⟩,?_,?_,?_⟩
    · exact Finset.mem_insert_self _ _
    · rw [← dom]; rfl
    · intro H; rw [← dom]; rfl
    · exact Finset.subset_insert _ _

end GMP.Search.Cuts
