import GMP.Time.Search.Nearest

/-!
# Serial records of all actual cuts

The seed's old port supplies the tip on a reuse. In every case the
record names a pair of the present dictionary with exactly the tip
in the cut. No deletion of an older record is needed.
-/

namespace GMP.Search.Cuts.Family

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input Change

variable {V : Type} [DecidableEq V] [Fintype V] {t w : State V Bit} {f : Family V}
  {p : Token V} {x z b : V} {xs : List V} {i j : ℕ} {v : Wall V}

theorem add_sound (a : Sound f t) (u : Transfer t w b xs)
    (eq : v.members = region w b) (bud : v.bud = b) (tip : v.tip ∈ v.members)
    (pair : (v.tip,b) ∈ w.dummy) (keep : t.dummy ⊆ w.dummy)
    (cuts : w.cuts = insert (region w b) t.cuts)
    (stamp : ∀ H, w.tick H = if H = region w b then v.round else t.tick H) :
    Sound (f.add b xs v) w := by
  refine ⟨add_ports a u eq,?_,?_,fun _ h _ e => add_external a u bud h e,?_,
    fun _ h _ e => add_below a u eq h e,fun _ on _ h e => add_least a u eq on h e,
    fun _ hi _ hj ne sub => add_order a u eq hi hj ne sub⟩
  · intro H
    rw [cuts,Finset.mem_insert,a.range]
    constructor
    · rintro (rfl|⟨j,lt,rfl⟩)
      · exact ⟨f.size,Nat.lt_succ_self _,by rw [new_row,eq]⟩
      exact ⟨j,Nat.lt_succ_of_lt lt,by rw [old_row lt]⟩
    rintro ⟨i,hi,rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with past|rfl
    · exact .inr ⟨i,past,by rw [old_row past]⟩
    exact .inl (by rw [new_row,eq])
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with past|rfl
    · have diff : (f.row i).members ≠ region w b := fun e => u.larger a _ past e.symm.subset
      rw [old_row past,stamp,ite_eq_right diff]
      obtain ⟨st,pr,rest⟩ := a.records _ past
      exact ⟨st,keep pr,rest⟩
    rw [new_row,stamp,ite_eq_left eq,bud]
    exact ⟨rfl,pair,tip,by simp [eq]⟩
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with past|rfl
    · obtain ⟨x,prior,sub⟩ := a.localAt _ past
      obtain ⟨y,self,inc⟩ := u.shifted prior
      exact ⟨y,self,by rw [old_row past]; exact sub.trans inc⟩
    exact ⟨b,u.at_seed,by rw [new_row,eq]⟩

variable {n m k : ℕ} {x y z b : Node n m} {t w : State (Node n m) Bit}
  {A : UMP.PairMatrix Bit n m} {s : UMP.Selection m}
  {d : Change.Plan} {xs : List (Node n m)} {live : Node n m → Bool}
  {f : Family (Node n m)}

def Available (f : Family (Node n m)) (b : Node n m) (d : Change.Plan) (y : Node n m) :=
  if d.tip = 0 then ∃ i < f.size, f.port b = some (.wall i) ∧ (f.row i).tip = y
  else num y = d.tip

theorem added_sound (a : Sound f t) (u : Transfer t w b xs) (v : Added t w d xs b) :
    ∃ y, Available f b d y ∧ Sound (f.add b xs (forming w b y d.round)) w := by
  rcases v.tip with ⟨zero,multiple⟩|⟨y,mem,tag,pair⟩
  · obtain ⟨i,p⟩ := a.port_wall u.seed multiple
    have h := a.endpoint _ u.seed _ p
    have hi : i < f.size := h.1
    have prev := a.records _ hi
    have pair := v.pairs prev.2.1
    rw [a.external _ u.seed _ p] at pair
    have sub : (f.row i).members = region t b := h.2.2
    have tip : (f.row i).tip ∈ region w b :=
      u.absorb u.seed List.mem_cons_self (sub.subset prev.2.2.1)
    exact ⟨(f.row i).tip,by rw [Available,ite_eq_left zero]; exact ⟨i,hi,p,rfl⟩,
      add_sound a u rfl rfl tip pair v.pairs v.cuts v.times⟩
  have nz := ne_of_gt (positive y)
  have avail : Available f b d y := by simp [Available,← tag,nz]
  exact ⟨y,avail,add_sound a u rfl rfl (u.contains mem) pair v.pairs v.cuts v.times⟩

end GMP.Search.Cuts.Family
